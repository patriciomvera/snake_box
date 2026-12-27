import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s39768 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162463) (lf 7231844335302459260950) (lf 90117)) (node (lf 1008911880453079184) (lf 10469212184) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 109964048269376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132933) (lf 1130517869235929162) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1400971) (lf 9060171800) (lf 936849887898239002) (lf 1400971)) (node (lf 26941055131661) (lf 7084324429206577840156) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 123158993305676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040902830) (lf 104464610787336) (lf 16040902830) (lf 16040902830))) (node (node (lf 1812111379) (lf 954863185889493046) (lf 101166076182564) (lf 1812111379)) (node (lf 12282388627) (lf 8412724189696705167388) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 114357061681160) (lf 14295916741) (lf 14295916741)) (node (lf 140754267504860) (lf 6493920523659648335884) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 15944730714125) (lf 1035940073541779532) (lf 882802288686039088) (lf 15944730714125)) (node (lf 175926223011872) (lf 900819988146356278) (lf 175926223011872) (lf 175926223011872)) (node (lf 14832804045) (lf 1130514567882424352) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 828744804740546580) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3359079) (lf 855780696290361366) (lf 1204359)) (node (lf 12013887651) (lf 12214255640) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 8486511185782886891584) (lf 14027399365) (lf 14027399365)) (node (lf 135805726957799) (lf 936825693675814920) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7527046280383705464964) (lf 136348502523928) (lf 828759099197227040) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 100066027552796) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 123159530176596) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 104465013489672) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 1116992772475125814) (lf 828755801064947750) (lf 10182728842672787832836)) (node (lf 11437512780695877238806) (lf 918828887084318764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040021) (lf 1130514566540247052) (lf 2040021) (lf 2040021)) (node (lf 3285391) (lf 6125012663782550487052) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489084564) (lf 14228185172) (lf 127556503666756) (lf 990879889489084564)) (node (lf 1153027619828400288) (lf 1008906379203444790) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1008928926708908190) (lf 138001461329958) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359035) (lf 855771900062990356) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 7453367393773962166294) (lf 4630618117)) (node (lf 3154436131) (lf 954873077803057176) (lf 3154436131) (lf 3154436131)) (node (lf 8043708269824413548682) (lf 8043735289215570313288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108541542600) (lf 1071938082556772360) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433745) (lf 10470121500) (lf 909831589071503392) (lf 1433745)) (node (lf 11879702695) (lf 8265006121918684200988) (lf 11879702695) (lf 11879702695)) (node (lf 114912724066449) (lf 14630600794) (lf 114912724066449) (lf 114912724066449)) (node (lf 974951) (lf 114361557975048) (lf 974951) (lf 974951))) (node (node (lf 10256524826167014998022) (lf 136348502523962) (lf 127556100866086) (lf 10256524826167014998022)) (node (lf 9076653869361651925142) (lf 8043681230626878980140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955625000986) (lf 1130500273559961622) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260685) (lf 7674584201973245181964) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 15033171979) (lf 114361960628294) (lf 12819095707)) (node (lf 1613893) (lf 918844280247222330) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 138001058758704) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227973) (lf 8191102047635353419796) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3473791) (lf 720660607472500762) (lf 1237127)) (node (lf 3288637449) (lf 1026940568519524376) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323595) (lf 136352864600136) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693645) (lf 127553683800072) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 1035922481355735084) (lf 747687702794911780) (lf 5435957261)) (node (lf 106114751783085) (lf 8412634117704157593628) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 137998104625160) (lf 14698586323) (lf 14698586323)) (node (lf 17249018089) (lf 122052099489800) (lf 17249018089) (lf 17249018089))) (node (node (lf 50031738740763) (lf 1008916276754251848) (lf 936849888971980842) (lf 50031738740763)) (node (lf 4362575931) (lf 8486511174787770613804) (lf 4362575931) (lf 4362575931)) (node (lf 6241869901) (lf 138001461231642) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 882806691430170636) (lf 3326231) (lf 3326231))) (node (node (lf 87045020344130017658339344) (lf 1138794) (lf 130857453862982) (lf 87045020344130017658339344)) (node (lf 125907840311491) (lf 14227767354) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 138003608961118) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 8191237155624174780436) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3342687) (lf 1044923084546768918) (lf 155659)) (node (lf 2885984291) (lf 864785690750451736) (lf 2885984291) (lf 2885984291)) (node (lf 12027628456416746422278) (lf 112163071557696) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1062977070778040516) (lf 1130534362313244752) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 80999653353768227677749252) (lf 116557292929048) (lf 882790194058133530) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 8043555121041219354652) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 9150611993433217990732) (lf 5436465227) (lf 5436465227)) (node (lf 974965) (lf 999889283538255880) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 127556100849700) (lf 10403094675)) (node (lf 12416491669) (lf 9150593952646429409308) (lf 12416491669) (lf 12416491669)) (node (lf 14832803989) (lf 138004682096648) (lf 14832803989) (lf 14832803989)) (node (lf 25636552798) (lf 666609715362562060) (lf 25636552798) (lf 25636552798))) (node (node (lf 85837127663781805736280084) (lf 13690830859) (lf 936845484885590064) (lf 85837127663781805736280084)) (node (lf 106115691389089) (lf 8265060179407863906358) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 8191029990041315360788) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335435) (lf 3391851) (lf 1044931880639922198) (lf 1335435)) (node (lf 6778298403) (lf 125351036928024) (lf 6778298403) (lf 6778298403)) (node (lf 127557309112516) (lf 1026926275271098432) (lf 127557309112516) (lf 127557309112516)) (node (lf 1108016365787996386) (lf 693635708220506120) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 253969) (lf 85771235573788) (lf 7674638256163890004000) (lf 253969)) (node (lf 1062946280693907620) (lf 954848888547131420) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 1035944469642133588) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 127554757672968) (lf 2056371) (lf 2056371))) (node (node (lf 10182981046451145187332) (lf 116557292929082) (lf 7674638259462424887334) (lf 10182981046451145187332)) (node (lf 105015777091751) (lf 1035922479140782124) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239497) (lf 1130491477332590612) (lf 15101239497) (lf 15101239497)) (node (lf 3449251) (lf 855768600991186956) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 1008926172627337306) (lf 122058139484230) (lf 1302559)) (node (lf 5570601027) (lf 126456051843126) (lf 5570601027) (lf 5570601027)) (node (lf 53332555735073) (lf 1130517866820010022) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506491) (lf 8191075026037589147668) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 936831191234428950) (lf 10000375941)) (node (lf 30239724199971) (lf 13422362648) (lf 30239724199971) (lf 30239724199971)) (node (lf 981897982089117834) (lf 8412697192288196706376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030211084331) (lf 792716001010696200) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695883) (lf 819749699509993516) (lf 8191237162221244547104) (lf 1695883)) (node (lf 12819226795) (lf 9150449837458353291292) (lf 12819226795) (lf 12819226795)) (node (lf 8265082710607389065360) (lf 126458870415456) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040055) (lf 107764890763272) (lf 2040055) (lf 2040055))) (node (node (lf 819742003734659206) (lf 1008911876090232843) (lf 936839987327451174) (lf 819742003734659206)) (node (lf 12953526455) (lf 9150485875051465343020) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350171) (lf 137998776188950) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 7453232280287582666764) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 15301640199) (lf 936856480001867844) (lf 14966841503)) (node (lf 55530505183301) (lf 109958276907066) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821457) (lf 138000521019440) (lf 17248821457) (lf 17248821457)) (node (lf 3227975) (lf 7674638249566820237332) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1677860873) (lf 109960223064075) (lf 6272640667264605274138) (lf 1677860873)) (node (lf 58827026571307) (lf 123152416636952) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 8486457149184428113996) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 101165807435784) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 11543085067) (lf 6494019616045590200356) (lf 3288604689)) (node (lf 97318457409680) (lf 8043735265026314502172) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 137999044263944) (lf 1728707) (lf 1728707)) (node (lf 2056411) (lf 127556905418760) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897410068490) (lf 109960491778120) (lf 999903582290165802) (lf 85232590957989897410068490)) (node (lf 4362575901) (lf 125355869110316) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 1130517866014703642) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 127555697999884) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972785569808) (lf 16644137080) (lf 1071984268622544976) (lf 87046201075363972785569808)) (node (lf 112713432342661) (lf 119853881704506) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 111063426048074) (lf 1876069) (lf 1876069)) (node (lf 3342675) (lf 127553281507348) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 828753600967917590) (lf 548899)) (node (lf 6644097059) (lf 1008900880973791256) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 954868681233039424) (lf 1646665) (lf 1646665)) (node (lf 1062977070777794724) (lf 738667307118723080) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 112710479126669) (lf 126452897726488) (lf 828753601639006240) (lf 112710479126669)) (node (lf 90673421238059478307602444) (lf 774704904928591900) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302214727) (lf 136353133035596) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 104464745021448) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 1026920779927552054) (lf 936838887815823396) (lf 12013723795)) (node (lf 11946721428) (lf 10469851164) (lf 11946721428) (lf 11946721428)) (node (lf 1827027) (lf 1130493675819008012) (lf 1827027) (lf 1827027)) (node (lf 141303889002688) (lf 1044916486805815308) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 88521223397517) (lf 981901276059746388) (lf 107764891713604) (lf 88521223397517)) (node (lf 106115288670369) (lf 8265096208204882935862) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510338079) (lf 138001461313572) (lf 6510338079) (lf 6510338079)) (node (lf 3326251) (lf 6125012668180596998164) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597603) (lf 3482023) (lf 936849887629803542) (lf 1597603)) (node (lf 125905692565667) (lf 900825483422728216) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 136352327729216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365787996326) (lf 792714901499052040) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 385035) (lf 981870490002604060) (lf 101165807747104) (lf 385035)) (node (lf 1433647) (lf 1035913683047759900) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 8412724223781565628506) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1126035161941164210) (lf 96761721257992) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 117108525670533) (lf 123154631229498) (lf 882806693175001126) (lf 117108525670533)) (node (lf 135802102669463) (lf 7822284272944942678060) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354475966664) (lf 138001058529300) (lf 136354475966664) (lf 136354475966664)) (node (lf 3178761) (lf 6051252709085342334988) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 14630838362) (lf 999913478834339920) (lf 2080595991)) (node (lf 5570650179) (lf 918839882200645690) (lf 5570650179) (lf 5570650179)) (node (lf 1585320401323032608) (lf 138001058709546) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3408193) (lf 738671707447132180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 1044946174291296278) (lf 13221666949)) (node (lf 819750800901554310) (lf 13690830872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 1008916274808094792) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535475786) (lf 936831191234035720) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433759) (lf 918828891043889196) (lf 127554086813728) (lf 1433759)) (node (lf 16040583343) (lf 8265042150715703230492) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229187940496) (lf 15301689444) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023607) (lf 107756837699592) (lf 2023607) (lf 2023607))) (node (node (lf 18143619751945) (lf 12885426187) (lf 1044949473899970598) (lf 18143619751945)) (node (lf 136352328261814) (lf 918828889097732140) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675210) (lf 1130534358420930582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 828755799320117260) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293663) (lf 126452897759334) (lf 1044949475913236548) (lf 53330676293663)) (node (lf 55531042021381) (lf 1035940071326974010) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397716005126304) (lf 138004279984176) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490121) (lf 936849887495585812) (lf 3490121) (lf 3490121)))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523915) (lf 6494019610548032061466) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 125351439925272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 8265123241897275113548) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960551) (lf 909815090625380360) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879456909) (lf 100064886734902) (lf 828759099465662500) (lf 11879456909)) (node (lf 1466419) (lf 954848890023739420) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 138000118136840) (lf 1744981) (lf 1744981)) (node (lf 761917) (lf 127558247759880) (lf 761917) (lf 761917))) (node (node (lf 8043492070650799079562) (lf 13422911560) (lf 104465954111536) (lf 8043492070650799079562)) (node (lf 864796144030826654) (lf 136350985551916) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105180088500219139439820828) (lf 1130493677161185312) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3375389) (lf 909804095509413900) (lf 3375389) (lf 3375389))) (node (node (lf 106113677893777) (lf 864776894657298456) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377247941) (lf 123152416636986) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604253569890156580) (lf 16846225598) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473749) (lf 5903651740395191353366) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 7674593214670058078230) (lf 1204357)) (node (lf 15235063971) (lf 11543085080) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 8412697187890150195264) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219142) (lf 101164465094664) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552835717) (lf 9329000472) (lf 7674593220167616217120) (lf 112711552835717)) (node (lf 95119232770189) (lf 7527091322972686172188) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 9150566961834990714964) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 999890383049900040) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 12214919222) (lf 1044949473765752868) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 7527091331768779194412) (lf 65424633159703) (lf 65424633159703)) (node (lf 2023575) (lf 138001058463756) (lf 2023575) (lf 2023575)) (node (lf 3219847) (lf 7674521151578461880332) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682645) (lf 1026937272601968724) (lf 107764488126532) (lf 121506840682645)) (node (lf 869299194036617376) (lf 8412697182392592056374) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101321423) (lf 1130525563267301412) (lf 15101321423) (lf 15101321423)) (node (lf 3359031) (lf 6125039689778361270292) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 909831588400414742) (lf 2483101701)) (node (lf 125905692565637) (lf 105560230330392) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 8486421118188385828936) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835915977) (lf 81368558239752) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723245044590002182) (lf 85769020735495) (lf 127555698163744) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 7379562406379015110684) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 1026940568922259546) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 12752191496) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 475143) (lf 999900283486847014) (lf 1237015)) (node (lf 135802505322647) (lf 864785693569187884) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909905995) (lf 1130491477466808342) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326217) (lf 855771899526119436) (lf 3326217) (lf 3326217))) (node (node (lf 10805829783) (lf 1026943869671735392) (lf 107764890779716) (lf 10805829783)) (node (lf 15235326147) (lf 1035933474257109050) (lf 15235326147) (lf 15235326147)) (node (lf 15101321425) (lf 1130514568553513002) (lf 15101321425) (lf 15101321425)) (node (lf 3522881) (lf 828753600833699860) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3359103) (lf 6125039693076896153626) (lf 73735)) (node (lf 8486322024707295297670) (lf 116555346771992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947084) (lf 126457259802696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 765696601867108360) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 981879286095626284) (lf 1071984265401319456) (lf 1187857)) (node (lf 4362477613) (lf 9150485866255372320796) (lf 4362477613) (lf 4362477613)) (node (lf 6107586627) (lf 16643981418) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161204) (lf 127556502716424) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50029859676187) (lf 918844284475113544) (lf 855780697632538666) (lf 50029859676187)) (node (lf 1414163272303001626) (lf 8486484153190006341676) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 9224371956382669815962) (lf 765696606900404250) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 1044928581433901068) (lf 3162391) (lf 3162391))) (node (node (lf 35736342700049) (lf 15436177510) (lf 999910174259494982) (lf 35736342700049)) (node (lf 112713432342723) (lf 1008922871206674490) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778806339) (lf 16845832262) (lf 6778806339) (lf 6778806339)) (node (lf 3260747) (lf 127556100718612) (lf 3260747) (lf 3260747)))) (node (node (node (lf 352267) (lf 94560952975371) (lf 792718201510559770) (lf 352267)) (node (lf 94569476931722) (lf 868376) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886822541) (lf 9150566957436944203852) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 1071944679626637320) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 900819990360948790) (lf 7674638258362913259556) (lf 14027202705)) (node (lf 1499315) (lf 8412697168098940895260) (lf 1499315) (lf 1499315)) (node (lf 12544308438262509879316) (lf 138001863180296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056413) (lf 5903624713299868942348) (lf 2056413) (lf 2056413))) (node (node (lf 1286173) (lf 981896878281670732) (lf 127555698294832) (lf 1286173)) (node (lf 864796144030826654) (lf 864791191127326774) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853149) (lf 138001058627616) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 1044949472155140108) (lf 3522845) (lf 3522845))) (node (node (lf 864779649745649808) (lf 1008892084880637976) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412670172896167502018) (lf 126450951569466) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474425541) (lf 138002265882694) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391835) (lf 7674539171474529533974) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 720658408449245206) (lf 155653)) (node (lf 1008911880453062800) (lf 1116978477548142616) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670172896167501956) (lf 8043699256020504772672) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307766132901) (lf 1130525565817438282) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1663115) (lf 9328607256) (lf 127555698114586) (lf 1663115)) (node (lf 59926672416811) (lf 7379472334386467536924) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 8486529206778466173004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040706222) (lf 882795691481792520) (lf 16040706222) (lf 16040706222))) (node (node (lf 1812127763) (lf 981884783385329718) (lf 936849888569327652) (lf 1812127763)) (node (lf 12416606373) (lf 8486511165991677591580) (lf 12416606373) (lf 12416606373)) (node (lf 14295916693) (lf 138002668584968) (lf 14295916693) (lf 14295916693)) (node (lf 7986864223) (lf 828743704692031500) (lf 7986864223) (lf 7986864223))) (node (node (lf 18143888187405) (lf 112159515033676) (lf 7674728336952530599984) (lf 18143888187405)) (node (lf 175926222913568) (lf 109963377180726) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832803997) (lf 1130517866417356832) (lf 14832803997) (lf 14832803997)) (node (lf 3326241) (lf 7231799298206673846292) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335431) (lf 3457383) (lf 7231916392896497319958) (lf 1335431)) (node (lf 15235113123) (lf 105557411708952) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035269) (lf 1008911876761583680) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777063) (lf 999876089398525960) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046286980976582794) (lf 774704907143184412) (lf 855780696961450016) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 864776894657544220) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 9150593983432754987092) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 882798990016725000) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 105557411708939) (lf 855777398829170726) (lf 83418980732527781374738436)) (node (lf 1396180759362191382) (lf 954857684640153644) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1843401) (lf 1130517865075179532) (lf 1843401) (lf 1843401)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084556) (lf 14228217940) (lf 1071964475802632260) (lf 990879889489084556)) (node (lf 1597507) (lf 123157516910646) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1130511269750145062) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 7231844334202947633172) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 7674728322658879438870) (lf 2483200005)) (node (lf 3691307043) (lf 981894675969933336) (lf 3691307043) (lf 3691307043)) (node (lf 927853687049044106) (lf 8412670170690432434248) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117020816129425608) (lf 720658405899026440) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695889) (lf 1116978478555529244) (lf 127556100816928) (lf 1695889)) (node (lf 12819243183) (lf 8412580074508629049372) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 136354072559706) (lf 123709085556881) (lf 123709085556881)) (node (lf 974903) (lf 122058139484168) (lf 974903) (lf 974903))) (node (node (lf 10256632915856673923078) (lf 136348770959418) (lf 882796791127900198) (lf 10256632915856673923078)) (node (lf 9076626847213796245654) (lf 8486403088396713525292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955624935450) (lf 138001058545686) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326221) (lf 1044925282898968588) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 1117015861950873696) (lf 15570812998) (lf 14966579355)) (node (lf 46734412128323) (lf 954873077803057210) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101305041) (lf 104465416757296) (lf 15101305041) (lf 15101305041)) (node (lf 3342661) (lf 1044926382947483668) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3506559) (lf 1044923084815204378) (lf 1368199)) (node (lf 162730942447652) (lf 119853881704472) (lf 162730942447652) (lf 162730942447652)) (node (lf 114912724082829) (lf 8043735291414593568844) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 738678302235164680) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731785) (lf 94567328989228) (lf 7674593222366639472676) (lf 2214731785)) (node (lf 106114751766673) (lf 8486421093999130017820) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 81371712356360) (lf 14295916739) (lf 14295916739)) (node (lf 17249018041) (lf 15569829896) (lf 17249018041) (lf 17249018041))) (node (node (lf 50031738707987) (lf 1026930675263766600) (lf 127555698245674) (lf 50031738707987)) (node (lf 4094124077) (lf 1008900881645305900) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 1130511268944838682) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 101164465569804) (lf 3424537) (lf 3424537))) (node (node (lf 87046200935750735069642768) (lf 136348770959466) (lf 8191291228506517274698) (lf 87046200935750735069642768)) (node (lf 125908377182403) (lf 1008926169741606970) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 138004682702958) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 1044942875622146068) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 7231862349700968775702) (lf 286731)) (node (lf 3422855203) (lf 900814488306286616) (lf 3422855203) (lf 3422855203)) (node (lf 98531217785703672605851654) (lf 8043735284817523802176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062977070778040484) (lf 666609712007053320) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 81000833945388945089052676) (lf 119855827861528) (lf 1044942876024799258) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 8264916049926136627228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465223) (lf 1035940071595622476) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 127554354970632) (lf 958563) (lf 958563))) (node (node (lf 12013707411) (lf 1008906378532012043) (lf 882795691616272420) (lf 12013707411)) (node (lf 12349489316) (lf 1026906484061798428) (lf 12349489316) (lf 12349489316)) (node (lf 14295802005) (lf 1130484879725854732) (lf 14295802005) (lf 14295802005)) (node (lf 17249018081) (lf 7453151215494289850380) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280076) (lf 13691347020) (lf 127555160555568) (lf 85837127663781805736280076)) (node (lf 141300197744825) (lf 8412634131997808754742) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690034767) (lf 1130496975964553252) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457321) (lf 1044917586854330388) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597579) (lf 3457387) (lf 104465953898518) (lf 1597579)) (node (lf 6778363941) (lf 7114014744) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 125357211287616) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 720657306387382280) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385041) (lf 900805696441352220) (lf 1044931881311010848) (lf 385041)) (node (lf 1062946280693907596) (lf 981870486714007580) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750412365) (lf 126458065109076) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 101166881308680) (lf 1859795) (lf 1859795))) (node (node (lf 10537312403) (lf 116557561364538) (lf 1044931881713664038) (lf 10537312403)) (node (lf 105015777091735) (lf 94565114003500) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950549) (lf 1130494775867523092) (lf 16711950549) (lf 16711950549)) (node (lf 3514795) (lf 693631313126834188) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 1035947770123173978) (lf 15570763846) (lf 2214846491)) (node (lf 5033746499) (lf 12214681654) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457348688) (lf 1130525563401519142) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522875) (lf 1044923084412551188) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 999881586957139990) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1117002666804314136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 119860189937736) (lf 1679437) (lf 1679437)) (node (lf 59930565173323) (lf 101165136265224) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1302663) (lf 94561892663307) (lf 1044942876427452448) (lf 1302663)) (node (lf 16040452267) (lf 7527172387765978988572) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 15033253984) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130743) (lf 12751257608) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768341) (lf 1035933476472012864) (lf 999890383050162214) (lf 18143619768341)) (node (lf 16711622839) (lf 7822338316140471222316) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 1130514567211335702) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 7674593209172499939340) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140627843104918) (lf 15301927012) (lf 127556502732868) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 13422362682) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101206689) (lf 1130514568956166192) (lf 15101206689) (lf 15101206689)) (node (lf 3260743) (lf 1044931880505704468) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40133852274697) (lf 112159246352395) (lf 828753601236353050) (lf 40133852274697)) (node (lf 58827831877675) (lf 15033171992) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 954875278302806092) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 104464342319112) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 11543863340) (lf 855777398694952996) (lf 5436088337)) (node (lf 864788446912544912) (lf 8265096193911231774748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 137999446966280) (lf 1728659) (lf 1728659)) (node (lf 958557) (lf 999913472794427400) (lf 958557) (lf 958557))) (node (node (lf 120407194837147) (lf 13422362631) (lf 1044942877098541098) (lf 120407194837147)) (node (lf 4094009373) (lf 126455380754476) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 1130525562596212762) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 1071957875780075532) (lf 3244315) (lf 3244315))) (node (node (lf 106113677910173) (lf 774704900767711256) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377215173) (lf 14630469690) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520133) (lf 138002266832970) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375445) (lf 7674755343157132083220) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 855775198732140566) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1026915279751708696) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 116561118134336) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 747674506507681800) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 7113736199) (lf 855775199403229216) (lf 112711552868493)) (node (lf 97318390292645) (lf 94568469331996) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8265123246295321624660) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 882796790993436680) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1035927978913873974) (lf 999889283538534436) (lf 14161207443)) (node (lf 12349374612) (lf 136349911810076) (lf 12349374612) (lf 12349374612)) (node (lf 1728663) (lf 1130494775330652172) (lf 1728663) (lf 1728663)) (node (lf 3162371) (lf 8781316788803793485836) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682651) (lf 981901276328181844) (lf 12752191558) (lf 121506840682651)) (node (lf 141300197695665) (lf 8412670160794827784246) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376087583) (lf 1130511269615927332) (lf 6376087583) (lf 6376087583)) (node (lf 3391789) (lf 6272586620770541846548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 999900282413105174) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 981890277923356696) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 7822338331533634011208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720846502) (lf 101165002031112) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647179) (lf 1026906486007955484) (lf 909828290536620064) (lf 647179)) (node (lf 3288719403) (lf 85769020981276) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1008926170412744794) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991349) (lf 936845484885409800) (lf 991349) (lf 991349))) (node (node (lf 14295474325) (lf 126452897726522) (lf 101166210400294) (lf 14295474325)) (node (lf 105015642841255) (lf 8265006130714777223212) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 138001461182484) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 6125039685380314759180) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 14630871130) (lf 127557308973136) (lf 6375596059)) (node (lf 6644392003) (lf 954868679756480570) (lf 6644392003) (lf 6644392003)) (node (lf 15101321437) (lf 138001461362730) (lf 15101321437) (lf 15101321437)) (node (lf 3440961) (lf 7674584206371291693076) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 1044949472826228758) (lf 13221798021)) (node (lf 1035923583015338118) (lf 1117004865827602456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688581) (lf 123158724870216) (lf 51132458688581) (lf 51132458688581)) (node (lf 13355938164705535475754) (lf 999881586956746760) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695903) (lf 918828891312324652) (lf 1044946174962384928) (lf 1695903)) (node (lf 1450033) (lf 8412616103305648078876) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 136354743648356) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 909834881834975240) (lf 2039929) (lf 2039929))) (node (node (lf 1261025489527668744) (lf 12886040640) (lf 1044957170481479718) (lf 1261025489527668744)) (node (lf 33539064422427) (lf 112161729380396) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029675162) (lf 1130491477735243802) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 855777397084340236) (lf 3195157) (lf 3195157))) (node (node (lf 35736342732825) (lf 126453166194790) (lf 1044957172494745668) (lf 35736342732825)) (node (lf 97926090784102505085681668) (lf 112157300195386) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 1130534360165761072) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 127555698065428) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 85770966892568) (lf 828755800259641370) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 15301640216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 8412697194487219961932) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076833839) (lf 936836688792256520) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14026940557) (lf 864791193073483830) (lf 855780697229885476) (lf 14026940557)) (node (lf 3959873587) (lf 116558702215196) (lf 3959873587) (lf 3959873587)) (node (lf 51132995625029) (lf 138000520839176) (lf 51132995625029) (lf 51132995625029)) (node (lf 1711431637323710524) (lf 130857453862920) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 981871590655615114) (lf 1117002667811340360) (lf 882806693846089776) (lf 981871590655615114)) (node (lf 105565935550638) (lf 900819985864540214) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101305051) (lf 1130494776672829472) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 936825693676290060) (lf 3391773) (lf 3391773))) (node (node (lf 123705863938193) (lf 900805692213133336) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 15033172026) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076771388835266596) (lf 138004682752110) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490133) (lf 6272586621870053474326) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 8191102048734865047574) (lf 1335429)) (node (lf 11476983971) (lf 1116987273641295896) (lf 11476983971) (lf 11476983971)) (node (lf 1477224663142154308) (lf 981890278997311552) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13208400242012121219110) (lf 882782497342062600) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112711552966797) (lf 1105944) (lf 8191102054232423186464) (lf 112711552966797)) (node (lf 130303739125925) (lf 7822239228152575868956) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 8412724220483030745172) (lf 7449862223) (lf 7449862223)) (node (lf 13651122103079349665842) (lf 127554489204744) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1220629) (lf 12214255627) (lf 1044957170347261988) (lf 1220629)) (node (lf 1396146124410372118) (lf 7822239236948668891180) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 135254830104726) (lf 138001461116940) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227907) (lf 1044917586317459468) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682637) (lf 1035944471588290644) (lf 909834889216999492) (lf 121506840682637)) (node (lf 1153027620231119024) (lf 981884781439172662) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321375) (lf 1130496976098770982) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 6272613642368306118676) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 127556100734998) (lf 4630585349)) (node (lf 15369281669) (lf 12885426200) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 918844282260521032) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835899593) (lf 936830091722391560) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187979) (lf 85771235967004) (lf 1071957877122252832) (lf 1187979)) (node (lf 7449468971) (lf 7527136358968959959068) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 125358956118106) (lf 123709085573325) (lf 123709085573325)) (node (lf 991351) (lf 107764488110088) (lf 991351) (lf 991351))) (node (node (lf 30238247673875) (lf 1105978) (lf 127555698212902) (lf 30238247673875)) (node (lf 135801968320663) (lf 105564659515436) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905947) (lf 1130493676490096662) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 720652910891106316) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 1035951068658057312) (lf 936856487383924804) (lf 12819112095)) (node (lf 14161633475) (lf 105560230330426) (lf 14161633475) (lf 14161633475)) (node (lf 17248821471) (lf 1130517867088445482) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 855775198597922836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3383707) (lf 6272613645666841002010) (lf 188423)) (node (lf 3288653861) (lf 14227767320) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939109294114897932) (lf 9150620998433449492552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742821) (lf 101165404733448) (lf 7315742821) (lf 7315742821))) (node (node (lf 1140957193) (lf 1008900883591462956) (lf 6272640672762163413028) (lf 1140957193)) (node (lf 3288702993) (lf 7822338307344378200092) (lf 3288702993) (lf 3288702993)) (node (lf 6107586579) (lf 137998776573974) (lf 6107586579) (lf 6107586579)) (node (lf 141303956300009) (lf 1071964470836232200) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 32437539397651) (lf 954873081225707592) (lf 1044931881982099498) (lf 32437539397651)) (node (lf 1414163272302936090) (lf 981879283881033772) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1810525) (lf 1130496975293464602) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 855780695619272716) (lf 3211543) (lf 3211543))) (node (node (lf 53328528744465) (lf 1117019160485757030) (lf 127556905418822) (lf 53328528744465)) (node (lf 117111478853827) (lf 1026937269984591930) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 138002266783818) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 882786895523250196) (lf 3342667) (lf 3342667)))) (node (node (node (lf 614411) (lf 94567328481304) (lf 1044931880908357658) (lf 614411)) (node (lf 95668988559498) (lf 136347495776280) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854109071898132676) (lf 8412724216084984234060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 765702099425329160) (lf 7449927727) (lf 7449927727))) (node (node (lf 936845490254913676) (lf 918834388602028086) (lf 1044931881579446308) (lf 936845490254913676)) (node (lf 1466531) (lf 981870487788011548) (lf 1466531) (lf 1466531)) (node (lf 12544308434414017740820) (lf 16844898312) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105581) (lf 6051198665889813790732) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236565) (lf 1008918476045942860) (lf 1071957878195994672) (lf 18143888236565)) (node (lf 105015575691422) (lf 105565330604086) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305045) (lf 138001461280800) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 5903633724897170210836) (lf 3178785) (lf 3178785))) (node (node (lf 1008894837821505680) (lf 1026906483658555416) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7822338331541218279556) (lf 15435874362) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425509) (lf 138002668585030) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440987) (lf 6125039690877872898070) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 7674566193072293806102) (lf 548869)) (node (lf 1335331) (lf 819749693805658136) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 8265060184905422045248) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108474179749) (lf 1130534361910591562) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 109960223064088) (lf 909831588668850202) (lf 1155085)) (node (lf 24741897609229) (lf 7527046286976412385308) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1026932872340865100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407076245678) (lf 90164651393032) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570256915) (lf 981884780365135883) (lf 127555698196516) (lf 5570256915)) (node (lf 12416606357) (lf 1008892085552283676) (lf 12416606357) (lf 12416606357)) (node (lf 117112149942421) (lf 138003608223752) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014640652382) (lf 855765302456254476) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 51129505521685) (lf 13690830855) (lf 8191237171017337569328) (lf 51129505521685)) (node (lf 1441187618913386528) (lf 9150485880549023481910) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832738461) (lf 1130525562998865952) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 675621312663830548) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3539303) (lf 792716002487304214) (lf 1597575)) (node (lf 8338730055520019054755) (lf 109955995090968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 123158187999296) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288167) (lf 127552744161288) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046286980775231620) (lf 819740903148535836) (lf 7231916398394055458848) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 900805692213379100) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 125358553464916) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 93463186325512) (lf 2056419) (lf 2056419))) (node (node (lf 10182981044251920580612) (lf 109960223064122) (lf 828759099599880230) (lf 10182981044251920580612)) (node (lf 101717107957927) (lf 981879282807029804) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040033) (lf 1130485979774369812) (lf 2040033) (lf 2040033)) (node (lf 3326211) (lf 6493947545257412608012) (lf 3326211) (lf 3326211))) (node (node (lf 990878240020267148) (lf 1117009264881107028) (lf 111063023042630) (lf 990878240020267148)) (node (lf 4765294659) (lf 1026920777712959542) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051105) (lf 137999849930790) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440955) (lf 720657308937617428) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 8191237156723686408214) (lf 4630683653)) (node (lf 3691372583) (lf 1008916274136809496) (lf 3691372583) (lf 3691372583)) (node (lf 981897982156300426) (lf 116561655005256) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136355080093896) (lf 738672804676943880) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302667) (lf 1116978478823964700) (lf 882793492593016864) (lf 1302667)) (node (lf 16040468655) (lf 864776897476165660) (lf 16040468655) (lf 16040468655)) (node (lf 123709085524113) (lf 125359358771296) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798647) (lf 15570763784) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856606773254) (lf 900825487650652224) (lf 7674728331454972461094) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 900814490588217388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765561280206010400794) (lf 138001461198870) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162383) (lf 6272640659568023879692) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 1117015862219309152) (lf 127556906369098) (lf 12819095703)) (node (lf 55531042021443) (lf 981894675969933370) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101304993) (lf 138001461411888) (lf 15101304993) (lf 15101304993)) (node (lf 3162439) (lf 6494019607249497178132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1677795333) (lf 3539327) (lf 6272631660065350516762) (lf 1677795333)) (node (lf 162730271342600) (lf 14630469656) (lf 162730271342600) (lf 162730271342600)) (node (lf 121509793849541) (lf 8265096220299510841420) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 747685501624123400) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473609) (lf 11543085063) (lf 1044926384021225508) (lf 3288473609)) (node (lf 864788446912544912) (lf 918820093004709916) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 137998641561608) (lf 14295916691) (lf 14295916691)) (node (lf 16712016057) (lf 936859778536783880) (lf 16712016057) (lf 16712016057))) (node (node (lf 85231410240267290920763402) (lf 1026930675532202056) (lf 1071957877793341482) (lf 85231410240267290920763402)) (node (lf 4094124061) (lf 123156845821996) (lf 4094124061) (lf 4094124061)) (node (lf 6510321749) (lf 137999044624410) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 909828289194442764) (lf 3522841) (lf 3522841))) (node (node (lf 87046201075363972919820304) (lf 16644104312) (lf 1044949476315889738) (lf 87046201075363972919820304)) (node (lf 117111747322053) (lf 1026940568519524410) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 138001864179780) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 936830091722801172) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 7674584207470803320854) (lf 548875)) (node (lf 2886000675) (lf 918828887084204056) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 8265096213702441074752) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1044961022799544484) (lf 693631310173929480) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 81000834017446539126980612) (lf 123154362794008) (lf 738678304516898848) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 8412490002516081475612) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6376005711) (lf 126457528238156) (lf 6376005711) (lf 6376005711)) (node (lf 958515) (lf 765703198936973320) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 1008906381418037302) (lf 7674728330355460833316) (lf 14161191059)) (node (lf 12349489300) (lf 125354795368476) (lf 12349489300) (lf 12349489300)) (node (lf 121510330671253) (lf 1130485979237498892) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018049) (lf 7674512144379207122956) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736230924) (lf 1117004866834595916) (lf 1044949474571059248) (lf 85837127663781805736230924)) (node (lf 106115691323553) (lf 918834386655871030) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510338139) (lf 1130500274499485732) (lf 6510338139) (lf 6510338139)) (node (lf 3195179) (lf 5903651739295679725588) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3285391) (lf 882806692101259286) (lf 1335443)) (node (lf 6778298373) (lf 475160) (lf 6778298373) (lf 6778298373)) (node (lf 50032947060803) (lf 12885770304) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071984270166999206) (lf 738671705165299720) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 647185) (lf 918820095219302428) (lf 104465953980448) (lf 647185)) (node (lf 1062944631225090188) (lf 1008892084880883740) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412361) (lf 14227947604) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 104465416192008) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 119855827861562) (lf 8781442903887011250214) (lf 14295408787)) (node (lf 101717107859607) (lf 11543199788) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711852233) (lf 1130496974890811412) (lf 16711852233) (lf 16711852233)) (node (lf 3547567) (lf 7453178237092054122508) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 1035947770391609434) (lf 936859785516154954) (lf 2214846487)) (node (lf 5570617411) (lf 136351656640566) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457348640) (lf 1130534359494672422) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3350935) (lf 6125057704176870785044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 127553415725078) (lf 13221601413)) (node (lf 127005875298467) (lf 1008918473160097816) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 9150566955237920948296) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930565173291) (lf 882787994900283400) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1433735) (lf 864785690750451723) (lf 936836688792567840) (lf 1433735)) (node (lf 12819226791) (lf 7822320292945868685340) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 136354475212896) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 114361960628232) (lf 2023655) (lf 2023655))) (node (node (lf 13745439023113) (lf 105562445267008) (lf 127554489466918) (lf 13745439023113)) (node (lf 136902151184567) (lf 8043699245025388494892) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 1130517865746268182) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 1044926382410612748) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 15301640203) (lf 1044946177378304068) (lf 1318945)) (node (lf 55531042086981) (lf 1008918473160097850) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821409) (lf 1130517867491098672) (lf 17248821409) (lf 17248821409)) (node (lf 3342663) (lf 104465953882132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899086345) (lf 123154362793995) (lf 747682205236772890) (lf 4899086345)) (node (lf 58827831894059) (lf 1117015860944044056) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301381) (lf 116561923440716) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307430383788) (lf 882793492458504200) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5436219409) (lf 1116987274916986924) (lf 7674611236765148987428) (lf 5436219409)) (node (lf 105564995960976) (lf 8412670146501176623132) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569923) (lf 137999715434504) (lf 14698569923) (lf 14698569923)) (node (lf 893021) (lf 127557308121096) (lf 893021) (lf 893021))) (node (node (lf 120407060603027) (lf 13422878792) (lf 127554757902378) (lf 120407060603027)) (node (lf 106115691372719) (lf 11543593004) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241820701) (lf 138004279803930) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 909831587729326092) (lf 3277083) (lf 3277083))) (node (node (lf 123705863954589) (lf 819740897712504856) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853765) (lf 1117012562409111610) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604257418382426180) (lf 138002669486160) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391829) (lf 1044949472692011028) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 7231871356900223533078) (lf 1106053)) (node (lf 11476967587) (lf 1035922479140667416) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 9150539929242110165056) (lf 40136939708425) (lf 40136939708425)) (node (lf 65428391780423) (lf 765688905285599240) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 95118293049477) (lf 9060565016) (lf 7231871362397781671968) (lf 95118293049477)) (node (lf 97318390292621) (lf 819740897981153308) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 8412697198885266473044) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 91264163037192) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 100064618692662) (lf 127554355249188) (lf 12013756563)) (node (lf 1499191) (lf 819749694074175532) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 1130496974353940492) (lf 2023647) (lf 2023647)) (node (lf 3187075) (lf 5682272791614206427148) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 1008922874092453972) (lf 114361961480272) (lf 86322065875085)) (node (lf 141300197695649) (lf 954863183674900534) (lf 141300197695649) (lf 141300197695649)) (node (lf 12913153249393756454942) (lf 137999715713060) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457325) (lf 855768601528057876) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3391859) (lf 127555698081814) (lf 872488965)) (node (lf 11611185285) (lf 1008911876090232856) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 8043699260418551283784) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835916005) (lf 104463536914440) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647199) (lf 1026906486276390940) (lf 936849888300892192) (lf 647199)) (node (lf 3288719399) (lf 10469457948) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 123159932829786) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958565) (lf 999895880608120840) (lf 958565) (lf 958565))) (node (node (lf 14295408773) (lf 9060565050) (lf 909828290939273254) (lf 14295408773)) (node (lf 105015642841239) (lf 8412580083304722071596) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133398278171) (lf 1130517865612050452) (lf 51133398278171) (lf 51133398278171)) (node (lf 3227913) (lf 6272613637970259607564) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 1117012563415990362) (lf 1071971072872398928) (lf 6375596055)) (node (lf 13624713411) (lf 981890277923356730) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 1130511270018580522) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473729) (lf 8191093040436098662420) (lf 3473729) (lf 3473729)))) (node (node (node (lf 882795696851353733) (lf 3506557) (lf 1044957169407737878) (lf 882795696851353733)) (node (lf 1035927981061849222) (lf 981901273039798296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 125357748158536) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355929156955920744490) (lf 127553415331848) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695919) (lf 954857688331354156) (lf 1044949473497317408) (lf 1695919)) (node (lf 3288719405) (lf 8486403079600620503068) (lf 3288719405) (lf 3288719405)) (node (lf 6107603027) (lf 15435907174) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 936856480001851400) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1269787) (lf 1116998270033264704) (lf 1071984265803972646) (lf 1269787)) (node (lf 32439015923739) (lf 8486457131592242069548) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 1130493676758532122) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227925) (lf 7453250294686092181516) (lf 3227925) (lf 3227925))) (node (node (lf 53328528777241) (lf 15436144742) (lf 1071984267817238596) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 13690830906) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 12752191605) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 882809990501924884) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 85771235328024) (lf 855777398023864346) (lf 106507)) (node (lf 783720904639398026) (lf 1117018059967332376) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 981896876067078220) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960527) (lf 999887084514967560) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879587985) (lf 864791188308672523) (lf 7231916400593078714404) (lf 11879587985)) (node (lf 3959840803) (lf 9150539909450900865052) (lf 3959840803) (lf 3959840803)) (node (lf 46734814781461) (lf 16845832200) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105595) (lf 5534689831825006821388) (lf 2105595) (lf 2105595))) (node (node (lf 981870491076804746) (lf 954875280248963148) (lf 101166881488944) (lf 981870491076804746)) (node (lf 105565935550622) (lf 100062672142390) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832853205) (lf 1130496975696117792) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 127552744636428) (lf 3440925) (lf 3440925))) (node (node (lf 123708011454621) (lf 954848888546885656) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 125351439925306) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604257418382180388) (lf 138001863196740) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3539285) (lf 855768601662275606) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 1044926383081701398) (lf 1597573)) (node (lf 12013854883) (lf 900819985864507416) (lf 12013854883) (lf 12013854883)) (node (lf 1477220814650114056) (lf 119859653066816) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 131407277777123) (lf 76970511663112) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 6346382602072256233604) (lf 196619) (lf 1044926383752790048) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 8264961085922410414108) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 8486511196778003169364) (lf 14027448523) (lf 14027448523)) (node (lf 2056439) (lf 1071947978161569800) (lf 2056439) (lf 2056439))) (node (node (lf 46731190509587) (lf 12214951990) (lf 1071984265669754916) (lf 46731190509587)) (node (lf 1396180759362289702) (lf 100067101294636) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1843413) (lf 1130511268005314572) (lf 1843413) (lf 1843413)) (node (lf 3252619) (lf 5903651734897633214476) (lf 3252619) (lf 3252619))) (node (node (lf 121506572181645) (lf 116557293109332) (lf 936856486981271620) (lf 121506572181645)) (node (lf 1153027620231119008) (lf 119858981978166) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14967070927) (lf 1130500274633703462) (lf 14967070927) (lf 14967070927)) (node (lf 3424567) (lf 6493974571253223391252) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1071961174986047510) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1116998268757737496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 112163608428616) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117020816129425608) (lf 999880487445102600) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187975) (lf 10470088732) (lf 882809991307231264) (lf 1187975)) (node (lf 7449468967) (lf 7822284264148849655836) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 1035947768177016922) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 12348604424) (lf 8121147495) (lf 8121147495))) (node (node (lf 30238650343447) (lf 475147) (lf 1071957877524906022) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 9150449846254446313516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 1130494776001740822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 1044923083875680268) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 123154631311456) (lf 999906882167226436) (lf 14966595743)) (node (lf 15235375299) (lf 12885426234) (lf 15235375299) (lf 15235375299)) (node (lf 15101321377) (lf 1130525563669954602) (lf 15101321377) (lf 15101321377)) (node (lf 3178821) (lf 747678906701889556) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3408255) (lf 828750302701420570) (lf 319495)) (node (lf 2617548809) (lf 1117009263874179096) (lf 2617548809) (lf 2617548809)) (node (lf 114912724082885) (lf 13422641224) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 104463939616776) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731789) (lf 1008900880973791243) (lf 828753601907441700) (lf 2214731789)) (node (lf 4362477585) (lf 8043699236229295472668) (lf 4362477585) (lf 4362477585)) (node (lf 12470404363979179180050) (lf 137999045009434) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 141303956299961) (lf 111055641034760) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 50029725442067) (lf 954873081494143048) (lf 101166478835754) (lf 50029725442067)) (node (lf 11584825526706189451290) (lf 119858310889516) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321755) (lf 1130500273828397082) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 7231916387398939181068) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293657) (lf 1106026) (lf 127557308121158) (lf 53330676293657)) (node (lf 125907571876035) (lf 1035944469373550650) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 114361558278224) (lf 15504023779) (lf 15504023779)) (node (lf 3457357) (lf 7453367392674450538516) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155211) (lf 100064618266648) (lf 101165405093914) (lf 1155211)) (node (lf 1417261) (lf 16643981336) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 8486511192379956658252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503516619794991923246) (lf 792723697592205320) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 918834388870463542) (lf 104465954013220) (lf 1204243)) (node (lf 1466515) (lf 119857237147676) (lf 1466515) (lf 1466515)) (node (lf 102762974726246480931749908) (lf 111058526748680) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105565) (lf 6124985642184786214924) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236557) (lf 1026932874287022156) (lf 882809992380973104) (lf 18143888236557)) (node (lf 1581121) (lf 7527172402059630149686) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 1130511269347491872) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 6124994653782087483412) (lf 3211553) (lf 3211553))) (node (node (lf 1008911880453079196) (lf 1035913683047514136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412634141899923931268) (lf 868410) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497681061) (lf 138003608223814) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490139) (lf 6493974572352735019030) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548871) (lf 3277151) (lf 8191075027137100775446) (lf 548871)) (node (lf 2617548835) (lf 94561892663320) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 8412634137495366893632) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307497435301) (lf 1130525566220091472) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217805837) (lf 112159246352408) (lf 999903581216423962) (lf 42334217805837)) (node (lf 59926403964941) (lf 7822194192156302082076) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 125358016593996) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 936838887815544840) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10134659219) (lf 981884783653765174) (lf 882809991575666724) (lf 10134659219)) (node (lf 12013838485) (lf 123155772080156) (lf 12013838485) (lf 12013838485)) (node (lf 14832804037) (lf 16846225416) (lf 14832804037) (lf 14832804037)) (node (lf 25636552814) (lf 7231790286609372577804) (lf 25636552814) (lf 25636552814))) (node (node (lf 51129505521677) (lf 13691314252) (lf 1044942877501194288) (lf 51129505521677)) (node (lf 106115691389105) (lf 7822338321638029361206) (lf 106115691389105) (lf 106115691389105)) (node (lf 8265136760400524181660) (lf 1130534359092019232) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260711) (lf 7674521155976508391444) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3359083) (lf 7674638250666331865110) (lf 1204363)) (node (lf 1351717) (lf 123151745237016) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 9150593972437638709312) (lf 15638077641) (lf 15638077641)) (node (lf 131407143526567) (lf 675621309442588680) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 139275) (lf 819740903416971292) (lf 792721500045443104) (lf 139275)) (node (lf 792728653582860428) (lf 918820090991296540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 9150611997831264501844) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 999892582073188360) (lf 2056403) (lf 2056403))) (node (node (lf 10182981046450943836164) (lf 112159514787898) (lf 792724798580326438) (lf 10182981046450943836164)) (node (lf 101717107957911) (lf 1026915279751823404) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040009) (lf 1130488178797658132) (lf 2040009) (lf 2040009)) (node (lf 3350935) (lf 828747003226963980) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489035404) (lf 1117009265149542484) (lf 114361557975110) (lf 990879889489035404)) (node (lf 5033730115) (lf 125356540198966) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 1130514568285077542) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473723) (lf 7674566191972782178324) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 1044942875756363798) (lf 4630814725)) (node (lf 6912663591) (lf 1035937872303685656) (lf 6912663591) (lf 6912663591)) (node (lf 981896882577490058) (lf 9150539933640156676168) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136355080077512) (lf 747680004065902600) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433739) (lf 819749693805658123) (lf 7674728328156437577760) (lf 1433739)) (node (lf 11745452199) (lf 105563585773596) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322191048) (lf 9150612004428334268512) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 130854232637448) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 981890277923356683) (lf 8191237165519779430438) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 109962706092076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350219) (lf 1130511268676403222) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 828753600296828940) (lf 3211535) (lf 3211535))) (node (node (lf 14966579351) (lf 1035953267681312868) (lf 127557309022288) (lf 14966579351)) (node (lf 46734412161093) (lf 1008916274136809530) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 1130511270421233712) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211591) (lf 828755799856988180) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899020805) (lf 9059893259) (lf 6493992588950267789338) (lf 4899020805)) (node (lf 1400875) (lf 1026943867054456856) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 8412670172889455689804) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 792721498568917000) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957257) (lf 11543830572) (lf 8781397866791225835556) (lf 5435957257)) (node (lf 105564995961004) (lf 112160655638556) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794259) (lf 137998775795720) (lf 1794259) (lf 1794259)) (node (lf 1153058410315186360) (lf 999910174259494920) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85232590831888008332066826) (lf 1035937874518523976) (lf 909831589742592042) (lf 85232590831888008332066826)) (node (lf 4362575917) (lf 1026915280154820652) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1130514567479771162) (lf 6510321741) (lf 6510321741)) (node (lf 3162395) (lf 936849886958714892) (lf 3162395) (lf 3162395))) (node (node (lf 87046201075363972919787536) (lf 16643981323) (lf 1044957173300052048) (lf 87046201075363972919787536)) (node (lf 125907840344261) (lf 1035947767908483130) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 16845881414) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342673) (lf 999880487445512212) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 1044925283570057238) (lf 548883)) (node (lf 3422871587) (lf 954857684640038936) (lf 3422871587) (lf 3422871587)) (node (lf 12027736546106338197510) (lf 8412670166292385923136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1062975421309026468) (lf 720652908340805640) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81000834017453136196747268) (lf 125353386082328) (lf 1044925284241145888) (lf 81000834017453136196747268)) (node (lf 90673421238057828838834188) (lf 8486276978811053899804) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449747535) (lf 13691076684) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 101166210138120) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 1026920779659116598) (lf 1044942876695887908) (lf 10403111059)) (node (lf 101167016476820) (lf 126454307012636) (lf 101167016476820) (lf 101167016476820)) (node (lf 990909030104334484) (lf 1130491476795719692) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248821441) (lf 8191020978444014092300) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397525) (lf 1117004867103031372) (lf 1071984266475061296) (lf 88521223397525)) (node (lf 141300197744801) (lf 112162400469046) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510338127) (lf 138001058660388) (lf 6510338127) (lf 6510338127)) (node (lf 3244331) (lf 6051225691885624573972) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3342703) (lf 101165136658454) (lf 1597587)) (node (lf 11611185315) (lf 136347495383064) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 1116998268758081600) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108013067185963174) (lf 747678904554258440) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 253963) (lf 981870489734168604) (lf 882806692772347936) (lf 253963)) (node (lf 1062946280693858444) (lf 1026906483658801180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 136353669906516) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 882802288551657480) (lf 1728691) (lf 1728691))) (node (node (lf 10537312389) (lf 119856096297018) (lf 104465954029606) (lf 10537312389)) (node (lf 135802102669479) (lf 1116987273641410604) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950537) (lf 1130500273425743892) (lf 16711950537) (lf 16711950537)) (node (lf 3383707) (lf 7674539165976971395084) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 119856096428122) (lf 127556906319946) (lf 6375612447)) (node (lf 6644359235) (lf 900825483422728250) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401457250336) (lf 1130500274902138922) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375425) (lf 6493992585651732906004) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 7674755344256643710998) (lf 11074183301)) (node (lf 127005875364007) (lf 112157300195352) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162635) (lf 8486511190180933402696) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030076604459) (lf 82468069883912) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 900814492534374444) (lf 999887084515278880) (lf 1695879)) (node (lf 16040452263) (lf 8043681221830785957916) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 126459138850916) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577781943) (lf 15570812936) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 12886007872) (lf 8191291208715307974694) (lf 18143619768329)) (node (lf 16711688377) (lf 8412634126500250615852) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 1130525562327777302) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 6494019602851450667020) (lf 3326223) (lf 3326223))) (node (node (lf 53328528793629) (lf 15301959780) (lf 8191291225207982391364) (lf 53328528793629)) (node (lf 46734412128261) (lf 1026932871938015290) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345375905) (lf 1130525564072607792) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457353) (lf 101165002440724) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899151881) (lf 126452897726475) (lf 1044926383350136858) (lf 4899151881)) (node (lf 58827831861283) (lf 1035953265466703896) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323589) (lf 9150539935839179931724) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 87965628104712) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 100059450884107) (lf 1044928583044513828) (lf 10805715085)) (node (lf 105564995944592) (lf 8486457122796149047324) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 137999849668616) (lf 14698569875) (lf 14698569875)) (node (lf 892989) (lf 1071971067906097160) (lf 892989) (lf 892989))) (node (node (lf 711654513434574986) (lf 13422362635) (lf 1044949474168406058) (lf 711654513434574986)) (node (lf 106115691372703) (lf 1116987273641803820) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241755165) (lf 1130534358689366042) (lf 6241755165) (lf 6241755165)) (node (lf 3326235) (lf 127556100653068) (lf 3326235) (lf 3326235))) (node (node (lf 123708011454623) (lf 85765799510040) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571875973) (lf 1026943867054456890) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604257418382426148) (lf 138003609010270) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424597) (lf 1044957169273520148) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 747680006213517334) (lf 1138821)) (node (lf 12013838499) (lf 94565113888792) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 8265123235300205346880) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 792710503452475400) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479093893) (lf 7113736203) (lf 747685503771656224) (lf 112710479093893)) (node (lf 130304007577771) (lf 7379517370382741323804) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 119860995244116) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 936839987327189000) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 100064887128118) (lf 8191291207615796346916) (lf 14161240211)) (node (lf 30239992635415) (lf 7379517379178834346028) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826967) (lf 1130500272888872972) (lf 1826967) (lf 1826967)) (node (lf 3195139) (lf 7231799293808627335180) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 1026937272333533268) (lf 15570813112) (lf 88521223348365)) (node (lf 141300197630113) (lf 116560447045686) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321435) (lf 1130514568150859812) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 6051252713483388846100) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 104463671541782) (lf 1409359877)) (node (lf 15369347237) (lf 1026926274868150296) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 8412634141893413404744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608659657) (lf 882786895388639240) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647215) (lf 1035913685262712860) (lf 999900283084193824) (lf 647215)) (node (lf 7449485359) (lf 1116978477548388380) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 9150593986731289870426) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958549) (lf 127555160375304) (lf 958549) (lf 958549))) (node (node (lf 954848892909928580) (lf 9329000506) (lf 936849888703545382) (lf 954848892909928580)) (node (lf 105015642742935) (lf 8486367059599694495788) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398212635) (lf 1130488178931875862) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 828750301761896460) (lf 3260681) (lf 3260681))) (node (node (lf 10805829787) (lf 1117012563684425818) (lf 130857454469230) (lf 10805829787)) (node (lf 14161584323) (lf 1026926274868150330) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 138000118366250) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506497) (lf 6494001592850987663380) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3539325) (lf 6051252716781923729434) (lf 1105927)) (node (lf 1035927981531652230) (lf 1026937269984591896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 9150611991234194735176) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164155175485482) (lf 720660604922314760) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7600842271574581133446) (lf 981879282806915083) (lf 1044957170078826528) (lf 7600842271574581133446)) (node (lf 4362477615) (lf 109961632350236) (lf 4362477615) (lf 4362477615)) (node (lf 5704933395) (lf 136354877866086) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161204) (lf 999906875724562440) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 32437673631771) (lf 918844284206678088) (lf 828759099868315690) (lf 32437673631771)) (node (lf 1414163272303001642) (lf 116559775957036) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 9224362949183415074970) (lf 1130494776270176282) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326229) (lf 8191120057635816423436) (lf 3326229) (lf 3326229))) (node (node (lf 53330676293661) (lf 15435874315) (lf 936859778536783942) (lf 53330676293661)) (node (lf 97926681115941660810297348) (lf 981901273039798330) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181475939) (lf 16845881528) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 909831588266197012) (lf 3244363) (lf 3244363)))) (node (node (node (lf 221195) (lf 94567060045848) (lf 1044928582373425178) (lf 221195)) (node (lf 95669055742090) (lf 15435874328) (lf 95669055742090) (lf 95669055742090)) (node (lf 121509793800333) (lf 119860458373196) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 127554086502408) (lf 7449960495) (lf 7449960495))) (node (node (lf 14027071633) (lf 900819990092513334) (lf 792723699068698660) (lf 14027071633)) (node (lf 3959840787) (lf 8265123215508996046876) (lf 3959840787) (lf 3959840787)) (node (lf 12544308438262509879364) (lf 16845881352) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056429) (lf 5682263784414951669772) (lf 2056429) (lf 2056429))) (node (node (lf 981871590588432522) (lf 954875280517398604) (lf 936849889374634032) (lf 981871590588432522)) (node (lf 105565935485086) (lf 12214288438) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832853197) (lf 1130500274231050272) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 8781559983183671934988) (lf 3490077) (lf 3490077))) (node (node (lf 123708011454609) (lf 981870486713761816) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 15301640250) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132963) (lf 1130517868833275972) (lf 130307766132963) (lf 130307766132963)) (node (lf 3359067) (lf 7231817313704694988822) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3539301) (lf 855777397755428886) (lf 1138823)) (node (lf 15235080355) (lf 100062672109592) (lf 15235080355) (lf 15235080355)) (node (lf 1477224663142137864) (lf 8412724209487914467392) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 128108608643239) (lf 909804095508938760) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7526974222789667537028) (lf 1138712) (lf 8781397864592202580000) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 8412535038512355262492) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 1008922871877861460) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 792726996127137800) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 1116992772206690358) (lf 6494019617145101828134) (lf 46731190542357)) (node (lf 1396180759362289686) (lf 900814488306401324) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1745097) (lf 137998105100300) (lf 1745097) (lf 1745097)) (node (lf 3260675) (lf 6051225687487578062860) (lf 3260675) (lf 3260675))) (node (node (lf 720662262378037388) (lf 116557561544788) (lf 999906881764573252) (lf 720662262378037388)) (node (lf 1153027620231053472) (lf 8412724203990356328502) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14967070879) (lf 138001058676774) (lf 14967070879) (lf 14967070879)) (node (lf 3522871) (lf 828750302298767380) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 882787995034877974) (lf 2483134469)) (node (lf 1368103) (lf 918844280247222296) (lf 1368103) (lf 1368103)) (node (lf 981897982156300482) (lf 9150503904843137646664) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136355080093924) (lf 127553281097736) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302673) (lf 10469212171) (lf 104464342630432) (lf 1302673)) (node (lf 11879702699) (lf 8043645193033766928412) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 126458467762266) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 111063023042568) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 1138746) (lf 999903582021730342) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 7822320301741961707564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625001034) (lf 1130496975025029142) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244301) (lf 855774098549407756) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 15033491552) (lf 127556503715908) (lf 10671579287)) (node (lf 1017928978064244931) (lf 1116998268757737530) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 141302345490641) (lf 1130534359763107882) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195205) (lf 7674593213570546450452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3441023) (lf 855771900465643546) (lf 581639)) (node (lf 3288653833) (lf 1008926169741606936) (lf 3288653833) (lf 3288653833)) (node (lf 121510062301387) (lf 1117002666804592712) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742765) (lf 84667093172232) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473613) (lf 1008900883859898412) (lf 855775199671664676) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 8265060165114212745244) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1745107) (lf 16845881461) (lf 1745107) (lf 1745107)) (node (lf 16712130745) (lf 114354578571272) (lf 16712130745) (lf 16712130745))) (node (node (lf 50031738724379) (lf 981894678989979720) (lf 909828291207708714) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 8412724198492798189612) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6241869909) (lf 138001058578458) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 1044931879968833548) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293649) (lf 868363) (lf 127558247759942) (lf 53330676293649)) (node (lf 117111747289283) (lf 116555346772026) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 138002669437008) (lf 15369789635) (lf 15369789635)) (node (lf 3490125) (lf 7674728321559367811092) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1269899) (lf 100064886702104) (lf 909828290133966874) (lf 1269899)) (node (lf 26941055131685) (lf 6715389547731715719196) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 1008918473831350348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040902862) (lf 101166075904008) (lf 16040902862) (lf 16040902862))) (node (node (lf 1543675923) (lf 954863185621057590) (lf 882806693040783396) (lf 1543675923)) (node (lf 12282388643) (lf 9150566931048665137180) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262509764628) (lf 138002265882632) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1941725) (lf 6272559594774731063308) (lf 1941725) (lf 1941725))) (node (node (lf 51129505521691) (lf 1026932874555457612) (lf 127556100948016) (lf 51129505521691)) (node (lf 175926223011888) (lf 8412616117599299239990) (lf 175926223011888) (lf 175926223011888)) (node (lf 15101304989) (lf 137999447277600) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 6493929535256949604372) (lf 3244321) (lf 3244321))) (node (node (lf 8265006124671624773776) (lf 85769020735512) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670170696942895236) (lf 16643981370) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909316706469) (lf 138004682096710) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178845) (lf 828750302432985110) (lf 3178845) (lf 3178845)))))))
set_option maxRecDepth 524288 in
private def p39768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7da16fc2df091e340a0fbc05b01be0a0415d807925da07dc06b84870e9907de37480c303ee16846f08b5d0b1a2d92976c08311c6193c6ed52cb8d52357c961818f061937061ba80070e4637026c5c083093a035a391d2d725360b3403186f90dd20ca495d837b04a2031406981a90392070401882050426068c22487231b1635dc6ae8d171b1a36bc6e78dcb02fa14f41428a889b17016c6c592cb25e609fc1408d10a597016c97a8d969b171be40d186e91a2a362c6ad8d751b7236f4144817d0a7a2a22391c1c5018a4a6c9768d3e800f0b34031800704264b2c16683750dea1c8c0d481c9038a07040dd83a106e60c5497747978f2e02e297cc8370eb94bbe03e92e71b824bf4940cd4319ea016c15b80e51af2357c977814f02061e5e3a5923b027d1c8e166928100fa4b9c03183750dea0ddc1bd80d706fa0e8419b92db25f209f497e93011b821c8c6a1474d81721d2438e875d02891c8e02d84870d4e1a7416f849f0a350b7e15b92fb01721d3416f87230f2d4c066a181b11abd35ae97f8d6b036a34da97fc1b10366353a97ec07700f2356a97dc0ed01ca340a97cc6a925e20c3297bcd5b036234fa978c07d032e4a42975c8470eb1001e00382cd00c61aa49758250a573016c95c5293a5261cc2977cd431bc2016c24d80b8a5d30b3403192cb86520942003c6f7059a01f497382a906ea1ba400d802d00624ac497880bf01a606a40e481bb01420274224844b02f2001c0e292e8800f00b495882050dee0b3497382a900f20aec977805b000e4bd46ae8dcf1b96040c24d853d0c9e10d496581668edb20b43b652f584c209fc67f92f3857601e437484950c9e2d6c139878d0e321d1c05c80e91aa614f46c240079b1a35546b88d991b2e040c0748006a5e30b341bd83291b1e37041308cf4a5df1bdc16692e705524bb41bd8329066e350a976c02d256200c437480d3039207142248d411a7634dc6a58d4f04fe193c29e8b5aa5d34ba469f52eb86520c2a940c6f5017e03bc9404d939b2633b420a8d94a5d335d46d78d5b1b7a36e407482b700ee040c003c49b0a7a001a973c21b04f54b96309840ea5c70e1c1948372a5c30df496fc31506e54b761668342a5b7064496152d990921da296bc6f725ab0aac157808105924b42969c2af25a3085413d52cf908e1f123ecc48b00be06cc05c87490e3a1f24204472190921d1a003c1670ed21db438c87210e8e1f6405c800708614b360dd82c3071a0dda965c76d105a1f62964c77b03c54ad6081805b25694b1e1bb80d706fa121c962c1e101724a4c3bd52c38dd24b0603f8172a57f1aa434e806100c60d0c94652bd817e0b9295dc1bb07120dda95cc103256f02e495ac74925671c743ae8140a563070493e52af820e0522956c75f105a1e1a955c1e1255304846f1c77d0ea721243a94375a54a4aa46f1834906ea0dea954d2a506ea0dda94dc08125354a9e2318444a467020c91952a58d4e1a740e492a3838a146a950c85d1053213c414529f8656052294ec2c301e20ba294ac6e925294a6e1648276a5330cac1c48372a52f01fc94ac10f02ed4a4e4238744a523012404e528f892e37fa946c0cb019a0dea945c0bf251303041bd528780c60b34942c21304a14a0e03182cd0426094a940c3a106ed49fe35d870723f61b5293ec6e924f701fc0bb51fd8d7647f2684d1fb0dad0dd616682c31ba636b412f8d0886e70dd406883728f3f034c1bb472d8e5a1e7a93cc21d043e1ac2048c585012149de11f831ca4eb13e43f986d90e571cac42152738ad207542d6418982be0622938c8390e5f1cbc42c926f8d761c2292cd2590f4149b617c830ca4d71edc1c05269842e00ca933c72f0f5d4996397885924c1498e10a804b047949863618708a4bf0e0418f925d8f5e1e6642d8798a4b715dc38047758eea1fbe41f87ee8fef216c3fb525990b620e2394c7290f3a0c7a92bc6b124ab00b401785e6812307c404881a2a4a70b1c13a52518b02199c1f8847a89b7135426d83d300261ef44238712a49f1b542d584d1907a20fc40744c7898e030c268524d8d860c72925c019005e0fea924c081042a491e1648274a48b1bf42be81fd03f606ec1cd52438e16191a920c0bf0186168291fc0c301a607ea91ec7cb247720b43af52398192033c01952378d6a17d440cc6f3103220fc4284217842e0864358523581063414919c4a3089148c63728530a45f129c06b522d8afa1202915c489096948a62999217243120064238800a44f041c09b42038afa12120fec203017e07f2912c66b0e01488e2e09221893e133a90fc0f5243b0e4417645cf908e1f822e3c2c50d0916fe2e785c70e0116d62df85b50e01486e24f84cf017e168290cccff0a7a34122dbc1bd03f207ec38785b70e01485604183b52429485e0de85c1093e168290ac45d093a1102909c4e909d61abc907830aa4231bcc1bf884d109e1ec2907c23b046600ca906c5850e01482e42d884aa4130b2c13b52078d661b5c2f792059076205e4278816a4070a2c37987951062214a900c66b098b15f438044bd897a131406b51ff8d661aec319866f23fb1b5c38391fb907247e642d8858a3ef1acc8fac6bf0db147ce8f9836106d22ad28f9cac706ca2ef28f8c36906d62cea8f7cac706ce2a4a8f6c4e309ca00ca8f5c2f306c20d5a36ac6b30da9) (ReplayFast.packedGroup 6 0x4dc602d837f07020b6416b81ad04e604fc97c878ea6df20fc41e536d9ac21c8c6a2536ba59a4b5a9b4d367038a1c8c1958149020e349a9b3cd37245234929b2cd4326c71c8c6af47ed909e1fb29b0c30d2452357a9afc4491bd54d7613d8db2a6b70e1c6af535986c24d24933c37f24ce1e829abc1f5073d4d560a78ce8a6574cac6f5535180fe4d429a9c1c106f54d4613c8277005a034493e534fa5e20e82391c1bf0e454d2e03f86e926954d3603f86e9006a00dc68d8d33269704240ca8174a6930bcc1ac52f181de4bc29a2c14f029a34a496d8d0aa6830b44397c4a10d05164e16986d7016620e42c9872ea67748a418652a59ab6193c6b340af85a64a9400380af26754a9605792a52677367c12f8cf4a54b0b44952837b066e4cc697d93078d4e1a7428d52fb894e1a0a958c4a101ad370615982b51b3534ae25385a083ef016c6de8dc1036a0512057c2d3015e22e40fb8d2b25620ca4677826106123622958c0af05a622e438ec2d10e3a0dea94fc4971b4934ae168929925761a743538d2b06520dec0e4851a9a571be40d08d3d1ae6355c695814b02f627aa94cc1c506560dea0fbc2d311720b440e081f6a52309846c4523585a21a0a914c10925612d6e05f80c525211c5603081c5253d02be05782d10e2a1c7606986828e2b02bc16881f685bf36040d68d4a815f0b6c05781a9056a017494d86e905be2d6c595825f268e05842c98cf11a0e33a4106927d04e600b400c802f01fa04243c7823d246a339441b860519fe1c6c67c83a7008a004a16fc2db03520dd494d87150e321c7490c807f05be03540fbc1f706f548669928d37035634e238ec2db0e2a06a4391933f03564d0238cc1a91aea06ac0d68d5b0e4634fa38ac2db06ea4a6c94c92bb018e03549a282df8c9e097c0d486e919ce33fc0d8844919d200bc93e42db85a602ca0fbc34906ed02ce1ba88b904be02cc24c8cfa81670dd445c80b304be03a402e82b7000e0b6c678807901721d1c3a487190e3a1e343c282df03ee1a9434e8cfb0c66185c98341f78d4a1a7431981f685bf083403c805d056e09f496b82730c9e33fc67d92a70c2e0b7c970824a85b70204164827725ae0a649a340b391720dd49a09219056e1ba40dd92bb0712030406380d505920dcc0fc831502f202cc16d92d701364b6c22287152662039497d8cf119d248a432782dd18354cc697e93488e2b4bf46b38d4b19fe040c072874c81671ba405680b3091e125424d849919f64cec38a873b25ee380490b8e02a5ef1ba4222932b089634b601a808a85b70e241b9831525760b2406a80c700ba0adc37482db08924cc401792b125fa02e43a4871d0f0a097c6788cfb041a185c12542db85b6097c67f42db87120dcc18a92bb059206ec90c805d056e01ec69692db25ee193c16d934984be339c674932782061d3216dc6e901ca4bec674922905b62d6a97bcd3f1b824c9c97b4d2d80f6017415b934901721d1c3a487190e3a1e343ae934b1a7e370497b818f1a594d2e03d82b7041a193c12f827305023382696cd3f1a5a33c40a6813ea693039406f8ce0a68f096c12f8ceca4330714195929906e60dec1be80c701aa0b24994872325fa48649a2c25f19e14d0e3bf8735906e1cd290cd2190e464cfe12f8ce8a4331c8c03086f90dd2052401781070892068499d87150ef64d0490c825f19c9486690c933ea683097c67552198dd205ec0a88cff0c9e145c90c8afaa67f097c675817b03c14cee02e82b70e8a02e424c825f19f522e61ba82b7000e4cfc97a933b00c20714195929906e60dec1be80c701aa0b246cd81490e46355c6b981ab266e1be4374802f020e112469581a11b4e05ec32788b915f602e429e87451b561c542d0877b0b46079299dc00725ea4cfc1ba86e91a7a4cec0d481ad036235cc6ab92bb00fe49f496d80d5059200bc96b8d131b3611241408da70c9e2db297ac07300ee01e46ab8d9b03824bd299fc0e519dd4cee0038d3d265e016c1ba9337056e02e43a4871d0eba4cec6b9838906e64cf618a874ca6774cec0a78ceea6774cbc99cc05b02814cde24c8da48e9b016c3a6532f81fa040c997533590b61e82999c0f70b960802998c0e501be4bec9538ce0a65f4ac46ab532d81a60dea995c6e90106111468f84631bf54ca607480e519d54bde03d92f70e994c9e94d80e519e14c960d681b11aa54c8e354869d03764aec1a1837aa643369c30b8df88e7b212439e531f9aae185c6b2520b8d361bcc905883290b31c24379920b10b148a69148ceaa63b012c04e531b83ea0e82983d30719a94c660d5817d0172022c98bc745108e1cea98ac6e9197e2fec0af8b0ea54f12749535313892a12646fc47278f9a02e4393874ea6231c74987c74901714c3641b87c8a617017402f8da4a613185c98152a780fa1ba4953530784d62fea982c6f50d521a741a183a106e54c0e1d5840ea603185c20552f5a4fa0b24979c02d04f54bbe164827aa5db4b6c6bb5295835606b46ae92951a814b2e24c8dc8a503193c1d5853d086d1c8e03f929483ef2dac3388b6c800f001c96b929b06ea1c8c0fb8db09b8303f408192b11ab507de1ba80070e460b3437a80791b8207dc1d0837306ee0c5419b81a90392070494041f79b820dd4003872325ae0b340dd837706f60c5419b8d191a86018c96581b10206)) (q (ReplayFast.packedGroup 6 0x11a404d8df51bee09dc2458db5057202e29cbc03901a2365c12f93969b271be49c881a30342034402c807104be09746c98d97272f4d646e54d9381a6034406286e9088a11a46c9935906124c146e253958df207349c881a302f2053c07181a901a6031402c86e91aae01dc0818cdd0eb21d7442388370e621dac0b393951b4e111495384691b4a36a46d18417007601c29cac53d272736ac0e48da0a723070c3919306a5cb0acc6e24dad8d0636b212cc0d301a2032c06286e91bd611246f3803107464b9412c528581a2032c942538f882a102a9c6c61304a54e2e2d384b6a713034c06886230d0d4a3e24d928ea70f02fc06882eca70b09f41725383892e35229a9c2c326a54e0697c876a8e43004c05c87210e2d36366c68daf25a3020496852e7842a4b9a9bfc0d5099d4df62248dca8f8320dc3e05377884a0fea3e6c7ad0f994dd615880f11b424dc61c382eca6d701f414a8276a6cf0b143415317a62e02e29a5c7470171173e05c84b70b9e1d129a2c08126494ba60bc817d263a3462973c081052609e2962c21325d135c602c80db1ae134c60a68d309ae302240388d6d8e6a1cfa66ec103027d1e8603187a0985f070453dc2c306ed09c603c827085eb07041a34173816633740b98a7b05e92dbe3c58263251a210253dc72300fe1aa434e86f7036e4b6c9b58341068e4c9415580f507224dda3c5c6b31ad91e2693e8109034d05ce6b88cdd0e4601fc05986e90d521e2c17a81cd036e05cc0c7830d258a0d2c53d8c2f16de20f43d9883f0f124b9a41ec36705b20e123c5c6b31ae23374391807f01661ba417a81cd036e05cc0c792c51ada210441e8831107e1e2c3d9934525ce28ac51c836307014b9e354869d25ce098c11f8347259a34bc0a68d40a68b2cac59c933b86c20e02973c2d9185947f61b0837e9ae3089c66e807f0dd21aa417a81b702e6063c18846d9857e09ea17ac0b305ea0d2436c4d2990ba1e8e42787a2912f016407181ad03c204fc97c877e8d1b01fc37481730df249f408481a7010a1c8c34646d999ba1c8c05986a90d3a4cec1a0468da68a34940a88d3885eb337439180b30d521a7417a834106860704166837685eb337405983151a5228ac44b8a3906c21a341bf82d304be0d2c53d86b323fa35b4337883b1172213c9b687a306b20d6c17a82f726e11a3651587b10f661ee4427883f0f761e8c41e886506b21a34349870926ea1b6453d4d298e4601fc37486a90d3a1bdc6b88d2902a2053c692936725ce3502694c72300fe1ba4354869d0dee35dc69c814d1a5248a4973d34b02120d1c0bb82c1017e4b9c172937b86120ab26b8c26126f634e46b8814d061234a29bdc151029e34941848d3a99bb3374674537986920d026a8c0f505d9349e3f387ad0e85337666e8d27016635846af83291aae09746a8537785820bb29b4cd5526b303c414f82e4a63b01f4078829f26394cfe9668d5c99bb357c67493591aaa4cfc66e80b306964da45158a3914f60d846b083291aae097c1bf8d6d26e74dbc3d9536982361be40a681511a6e354c0dc832d1aae097c6ae80f503f2069414f82eea6b3046c3549355844e0c4299fc11b258a02ca992c21b058e09ea962c6a906920c3294ac2c104a11b5e36b92938de620ec427884ca51b20c43c5527581724a4c0384d51861235525cdc2c50e5d2de63418d50943f1acc26a855f24e91cae39587f28f430b0494240b381664d622c9c38706e502ce0598935126e164c184937f06e64ddc51545938166164c9b68d3326e628aa2c9c0b316ea24d449b837314564df49bc40b38df21ba45cd8593122a2de448b928d26b20e241c387a10e4648a40e0837b02e60b440d38085143e4dec9a28ceb035a052c0598e308f432de41c383891aa64a5416682d10f424d8294ad2991a6e4d5450f528d9bae4db42c9937f061234cc9b98a1e9adb1aec36b4593973635b42c983731bae4db41848d3326e628e22c9c59326b13426354933a8f434cfc6ae45939ada1b0c37486f506120d3c2c9936d19be3584699807f26e629ec53187a1073e06dc0b981f514d21634684926e8f434db4699937305e60e4494683590f42216c41c91f6a51b1be41b18365142e27fc449c29f034d164e1a78d6d06121b0c5cd86e907124a341c3932500fe07049be817306f629ec449889714c605e415882d10d660dd42c98d77252a33cc96580e325894d8645c8d9ca64b0c2417986f926f206846ae89ff06ca0d643d28ce9107e097c3ce831c9adb2e6c354830b0622046c9b0937f071248a4946838726d24c946aa8d5d04b602cc6ab8d6d05a2188c12b537f8d520c4434e86a726da358409c810924fa070c28d536186a20d3c1b9894d14724d846b047f9909e1fe29bec7230df21ba41c48387038205cc1bd81a705a202149bd813d268a02cc679537b9a724da40a88ce6a6f3358469383891aa60544674537782364d846b0838926d24d546a953618dd20424914817526da063c6bd814f19ed4d6635493611bad2e6e1b08b9b05e60d643d587bb10ca0df41b98dd706a249849ba836105e60d643d2883f0f3a1e8442d87af1bae4db49ac924d0702096c0a58d91061234ca9bac6e914c616342928a6897370df41b98dd71ac201fc9b686e9143e0d445cd8def038605dc0848d3326e7053467b4b9b8dd22e6c2c685251741) (q (ReplayFast.packedGroup 6 0x34ec0e693910df21bdc69e8d61010a05f40d182ab152534f60698df31a7a123c24a8499265534f69c88d610b264d1497e81a900b202e413087491b2234f441b92851a8a1d7418a8d93829e33726c7d3131bfe12447024d899b1237ba6bec745017135569538dea9a7b36446eb832d250934ee9728db28b27034c06886830b252de624b8de68b27164c0e28b791a6f37cc15e8da096f3164c0e28df30b2607146c78b791bdd336e10a825d1b312de62c981c516f2336c6d080d104be347612e8d8c99b72de49c88cdb1a1b355c12f8d5c96f3126c5bc93910352034c06280590dd234340b98d571a3a4bf495280b908921d2498f8d6507460ed441b8d630f924e3a68ed39125ce09746aa4d0d8b2606e40e28d7b09362de40d4805900ee02e466d8745108e1cec2c981c500ee03440628db304ee4dac13e939b1a35336e24d8b790352016403b80b90e9220dc3e4874710921f543c687690e8a211c39d85930372071406980c50dd2336c222844908960e8c68683b509524a9c69b8d3b1a3a347c0be92f69a7701dc6d18d13007605f40454d1d80ee016430b840b00ce105498c8d1c9a6f01646b98d7f1afa349630b938e9a1b031406986e90b2607140dc849b0352016403b80b90e8e21243b4878d0faa336c22483a30e9220dc3e48d0d1ae6360c6bf8417260134362c981b9018a1ba406981c5093606a402c807701721d1c42487690f1a1f5466d844508961d1442387e11bda379c2d384170961336e03b849b03521ba46bd8da126ba337c6f5853d0c9e2fa41398435086e0d4c1aa87031a492de62c981b9038a22e60718d7a8b27164c06880c51a7a22e469f827b042a097469d48b98b26034c0688b790b2634f415c8d8f1a9e4e0c45c93911a6e01dc66d81a901a201643748d0d1a9614f43278be90e060d4c1aa8d45264634e407180b90e8e21243b4878d0faa09cc21a84371a4b199400783b10766482c0bf81669a1b22e49c88d3700ee06a406980c500b21ba422284491a92112c017801d07460ed430b8d470076105420587c50f8e1f244238849106e1ef438b874907a6004c05c84f10202038c06d8d251a7234340cb81369b1f164c0e48d89838e351245cc0d1018a0814106827b1a7d1d6624c8d7e8b271d642c98d891af6097c6eb8dc5072222e26c4c0d10272164c3ac9323017e034412f8d7926e235da696c1bd039235ea45cc0bf01a20bb46e248358266143a3c3c84f106a1a6a3acc5931ae6034409c93231b41164e69687590f0e22e46c483150b26367a6c4c8b91a5a1d643c381c91b564a7c99792f52722355c0a780e30352034c068805919ba225c3af817d105a344c3a5936b0172366c15d8dac91731d646968787039a04e406980d11b3a4c1434188b88f0f072407193910352034c06280590dd21e1c6c48d8f0efe1e0441b882d0e361d743a58d9304be09141218d5d1b9e01dc08180b90026124c1d1937c9b27053c0d48059000605026c7cd890f0e053c07181a903ce363c3af882d0e96072407193910352016412f82451aba373c03b85a70172373496593411ba5363e0d4814f1b124e4402c825f1aba040c0a04d898f0e0c540e485931bc2362412e8d8e9b134e446af8077029e038c0d480d3018a016497392e91b62078495a82b90f0202e4416848d0926125c3a092f71bb51e1e9c8825f0f0e35746af838727311e1e0d4825f029e038c02c80770206337444b875f02f205f441693990e961e1c12e8df5070e346498e8d8e8eb334b43ac8da08ed7034c068868282cb040c03b876b02c91d669c8814f01c606a402c8d6102061d640bc92b303c134b61be8d89062a0dcc6c993690eb334b43ac80350072346c6c8931d26eb097c6e24759a7223584081814f01c606a402c80710e62211c3ac8140a6bb03440628205041a4d72696c41126ea37b46968de5082a379a9bac4171bcd34b69c88d61020601dc0a780e30352034c05f805902821d64423873b0ef64dd40f185a30992112c2388d2d1a354dd605f80c502f605f46998d1b009211c404f5369a7220c541b98d610206053c07181a900b205e49b481e325674acc3bf53698df207349c881a3062a0dcc6b08103029e06a406980bf00b2168c0a08759108e1cc49b484111bce105420b8de51bda11c426453698df207349c881a3062a0dcc09c81cb0b12053c071805900e200e412f93691b891dae959876a9b270df46c4831506e636826c4c37d029e038c9c881a9017e034402c8d932732355c03b8cdd0eb21d7c423882d0e761d2c9c980b9273a362401c82611b3a367c172937504fa4e54689539da722355c03b837d01c602fc06882d71b3a4c741728d1304fa4e6e01a9394a7274a7c9c95399a72202fc068825f27320bb46ae53998352097c0a780e300b201dc66e875f105a1d2c3c3938704ba37d29cbc6130d0d4e560be80889beb06a406980d11b1a083415c80b904964b2c30986871ba5364e1be81cd27221be40d193951bea01dc37c81cd2722068c02c814f035237d466e825d04be1d7441b876b020605e46c981670a7a4da46e781c91b894da606893591b3207246c84df5a722034412f825d26d1364e0a781a900b2364c416875f0285364e0e6814f01c604e439b8df51b254da69b48d5c9beb1d2c37c81cd2722068c07181a901a6034406280590dd200ec9cb8445254e) (ReplayFast.packedGroup 6 0x4c060ad8d899b4236241bb52f7862a0dea6b1c0830dd2358a94cc2bb02b601646d48ded041a185c1bd83150495358e24e80f91ac611226dfc059082e020c374858d081212c41d1844b088d07de0ad869d0d4e07dc9a28db3059a12d61bd83370a3507de0fb84b505920afc2c9d3751b4112d60fb875f086a072c0ad8593096a34dc15b82bd06ee36746c4c3871b3d12d6374808304f600c4223844b0892127410a827704fa1a743528633251e06cc03b805901721d14423873b0fc2380c6c4809b0b1a4c5425a8da90c2e37ea0fbc1cb0ebe4a3c0d9807700b236fc6cd8db3057a4a642c9931103ed4a666d982c325d107de3ae815b06f60c540fb8d3f253236c2970cdc7254e37322c9c08302b6036407280db01ce164c13d802301ae12746e6936b1a45380e01a808c9b13344c12e8d10839714f40e58deb059a0b0c6e8478d81c603946c48d8083971d7c29e8e050f1a36e415d928f036601dc02c81cb0172038c0728d811b964b346f541cb8ebe14f40d9815b00b21d2441b875d1bd60dec1bb83150fb2369c0e580068f1b14f43c641cb866e4b340e58d931b011f6612f8ddb070e372a3afc7d90ebe380c696475f8fb2380c39787d90ebe380e16282cf1b7b373c12f8daa8ebf1d7c3414b5b891201641d58b5a9a8f01645adc41708151d7e3ec8e07019237f46f78b5b1b7a1d7c6a392fe8ebf056c1bd84170fb2380c1d5848900b21d7c9704de1870e37823afc3151c061224073807700b21f243e58837105a1d243af80b905660ae46e78dab259a0cdc6c28d9303954b862058cdb8c261a025add32519b51f663ec8b5b059e0b1415880d5018e14f40d980770dd24b8422292a708ba11241d18dc70cfe184c6f992f580b2125c9888da29b8f039406d8d169b4701643e4840b082a368c12f8dc6a5d336bc12f8d9aa5c30b3c1628dd08fb32d6c16782c505620354063853d0dd2374422483a30fb14a063f084b28fb31f646d4825f1b991f663ec8df39b4a097c6e44dd19b9636b612f8da696b71a0c29e869d0d4e12945ad851a9b134b346e5478d81024c943c64d63804a035a6aac27f015d351e94c8de099b709ec66d8daa9a5b12943414b5b9bd60b4494c8dda91730204165827b00621ba425284488fb301dc07384170fb11e3613d8da7042a09746cb47698b96133a0adc15b037a06e498347599bde37b468d853d1aa9164e6de8d151b7614f49538db882b7056c07280e30b2635dc3ac92e31af11d6645c815a8b9f4b8c6d84355a68a36c20b2c74f0171056e0ad81650376379a0e5cd4f0a7a352a0b2c1650392056c6f34169a68a36ca0b2c16502d2164c9c881cb25c6056c6ec416582b607146f3415ba722164c9a292fd035201643b585cf02b635bc6ad8d63057602e20adc6e906aa056c5f5835502b636b40d480590ed21d640e48d2d02ca35123acc3551b5a173c3b593910b264d1497e81a900b2072c1ba875901720aec6c481031a7d1d663b483550eb11da61aa8dad0b9e1dac0ae878d039236245ad43559b5a37420adc15b1b5a173c3b593910b264d1497e81a900b2351c1aa80b91be64c1a1aacdad02d24e442c9934525fa06a43a388490ed2059c08183551a89351e0ad8dad0b9e1dac9c88593268a4bf40d4805902c6351c05c8d891be707246dacdb3057637ca6c4c593268a4e440d480d3018a016437481cb06ea0aec6ba8d3f1b7a14f49528db90ebe112441683a3076a1f2c20484151b69351e0d48749106e1d743ac8589039234b49528d888eb31d2441b875d0e8a211c3bd8dad02d2164c9c881a900b2072c9718d790eb2053c0f092e119b91d666d685cf0b26034c06880cb018a1ba46a7853d1a9611243ac83b51a8d36b62e7876b2722164c9a292fd0352016409c81c51b1236cc6f982bb01721d1c42487d51b5a4a046f54dada722164c9a292fd0b9e06a402c876b1be636cc15d80b901a6034406580c50dd236462248759076a37920adc69d0d4e056c6c881b9037a146a6c8c78d03921e340e2930696b71e340e281690b264b8c2e79391268a4bf40d4805901721d2441b875d1af24a946a1478d82f2173c3b581692722164c9a292fd035201646d98df31af60aec0bd817d017234cc68d8747263a2d6c4248d9104fa1c5c3c68dac9ba306f49834d638b9e1dac2c9939101a6034406580c50dd237442248759076a358a95ac50b0a614ace2258444828305340a052a580b2053c0a0529f817e482e06882e89ba3164c9a293911a7b05cc9528d6e96f3193c21b47598e9220dc3e483a30062016420a938d08151c0e18a82508b9f1dac24c843586ea37ca0b2c14f02c90ece2d385ce87634b8c6f04355a5c6350a141c7350fc905a62c981691b8a001c9c48dd082d3034c068868302d10966393840c82d334f49c88593268a4bf40d48059000e34ec6968d7b1ac2337c6f98db31bde06e43ac8d450172040c3a382591092193c29e87690f1a1f540b48167086a10dc1aa83530ade1c0c00883b307620a0c13947598eb2126c5bc4df587c2183a5bcc499037a37f2141c283241509660d48b7901721d2441b87c9267a09626d6c593268a36cc9c892fd01a6031402c86e90072082400982730746193c9af4d3d8dea07342c980d301a21a0c003839f268a34f416c8bbd185a09ac6d94d99829e225a69ec593268a034c0688683000e)))) (q (q (ReplayFast.packedGroup 6 0x212441b87d50f9210cc204840f0896104420a861304a6006c01480311c1203e46fb851d07f510b69a286e9085a168230ac1590582056c37481cb02ba168498a934500ee122c34184350c2a37ac6dc92cd06f60aec6c08315066e06ac9938d4a8c2b01640ae81cb0dd2056c2d085a3082e122c30a4bf981e238225e8c61317f105660ae81cb00ee056c02c9367086a12645e88d1f1a1e1f2441b8749017206ac0ac87c51b0235ec692c2c326091f163749217259a37b20acc15d26ce10d424c807702b62f4468f80590396343c3e488370e9202e40ac816103561f14423873b02aa1be4374842b1a4a4cbc0428035011610bc6df8ab3242e068a687c4990dd2056c2d080591a1e0e8c1d58d9726424c242064d978dd2362604184489a3f0ac415d82bd1a6e0ddc6cd8da9070e020407c8d13a57e035a687c4990dd2056c2d08059081e185c68f4bd182ba4d9c21a84990dd2072c0ad85a10b4601dc02c841717a210fc68986171a1e368415d92cd017206ac6b94d1380b205740e586e902b616842d19367086a105c66f4d0f8dd24c8430b80830892366c01886d899bf12645fcc163081910fe24c86e90e8a1d2442388370fc21f242588409081a112c1d1843f26412f4620b815d26ce10d424c86e90396056c2d085a300b218561d5840902c71f1442387e1096d05760e584a702ba379c0b185379b92001c227c25f1b49058e0ad80d5262205760e584a7093e05746f681631b9a001c1a9c25f1b51058e0ad80d50396127c0ae8ded06ee0e1c6ef415d8396129c21a84a3090e162403b8059082e057415d816317a2001c6f58cdf0a6e193c5fe816106a602e43a28749108e20dc3f087c909662d6c227861510b12f460e584a702c610d40ae82bb0946121c03b80591ba2193c0fb80b902c22ff20fbc749106e1f2420b805917a1058e0e584a303ee058c6f592e31bb5058e0b181cb094e10d40ae864f17f9058e0fb81cb094603540ad815f02c62fe46f5837b06ee4b3418a833706fa36046cc8d4a97f3121c03b81cb094e10d40ae82bb00b2058405c8749106e1f2420b8bd1875610220fbc1cb02ba128c06a815b03ee2f446f58377070e376a5e8c1cb094e1a743528633086a03540ad864f17f2185c6c441f78396129c21a815d0576128c24380d500ee056c02c816101721d2441b87c90f0a4c04106861716b6092c97b8dea82bb072c253815d03ee4d140038db283ef072c253815d086a128c24386a50d3a18cc97481f702c2373c5fd41f783ee173e15b82bd1b3905760ae93450b9e36ca0aec1cb094e10d4251849f090e01dc02c86a50d3a18cc6898d9717a205743af8db31b364b3415e92f50e321c9a0aecd1b02ba4b340d58d0e97a31be437b808508a212045e9867117a1344e24380d500ee056c0b0815f26be34440ae875f1b660ddc1c38db082bb072c25384350946121c68a815d1a254d7e0e584a7086a128c2438db91b4e057615e815c9a2300d41d5845101161cfc41b87c91a21382603182c101ad361e3748d23242e343a692c6e90d4a1a749b386331c12485c6c08d871ae6193c6924e099c0238243278dbea6bb1ba46bb92171b994cbe374932f242e35d43af8d0ea65f348c3af8dba9b7f1a9434e8dbf1b514cae2478de11bfd4c7e20c84b0a62b020c3748449076a009422286f70582358c06b80f104054c4e1608682a613105c973c5b91c014b8606180d505d1365e9908bfa9b2b129c6f04d1180b2105c20441f79ba201dc02c80b90e9220dc3e4815b0dd20eac0fb8d9d1a2203542d08409082e347e2dc8da89a23020413d8215252107de1d5805901721d2441b87c925c10576040807700b202e415f92e70ebe09dc13d827d040a05746fc874710921c5c3a288470e7601dc02c8d951a3e00e40fb415d80ee016405c874710921c5c3a288470e76344401c825d1b4e344c1d5815c9a231d1c42487170e8a211c39d807700b2365c68883ab006a05760ae8088a5eb016498452e18c2e103a6f0c2cf0d0510b62dc8dba876310b41d84dcf8ce22ff26dfc6331a4b185c5fc475f857e4daa0e5c75f039637bc69283b19b560ec40034d25839610b6216875982b60b0c6f08376885b097c6e741f79c060224216815d82ba004a0e5c75f02b6072c69281f701c6036c0738759059a4c1400341f783ee1d7c0e58d25086a0aec041928f036601dc02c86e901721d143a48847106e1cec3f087c925ea001c6e28de71b7e37b497087589bcb0a046f252f58ebe4a3c03b81b303ee072c69284350576016405c8749106e1f243a288470fc2056c1608d63262637b49718ddea5c30a0424e8de5a566380a6d1c0c305d934960e58da31a4a039406d80e70eb20b0c9704d258ebe072c6d1843501061ba406a8449076a0e8c158928f036601dc02c80b90e9220dc3e48d25058637cc97a8617253134963af843500b2379c6d08d251bc9368e0e5815b1b46038c07280db01ce1d6497093059ac64b346c14da383ee1d7c21a82bb03964a3c0d9807700b202e43a28749108e20dc3f093051b4637ca94cd3611b3d368e3c287c90106056c374858d1b7e4a6490a849d088a112401283a301ae368c261867119954c163af928f00ee06cc0fb84350576016405c8749106e1e143e48745108e1f840e5815b1ac64c14989c15b1b7e4c466f38377070e3762982d2991bf5) (q (ReplayFast.packedGroup 6 0x1f44d781a30c9e22c46c0817d1a4110b60ad8dbb1aea34fc07c814f0206035c44b807d02fa34520fbc07700b236dc0fb82bb01721d2441b875d1a1d0ec602c8d831b2635321aac1631bcd07de6ff84a11bf5058e0ab8011058201dc0ad816306f60c5419b81f726ce0dd44d6810319b60ec421682bb0e9907de0b1801102b60b041bd833702ae4d140ac807700b207dc1ba8cdb0762127c2518dbb1c020aec1aa49ad82c600440ad82c106f60cdc0ab934502b201dc02c8d4d1a7e358c15d8d4b06ab02e45bc8df70e8d07de34e86a71359058e0ab801105824d140ac807702b601640b1868303ed058e0ab801105824d140ac807702b601640b181f79b6a02e43a388490faa36cc6f684351ac62de46f54163894237b20abc0110582018c0ac807702b61ba40fb81631b7e4b3407a80d700fa020c4978de71a3637ac0ab8d1082c70d54008815b05820dec19b831525c64b340fb934519ba058a1aacde703ee0044160934500c6056403b80590dd20d546da80b90e8e21243ea8db3086a2de46f580831b210d560fb9313002107de00881f725c60d546ec4d0f9a92364c6bf4cdd80ee01646d882bb01721d2441b875d1a8633740a78d7886ab07dc008815b05820dec19b8315259a36fc03b8059082e343c1ba8cdb0762128c1aa82bb01721d2441b87c90eba347a5bcc3ab16f1347e204800f075605146a5435580224b8c1aa4d0f8d4e07dc008815b05820dec19b869d135b129c28d41f79bce07dc008815900ee016420b8d0f03621e1421a8d45094637ac1d58d1f0fae20dc3e489ac9a1f00449a281f71b6a056403b80590172343c3a388490faa37bc21a84a31bd60eac68f4d0f882e004403b805901721d2441b87c919b626b64d68dd699b7162498349ad8582018c19682570c2610320fbc4a70f0a07dc6f34785836637ba0fbcdd7094a129c0618011058207dc90e8d7a8eb30e4410041f7895200449a2815900ee016437c86f5039a17440fb80b90eb2169c6f747598dd22f8c659826d1b6507de00882c102c3336c3a488370f922d6c6f5401182b60584008848703ee4d9c1618375093237ec6b18d8e83ef122c0fb8d8680230584161815b06ee0e1c95f81590dd200443ac87851b5203e46b1936701ae369c1ba8081135e193c6cd478582c20b0c0ad8377070e37643ac801102c20b0c0ad8377070e4afc0ac86e90d4a1a749b383750c66185c6ef89ad01f2035a3acc01102c2056c96681590df21ba437a84a903ee17443ac8d731b56169c65a4759a59a1e14161875902c71a0c21a401182c20b0c0ad8377070e37640b082c302b60ddc1c38d9f0d3a0044352863302c20dd40ac86e902c51d6668c815b05860ddc1be8d0f0eb134660ad82c306ee0e1c9668d789a1f01dc02c82bd01721d1442387e10ef6169c0f3806f271500460ad816105860ddc1c384a11bbe058496684a70f0a0b0c0ad8377070e00446ec4785836606ac6c2401182c20b0c0ad8377070e367c0b084a50586056c1bb838700ee004415c8cdb1bb60eac5ad82c302b60ddc1c3815900ee1f1c42487d5086211446d8875f1a3100460ad82c306f60c5402c80b90e9220dc3e487851a1e351c008824a9a1f0b0c66d416182b205849b38de7086a368437486a50d3a343a0b0c1611bda36840ac86e90d4a1a742508de70c66058c21a4cdf8dd2121c0ad8cde9a1f18cc0b1c617197d05866e88da102c2056c3748e050b424d9c2d18de7082e058c6874e0582b201dc25384a31bce10d46f5861707562d6c68f8dfd8f8e37de42487d49ba3121c245848f26ce37fa6e7c081057e035a222c0830889343e02c84171a1d361e2468dfc82c305846f34d1f96f210c46d984510ebe346a0b0c07700b2122c20b816126ce34dc6f781b301721d2441b87c91a1f102420683a30756365c9908e0482c3105c245807700b237bc6d081b302c210d469b82598c2e09620b0c0d50916056403b8059094a37ac1d581610397336c5ad41618f8e1f2442488370faa1d2421880b908a20ae40aecd1b0ebe36ca0acc15b0396056406c80e301ca036c073843f26ba361c16192cd06ee01f46c18387093e344a0acc16102b21ba40e5815b02ba337e2d085b91bf5185691a843482c3057430a8de119be001c0b04cdf82ba056c0ac86151bc210d4247934500ee0b040b0837b259a0c5419b8dbf1b6e352415d93268c2b05640e5815b02c237cc0fbc6a90d3a0b0c1bb837b070e145c1a141619bce05660e586e902b605742d0815903ee05846f080070c291d3e05c87450e92211c41b87310f9201c4002840882c307dc0ac815d039601dc02c86e90e9e10d424c8d0f0b9e1f2441b8749017206ac0b0935d19be485c12f8d7299bf1a7435286331b52185c5fd443f8dd210fa3a7c1f703961ba40ad815d0b4248d430ac5b91bd910fe6f692171af507de0ac86e90396056c0ae85a10b4601dc02c848b082e07dc9a28de1086a001c6d982bb096e1f943f388370f5a1f243a7840d017205846e741f7882e122c0ac86e90396056c0ae85a10b4601dc02c8615086a173c66f8161017207dc21f4cdf9b9e337a30ac68305a2164a0acc6e90396056c0ae85a100ee01640ac9315058218543e29313086a363c21682bb1b7e02e4973864f1a3d36fe0aa81ab243235ec6d2c33706f5347e1d582c100c6056c02c87470e92) (ReplayFast.packedGroup 6 0xe840f880d7090e1d2405c807900f605723a4c14102b60b341bd8329062a01643a488370eba1f64698813e8fb305040ad82cd06f60ca400893648e071ba403f815b02ee03f401692c302f20504166837b066e0c541bb837d268a018c02c92cd0a6e1a3422780c3090e01e496380b90e0634e23eac14103ee056c3e4c2cd06f60ca40088d5e83ef0504354869d03ee1d143918615185e4d4c1c383428e8b0394071814100224cfc6a941f78282056c37486a90d3a1d14158837706f60df418a87c900fe1c8c961817726460d0c0bc802d01fa0e1c13d81f7089d1f260a0815b05620ddc0088d57056a4d6c6ae47458e8a050400881730f9219d41ba47c98e8a121c91a81408e8b00440b9816302820ec42e782c905a21d1c1ba92e90c9e36b22e7c6e900fe056c0bb80fd005a4b0c0bc8723028201641bb837b264609ec1be83150d1a113c03c80b90e8a1d2442388370ef61d740f0813f1a710ec62e78163828200440ad86a90d3a0b0c1bb837b070e4d8c1a141418022056c02c86e9076235849b6807f0e4605dc30a802d005e03f408487c91bd611242238de701aa121c252849d0946112c0b1827b1b6a37bc03c81b5028202e23e4c01126da3584374807f02b605dc0848d33029a03f4010802d076218540b9807b0f9236849a28db31a76193c21a82cf0faa1f640da8d951bdd1f6602c870301711f562488de68e0701643a488370eba1c0c09f47c987624dd20a0c0590e8a1d2442388370fc21d743e281411a991f1620b84b28f0b12946f047479b9636bc3278dd28c2b056c07180e525da371a2e7c0111a190ec6008817302b6016437483b11ac24db421a807f02ee4d3401781091a6605342e780790576193c6f584491bce121c24e84a3096a37b46f78417036a49d22e7c163057e36ca29bc6f90dd214da2c9c0111a79113e69f8d991ae90ec6008815b0df21ba41628b9b096a35846f6807f258605dc0108109089e00449b68d610dd201fc0ad8177021234cc0a6934d00b2121c2528deb1bce0eac1d8453780fe4b0c0bb80210212113e22780d6896b00440ad80e301b6039c6c18d2325b635a20a0c1411a69113e07880f5034d0ec620b807108120d4e967873082c700440ad86e91ac236cc0acc07f02b10576008815b0dd2359c6dc8159a5e605da0abc05900f61c9c5ad401182b6056400880d901c60394073815702ba371c6bb8dcd00fa113c0b0c2d109424aec689415d82ae00440718d1882af00440728dc502b200440ae8157086a039c0ad8161058237b46b18deb0c9e1ba40348a6282c305740ac801101b6039c0ab8ded1a3610d49538deb0c9e368421a86e90d4a1a743198de70c2e32f20aec01101ca371400880db02b9055e0ab84a126ce00440728dc482af00440738dec802300440b0815706a60dd4003816304be4cda1a9c15702c2121c91a415782c214dc9478157086a37bc24c8cde82d305e40fc4163a596374a0b0c01102c605840b48007076105a60b082d102ae056c1bd816302d20acc25a872f062a01dc6d483371a9a040c0d8874c82d3058c0ab8161268236ec040932506a505866f381690a6e055c21f807700b2058c0088161268a34ec05c874710921f543a288470e7605643748ded086a2de46f58083254e12746f28d1a82d305a40b0453782ae05841678ded09421a1c3118df0896b097c0b1443f835610fc3c2442d8896132a0b1c157002205646e68163085a113e6e480071b3a374c37486a50d3a1bdc30b8633197a2f9c12e844f04ce193c1358dcb16b24a9c155444f9b5e0b246c6442d82c6055c0088dcd0cde128430a41578022055c243848b26563724245844e8763097c94c415782ae00442168537076110b60ab815b07620b441bd842d06523762216c0111be50ec66f3815780220564352869d096a055c00383750c660ec20abc4b502ae105c0ac815b00b21ba42168785086a16841d885a317a110b625a842d268a36d40ac8157082e01dc02c86e901721d143a3884710921f843ea84351b662de44d984b3256637aa216c4b502b21a9434e842c896b055c91a81571bc205820b1c0111b89055e00881590dd2058c9a28157000e12d43c284351b66128c6f5864f198112d60ac801102c64d140ab80071b6a105c03b80590dd202e43a488370f9210d466086710819055e0b180d502b6129c0ab87851b4a4bfa0abc4a702c603540ad869d0d4e12d425280d5002201dc02c815702d2058e0ac86a50d3a058c216c633086a0ec63748cc10ce232fa1aacd370b9e0dd20e5c44b0965058e00884a702c606cc6de41638022058c13381cb03ef370415c8d9c8397056c06a816106ee12940e587d91b4d072e03b805901721d2441b87c90395058e06a80c9002201dc974827b042a07dc0b182b52521058e06a801102c507de06a84a500b202e43a488370f9207dc340861304be2d6c6d341f781aa058e68e8d9c82c300442c94157a5ca058405c401182b2056c374801100c60b040ab848702c61a0c9478435092a07dc07c80d70cea26ba0fbc6e91c0e380498a85a082c7121c374848b0912361c2d093151bf1055e00882c102b6055c0b18dbf259a1f143c2416382ae0044160934500c6056403b815502b6016437c86e902c60d54966837706f60df418a833703ee1a0c1ba842d057602e43a488370eba0ec407c8d6301ae))) (q (ReplayFast.packedGroup 6 0x354e09b810b0615353e1d284089a9b078c0458d4b8e7a1df26a4ccef07fd351e19c83350d613516168922e9a871d5439f4d418ea6048a69fd2f9267134f608081209a77115c0454d39a5d64ce269ac3030d6134ce99c923b0e3d34c63028d2f8dca191a692c0c1017e0dda691c2a50e010676079819d08e6027a68fd3350ffd347630986449a3700c41fe4d19842e08f268bc7d32591344e3e992809a230b443424d0fa552078a686d3392702059a684c37d06f133e667c81489a0f0e942054d0588ea0282681c1c5112d33fe3dc86f299f71f842584cf982220c3267bc60507fd33d639f8755024133ce0798471014133c637987b9070133be1dc83b70d612de602582a508f2028242dc1b30fa5215e168837890ab03dc264485382060512428c6e50c891f2602481970f910d16368833e867b0cf4351834482b701d40ad44db81ba4c6226cc4d909b51f1607687c482af12440ab484f81ce4c7a426c48d2715212603d8b78908f124c981483f80ea35c241bc585248912d60d684b4906706b495248318916351a417c0751c0501c602c80708be31ad42f845f38d6a17ca046c0750119023e03a808e84e701e4139416780ee059a205c05f0815022603a8088886701ec219440980be1022207c05f081d103602f840c84970174125414580b605120a1c05b028504fe02d813e886301ec218408b80ea022a27dc6b709f513fe35b84fe89fb1adc27e44f98d6e13e221bc07b086d13de35b84f6905747c48f745f58d6a17d22f6c6b50bd917be35a85ee8f3b20fc3ce4763907e1d8a409c84f10651e4e42787928ee7213c3b9471b906e1c6a3aac8370ea91f4e4238d7c8e27211c38947bb908e1f4a3dcc7bb0f711eae3dd87aa8ef31eec3bc47658f761d92408c81310211ff640987fc8fe7204c3f947df90261f7a3e8c8130fa11dde4098776904f20c441548239062208a3eec8310fb91f3e41887ce903720c440d469b90b61a6a410c85b104d1eb642d882089bb1eb426e482d8f5a20ba404c7ad10111f9e3d687e68f871eb43e14807905a201a3c0c82d0f011c5e42487168f7f21243df46f390ae1bca425c8550de520ce42686f28fff212c37947e990a61bca392c8510de51a6e419869a8ae31ffc2b844dd8fd21372009c72500251c7e38f80128e371c6c00947178e2e004a389c713002533b6031929499d702049294ce98102491a673c0f7244511060418440814b01f405240a180fa0282128c06304a1110e0418442888f020c223425580c60952129c06304a5095e031825684f7020413d4275810209d213bc08104ed09e604082788aa71ba42a945558dd215522abc6e90aad15463748550829301840a4409f80fa027a04ec07d0139028e03e80a282e301fc0b8416f80fe05ba0bac07f02e9156637485588db3020436c4ce580223412670c0111a05337e0088cfa99bb004467c4cdb802233ba65ec01119d92f9e0088ce697a300446724b9b802233825acc6670e0126b60dc889780c24aba3edc47109951f6638887008f2b20c43ca47d5872a1c04333823c8f9303bc03e809f013a07ec3ae81f88f1b1c3c262478580c206e40a447678cd60aa23aec70f24011d2e2e287498b9a1c023a3c1bd0b7a07ea3a2c5a109ce155a38cc6fd07351c0e3d687da8d1b0ec40b082c3070e18561bb80bf05d9173e39d8593908e1d9a29bc07501be0a2401f8088896b03fc0a5813e889f00bc200444980fe070c0ae43b1802233d21aac0f505820ba216fc21304790b560088d0684db0204904426985961a1a0fbc01119d505de04086f725a609da0b9c01119e502e63a580b882c700446744161802233da0aec0f9093e035a0add317011905060088cfe816333c4008c15b028202c400882cd06ee0dec1be8315066e05840b192cd24320574251853682c705840088269028105860a0801102b60b341bd83291a120504008815b059a0dec19b9345016235ac6ca8592802305040ad86e90022020c1d8872302ee00bc22480d509460ddc1bd932306fa0c540ae40118282056c37483b100fe05dc01692ef0762056c3918163028200440b9816106ea1d1c0fb92db25ae02bc136864f05023482136c16325d107de058801102e61c6432782de82c305040ad872305a20ddc1bd932306fa0c5497d815d8dd201fc0ad817701fa4b0c0bc8723016205746cc81b51b09057669c81af1a9d02c60a080b102c205740fb82698f0a001a0fbc141016205840ae815b059a0dec19b831506ee0df49a280830dd24b340fb92c302ee1c0c29b817901fa129422782bb06e907de0ad80b1028205843e4815c82c305040ad80e301ce1d14692861482bb02c4041815b0dd2058c1d88177005e112406a8487094a0d542e740b1828200440b9815b0dd207dc9a282cd06ee0dec1be8315066e02c425a878d0e8a01fc96181770c2a05e407e92cd1736113c3278374816305040fb815b059a0dec19b832906ee4d1437a815d0e9201fc961922902f209b400383a125b607c496b81610d1a02c416a80ae816302c400881731a5e36bc68b8dc91b9a00dc0a68269082e35c2346cd41056634fa136c6e90e9201fc0ad817701fa4b0c0bc814106f60c541bb837d002205cc966868d089e09b45164749a662164a0aec14103ee056c166837b06520ddc03180590dd21bd43ea807f258605dc91480fd0e06) (q (ReplayFast.packedGroup 6 0x3a069d389ae90eb01fc43a826b1d023c948338309113222ec4de81d51fe23e340a68e5690eb031c13e80bb00fa020403f8f231fe621d4832828905d241c243ac08100fe416c1848f351f26052c43a4f2580fa01fc142827f1e493cfe79f828121e54f5e35f939ca78b1c3c13e80c7018a02ec1748f9b86f60e7a79ac081278a3cd40be81811f353cd69e2807d01023bfc0bd8f34a7a7031c062837b02c13a0613e93a0935f26bc45d499980fa01fc4cc89b98afe07d40d14999818e00a412883630192031400f807d00fe4f4c4bb85850122069482f839107120e5408d813302c21c0432c86671332475c74089b89333031c014825113323a061158e80a3af15948eb53d386c61acc33293d32489475e359884b0e4a1fcc8eb53d58d662404949d29323e94f4e03e807f0ab615ac2b381a5026626524bbc3630d6601f403f88fd12f647d49b790df0e4a156c2b281a5026625da86fc65f13053a0686f8e8104be43ca9e6c08300fe15d49e653d1804e005c09b516784d610bc8b353cf89aa13e2833c07d010201fc78f90650502419a9e6c4e10aad417e03e807f061206927fac6ff034539761c383911fea417c0a78e5ca79704e418f4d598c3a1ac268fc08100fe0d746ac8d1ea7931fa440d85eca78f08ac97653c580fa020403f8f2320b6060c7c953c18556031c9e053c38bae17ba9e0c0bb05d94efe11b82ac9ee33dc4329538f86c64e3a4d7c15f135d4ef604188d91b72237a9ddc6ad06214ee64f0865f11d54e6e4e7865b13c13e5603e807f1e733ce47ca4fa18d7e4ed279cd39b1f42060479c47298e52217a7cacf9520bd4ede15082e8a76b0c7c36a93b38e5a21129d8c15f275f347c1ac53ad8cbe245a9d5c4cf09014ea62c68540a74f020c03f93a589ce155a395c72b09f14e8e01380c502914e8606380bb05d14e7e26a91f1a3e21c92954d2a909ed4e7635986d69f2b3e540c18f28a73705ec0be8f04a7330b1c10d8252a72b0b049c55393809a02829c7c65f04d61ffc99a8356a71b088411186b0a717084c129443789220eac2078dfd086d4e2602e82070e254e0e07a839105c9125624a83ab0c2e103a9c0c61708194df62218d8926eb15dc969536d80f6124c3e94335866a05229b5c44d08ae3db29b4c1c102dd4d9e3608706a6cb06ec06b53638afa119c380536181ea06f406b535f857e0ba299bc1bb266d4d7690286d4a6b7175c2f9497d80a635224abd35312ae0f2c4be5353879a0f1c4b14dd188a2113478346939ba21022191c25f1df90c6e18d869306454d3601a845101154d0629e8430a67f1d04045533785860de2998c81110954cbe04082c901ad4cae1668250a64f11d49614115822a49ea95bc05b256d4c960298032a643178c98fc6cf0d614c66171866b01260aaa98bc1c105920dc298ac51d0a460fea989c2a305df03c405042e785de03041735311873a06643805309854a065c1885305a3ee4c0e8fd8708a603161404d81a6a5ff0b0c1bd52f7894e171a97ad1f90e094bce123912ea5df2aa41b48bb2a5db17542f747ad8f5a2052974c5ad25cf204443152e58fde217a971c70d0e014b6e2bd8deca5a7139c2a952cb821205ba964c36106b54b1e07984cc88074aa427f43f987f2007420152c381e6028295fc04d08d24ace1da83faa55f1ab430752a98fe6212a953c70b0e014a962c6855d0b5937e632d8df8a5331fb440b85ed0d2a13da94ac4e10a1d4a4611b8310a51f0fc428752818da2146a93ac6d106810c3e17c830ea4bb20ec3c552538b1249ba923c3f10c1d4916392922fa6de1e2a911d20909f1487638781f50739486626886d4a42f178401945438b1a150a904c7f310861b528f8c7ef09f147be1648376a3c720ec36a51d9901a203c3f691d7a6de13e434886d4826304c42874f778bc2177c0194df38ad237ca7b8c8210ffd382625485aa9c0f13e427b811b0782069c24281cd095216c2702c4e10aa1380e9b9838083e707cc0f680d69c0304cc1884dff8cb21c026fdc21504e937e603d80791bdd37ce03b807506d2075c0c54df18ff64dbc36a4def8bae19526f6c70f0e010d7e179835e9bd701f407780d68123161404880d700fa068a6f3c5770aad3796026809e9bc311146c483b50405376e39e87c6908f016c423923d028937660c180889ba715fc0d34dd186a601c26e6cf770c2e3dc26e5c5730afa05c400c809e9b93167427385509b8f06fc087816e9b8319ac2414dbf818603043414dbd822a05ba6ddc1bf029136e627385730b2e15426dbc109036e063c0b74db5847a0bec1864db381c2010422b808c9b5f05bc96081170aa136b617480d5099536ae0dc838d040136a62e487009b4f06ec1004da59b4a123424b91d69b4b478c24591d89b43179c3584d9d872203d4978819700920a8c14f809f1aa616046c64d9b8b061c026ccc2c305d516fe978819700920a8c0ce85bf1b1a07f26c9c5cb098d364616183871b01363e67783fa9b1b0e5c3804d05854634126c3c3930e01361616180f5071a0b9269fcd3f0e7d360e17c830a9b0303e41764d7f871a0bb26bec48d0fa535ee07882ec9aef00d420c845700e235b66b6808a9aeb071c0a44d738dc2191a6b8d25d06fd35ae0e282c3070e0cac1b84d69858a0ba26b1c0d103f1358606a84c89abf16043804d5d85860bb26a2c1c91a89) (ReplayFast.packedGroup 6 0x1ab4185489f845617d22acc70d07ca031c06280bb06f60ba41cd4555819202ec2674287803e0f9449082870aaa1564483487f8d5e0c322acc70d07ca031c06280bb274e15e41bd81fb0739155603e807f0aaa229c49385588daf4cc42d645598aaa229c4648901121a032405d802b002e149c47c85590b0a23f426483fb095e0f1c8ce45598d6e15749d6836300fa01fc0d2811b273d155648680c50176009c00b807f02f2057c290890110fe07ec09b81d5023e3e32143c01f0a4a248200fc91d27a60f942ac801f0aaa1b5c9e688c1113e0a1c96d89a8850f1acc03e808100fe158c0af82f306c641cc7938287275d227e2ac801f07ca155446082f306c61acc32c889f0ac64ec244fc01f0dae4f3428e89a890f70ba41d046d78ab2007c1f2855511821b5c43d89a291070bcc9c7487b84d6197c179836300fa009c00b80810ada347c7a88181026e3f1a36bc99f0ab2007c1f2855511820d8c2b686d68aab24bc4568083010215542c2857912f626a44de826b085e457a326c7f309ed15564568995121a1afc03e807f034a046c9d38a1f1351007e2ac83e51106155400f93cd06c61acc49788b10aba47d441d88130cbe22ea00fc3e50aaa230400f855b0aca15749d38992803f007c0e683630d66020c03e864d102216c425491f71076204c32c866521be02462c28480803f168c1b180c9018e031400f807d00fe067c048811b12ee19948eb93d48aab0d8c35993ad114e24bc480856510961fcc408856500fa01fc2aa81cd0346067c2bc889e8aab1594041807d0b6216b42c485550b0a15e447e890709aa21ec27b45558aca020c03e807f034a155444fc11b279e241a441c5590ad20d8c3598883275a4912441c3630daf1acc8fb883b2772204a326c3630d66210c42591f7275915661f288c90dae1562325c45709fd156646a855911461afc17988d506ca15b4359808301021b5441d8813113e234c441878711c6192c326915e9107020c03f84d309aa379c46c45598d7e22b446f888309aa15642bc88d891071594041807d00fe1b5441d88430fda204448884f909ee073408d85b1034a1614469887b88ae11347b246d787ca4f3446c86d70b0615ec451815f10f51b5e9e688d90dae228c0af851d10f7228c43d80c5017601fc46f81fb03aa417236bc07d00fe245a1f2d3d327460d3c4f486d7127e220c46488f1114624ac1b286bf07ca237c3878dff126223549e688d90ac64e72498c3650ada4ef40af86b312611566041807f09a613542ab88d887cb1afc06480bb010601f42d1856927ae196444f88d3090612041f2855911a90f961f284ce9257228c1b286bf0d66156c49588d5279a160446c88d302be227c498c6f30f564d22495c8a30ab61566904887b010601fc08f84f909a6135446c93bd0ab207542c491d90b5923c646486bf115a24bc46f88d50aca1b5441d88430fda204448881cd071216b42d8858912561594041807d00fe06942aa88f09257020c03e85850af2234c46c84d526d613da488c07d00fe068c0cf857911e3046c9e788d8913f19744714883913e220a45ac6bb273922a603e80810cd24efa44fc391070e01f404088a9113e19a49bd489f870e0e44454807d0102273c184889f055922a603e807f033e3e54460489f872201f403f86590dfe19ac0d1898b13c223042eb83650ade227c454881b0bda0f344d193cd1366057c72e48a98d661fa2441c07d01020aac15386590dfe19ac33482270d66417c441868f0d7e23f448888a70bde0d942b7881891071b5441d881711524f0c4bf8883116922a645d898311070d9474046d7869e27a49e986d711e2220c456893123ee24bc41d88a9125524be03e807f124f160c48bc133034922b603e807f137122a63f686bf010601f403f91f70aca210c40888a9125e135450f84f70236067c0d281cd071216142d8936b124d22a62bc93a6910722b435988a906d6220c4988569252522b632f8936910722a435f8083122e4f4449588831b7224ba441c70f115a1c042be8927010e020c03e8883126e047c2178f0a922f1c3c35f93cd0af624bc38088ad8ac60dac32c939c90eb3e5c0be8efa8daf0d3c4f4899910ea245c04080c70052094406280bb00fa26bc1848e8d07220e240fd8e590ae615f436b88ad1e4a021c7a78e1504be3d12792c0830102459c4584e8d9e6a229c45d82f30ab61acc9c749af935e031c01482510102436c7c98081070e43aa4d7c0c70052094413e80bb010226bc746826105d2447a4d7c08104ba3f141c38ea0922f031c13e80bb05d221d437e834f13d2266406380c51e4a3e6a36bc55b06c61acc48b89af0d7e15dc4c186650dad3c9613580c501763c944d7857303f53c9606280bb00fa01fc7929067061222ec44c81fb0af615f44cf8983023e021c77b4875869e27a49e98f3f10e93966063802904a2020403f906920e2097c72c4f3f93323cfa7e2c25d04b63a7a7c9d0e904be39ea79fcf3f07120e44063802904a23e4a7a7c07d01023d3c0c08fc49f2702048ac912304be3a8279fc38907220d8c13e807d04d63fc479f891711761afc7c94ff1850a09fc7ad4f93872a1c0432c801700521f544c18e818ade4e7243ad3a3069e27a44cc93c510ea3a041b1827d2772230479a815f27a24f344d489070ad24f5a740c26b1d0122b6456815f12f1))))) (q (q (q (ReplayFast.packedGroup 6 0x350c06580bd20ce39bc100908187123b2a833c4110276350c29880611c9e226c0a581d51c7204cc45e4f4f8cd6026c2424d438276104c4f2878b107620e43f691f91a8626842b284f70d221c226a1cd43095e261c2088f4f11353ffe1c482009e9f137c09d89e50f16210c4089273117a160441a83f10c8d350e09d89e50f16210c408883b102e12bc4c38413082e10447c08ed9256a38fc6a183f11396226c0a585ad0dda17b42eb89dc9a8710446a14f458b0620d2744c3ab0861395e0d892b89c53032c010920d02e1350e09d853092cf033c06586e912c31684672495b80c63a64744825b1d6925164798e2b1c1605f471448f391e6383c0c08e5691e7060c0bd8e0c90d7032c05e8201106d21a60458d4302451d1603a807b10d638642348ebe84b3219c95b413b819602f43a2813b11e61b9412c88690402251420b84131d76142c41b889a928b1b947a7889a90d3033405e806310d244cc1768d0c90d3104406680bd00c6009400a841708263a3c75d83ff0c0a0bb47a24857a1c63af212cc89b20d2149c065813b017a080447986e50e8a018c030805710d2251447b90b1212239a47ff848b01ce04f4856885721760af412c48f382761d1444d85270a4241a4479896712c225144ad8fdb24ca202a4b3c0cb017a08044b38e771f02052c71f8ec5019a02f403183091d363a2c12d82ed1d6d23ce06580bd040223dc47989671ced3f6e2b285ac9f03018472a496780c2105c826814f21a1227e331889e92c7106481f413b913641a409d490f921e105c20c8fda921f38e42098e36906f01847c0413b8a42420441b90eb0a4e1d143729067121e184c48c8025002a0ffc03080570486392c75d8ebd0276122c1d28413081a21a44ad89630f8e0f4438b490f804a00541ff905f121e43c41238ebb1d7a104c4b350f191ee0f2c75d50eb8e8a420441b90670dca009400a852707fe438c4b650e9827a04ec39050e3882e10648cc4837a1021b943a2852721c643a40318cdb0e1a009400a913107fe20dc1fd50e981ce032c05e806300c2106401d90112266053c0a6848b074a42447dc840903f6065c3e381791e8e1cf469d50e380c63a3a6edcddb0115438601280150c020ffa1a6c6cb069a0a1a86fc4171de1436e36486e6a16f19a438050818d920d3c14350698d960d2c74650678c6a246412389d4a0cb018c74a90e104c2449a4e3c0631d2e438c1309128921f243c12389c6a0bf266c12388fe9fe3053c7cacf9510f91d1644d85270e8a3fc27c0ce811f0238cc030905d8296392a7c0c0611cd23a06740814f02a23e02740cf9f029a3ffa0a2c24b255a05123a2c7451d021b944f08eed21aa01840a790528e8b033c06585a10dd214cc29080bd00c2009400a820103f605e42bc89e1069e41747e88197031e1d1482f83ff1d82469c8188f672102467401a80db020606c420a816712b61db49a9933ea0bf1c340678025106e110a82ec0611d8241560a690309fe7053c85b4ff18a4e3fcc7f84e81819e02f42678e809fe7149c44d80cf017a1b947f99055099e3baa82ad055029e435a82ac06120a9416e0308e5320b639d27f9c0cb017a3fca82dc14b1c793fce1a782009fe327848d84fc78d920a1a7e2d2611f370dfc484c7b910c923ce48481dd11e525164b0888503ba25127c3c14f02a23e1a7cac24711213e4e2c1858507f53e3606680bd05d926de4db8e769ea315e43804f4f80c240bc75e814f21613d1673f825b1d553cfe0318e8f224a098486e4f3584be09748784f258cd208dc957830a906f033405e8021002a199c41b870105d2161411b8137062520de380883707413a36031806105f20d0a740c06120623b040a790b49cbb09747764e5980c637fe2ee862e9a3f3af412e91009a1b3af412f917493c3033c05e84ce93b31cdc3e584170812001403849a38362497a2e7c0e10366060429e8d3b0b9e268a4e2c579034d26e684b8417213126de855825f213926ce06980c3040126be06180c10d0d269e1da8440934704040c0816693330adc06f930e8a97152c93d4995a4f20942429c1b110a5264e27483bd0d61263e0ca92ca931715dc21d8dc88f2306c4081817b02963432139c2730f2220b433e498383ba25fe701878a92ef068c6e9810924f524fe2528931877a110a0f9c1f3121922ce4cb811f116524ae03182530052035a493c83b102e17b2490c4df123b1b443584917879624462eb85ec921b15fc2e8437586ea0b4434049078d2a13d42f949018346068402480a09163177445847dd8c16182402992b288b71fa43ee845a91fb0bf409683108a7f15742c6853e91e319ac04d82aa91c70f741f78032889f006422748df8cc60d9c11582d90521236602680a49193046c18948bb803e22a445d83e50d92232246ac641050d234e7479131082a44ca464c2870a4e1902462c6710c3522ee00f88bb115218fa460d121226a193c89e48bb818e00a412883e5123a2764453c2472275156636382878e1a1b9a00fc93f050e149400f89e8850f007c2ac83e5050e0bcc45388bb279a26dc476807d00fe230449388c49183263c03e807f010e057c79348bb938a278c9e689b70aba23b432f826b0b024f344db836300fa01fc68f815f122e2312453c01f0ab223b44e28287114e269a458c6370c11229e4f188838aca1adc44148a38c16) (q (ReplayFast.packedGroup 6 0x17da75ac2d304be4192753c0110e013a8612d8eb29c4f49c43c54e23804a00547d94ce58afa0fea5acc25b1d61265e346817292770334065837713ba24ec1358ea08bef11bc26542119c4e08442088b590bee16e42e585c30b923b0c73a8ef119ca1b944cb8eb522ce1c024cbc0611ca606b407480cf017a132c672895b1dae1c0422580631d320ad477080cd00ae008c889866b08ea3b9c13a8e2309223a9c020828102b5256e2858ee48bef2d6471382110822009400a90cf0bee33947758ec308263b5c28583fb224e0c2492f870f1f1a256a2fbc2111c4e2d6486784110b7a16cc2dd85f70826009400a914f132e0ec47ff8ebaa29f018c012801519b63ffc7494ee5a24e497a4cbc0cd004a00540118ee5229e461428583fb24be0c243468cbd04f6058415489971aab3554058518599ba1c028a7c0bd002a449c76c86e50c8e199c334860301423a0c01f8e1a9dcb018477291271db2393473681ad01d61b94751c48b00ae453c751807905721f4c39d8647019e02f401280150cce19a430180a108863a0c70d8ed3050a1144046514f819a008c13a86690c8d449e28590e09dcb1c0416a8ee5132e1a343804ee58e0233742858cf7268d265e0b987008bef2d641088e271d8217dc77649759dca115471045f78dca33842dd85b308221c0418285150a2217da4abc95712ea0f244cb50cf96b23b842888b591dc6389c77082110822433a88bc55f279d433e75e86e50b7616cc66f85150e020c142fbc6b10bee191a5acce2704222d6428e90cea227033c05e84610995433e20a84190782004420880cf017a018488985b90b96170c2e4904b219e053c44487010796132c333888ea227018c87991490612444612e9110a21b10440318417235644cc67b8d1e96b3389c1088b590b7616e40088411004a00548868fff21c64672886c2111c4e2d642dc85bb0b661474008841100c60c2438090e1221a105c8a1825d22154436031914504ba4432870c025002a0ffc33383faa19342d420b90b0a18f431420b90c69fff142c7d9c3ff1f660fea7f7d1cf0b9643227d9c66724bd2d660318b592352452c184825d22252d6620884171f66170c2e4851d16b13f9e8de8d9123092d6600880cf017a2d648e9919f0dca1c047f0c4cb1f6b199c3234b598022009400a83ff16b20fea7d9c063239e453c8f3850b19ee097488b4fb188221912720c6d525ea20e2713cfb3137d21b62088646875f0c248d84211875e084471c8fb310d90ebe1088e39075e3f9420c8e3900c23e147f385bd1f4a053c7f48fcf0dca228428e88890b2e3566445878b0abe20ec3f684fe9a3b181412e8fb0875f08447f385b92525084620880cf017a084420b83af1fda3fbc671c5b9099d0ebe1088fb3075e21b6037888c875f10441088415082e0eba3acc0cf017a132a1d7c0630a3a0ebc7e08fe119ee09747da43af8a3a018c2dc8fbf224e3f7a108c2110a4a04ea108ce3d1f662f4420885110a2a084428e85b30b7216ec87042119c6610444e192931c7638fc24583af0eb23474436821113751d6606580bd01d603b471587591c610ebe0308e27019602f40d68e351ffe38aa108ce330422018c71780611c4e338c5e8805725720c6472082f11ab108460318e2f019a02f415a8e3526e238c2107c211041e1a6a18cd30f261a103c00783af075a1d3418c911ea573185c15e930f261a103c00783af075a1d3418c8317223f1b5434d8838a1c338ec4878e3f21c21c027d9c5a3124e3ecc88f8e3b252710444f0511f8b464a4c4938fb3223e104406780bd099e0c2474352b38bae196c2f75293819e02f42088fb3124e133c760528f8f16228288fcfb30822033c05e84cf223d49962ee860aa4bf008400a91f5a41a04da3e8c78b083e1f4442151d98c2e1a14777511f924e089c208813b256a3bb488f8eb322ce46c632386450bba183a8b3c0cd017a191c33482e8a23f018c12d8e969f67249c2088fb3223e459c20a813b256a033c05e8063099e09748a25167819e02f403184cf04ba452288fcfb30822447c4939167082a0c2406780bd099e44428b3cfb3082204ec95a892722ce3ecc184911ea2cf033c05e84cf2219457e2ea85ec9f67249c20880cf017a3ecc318c4cf1fd918b6318869f0c593ece4938411019e02f47d984cf1fc93ece4938411027610544f08fdf1f66191a894c0cb017a08027d9c0631f7e18147d9512799ee3ece12e8fb2a23f249c20880cf017a447c2678fd0a23f249c208813b0a62142c4f090f3a34e419e20a919c99ef009400a8cf69e7f3cd479f4927882204ec6a189271d7a438c83392b51f9d419e6a189271d7a0184817814d11354186302829f047921a60c1886892cf259c83081811e75259e0c1817b1e55249e83384191a8612bc208813b00c2226c8798927256a40fc0a790c4924f259c09d80cb017a07ec1008199072a249c3808667130d43ce44d90670832350c20889670276032c05e8061223e44040fd8201072a449c0a6904d21e640fa893cd4320ce226c030911f2202032c05e8201072a07ec20c841112ce04ec4878fe921e714c4879858322471804380511f82a2053c7c2510180c2400c0a68fa4a1e7259c09d80cb017a07ec1008583072a249e380865913ba27944e585d7124e1e2a878c4df0b024a3a875c6bb0e0942ee2a685a0a0cf) (ReplayFast.packedGroup 6 0x18c420d841d0422104417583b11d7a3aec20983a51d82170c1d78edd0eb2386276ec743019e02f401080dd0082132c75c844b011605e40be8ec7a6d2396a1d7cebd092e033c06687cd081e184c30b86851d8d0bae318841b083a08442088e2d05d638e47718ed1075e387402080dd19be06bc0e685891f5a172476e4fad9c3a3b442e88edf0df6115c2428986875f1b9466f81cd0b121d642e886fb075d1d662e487590e013b7638080cf019a02f402b80230996112c335846104ea3b7475284930572056c14082e91d610bae28e82ea8eb3033c05e847509950bae1088589039a107420d8e2d05d610443ac8e3f0a4a256a753c0630d9a18ba3acc41d083608440108015026e16240e68e2d05d61bec2e880cb0eb211d423081a31b7249ea3acc4110eb138b601080150b8615ec2bf8137121d388e0308e4d1ab3104c72842eb842216248d4841d0836347438085c9121e1474184860f0dc6356417589569ab310448d88ed892af10444ab42eb842216248d4841d0836347431887010b92243c01080150a3a0c2430781370e1e1b8c06680bd1e9e0bac6ac8ea11d0d356620884130c8e3b62487c90f1c7534762c48061260d256e37d86ff12b617424dcc41100c22f9c72684131ca239542e185c90dca3472318c41b083a10440318e951d1e3a4c2098e971d36170c2e486e500c6336c68e441b8822018c0088631083610644dc91331f7a45248a686e513c235642e48d1d92b61c024dcc9b91a3a388c2e485c31d4d388e9498d1d9372106c20c8631083a10448d38fe523ba0c2468e4d598042005428481370afe14c268ec6e523612f46366851a937326e420d803b083218c420e82110822033c06680bd00c2015c01190f3205e444c86781b509964694858844b0cd611d424980e304ea3d8c8ae82b902b60a041749174937318c44dc80cd017a097c12e918b276e44524dcc41b083218c420886e522ce3ecc4adc0cf017a3f8249dc2890119106e3188011083a084420891990836472c372893b12b643142e285cd0e02018c8a1916704be46024add1c9091a018481f814f137124ee8e48061207e24ec86385a7029e223249dc0cb017a08041c491b88837104406780bd099e10743188061207e172c862814f095246648e5841b0dca1f3c45088410f1518c6037863089b70ad426d4631882e1054108841d0822033c05e895b0c6243cc2678497137118c61088411083a105420b895b092e033c05e89b9099e3f7c20e8415082e033c05e84110422125c4ad89b9099e47442c48011127618c24dcc1b50b46149428e88a111121e2c41d87ed09f6135c26a899da67216544048760927746a403180610d9a146c31785030dca24ec8cf88a092b7018c030902d1f064054184825d201524ee444830523521b3427d84d30d6118c63728fb0883b104406780bd004a005420e863107f6142c49d895b082e252c7f6495b8822009400a83fb0a1638fa4a5d315099124ee108858900c2104401280150c620fec280851b0d46142c1fe8605062118c6108858900c24c1c318480180c206bc0da8e428c6308443188411224e142c00a8e23061200941ff85892352182c37292b512b61c3c7c68801019a008c13d82a91276239a400c41d1c4618c4010850b002a0c24012841107fe449c10885892352182c37292b5026e168c0bc84970782252c071806f035e35640f185330ef620042ca494b84221074318850b0042005471181370612104401283ff224e16248d4860b0dca4ad48a78585221a256c3878f8d082e018c4dc825f215118c62088bd1129618c42be899d221a3fb24cece230c62104468e899d0a3a33dc7164d1d9c4634743184e2f84be3c0268ec4110afa1b9468e84110c8e1814717806304be09847d64e2f80c63edc12e8fae9a3b2f444e8d1671c6918c64a58e23082227443188bd1082227843728d1d1f92459c7178e359b0e3e32717c50724613476031825f1f7d18c606780bd0c61274606780bd099e38ea4a5c41d1c46105c71f894b0c0a38b44cec0631c5e096c71886191c69252e20e84171c4638fc372886c883b388c20e8e391fd21b940318fbd082234743234619870e3e3220eccdf1c460f0410885890822018401280150a16449c1fd895b1f9e1bf4371870f06123e3420e8db925a6153c234851b055e1ae436686d10c321e2c4f24619907621043d187ed1046252c30c86950bb613ec4ce46198c3219c44ee494b91c2252c49989d1122626c613591ea883b388c2858015004a10441fd8cdf12b61b8c1e08d59083a26c28d4c0610fe31aac34f851a883b10447118cdf004a005428583fb12b61b8c1e091a9134a157c27f841d0fe146a61e086bb0daa210420ec7cf00de10726acc8891ab222828cfc6bb2411461638086e30a613f3e95a86e312b5388e7e784111c460ec406780bd099e44362fb8da8a19f172c4f04fcfa19e142c7198fcf082e3f42867c41100c6433c7609137236633dc12e9102a19f084488684110b12018420b90cf1d89443688691a6a29f009400a83fb12b617343708530a21b443475e4e238762104437e8507230a453c7118fcea30b0ec428386fd1c4638ca8a7c411004a005428383fb08da08442c48061082e46cc867ccf706163ffe35786a30a353ece12f91889dcf097c8124d0d9a1a44ca772c0cd257605822fbc0cf017a))) (q (ReplayFast.packedGroup 6 0x39a40d68d3f19c9252e20880cf017a009400a894a8fb7033c05e87da848301b41204d01804a005423b8e5e8483106c20b83b10822018c00a8023048243cc89b91b304ba097c881917719ee1814283823d054235cc3804241883610541d88411019e033405e8063048244c412e825f21fe45cc1748d810542133c2e18dec84830ec420880cf017a009400a85f70482340479f860507fa11b43809243099d34062fb80cf019a02f46c084cb099e11b46f642418822033c05e8241235e1174265424188360844031913b04be45e412e910500c240d407f80370822015c03d8491075609043ad90cf217212d40d68d4d048a4c3a120c061206a018c89d80cd017a015c38b8d01048609048b18797052606b417290b9071a465a4ddc5c90b861c024adc1b52671106e20d8d0d0836256c8c980cd017a35fa4b1d3730f1512b605e8025002a027c1fd81791a3d106e208841b095a256c68789631a6226ea71bc0cb017a00540fc81fb013e171423c8dec9c3b0a2404449639a1e018c44ad14d04be462a20dc95b095a104420d90cf1b95106e4ad82110236104406580bd112a48c40fd8583083522564ad8cdf0b8a173438084ad0422256c70e86e512c605344508d0f002a008c28e88890f1626ec41d8603102e08f432c8669111e245c44a496380c2258c8244e1d8822433a6e5d1cb08324772687c0cd243d259e3a5912892b712b4108806312b642c484b8d0f214e259c6e5829f04ba42326e5c0cd017a0ba24b3c0371e76036c4b38dcb0e7e022413e80cd017a0b941c390be9b97259c030900301fe018c84b811b220200dc208875504ba048c84684f1217e434467b8d91218a10648664967819600840bc816f12cd343e256895b00c6097c84b495b895a018c030895b1c3a343c6e581ad1dce405a6e5c4ad00c638dc256821102a2038c01b841100c6018420c892703c61dfc3aa89bb1d0a097c80b91431b964532742c0612302462c8128dcb99ee03fc68fc4f1024534360318d0c9a1f12b41088cdf0236033405e80631d0a3a5468791331b96438c2bf8dd31a3e2de46f693589a1f3a5449384ad08323a1470e821102a2038c01b84111d4a03fc0d68d0e924f168c4934ea599be01840128015207e41343728f9313a13a564ad91a71f1a0e1c8e04e859c3a12b4108815110e538764ad84ad0422018c0bc81831c3a45247b98e85263a4442742c0631c6f3ecc8a44e1d842205e425684191c6e387272fc50707f538de065802102dd38760bd817919be02f4031801512ce41b483e9089013e11dc23c8e3504be41e26e5c95b095a08440a891a7124e22326d4c73d0111256e20880cf017a256c2674d4da5f203fc25a82430e3526ee75a906504ba43da4adc95b19be10443acc5c30eb1256e256821102a2046c6e98873019605e401082111376259c0b8857303063d8c2088d4d1eea16e4372895a9a9b337c6d449bb82f202f400a809f0afa26ea5acc237111d26ee66f84110eb112b666f82110822018475e8e4f01fe26ec737814b035a4ce497c877f095a2d6476f85c31b9603746a64dcb8b86168c0308e4f035a052c66f81e3030635363ac8e1c96b3168c0308e4f035a03fc0a5933925f21dfc3b0880919be032c05e8021002a03ac0f18179030605ec70e8e5f013e02740b88dcb0cd614cc38085bb1dc212342ca44ad80c2393c1088ebd137639bc0d680ff02964ce497c877f0822278476f80eb124e078c0bc8183095a3872493c5a7124d12b62568b591d4912b607580611c9e06b407f814b26724be43bf80631d2a032c010807905724adc25681e302de05ec72f4b59817a005404e80631d2a353414a8b591d0933960c18ce49a9b02f400a82990139340603c820d0e2d339606e808a937726ec84091289377172c0308e4f0b7a3b840da8edf091a173407f89bb03ea15fc066851d19ca397c03b8d01243e3ac4076874d25be3b2a680c0631d2a033415a921f1d61339676f817900c63a5466f8411019a015c0c88e1d0e0201d401e80e121c23b4469d921f0e763ac415a87d29377032c05e908103f121be01280150af633922e7c0450b9d21a60c18d4c8d0b00f406e886885d71aac28742118822033c05e82eb099e084220ec5310b02106e26f850e8423106c20e82111d7a3aec2098ec08423107420d8ea305d6084471b8e6d0d0a3b7c2d389be8d0b107420d890f1d461b9420882110b12018417585310a06146c36686851c6e39b44008063092e388c43784130b4e3a4c76d8617137521be03180571d2e34047778617137622444ed886f03b64ae2342c0cf019a1a12736ce6d1ce6104c7374ea39dc638e676c84131dd938de20d841d121e032c17580bd03f6104409992309c5b104c74b4e219c42104c70d46319d5e104c75942eb8836107410880cd0196018402b80230c620bac76e8e2d19be3b447378e4f1c72172c0da8edf0f92123470e804101c2115c90f8eb1056a056c13e828104ea3a92716ce2d0822032c0308d1d1f5e38dc7268e6d036a172c3a48ed50f92149476c8e1b01c23a8c01f8e830c06191a7d7cfaf0b9639dc37285c91a3a38b42088fb18e0216244ad4faf874a104c68e8497019e03340658057121e388c73981b50f92388490f8eb31f5a1f34207861323b13eb603a82b501be059276ec2eb0836107475e8ebb1cd2104c2e58ec085d7) (q (ReplayFast.packedGroup 6 0x14c435c86d5108220e43e789671cb222442028407083e00dc29c81b51c4d14e62d1806300ae4ce43ad876110121c5c68490cf08ba16e484e90d721a6083c29c85949a13018c030915121aa083c2de84d30a35259e20887d50a62438443784ad00861a744dd87010b9a43523eac4ad0086084407f80610a021474446928f1076210c3d188110b5e16c42c481b512b61bc42b4855d0a361d6c36892d910fa059c9a48880895b010c1e0821101fe10440a581ad0faa168c2568531251e13c442093390f9e1d6c3a9841f006e0492256c7d50b4608440a581cd082205a40308025002a1b7c371813b0b123474290851b07f643842738e290e0211b4680861909591f56108814b111a1494108814b111a10440d683c101fe106c0128015114214741ff888926721d8440486b90faa1b5424b859510db20ec2af84d51a111ae635c86bd1cb222423eac2110296228498186d4840f47e438440438422010c0a5889a8087106c20b8411042205a408d820700861f540fb8e771c1e1b9468089d10a62399c43690f10c8d21b60318e65004a005443647d5819602f401280151dca44a40fd88db0faa0fec1fe85070e02180433480a11c491f561c88ee500c6005401185850e0211e43358e131c2e1f5412d8e108087081c20d8417082205a4108886f00863b942e68d4d1ae6389471b847903ea259a6b9c6e51ae635fe30086469ae73b943804d4d8b9a05a4208886f0836105c012801507fa35cc6a68e249ae73b9405e80151c6e02840fa866912cd35362088025002a0ff40b48ee52245010e208886f082e018c01280151cca07dc73b86e513a2399c021886d87fa181412d8e628087105c707846900c639942088e770dca12a432392510085081e20d8169040e353428e85070822009400a802310da3b9489488db07221c046b983fd0cd61f54697841700c623426b9c41700c6180430388d19d363adc12d8e8a90db141c20b8411004a00540fb8e770dca21b41fe860111a121b6254925110d9353620d8169040e141c06780251b2e35346b98d7f07e21c0437188db10db105c4368e769aff35cc6a68025019e365c20d8169040e141c20b85210e02234446dc3952251234600a8411004a0ff40428e770c0a274473182af1cce0a2446d84af11a135ce067802508ce110a6a6c41b02d21474103c085082e10440678063004a00541fd90e1040e365c2328d4d1afe1b9467b8d731cca398c4e8825b1ccd35ce01280cf1b2e35ca6bfc411082e438401280cf010a081c6cb801507f611946a68e771ae717349b14d4d88224612103c41121c2009400a83fb0952032c05e8207245a161429881fb0dca39da6a1c73b07564e22103c025002a0fec87084808087104424580ff019e033402b8e711cee01ec1d58cf71cc6010c10380130f9a125420793971cf10ebe0d683ae9a830e1c1bc4d3f9dde104c76d4d1f80c638b47494d0f8d1a033c06680bd0dca36048b384cf0b86361a686c1ad01fe343497c877f03c6079c0c1837d1b023d723edc5a3035a038c00880cd017a00543ed8d0d25f21dfc0f181e704ba05e41be809d05da348c87a4d0d92b63f9a30cc41b082e084407f84110c32141c6808833004a00541fd844b006e018c3ad873d19ca3d2c7bc825d19ee3d02684c7ed09ed18660b4841b082a105c031914504be46ec30c9182938714f43c8494b84ba43e2464c2d300c6097c8a889c719ee4512435c5bb0e011d162b48d410eb512d6743921f1d4112b608d88f3033e21ca1d7c0e9256d096640887b68483199c90641698422046c0b488370836104403082411c96105c8679054848308440b4814d0482084408d8169106e106c2088ebb0826433c7604241842223240b48211029a046c2088ec519ee090428e886a84830054208802502d208440a68ec50c0a0ff467b850700460904335823c848305a4108814d023620dc1d88701071e3ae20b4c41b0422018400a80230482392c07f83af1d82104c2458ec51d76252c0da82591d5605a401e80431c32418473f416982d2112c2568241082208440308e4b01fe0ebc760841b0916104c75d894b036a096475589c30eb61d4c39e84b51d8a018c74783b1019a02f402b874521c233dc73f82070e2e0eac75f846508d2363470c80e1270a02323a2c0611c9603fc06580bd09e2048c0bc851d03f505a612084110422018472580ff075e3b0420d848b08263aec4a581b504b23aac4e1875b0ea612d476283b1019602f4012801507f60ff427885070c0218146c68e7f008605a409144ad93861d6c3a9824108360ebc76084131d7608440308e4b01fe104403a80010e8a386422584ac84b3018472580631d1e0ad40768258929712d4120841b075e252c76049c3896a090420d83af1d8208440308e4b01fe256c4a5cec30b7a350c09d8e27138512d612083af1d82106c245821100c2392c06680cb00ae39a443381ad01d6249c4a592f9096a3ae418a8d0d01721e0468481e69a1b018c1228e8e9297018472581ad00421dfc0f1817902f63b1c75c43af8482018c747841b12963aec1d28d0d0ec24a4c2dc83af1d85343620890cf048208440308e4b01fe39a40d693389297104406780bd1296133a124c03d00ea03fc0d68ce501ba1cfc39d92f90e361f4c124813e9297252c2258211048210443ed8e19007a018472580ff0b96) (ReplayFast.packedGroup 6 0x18cc4eb486f83ea2432436c21304a121ae115866325d921a616082568e9f1d3c000800d0d250c9619282548fb7084c12a47d5801a10223e8c6ad0c5d1f3e357834284d312941344759894e07242d04749a5de0d841b28abc8d73157c35c4745a35e46dc32791628e3f0f349ad47178e2e33443308c8e8e2f197432d8c868d7315b42b58adc8d0329542b189f48cff105c6e5454b8d9e17743144117822e152a318c2930c0a186610a823c8bef13842a945af83864b2a0c4c563031114e62f2803289eb1aec72044db874e113421844b5843633aa256c60500a608f4323829b0dc226ec380846d098d10b608b854f24f5106e25190ba880f1b3431442118cfe035434041e7874a122c6d9873f261a10220c2c1fb1bda07e20b4c6610bd9010e33092068023018400881690836104403181e7030a08447238e43219e44a402183911f023924698842c842301845f38411019e02f40128015082e08442648043200a414c1fd83fd11b6141c89142118822105420b8211019602f40308585080e07ec802440780c2433c23690008423104406780bd099e104420b806117ce018c021901920a634c437289d1201a096c813418583ce01840088be702d2106c108841100c6101c01b8415082e061425a84db13c2406482986e513a212b226dc44b082201845f3806300ae1bfc37e85771c5213d4236845f202a411c78b8ff72082343c03a849109b6408a27ac581089610440318061008640648298f191ff2119467b807519ca04048278d43201912d60c28411096a34042398042896b104406780bd099e105c0308be700c6010c80c84791c6a12b612f9026830b104420b8061019e02f40318025002a1324021901920a60ff43028184892b16140d3442d84b63912203c01100c2079c9498e51124e26fa202c1831c39079e008841b042210440f38405082a00dc2e185b90b92172c2d1806117ce033c05e87010eb217dc80090451e2e038c0a881af085a21a2202c1e700c200445f38169083626ec20885f71371079e00881690836104402181e71f021b946bf8211083605a4008804303ce01847c086e5082221bc5f3811b0e021c3c921835106331814107c2f90621079e208841b0022010c437806102d2105c82986e50022106c030841720a610445f3816903ce274481341e78022018420d841700c6097c80c418584ba4032021c0611c46105420b90428023106c0218185082a105c0f383190022431c2de8fef036a083a008c31902d2106c0c28415082e010c0f391d10dca10440319145002206b412f820f2306473c8b385b310d50c660b4841b030a105420b804303ce47443728211029a00dc08d84110a624a3c26f88430a1e204430c85ae83cf10448678411019e02f40f384ce862f160428741e7842206140a6841b082a010c07f81690822033403185a30b9216e42e181e7035a038c107914704be1f6c686420f8b4608440c2814d0836105407f849712b614743b0852511122024450859510da1e2a0f3c063212a432c687825f21490616021821102d2106c208818502961ae410781e7062e12a42e585c90b72170c20243178836010c1088169030a052c0f38e6d0b7a0c640678025080e110c18b43199dae104c77543178422106c0b48043030a101c0a581e71cda17142e68ea30236083c35c84110e020c5c35186cd0622180c32143178836125c0da8211030a052c0218e6d1a3e05a40f3851d019a015c90f8631056a12b4710807501be3eb43e684b50836010c68f81b5042203fc24b8169030a052c0f3874d062e39b42de91a9041e018c02b8d3f0c66185c24a89db19fa0c6225ac0cf019a1a0a256c0bd002a028433482a512ae096c74144078296079c73685c51d46083c35c8406883f064404f440788223ed43a444059cea3ec429c420f88221b942038e3883cf046c20880cf019602f40f3853109be143c2c1858103f613247364185808605a420d82110822061410781e70a61083e08d80cb017a008400a84df0a1e160c2c0857503f621cc0b8809f11e5079e20886e513c238e20c2c1850a4a22820c2c043042203fc20d851d11121e2c41d87ed030a104c24586df0b46222c2cb8ed7036a26720c2c78b10821f3c41c82110a3a2224359886701fe106c0318057083e0e9402283c709ea0f2c443888f0cce1aec0c28cdb13763a5a0c2d1f9041e1c7c91d895b0e11010e0b482110782010c20286e5095a052c45087d102d210143728211095a052c0d680ff082200dc0c2853109e24ce43ad8753024906162d1851d095a038c108801102d21014372814b114206b420883c101fe009400a83ff111217e499c92f90efe079c0f1837d030a0d443c586d105f220ec35887ed09a613da256c1690086084425a84ad113512d60b484050dca010c2088211219e34c425a8037029a1c5c28e85af09a24a3a38bc3c1019a487c464894b138d12d62088169080a34c48678043019a018c25a8e968dbf157c26a84f68b5f03fc44685310b5e13c42d8874512b512b620880cf017a053473985f7099e1ae44dd44058086104410884ad080a053429c46b99dca07da29cceed080f433c73b4405880a14840b484050dbe12b402183c100c22224292888d027615942c4851b09a613dc3f6880d0b61101643384ad008610441e0821101fe106c012801511421acc3ea83ff07f6)))) (q (q (ReplayFast.packedGroup 6 0x6f40d0518b8b0a37028c2c5790aa145d617982472499410e2778552a07f15fc6f64439a45a378421c923290330f2c40c4e4da086393420b903e919f0044467517384ce10ac32a5167818202fc1bc46518bae194263ac55f0ad631d28b1c3cd1cbd457664b856118d9453e35d8eb4a2870f348a1514d8cda1c028a4c3510615451e1a7839ca28b37dc3f14c7998f2157c2b08c6e98f332642b58c78a2870f2c61f51298796227a261c4c30976035a893c5db0ca5448e36686b10a73178c29c511f9f0200ca88ac3df0a1d444e02983fd222300c411e4eb58bae196c75a510d89be143c1e085f49f8b0d9c7e250f38cb643ca881c0531a310a2e145837ea20313a42f18f3e8e3f0f34731871ea1ff13a499050f79a4e12c287ac7bb0e751cae395878aa1e71b5490293c2a177205c3f693c3217613e2870c3cd079630f2403c0b9100e1652775c3671dd521662c48858a19f05540d047d78fae10c2862d2e90e1142ee08d93549f5f3ebc32f865b16d142562eb865290332064488508d8aca157464b50898aca157464a461b848e186a145c7b10f260a2a6f7c4b91bdd42063b187b296a333bc1fe4b4f969e2d426bfcd7f0be941f61678994a0f3034c264506d89d2483a743c36703ba3a1c379506589461112830c4e90d61415624e8444a09f0d2c93647fb825e08ec18847ef8ff61fbc36f504d87de1832823c56b19013f1616c8fc4a08b1bec1d0478f8946110a203c5dd080d09c616782508413082438d878f04e131c62ee860c98cb31c463250418342069407780a09927006c01883fa98cb31942b3855d18c531966328561192540be2ee931e9ae710bc6b9502d89aa4ea2813cfcf10254096656865f16ad408e8cf84fa996f15942af8cb6a01b0b641bf500b8aca157c60b5005887611ea801c07d010602ec06493aa910b004444250018aca13fa7fcc55d193120d62c184df106910a605e80cf099a10a27fbc1bb03413fbe10081a29fcf1d4c9a54fe58342069407782009c47388c2414de3857e09d2091c1231bc6078a7f0c3b508853ed67da865d0cbe2d4a7e7ccc10cbe2d727e4ccd90cbe2dc27dec65f16393e6e7cd87069f6f197c5b248b18cce22c22a2c1550a893ed6647866516d93ece2b4856715c93ec61da84469f5f33443318b6c9f5b052428d4f938ad2157457d4f8d8ace15746394f818d9e17943584f759eea32dc2b18b089eeb15742b48afe9e9f1aac3508f4e9ee731ec2b08cb09ebb2afc2ae8ac09e9f09343194f4b80a20ff2581c56716053cfe36686b09e771ddc9354f199e32159c2b48ae0980b3cec602856f15813cee2b3856915753c6663d856f16013c5e2ba84e11ddf014c027850e9dd70b649084ee78ce22d9c95093669dcb196c9ae89109dbb2d9c95087049db7198c409481d8796245c326c64d1039092602e82489daf157c2b58c729da3014c1ff47058ce21b043824ec7879a4a6275ac22b240d31c62af856b0aca31c2752c0ef0139398e731881c9d4715ac3f44ea18aca2a7274bc5d50d7a481a74ac6110c160fd490b4e938d9e0d0a743c7b91079321635b92a88ecb1fd43b28152969f196c5a74b678bb619c43284b5196ce198c3308b5096cf2d9c3328c84969f197c32e8b4e9d0b134c27c4aeb9d0a3a1c56d856715d53a1e2b4856f18c93a162b585650ada2b7a741c04b013d39e616982a89ce303cc04f4e638fe613fa72fd29924b939661de85e69c9712742214e45810a0aba720c67126cd365e26a8d969c7320642f74e378d8e18ca6bbc0c1018635da71ac1d703a6299a716c6cd0c6538a60af8ad29c47362424e848499cb33945614e2183ae27fa70ed2190b59384e0178d889c0f074c68441318b020fcc0984973802225ca701c02d005e09ec06a8d889be303440698d7684b309641c24def8982035a6ecc4e90065372e32d8dee9b771b0c3834dab8b0a20ec42187ed1022381a6cbc5db0d7a447a6bfc7f3103935de13d80311b1135ce35d8df10a7d22c61f388b09adf03dc2674d678c6a177436386289acb19c462c4d5b8ce233226abc671195514fe26a853e9a9b13ac3584d4389d6051c9404d3f8b1a389a689c0ed1a2534ee32d8c1e9a63047c50f4d1fa41213fa68ec0d104011346268878a8caf176c33886569a1f03340194d0d87ce183a1f4c3e90909342670191f69a0b0fd411c860e9a03175c67ec6bb240d33de15f82ec99d74b441574ce583aa28da455c01111552dbe1238b6e95bb18cc31f41ff836e07fa4fac8c91c6925de2bf897693c31b0c982440581d210124ecc0e713b1266603a8998908f06d442347c5891e1f120abc0e702ad1c7e32d871e8cff12a433f418986ca06224e8c0f51b5524ee01f893a938f01747d649178cb6245a4dcc499270126760708d3a932f00f46ec45438aba150a4b3c0e11aed2136075884c90931244424483f806a20fa192c21d064918c6029863089b7122426d441b8386106a46dc5cd11b5255e01e8ce4929716147a74927821e36ea45cc0f31a0920be06d882e911b01dc03d8d671aca01e46ad93451aae22e46b786a50d3a2232479c6e927224b02464c023019a09ec01080cb24fa4bf40308be702c6040c66f80250dd2033c6c481410922265c0318cdb056a06c40b0932326524cf41bd41178386045a0cec0490339226e222844309c20ed4287488d8c2e) (q (ReplayFast.packedGroup 6 0x99c73c546f86c24842a36c2cd250e094410e830aa8d708ac9595469859a26522d7c5af0aa1519e94c91e286671ac431992790665346e00d8d1a86670b341998250a8cb0124052546399da1e84a30c2fb0615517e173945d8cd208dc93253b38cd2182a974d2e9006544ae35f90e527661e2a1ddc4e70775439612393aa91a32344872825f04ba43ea872d0e504c244aaa2dc6f705524dca0f2c5a703c9516607380e32151515e02c80e5056602e2875c58d21d551560c1803d01ba02243328956824703fc0d68122a8a7012c961535da6ba245aa28c2f306ad513e2539234a89b199c308544b821204342a954498b06143a843c1ab035e421a790c18302f63c8283bc07900ee41daa23c2cb04f5499e93391ea921336ec484883c9f231adc2b688129a973bf47c8817d1f3107a606e818312ae352c0f4544584be3d3201cc03900e1510e12b8253065e49e2a20c02b07f950fe01a8088807f00d401f8e8aa87b040c99c543b8206059aa1cd38d04f550de251854d134d50d63bf875502513fa67f684171fd150ce9c68ce8a8630304265542f8c3e1ac2a16c8f302c550ae0bc9368a8530eac248840aa84f00d40385425817e034c2654f7f80325092724c1c302dd38c67bf8e491c613c8e03c80771e45509601783fc95a3052c7814acf95a2163456754238bba18d430542c784360b1c1285421a7f2095c08980d102913f967f281b90341507e16f941d85f20d24027830ca8370b146d185c690a3109442854198936123c2d5432180b6017419054178ada4e7271cc6b5273a1a3c71c5415826649b2a09c6ab0aa6155c1de878e8ecb1d9427f541189461102a07c3690701200e2ca816725b2200aa06c36f073121864118860a8170d24936540986ca204a922c6b306ca15bc92254078692360a92dc6e924b55016359856f06d24912a01c05326a54b1e23192c6a803185c8d547298d861ca493053ff83f607e42be8d8ca7fb06dc0b753fb81da12ca9fcd27904a94fde24883ab0811416e08081ab02cd401e1c787009f5303cc24e8463013e00742204f7f82a2053c7bf45f78aea17da7c4c06120b6401c7d4814f1f11401e0a68151200d40ce2b388129fe740cc7f98ec2915f15742b488aea687038c0f0934300e1474620a91d0a7eb018c030903d2026185c81b4e1d8aca38729f9c14d029639da9f8c06300c24fbe356869f06854fb60308f8aa7570bcc18e45038d62140c1884405807a10124ecc48b13b14d9e0a593ec9b4b16246d252478af24d9a8c5c09b2315194632d8650a12b196c84a486f8e1e21ba682c66b1a09244632d8910a1d3199c923493b81be24ea4cbc0dd132d41762b9905ca08715e482144ad8cd24eaa211c4230959268e02d90e88f2f016c3cb447f8356268a23ec47f0dfe11f29f6c1ad267d4fae20c803b00e11a4e0a789d9082e48ec419800f00061a4a76dc6b51db54b9e2d592e70e114fa635a8812a7cf0b8c17080d6a7cb158439253e380a2492c09b53e180a20fea3bac56309aa047c27c877503114f7e66c865d19214f7615782ad05c209ea9edc58d24c13fbe03f807d1fdd4f6603e808309054f560a38342a7a7124c29e8e88a5d34aa497453c58bbe0f8c3044d0f818e343a724c151029639229e1c6ad0d3e0d029cfc579273d4efe0fa8dd2a77b135427e53b183920dda9d7c49d09914eb6367862ea4fb0fdc93e53ab8bc208c43054d1d818234729d4c1b724f54e7e9d391850065479e27483bea0c31b4483047ef8476479a29fc7ef0a7d4e5e17c9320a0bb165c9694e819d0239a482e8e32815f05cc0578b9aa723099c0aa835aa7130f8c271850ea70b199432f8bd29a9b1b346a65381837634941004fef817603147f7535381064d4a9bdc6e9255224729b9c17302c2355465e53718176031c172536b81ea08029b3c12b02da0692821c16d20852476273891c8f131c043c481a2a0f302fc83c52bd81a24af26cccd251b3102be94d80af050202c24cec04113394d8e0e0927aa6b7068c0d39359a45205829a9c3b500654d1e22385df076a183a99fc0ff267136962498da4a67b0b2413d4d55a53635521ddc3bb08813b9e32e8ee6a6634624836d2e920d940361b3900ca6470c241d8453b8f461e1c29d8358a63f0b341295307a4f60682982c2f906894c0e1b09348a3130be448e5183887a11ea759ceb3230610548c450c9a19239a28c2c57909de05b48c292fd8f1e155a8c2c579230a154c221816d24714bd60b58552a3cf483c95d91e6a5df1b3c95486b0a3cf04ac1864f35806e01c2148c66505213aae0ee883c9cff3aac73f8f3521b9437e8ef90df23cd4bb62888515042d4ba63688d4c9b2f0bcc3598d96a5bf182c35685df0bc20c44968c12b00654aee17d82fd006549f61f1927ca5530bfc9544cf3809a33ca193c3270d614ae628c85130d61490e27391849d57490c75552a9860200ca950c49f09914a4e8bf8ecf04be4502947c2cf04a549f6099925ea33346647f252718b124612935c3610e1234a41ad525f91fa0c4417d8032a487098412d8e8ea4630d84684521982660c4a90bc6d109d60c0435852099d8a45e4902c25f22754766189831105f20d428e7c237055d472e04d80909d57449479a8eaa8e9f017c3a751bd80a246f41fd51c983361c028dec2f919dd46963ce885ea33f042c08686b0a333) (ReplayFast.packedGroup 6 0x184c1348eff05721d3c0d7884680db395c68589311dfa01b4366851324f233b4a5b89318fc2382c12e8efb1e0635ac72b80f51df203e478680d9018602f405d8e0b0016003468585130a32145c1938f09042e3c3c20b848b1c5e169c2588f07089624c4a664e579e0250bc6c8c00b001a52c40a44d6b9ad63644a174e2f86064c926c8cd6b1c16098477d8f03258a3c126b5cd6b1e0135d62658625099e19ac6f64d6b9ad64ab41764d6ba96a3c126a0d40710d1341e93c825295a30adc98749f58916104c683406d80da21a2423cd751e1d0c9e0a485130a320c9a3b4c0f709421da2312c4cb0afa133a191c1af26d9057607c92b08227382c08983231e023c242488f0b00c63bf478180cd017a121c685825d1df60ba415089f50b6a117c26641138c4a003408982c502b918960418f0b09223c22191c0630645044e7808f051c16097c77e800d022652ac1bd4113859e0c8a005c00d004e00840178f091c5e3bdc00584870932125c248848b1e263c3c7858f0d0a9a110420d86250985002e0058f0f15a2211c7178ef71e12044c77a8021298e3c042248f0d1a82364477c4d4195a2531ca598f0095a335ac77e8f0505865312423c021004e003406c94bf01ae127c786400b805a002c77e8f05059a52f40058efd1e0a0b340898ef5036a534c07e88470e9a01e4a564847805a211c309825280173504a548f011e122b447898617255a044c77a81b529a603f4423800b0e992b46a548f0102263bd40da94d301fa003416294db1cae1d3456883151df23c141c683709caf00b403c94d895a352a478082c529b6044c77a81b529a603f495b874d15a20c54a648f049c5f38bca638f009c5f38bc78981131dea01dc78494d30042009c00682c529b6535406b80f501f2382c77c8f0d029e122c72b54d59c5e3c4c0898ef5036201dc784805b29a6121c25284a102ca3c2c78687cd0756535420454c79ad650bea548efc9c5f35ac77e94c5255a35ac77e94c51e063c14a638f09093235ac77e861702263bd40d8807729a603f418a874d108f3c240898ef501fa0084013800d01b252fc06b8f0d093e127478788471e1535ae0168f05059a52ac1284d419e063c147058315001a35aca548d411e0135ae1618e2e8c4b0b3c77e82c52989044e6b58113255a3c02089d4a91dfa00b408881131a163c44781832d04aa1894a174d6ba9ae3bf47828e0b04be3c0c6b58f00a9b70084013800d01b252fc06b84a11e19536613d8efea9af52c40168250a9a7534c158802d04a201b4a6954d5882e382aa69cefd05723bfc158802d04f553461958f04876706bc1d94f4f85fe3d3c7c054cf8b2e49eaa66d4bf09523c2c7f584890961532e2998594a9930b44a63c00d1a814ac616292b0a98b52a478054c18fce12c2006c00d1e1152fe0738e0a881701c4002840a801b0034a6252678826353a006c00d1e1a52fc77c848b01d636463498e0a801b382c0068efd1e0a3c0c6c88e2e8f2f0d8493341438ec21f34206400d801a5304705400d81a2003412b806d9e060ca4782400da98a3c443118f131e121264705800d1c1602fc068825104263bec1308f0105da382c78182611e020e1c782400d9e123c4c30981a9062a050c3b087cd081a103c036800d001e1e5c15d94ada95a3c12a60d4c1029e531677a81c51e09530e2bd850ea9833be4a5fc1bb1e091da62138768a97b0c5412854ada95a3bfa0a2c489074e10ca005c00900160512956c2c31e09092e12592ad10a552ee0a781491de90ece24683b2a97305e40b754b79e060cb477e532599de4c92a5ac3871e0552ce6a883911e0552c61968f02a95f12642064273857609caa56c2c729570ca47815317862a3bfc98b8ef6a953097c70554a7853e33caa52c5bd0a35528e31b94a18cd246c2a4fc30b24da5276027813688cb11946c3549ba55249d297ac57925e93f7e2c2847a9ba337447ef4feba9363fac22a8f0ca937115c2268f0aa933014c20054979a4e12caa4ac00f08114416882913b04ba3b12a22cf5f288a3892a49c1c30a924b02a48c6ad060a0c0c17d82fd077e0154019548f8b424e9c06b4fc39f9638fc12f8fc291bf0da41b08aa4830f061c46f425983ba09642d652e5a5ca1b7aa46c41708263b62a45c7dd07f1257e2c6851b09ce257aa44c56d0ade31a2a43c4df1e7d25ee333897aa4b3135408f84f8935347dc92c91ea92f716041f893d892f326a44bd855d12f126a62b08567135142b637987b92675415e335920c9f9b1a8c35686289f2f42b40a7902a9f1f05347e6487590ea3e3a798cf3120ae06047cb4fbb829a3eeaa42c0c7018a0ddaa41c73f1e674c349fb4e7d8cce400c1f393d89c2f06047994e158d0618b2708ce151cfa384413f8e169cfb0a041428e7c8fa31a8c3e84e9f82fa078a73dc50b07fd385670a8e7b05123a7a74ac6671d295206351830a8c13199c30442eb8b020fc417590e89c9319742b788129bcf00bc2768de71c92154255ecc0d0ad22af27aecf5d0ad2158c60b4aad8ace15bc556547f855a3e4e078809e99673e4c5828563196551f61b58569102551ee1e68910904b1cb4412435386a64fda26ec46301e61274265401389ba004a3ded2cf0f7951e62388de4a8ef03849fb84511bb551d607393eaa8e71b3c1a3547184d60d7230dc6c50c3539e61b091eb06fe))) (q (ReplayFast.packedGroup 6 0x4cde760831324da53dca79913704be465499b9176a9ef3b04189926d232a0e348bb825f250e44da4e2c9c5252d50ce07f80df007a377c09087550e7e0224140916128664652a7ac25f226e53ce9439194a9e301e4159930ea88303e42674dfd9d1237f49fb4f3b84ce0d6a6b8cd7122e9062679d8188a3d7005ca204d098c6e49923c8ccad0cba31b21d7c2f323ee34247d0883b108a052c0d780ff26ce1e8c3dc92f923d64d241bf877f00f20acc0bd879101d20ebc2c581e2a9df01f415354ed84a64e6416082a6a9d7051c08c52dd818e4aa496e549b80ee14f42498806a5bb1b4496e949aa9d3046429c4bcd979a15a455354e78ace15bc58354e585da0a9aa71c1dd267553860eb933aa9bf3eaca6ed3f3201105be6de925702dd2af655e856d0aca2b02a6dca570cb629620adc0df02b534ee69d8c22a9b32e9c32d8baaa9af30ac32d8c2c94d329cc32d8a78947328e46118b0503a629a2a6aca6b1476075c50054d3972e44ac65554d1893609caa66d05d0b2e4ff42e854c98a2e531e6e392d2a4b31a8c35486af28713a7e0d58e9e9d8f198476348c58abe4962360c6c1118953160ee89629bcf10f46f3545780f2515a9fdc48f27f5461601691849d1312447444145889a0512933c48b24cd496e335925a9c5f1b3471752638532498aa5fc1b9266544562c09114815f4b5c0574bf980fa2fe2a2cc0e528b1509e06d9426a58f1274963505b82f6416a702c5751c093d660cb8f589e4701d47915297837e4a5aa3cc0f328f141b617c906c8847085421141e78826079a124c14b0491461600c91848e3f15ac38f51838aee460a48ec6e9123940b62af902c9f030bfc7c054bd81de379220fc0ef083d49a602792689d3f037474f543d836250f2a1fc281287d4cbe02683b508d20ff28d3c1c1265d0b2e1658dfa8f9f1a843e7485790ae469a9aac2cd04ad38869aa85f4947328e40ea81dd158928e67108a38a8cf159c1e6946689a31344939496392c64ceaa5dc46d1b0d52de10a9446a96b163497354b38272146a2acc6390ab14f3e33784f49b2b17746ff8d950c513f6e0ee8fda844b093411251f185e21e1a867c6b723e1150626a93cf0a82046c867517b83a64cea763c56b1d8d09fe35b827e8c37047c91145d58baa186a8b2c3690e493dae8b28f6b050245eaa58ccd70ce233627cbcf971d7152b62bb8667087a0f8424154ab868a0522462c5db11894bd62cf92f4a9531ad435b8c42a85f179413d541d846e4762332c66528f94ffe2e588549cf7014473d4f3f8bba3cfa9f5c34106860b3468353bb85860ba405f92fea72f4244808814f1d1d4db61c6912ea6cb0d2c6c1533185f24cc29a0c2f30f0d12ce24584b2a24f19c489353178b4a4cea870d0e1188a0f2463652c5884e131a958c48b0d254abe0d681e29033196c40c514781ea4ffa76ac70d228d2a8e1b3836315453b4e1b58365165d100e35b84029bb73b542288ed296b7038401a8ddb16b54ab600d802d026d358e0608d62a39700b40188c931d2a0ffa8adc12f025614e28a9c0511a91447e07780a2815b1f1c3998409015a01c288dc493268143ee0d18049034143be027804b034937660868dd8904b4394412861aa09b0be49cb911e8b5f16bc9d24ff99eee08dc4984f5f846e497a0b8c10902e13cf679e8455219539c60248e709eb303bc7a1c049013d3c4e11b8ad18dfe2b44788d2af062134d669a86e69e1f00b400c823c9e1b0d949ce4f0b9eee1832784c3bd088d3c1e8aa911d04ba3bca782cf05211e446c2d391189e0b3974782825d213a169c8a94f059cee169c7784e5d9cba4542781d2bb06213c069dd860c9dff0f340b4431787e60c5a77ec5dd0c6e413277dd41d280d3be611a812f06213bde17c830b24ea08d40a380329deb074c4bf4e578d2215b48f84e2f8bc618a2705c06f1d890d5617c834907360e741aa833e9b230da41b08aaa84ff15b408f91f0816f02dc7af8f4304fe3d626bec6fb0735080e25f82029ad719ac265400d80c60032685c0f9244132de27086bb0a1e0f047724ad187c60fdc286925e93730bf40959290926319a4307435784d60bcc1b18356908f08d409a83108edf00cc8f683df28911d0665b8ff919451c0e37e86fb08f6120c079809c8c6319ac8e544318d5a1a7c19f42b985a24d9209fc0e915a1044e24680e108a214f40b3876f0eda1c0c3a08431000a022a05bc0b722b60a1487d40b785120a04877406d8dfa069a005c0eb1af9002607186928007000c70580091dfa0ad415c825d1e023c1477f8efb1e060e1c42340099e0a000c05b80088007000c784848b0932125c7868f1302263c3a001cf0500063bf4004d4ab00163bd46b580d91c164a1c77d82611e0203e407a8f0d1df21a4c78440039e0a002c77a8d6b01b2382c02c825f04ba3c047888efb1e0603e407a83871e1a3be40a781ad00121f4c398806d00064ada004c00b1dea35ac07a8ef9035a382c0a7807900ee4c5c004406d9ad603647058071082e3c22006c213264900266b580f91e1a002c77a80d91c1601e40048eff027e18c491d8f070e6e4faa005cd6b1c16002c0068e5701ea3be40368931297501b60368931a9a23c0a423c29305cd01b60368d911df901b6784806d259e35ac72b80f51df203e478680d91c16002c20b848b13724fdc2068f131e16) (q (ReplayFast.packedGroup 6 0x40740a791fa827b148c4df88ab112204f410380cd019601843c5883b10821fb43fc88230cf223fc2a0890309ce146c1bd86cd12261a4c36089148d2749fc337861727ea42fc0a78eca8a8315942c685408cf31e2c42188111082208c41d87ed0d7646a4393885f1f1213d48e8811b0cf21574952924f2832076c349911720bd1a4e03180610d2519e627a86bb00c601844c889ab0aca38741238679249e076c349d01b22961a4c74c485f8b1a24b43f5c063225626ac36691fe8e4f0184273851b0d9a1c9c49982470d8224d2393d12b13a9081e06680cb00c6018448f89a5040e16344da84e70a360dec36689db048e424c809814f1d21081e48f86c31f12046c39389b5222e081c3f54727923e0334065806300c2139c28d837b0d9a276c123913e827b148c4df88ab1122104406680cb00ae16241bd8e2710e2247c4d289410aca0bcc361926125ce1ca442e885f10c604f43f6879d102222f42d681db029e3b2c24587270759233e1c58700917b0bcc122831c875b499c40583ad09ed2246450888910fa15948fb883b0fda22f408d84f909a622042c489e09103018428d86cd110244ac44848bda3ee20ec3fc806103420554816888b09ce220489589e1112222ce2c48bd0915707441a48924911f04dca054885826e0c42296c30911a10b9620a90cc83bf22cc44741d185ca074437289e50022253c3c5883b108a1ee480681df12fe0da4473896d03a20b94372852d06a21b3c0318427084a18dc4e588bd1296261c76391ff13421aac7a241df929e1e2c42287b9201a22140ee89bf03be148c46741df929e22140e988ab03ba077a455c0cd017a0bb429681d105ca1b941a882f9004a005432388ab0bba08dc700863907f624c247bc575252914b64ea81d105ca1b944f2878b107247e472089dc85cb22140e880cd017a018c29682e511a20c247e188f70a5a253c16c88e691b70184a6e452d910a074446480cd019602f403182ed11a214b41848fc312e63f6c4db81f90afe236c3804fdb80c2052c0a88e549d1b26dc0c1944492e722144a780cb017a018c4df820103ba26da296c6590cd219ac4e58063019a02f417688d1044e00444b689dd0bae14b467e89e491ef018475b814d205114b601280150a5e14b41c14885910a149c45088f70b12389a47bc1d1110a23dc293835105f222844df91a9123a389c2c6888a91ef148c442480b891610223a7c6af0a1d14d63348d9a802714d40094639813610a633582ae8707100421440a9815201c215ec66128cd074640581d112e622220e8c80b0c72228447b81d103bf148c4df41d1924a07442d1894f1016032c05e8063040221f48488e6923ee0e0c42241d1929e202c0ef81d110fa47dc41d88390fda47e43cc82bd11020d841d78e26857b202c43e856511ee104406680cb09f21a641bc92611b76163c9268eb9057a1d3c8c94837835e078a405c8371c4e202a41bc589106e1f3e03180610f9e4a0241bd3cf00c20334065906890174f3c41b811b00c2018c9cb89730c72253c46480cd0196269497989bf0aca0774734880b0b1246a4746918920d13a3626984f90fea0e0e3dc825f0705202e0308ff31fb614544058e8d23f2498448f53cf819602f410092f38a4623da4b9c51f11ed21fe099887f289123de47b8925a7e2018403187cf1192462247bd2f3039a18e44b9801111ee1afc4a786d5108a1ee499d8924a5e703340658061110a41a61bc8f968c7341a431c801112d918e69e78639019a032c1bc806312324bcc4ea53cf819a032c1bc9196a177196c85d51dd8ac650228e8c063279e38b283ec569273919fe33f8eed23a247727e6c6ad0d461aa4357862f20fa3f328f2c0531b690b2616492588cff19fca468ee2a1172f2c2578bd4a0a32c541b58a949fc7114441740099b4a3ba48f291db21a600248284f1fa68a0a9a43acf1f10e93cc6865908b02f63f8a78fcf31030605ec78f533787fe0fec33392649e5b01d403d8f2c8287050c99c43238b4e0c8a79ecf3d21a54ba616c8b70a53b1ad435b8ca69a4f122422884b11a4e023281ed1ed0a1d40e683092e889df1ba435884ed89de13b401950378d5653a280fc66b0405212681e9037203e212481c4da99b521f1a94dc48f096d47ee86c90d10c2e42728e6c4771bc93e3e7c78eb89ab7356c6655177896a4a6c19f4c81a9ce2b9c2b48c8099f71294221485b80ee216a191c48901d60c8c67d50f9838236f2876c0bf01a6133a7a0d0ed1e820a0487c516ba3ee47ec6dd5031a3aa45ac32791cca01306bc0da900880b7016c02e901c959b15bc2b58acc9fa30dac5914d13891e344a6efd29f02912a8e18682fd154649b48ca8ddd838a0522551caa322ee49b46ee831295472a8c966919495473f4481890b51bbe49b4189830d0d5e1a8c5518f67263a45dc6eed4f51d812a8e0d6814b01fe377401e818301ba0484955875506fa1cfc3bf8089011651540f1827d1546159ca199210938b27140cf4ddfa32a4cdc18682fd062653cc6ef929ca9e7067c0d3857926c54a7693683729bbf377c94e926d250e0c3417e86ad0d46012c03e94f707421bec37e870d03424d8c0e0837b019a0b4495d94f3046e2b748d954f3809636d405083e1087a3f7a94ec29f2539377e6ef80c101e245dc760926d061a1abc351899504be44da8c1c3d92305) (ReplayFast.packedGroup 6 0x192e0088d448893004422445f18022483a2ecc0112425035e00880d6897b004425e4033802200ca2e7c01123d916c61b481d3070916a632d8c5c8b17198c5a345718abe15ac61a454586c20d9455c45418cc2196c61d45098ada15ac565447f8022034ca1281f287a7134c62e85d726810eb604d8577107636ac40b929909a61a541e085510bde252c21d822728820aba0bfc2f326923e8423f8381020605fc0b385930ae10af664286912739099633592e282d315ac1e682bd0d1e1a443268168840f3b1c8f141df8136462c0d2842b0a890746178830a839f19ac04d82ac82873b1c92e413d8cc2315209dcc472286315a08ec1d71489033e9d481a6819b004409792d080c303d467b40159bb6386a008c0150a4a004400a813b0b1226fc06680610d92257a066c5270029032e1d283d2817b08dc33488a2813f199c3c640638cc24f92011c70f26350056008801512d9008632388d0802b008c29189bf019602f4010801500c6228406689b50aea15dc2bc89a5013e26340fd81371186075408f80031f4a3eac0438427084a3e9c0f38fa2819b22ac031891f0d86008c2ad8523137e163406681cd218903362918063114226fc06780cb0a66168428f88ab040d018e45580230ab6148c4df80630f9e1e2c41d88430fda20442d69273019a15e409e40cd839a033c06585a11f12142408d80cd222e278447f40cd93c2240a031c6bb0d66008c29189bf004200542c4858d019a018c44588630aea15dc2bc8889110e04dc43986d5062220ec33288771d8e2d62066c523137e16342c488ab0046032c05e81fb0af2240c49691a90fd5018e29189bf1156008c3c58843102220ec3f685890ab602f40308021002a218c28f80cd0aee139c2bc809f0a3604dc3668311044e050c03188ff114a073c08e88fa80c71e2c420928d048e09943c588390f32018c93f866f0a820c6c213814d1101050e00a80bd013e266c4c088b703aa047608f85b10c96000a066c5892352163442f890280d31d3c18840578266380435794488047147c01140259c66396c70c8ebb1d7e173c7614023804a148c4df8411019602f40308021002a1c9c8d481fb026e1a4c4318311061a089c0348057004603340e781d1114221cc44486bf23ee0474420928d03be109c1328edf1ca2050c2b4924e828706bc24b814283bf018c7538f951d350746031806103aa052c7238e51048e109c75388b6839f22940ea887c819b39cc2138e768047008400a813700c601840668e751cde390c732848d100203fc0a18023114a047c47f402380c6399473781d11192005401182471cd610341c583870f9a1c044db8e67138e180c70782a50479050e43e82470285033603180610b4e03ac7c48ee11ca63a64433887d091606b407f8245256d015e03480250e4e01843498021002a04dc431830d0622148c4df8411006e19e407380570b4e05442d488a110e6222443e8071039e47dc398883b259e4bac3f6933f075a412a02bc0250e4e1a4c0108015026e218c188830d00d219e405e8523019607ec03180570e56426a02bc0250e4e018434981d10042005409b886306220c34034867901ce089c05e8523019607ec8d488c9019a097c4388057029a162c7fe4057806e104402b88a110ce21cc444887d1f2a01c43c5811d048618dc398883b0e26077c40b83c50bb217c2395c06300c23fec84b81b501fe053499c923b13b119e605e8523019607ec8d486790e56074446480cd017a097c43884270b1642a2438cea711b63e52395c0632132109c84e4679806e46a40308523137e104403180e302a22284439887d00e215a40e786bf0e621cd492792cf25d64cfc3958679202e108424b8d4f20291cae43e886700c2015c7ca82451d4e4c3c2138497209101a6012872700c21a4c0108015026e218c1868311017a148c06581fb137e018c3958871110201a412f86cd1f2a3e2444785a71f0d223e0e888c9019a02f42c58f9c91033f047cc85a71f7d21c67158e3d0b4e38ea395c1d11192033405e8063084e3f0c2c5d3b71b0d01a629189bf00c2146c27388af09a6008400a8137017a032c0fd91a9110210943958f8900d2019444788711186247c4da81d5048a090c2c58fa51ef63e8c1d289a2911f139c45784d30f1620ec3f684f90b1a2642395c8a10e562222440c0631f564fb43178ff090c701847ff4727804a07440108015111e16240128523137e04f439384d10f9f278443e47278ad2228448f81d507071b0c862413d918627844524025827a073429189bf13ca009444483830b121634393887d1116139c44043838d763872012c9e51c4e0e0c29189bf13ca04f40e6878b10862044952899110761e8c49485890e4e23fc969802505e6055437883588707148c4df89e5027a07341c186bb1c3a2464393c5890d2707441a487ce8707148c4df856513ca04f40e686bf1c3a009629189bf0b1a162406680cb062a0dec4f2813d00c649fc3378025125a4b4c8d48db71c5a24cc12393f51f763a42012c523137e27942c691f710721e642c480cd01960c541bd86bf027a0bcc18f80251f1e36dc8d492d30fd500964f291f710721e6435f90e524fe19bc09e858903a223241ca87010cb222d41b185231192018c0128015235238b447090b720ae18fc1c1467980c6018480d85a72031150603180611d36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4405e4b5996b20d9c1b08b28981f352c7908e1720b12cd676b8c670ac23252577cd4516692b3660f8565181d2a967158acc930326045528c7a959b2b345764ab1a9122bba547cab1151e0d945944ab186d60d8c5584885806200bc00e823d110938f6099887f061a38ee1f683db0f9d38ce4f284e720863eb26c5c30b062604bc3e74b91819a0c425c4c0cd0f9e0c3254cca990ad215bc5c44a9b9b162e442b48a9a9c5715b42b58ae0953b0c2c1868f0f2939245617d89148be71a542f94a999532159c54e4e299f662c125c3ce29170e15bc54d4e298ada15ac54c4e1f8d9a37fa603cc070ade2b0a581c56f160537660438dd897872f0c15445cf8466173a70ec66b1abd24a660489291839386e1f182fb1335383e0798e829bdf02bc1cf4deb95f215845704ddb8ac631ca6ecc11f0005373e6e7836106ce2cb26e7cb3b06c62ef25bbcb1d06c62dda6dbcccb184a2e8c5b28cf717e536ae2b6856b15cd362e2b68ea09a8b0d841b38b2699ef09ac4d44c9d8a7218aa642c669046e18425e2c5ff178918261f0860898fb0ab415480f11e852f8e9cc8be298d3467c09b4c578096013c0d34c498066220483049d587c62752621c3f10c1121c648e85e110e1310653c865f14312dce5b98c7d0ad6327261ecc3d1942159c6364c3d8aca411a61bc56b18ed30d633491ce975f177c5d74c33818237925f1c25305820aa25e8ccd50cbe2daa4eac5dd07ee27525e4c4a1178f093c34148e1933623824edc9db02c12f1628086b097873a0c1554bb98be2177c3f54baf8bc2266a5c0d255233d2dfe2b5939c95c715ac5714b35966a0d8c5db4b738aca159c6344b59966e0d8c5dc4b45a4aa485a56bc66120652b46018801d04792b362b78c669597137c28d4ab98bee128c2d74aa58ad6326a480c1eb0af205ac48049e589ce4bd24eec2f926f116be27085750b5d276e34680ae93ab173c443499b826a266a4e5c55f0aca2f8a4e3c019012a53ca4dfc0cd034d26d672493e515d126ae35d855d0b1a493a4d2c36317f526861a49414933704b4019499185b247f24c6c56d0abe2be24c3c24d275926062b3856518cd25d6276889092e70dbc06b496d86d23e424b1c4e9114923e608481368a1314245668c32918b02541fe41238296048a403c235006519de0dd928903f517ae37485731bd916ae1b58eda8b17052c27f43af86c63b6a0ecc6bf13c245ac4b183af035e126c33b81d9143e201a2b8c09b0b0a068a09ec13d18c10eb68fc933524c216249a481550bed04f65c1813d17960eb43c58e27107620e42c487a323f214749a48c5302aa4f6c2fb8c4a8a771c4490643ad875a14ea1f9c70f26ad0eb609e83ad18aa0fcc1b1892f0266160c35f8b4709ca0f047728c5c87e704f462a81330b061bc437783f3178a32dc5e443f3925e04cc3c5883b1086205c40884df0a3a51245e383c10b1a38842d582fd05f6422c1f9876e875b04f45bf88f916e6162c35d83630b062c5c09984e507823b945c0413d98c204f41d68c55188a1e2c41d8ad70b523e421e9d22f0f4904f65e5813d0af20eb4a548c5517061aec3c5883b1c4e1e8c2c4934902aa0f4c2a943ad875a14ee4628bca875b318409e8bcb18aa31143c586bb06c60d8437886ef0dd2081c713858918022d1c61e90570cd61c3c1d68c52827b31842f5813d29522e0c35f8bcb05e61e2c41d87a3269215c4622853b189517ae09e85eb118b0d9456b45eb827a162c35f86d510761fb45e18aa5178a2314512458b96e60d9454b413d98c225b409e453b8a76389a09ecb830d7e1b5409e8bcb188a0bcc35f94a913c2312c29dc6d510761fb436f855f0a7617ac45a413d90761fe43f68c431892157c26a91170dbe22d409e811b0782077c2c5496d98c231545c18bcb18963114a54878b10761afc1b187ed0de21bbc94c84d5222e0f049a0811b0bae438441d87f9168a077e2c281de8ae338a4624413da6de20eca54813d102615c462093e51865162e2c58c5492bf4e3413c494f8d6a4f22410c8151042425246fc4df1149187608c831700651396287806909ca138c11a822f0065151646f8545175d150630e8920827b04f42a08c369283069c0269312926724cc49ac93508a211347b04935a336115c7b24015802a25d422684571c3d24ce7b391ad08aa4672067c0cf034924b69619363034524a62b0939c924b0aa46bd82ac923f0c0c8f2447f924e3f920f9c0c501a2034c0e081bb08fe07cc23a8ff4923307047fb4915a55a0c42489c0352685028e07880a28023004481e44ef802213ba276c01109d9240e008903691ff004481c48fb802249a2473c01125b9238e00891a691c300447af48db80223c4a464c0111e15230e0088f02917b00447fc48b78022472a457c0111ded22ae0088dd883e700440f94539802214e2452c0112245228e008915a91430044568489180224132447c0111b15222e008932491130044a01415d8022057215cc01105711dbe008876e910f0044977488180223dda43ec011291d21de008949090e700449f3487180224e7a433c01125bd218e008935290bf0044836480180224dea3f7c0110fdd1fae00893308f9f004495d474f802249f2261c01109851cae008925e8e4f00449544713802237ba349c0111d291a3e00888e28cf300446e7466580224d82326c0111bd5) (ReplayFast.packedGroup 6 0x4f5c80989ef0ad2289a137c9f1144628d2032c6d306a208b40fe832109b22b0c85c86470c7e109c21284110c2639a485a90b1215e01944fa83a50f8e1efc1ea83d7089613c413744d98cb613648f98e1727ad136635f86d51076205c959865b09e21afc36a88450f7220ec3d191f327ae404c6a58ab4864330ac3698351045a1afc36a883b102e196c959822706422af49ce882b1ebe476448a866b1aa6012472b43218da60d4428f8b5e845b1afc36a88390f3220ec40b86d306a22b341168a69064229cc36986bf0daa20ec414881710724acc75a822722920bc426c8fc1141e2ecc27993d689b31afc7e94321a43204cc71e8227061a191c9598a291f9a45d4537422d8da6382c29886d31c162b3435f86d510721e6441d8829102e0d4435984111fb626c42eb92b3122237e41148227045a0f048a486af05e21ab4190878719ee112c2c284d91fde362c1df843d1d313f6e3698e0b159a3f6c66281dd24622fda80dc36117ed3f6e35f86d5107620a432d8fc11fa730f445a820786c23dcc1038bd49c170d442c181331c7a11fc3238ec5206a05347e94acd94761b4c1a88acd16bf3eac3238e0a959b1b4c1a886bf1c7a2d7c7d7901b159a3f6a80dc6bf1d6a2cea5afcc2b0da60d4471e86bf0daa20ec4148fc1164f304c1038c088d83091c3604aef87c61f3a4d8c6bf0daa21143dc883b0f462bbc4d88b5f164e3aac5f7501984be45c280bc94b10c618c280ad2190266479443f5013a3ee21143dc88390f321afc9d5825b06fd3fe692c82a899ef1afc77291f710761acc2eb8787075220e432d8ff9040e13cc67b93d69ff347dc41d88291bf21afc77290f3008e175c32d8b3127ae004c1158b229fef15a445a4b6394f2047c5884983942e260c5b14ff398d6159c64f4f459e8a2c2a5c0cb81026d2fd65fa820717a53a8632f8b3a9b6f1afc6db8ea11eee260c6204bbd96760d5c5de4ff1967636dc32f8f769fcb19746044fdb95de4e7267bc36106ce2c82137d1f710761c5c7534013a3ee20e43cc883b0f461afc35982f3260626a41379341064204140094b5f99ee260c5af4a35a0fa28d24d8ca13136228a27e8c4151d893f0632d8fc090cf22a433488669a3f0c4c792811b0782347a433c60b0d5a219a7e0d0f30bae3b947dfc227078234ea433c7fb10cd2a561b48361152929360e98a4c85d743a44bd82ea9f774e145954fb3a7723ed487482eb975e0baa7d6c3691c0d38d61b9816099cb2b1c0ee8b06983f23f445e89310d5a211a470c8a90cd24f14256861107ee2382561cac31c6a339460f485f8d4e217a18bc6af062d3eae369813c81db03b494d4fa781b650fa45bc029116d079607581e49f43038c95846938c121a4a3a7c74f0b9f24bc2e744078c6e101a71ec92f1c79387e31b8e1e9f2b07049604de78aee379a7c6c02f23093e2637c935a8c13177c3044f2d80ee3cb27bdc6b32539138e27191149caf0abc412c6d905591b16362882490ef1abc43b46898d12395a7bbc5652739344e17c949e90070adc68941b38366200a42fc6ab10bd2d6e2288b5a916f006c45b400b835e002a089c1b3022507960d781e491b722a446d48bd915222f23f7c7ef1b1534ee0e7917323152eee51c865b158638d46728d3a95872b0c4fd81dd16012aa60288d52903b1b4c2f4881d02792a1e54383651fa12a1e5548363150d2a46548836b06c62aca53fc36514fd2a46595836515212076378935d0d2220725d9c36706c2281a598cbbb16620d8c5d94bbb86ce0d845914a2394460da41b089ee944727c41b28a228e9f24bc3a74b399eee2ce41b18bba9eef0d9c1b08b2a9ebf2ec4103874897633d7c5d8836515753d9e7b38bbb06ca2b127b9cbe106c2304a7b3c36906c22aca7afc36906c22a9a7a2cae5040e2bc2790c3d904053c4e8e991df082a3bc2785c6cd0d5a18ca5cfc6af060a2e7a781cf8d1ee52ae635686a30d5e0efc69686328b5f16bc22180d325962ae277bd4470c593bd66778ee180a210025a8c84716a13b7e3588cef0a0a4f826a5c5690ac615bc6a544f38d66175c77284f30d35391e7238b969db72dec77a8a209daf2d946658ba306ae2fca761cba30aca2e5a75fcc13282e2b1a753cc2b194a25b45864ea198262e5c6568b5719ee2f8274cccc1183a2e745f58cf716b938ee49780571c76380274ac6e9274e139c4524e91993e15a45784e85899e11f273ac55d0ad22be25ecc6af173f445418b4b93972615945cf431785f6266c18b87ce97af2f5c2ae8bd89937422464d4e299f6638a42b78c7e9ccb07d42bf93bf0212068a68fc6f11a3d077e1e081de951b2a34557836b164d2a361b1836515192ede7328aaf06d22eda739c76b25f63eb2737ce850d6139ae7358ab506c62a4a735c36506d62cb2732c36106ca2b0a533ca670ad227ea72dca570ada27ea724c2331229240605f890084e3387c1388406986f157c61b4e47995a2d5c1ab8be08b9f04cc02b94490476173a721c5971c6538ae4ef8df913990bbe14f82ee9bd72a845888a93158e26c455a4ddb84763bf2631cdeb0ade376a571c56318c52ac6558948915c536ae6d58af10ad62b926d5c56d0ade31aa6a2cdab1a891cbe2038e1f059e1cba54fcb8b0ade2a7a70bce1715e615a46504e178aca15b45834d4b974630940bf8bf29a8b31b42b78af298cf)) (q (ReplayFast.packedGroup 6 0x47347c98d8f01823fe2703c0c11c0d382e59390ed2512133a703c0d103f537d6161942506f51556263855509b12d366709031082a30ea5a5c0f5241607ea506cb21169a2a145a58775141937ae63f85cb074136de1c68aba9b5b00dc01a80029a973abc2098eb09a3f106420a90489a0b02bc1cd4cf780a2014c18946778cee0e6a670cee91d52193c7794c9b84c2442a1f2c34907c931fe07c8dac9883105c8f44895912a454412f918c987747848ed864f22d9225620b8894986f338466e841319bd2d7e8d98ec50832468242bc85716be419c76043178a160f7c18b4c03a36a46b4327916097b3199c6af487b81aa030c91f887a977b3b148d9841723552ece35685e30bca2ea64cd830c96ff15b408f83cb1cc6245a5bdc56d0abe2bfa5b1c4af19212d7e87184131d752cee6228b831796220c5a34b2781aa4cb2582d44f0665206635a881896030c2c186804f244d2bb6130912c95c724cc61d4765985a1d9466c49dd80a239ec01781368ecb0d3c38690db0a4227746568b6316221494665856914f2075462e8ae319a20f2c037876495c72eac62e8a79069e392431a825519aa01bc1238e8e95b748fc6b74acd8fb64822563cf250a16182255ecf25046e2aa6554831295770e849dd839c93bb0d3ca0582f90d96344c1a692ad021a041c1d889dd06861ac4557c61f263d2a562638aa294df325c2b18af294cf1ba42bc90b68adf30dc8ae45618ace15842b78af692a71bc44a98ae315b528de51b856f0ac22a2251bca850ac62d32494c9291806158c55d4a35979e15bc557498d931a32542b18aec83b313840ec83b50aad28a69908539110d289e31c81cf057e50e2382c6ed16ce1c142159270944718e4478894b0c62085444490431c051a26344939c943f19c45d449fb9d2215942b68b0493eb3fcc2b5856518fd27c6040807d27811b7e40b87ed0bda1a5427e41dfa22e1b7c08d81de93df020403e82ac939308dc335831113921ab46fa49c9846e22a418888c30d5a34124dad1170dbe046c1e08f1093531acc36a89a9107526c693f864928a126a62eb91f1217525e62eb8ee51f7e4aca4b6c65f116909c631b827092a719744da49298ade158455f48eb8d5a0bf417d860f07c20fd401948db993642242af8cb0841337e43288dcb05760822395c65d164101a69c4806907ee1caa43fd3cd12f11f1e658856316011e46060827a8f0f08dc4548f2506160f741f787ce8d1f08bc461460991b622a411b8c1f25224e241fb87ce89b318242f8869287af199c8d8944c87531a3c4984317862e0c320ecc4e125fa17da0bfc23707d6307a009c01302fe2eaa0e8cbd9061905fe35f86d5108a1ee4009817f03a240345b641d1802605fc13e86bf0daa20e43cc91f917fa4eac4d4917524c245ac12194d082ff30b4009c013144205fc00981d10f1621143dc900d163905fe0e8817f00262a5476d8aa083a3004c5bd417f80261b4c1a8878b10761fb40bf80651152507479287ef02360f041f081d10dda13fc3c841d1846e1aec5cb8b8f1a3e2dfa0bfc0130da60d44a6c817f174e1e2c41d8829102e175c67e8911044e0f0469d8b8f1d8e2e5a0bfc6d31c7a2d7a009c1d103b2004c51d86bf0daa20ec3598a01143231044b6947d02fd0c860ea8b3283b307640e8801310561afc36a883b0f46381c6f5421d8bba521a0ecc1d1002620ac35f8ac71d423fdc612851d1d7d004e0e880130da60d4410e86d303b1087611b941d15523c92103c1d319c907664548237283a3c9470d830a83a3074400986bf0daa21143dc8a3b03b2403450c41d994761afc36a88450f7220ec3d18669046e39e451641d1840e07640e880130d7e1b5442287b910761fb4369835106420ea410e900d0d9a17742bf8b5711d62d1c3f785d900de00bc7218ebd16ba287c36f811b0782104c06783bf09ba2a8a1d4c2e70da6148c322917905b223ac5b587ef114e00c412a4321840e07640e880130d7e1b5442287b910761fb43d186d306a219a44548237283a3c943f7830b1cf2046c1e083e10d462f8427f8e43186d081e35f86d510761e8c5de86d3002607640e886bf06a2304c4a982371e4a1fbc1858d1f07c21a8c7f28e43125107660e88013040e07646e78db6840f074400981d90d7e081a10ec6371c3e09c410e822d84664522103cc131b9e3fc20ecc6d306a222a479287ef07ba14c2030c63900c2073a0e8c0130da60d44032c87f125e0f8c3f740138d7e1b549b786b300ca004c19081d114d227ec51b8e5b22c907466158fad1619004e19080650da60d440ec86bf0daa20ec40b92b3044e196c8f993d703a2004a0ecc3210cb601946098ac70ada47cc45a417f8d7e1b5442287b910761e8c3598a0106d2501451693d723ba05fa032c20714e60c84103822d00ca168c35f86d5107620a47158ca51392406c0ec8bf6864314740324207845a1afc36a883b102e4acc11386d306a2486418582f10cb61afc36a883b1052004c9ce8dcf1f82081a009c6bf0daa20ec40b89110d66175c3c383a92566011c4148df9107213cc0098be0845b30ac35f86d51076205c95982270da60d4490c822b045909be33792770c6508b636a883b102e24441e092b3044e175c32d8829164e34ec59d40658d7e1b5441d881726de1acc116806514d209bc19092b313f6299c8b243219446) (q (ReplayFast.packedGroup 6 0x52c68f4a05a4fe2b6202ec34904ae0044387839f250e0c2428e834f07f2270c502867f13860d3c008870f073e095c16a8349061214749438a0507f2168c1818e0f0b7226ac50385130a32249c78986b120ba3c24a2289b700de03740d78eb71d36398477482b500ba526a503cfc30eea4072502cf5f1f563f0c623811f15b127e67e189b70eea09fa4d5ca01121f3a347e14011869e00442984127846602262ee81e48023095c1a4808900220e24703886d2525022626f801104ae0c0c1f28349011208ec11b80a5025208743ed890f0bfe0f8c35885f101fa097c28c812684bf08446b2918f1de6097c8aa490f84ae022411b823b014a0c0c094821d00220d3c263867f1aca49fc63041298dea37ba044c4f10022095c181834f0692243c3ed82d512c608bc11a82bd1efe2d4443185070a2a381494984c704fa0b54184834f06920e2c38a8d231f8651144db818301ba00f4044813d26c61cfc86f875504fe1dd40944963a2260af2487c25706060f941a486cd121e3dfc8898d1b1d06222a487c25706060c2426f8011044e0d3c1a4850f0dfa1be41cf9487250e174c487804b046a2d3c2638fc3288a26dc0c1867f1355243e12b830909be143c37c83490dfa0e7c3668217047a303c4874273841a09ca487c6fd073e1bfc99e82aa88ef270c11d82330bf6258a008c34f0a62095c4e1823b0c0a17ec119830906060f941a780110df2521c322414b88ee39b40a5890e93870d3c32349ab95a633f456c49638c8a07966a689630065049e1a482570fb613c4184837d0a2a131c0938fc3288a26dc03781831401049e7e19445136e060c01e81270ea21d54975877f26ce394c0f28e508a130d3c3224477829a11dc28448a18832105c8c0481d9fd637447ee47758eea05340a88ffb04be3ff23bac7751f3a097c7cc47759c62053c12f8f7c8e0727e450189ab13ed14267d184151f4911de0a8814f1f0610547c242bd8c86131c760427f9cc23ba44e18e5484af095c15e827f013e0bac48a8161267a516a13fc2bd04ae0d2413f85090a3a0c4478089150d521a8c35682fd08ee09e446c9049039a0e249fe905d1d9e02dc381806f1431142615e827f04ae0d2428e891527c631c480d427f84ae0d3c1a486450d9a09fc18886af05fa40e413f8257057a0d3c32283110d5e1aa417e85dd0e1e0e7c38a86cd160a146a13fc2bd069e095c32285dd0d9a147448a834902360c149f1860f2946196437b86b118d2134c27384e90092111c13c881d039a172c450850917061dd45028ad91da609fc6234a05916a1afc9118a869143228451b8a0d002a01bc5028a1b0d7e281a450ce111142106420b8c9b230122867088eb304c23d0240ec70f073e3aec38e8e2c8eeb28745208a4b0d7e488a381cb41167e2c7c505877515050af612b870f069e0d2432382d51db21e3490086590a3a245409e827920920e242e58ecf11421c0c23c80b700de283c50b8a1b13d6284c2b6881d0579228620c88a0a0931c3c7664ed9869e191c12b870f0692147448a8ed906221abc35182fd1d9a40e63c294a49db3095c28e8915069e191c16a870f06923b347ac85c51bda19b478f88d08e073b648878261230d095e1a7903904ae0bac2984257a0720f941a78257059b0c445cf853084af0d3c298834f256a0b3437a88fd026a0c141f288df09be0d3c323903906922344163825727f209543b380d101aa1454018870325964df2823c02f07fd0b361a78531060a0f941a7834911fa04d416683891c0e411a166c13511fa137c18283e5069e0e7c32382d5114a0b3281cc349069e40e41f2853100d20c4432388d1207b3f3419248a1a23209848c64069914201a27c3ceed1f0e43523acc6a31e161d64565503987ca0d3c1a48305207a40e41c48e070a624ad447e81352092404c32291b10dee237a824c8fd208f008412b816111bd40f61f2834f06921bec2638531256a23f409a91b111923b0281cc349073e40f41a78531026a23f426f839f060a0f9481c503da5163d0a81cc0af114a1914166c8d1059a510a81bd40706f507ce0e481f2a06716149808395244940c62c1858507f140a675d8e0704a140769f98e549d07058496b8c0fa5163a0a43ac87504ba303a80dc25511a1404e780813511913b6e884914104ba3b3a766cebb11a13b2e76584131d9929ae67b8083076a2ea2528ca5114d53936a3194690735356676d8e8e9a3f393468f8d589ff3084433f8ff39aca46da7f8d283272a0e6a7f2d31d269d393e33b8ebe9ab335647274fdb80a60ff2164cd7d07423d6416482a69fa7381c1cc4fc184ca191a6b2cd6518b92ea63e78ba89f7f191c9044a51895e29427d6c50d07be400c4cd4f9396be04f2350c58109050efe35083be9ebf3eac5254f118e1a38dc1998ced07353b6e8998417226d3b0633f813c9d7f0d3c38683a09d7b0d3ca4082869d7733b4995839e9d6301446344885860a014444283fe948f01441ff4a25948e292c512912b14393abe22f93ae9d53013c10b86b111f6177c11e4285a1ba3d1c14291209d33091c61c4689962233643448cac9d232a4445a4e0b9c160e62344c56d0d1139e688883fe9cdf1e84943839a9cc71e8494387189cb700bc00e813688ef24c433484771bd9281e4f58f0d140d392637684ff204938f608d83051cdd11de9ee804d08ee) (ReplayFast.packedGroup 6 0x21dc5a683111522046c344401588ea11cc6c3400988c2117c6c3400380aa044c00a808700064a4411b86ad2765000e00a808702260154008838707220b4c1f2834f06922364034822706061e8411d82330c0e17fc0448d872572141c29883fb0fba26ec2d983a300ba437c6d280090006028c4fe8a0316de27b2051c0a31fd20dec0c18f6e814738fc73b81831c49000e7c3800303d2114471f8e9b1cee092472a4069802a2364043811300aa00441c3839307220f941a7834918fe01a41888915249614c43568ebb0c161bfc2e894cd0a2e05d4131825e810f142c9f1401582260154642801100aa044c043823307ca0c0c11d808906921e8418480a307220d3c63f92e10cfe046495c85df144a110c00a4119869e0f94181823304760224184805500220e441a482111aca28940f48ef2802b046400a881d02a23cf2043c055022600441c9839107ca0d3c1a48f010c1a31c430880870bc2177c43486ff133614c433f85d11aca4bdc7834113802204a41fc851d0a0e131c1c9870106920e442858055070e0d3c09e8291054609fc13189270a2e532486f8fb102263fa40a8837a852304a41fc80110a0e0e4c8a6427f940229447bc90d503063fb2089ce3f1dda389473089451dd20404089426383d23b3a094c349025201541a78ec084bf049450042578582265200ace9b002a282a094c01101f201541a7834906fa021c6ba84c7093a128428e89bb0cb20a5c09e8b4d1b561d9445a86bb1e8a0d945fe408798fe004202ac3e5069e0154181847680bb017456a8a9716de2b6202ec05d0f1630fc6238a4b1bb22d2202ec83b10821e4c946826300ba282c1b58087052101765a18247162d01561f2834f13860174034806b07ca270c02e8069062200441c98391069e14c402a86011b0e04a407891cc82530d3c1a480110722270c02e83e500d20c4417d83931d7614c402a86011b0e16cc9ee864505fa1ab435186af1e1635a405f83270a35015617e86ad0c1e24c402a86ff262631fc2e894cd20ca21da092c8751289015649880a300a901764e1834f060a0174035834f00220e4c4e1830500ba0e449f185310c8a46c436694a30bba1bfc63f86b10a22174208ccb7d178230fc8958c3880bb0874322405b8d9a04dc45581070a35004602e82d50022095c184834f0232016c1ca805d0022095c18183e506920494109886d0fb60b3c81480d50d9a38bc9008f0f05be00349fe804b20ba36242e5847c824b0d3c02d839500ba004412b8349024a147490085cb027a04a4029867e825339e433f412587122b6c09e88951d9d016e008825706120d3c02d8119a1e201ae04f853080b70174008825706120f941a7834906fa016c1cf86fb0dfa1c3c20e853100a60f7c278806b025208bc01980fd0232249c28b9375027a437c12f84811b4a498c83b843710da1f6c16782b10c2609fc02c94591fd20dec01b8151210e3f9c092427f9cc209fc29e8ee8886f3b3c02c94591fd200dc1bd8151210e0494955875102f61f4c83d82b520dd0dee86a841721a1097e2348e03055504661f28257069e016c1cf870f00220c2420e80530a620f7c094822f006603f403584df09e21bec02e844b06060d2408c825f250a21b416387db059e4b041558613027a14cc997827f03d2019c7f481250ea21d5c3f3837b2156435486887c521b10dee3dd92eb1066212213fcee319c210dc774425f80ba4a4a094c05b073e1c3c1a7825700220c2420e805300ba0b7c949406b80b60e7c387834f0022095c184841d00a61bf437d805d069212a4a3c845d02520aac12f89270a2e4dd409e8ecf058e01bc035425f87ca095c1a7805b073e1c3c0088309083a014c29883df0692017437d86fd28f21174094822f006603f415582c709e2112c76781e91f86511434289b683d307a4a6f4129a1da12a42988f0f05be08f40a492ed1c0a36bc04e877500d7243c381405b80ba004412b830906060f941a7834907164a1c094857d0f1a480409e8f0f0e2a016c2e8851525da222c33f405b80b6168c23a85b908c226ac6dc8175013a01ac0f490d7213a42ac869906320120ad4a4d41e982a2053c7c5409d813a3bc2094c34904ae4a1c1c5805d0022112c184834f06fa1074298850700a6137c6af9225047a11e423784671e1e4bb42a88715027a05d486f809d1f8651144db890f00de07a42d38702813b38fc13f8e7680bb095c1a489c3047608dc1bd805d0712058202ec6f5073e04a4945809c802301741c4816104ae193c119823b0a12004402e830307ca0d2404487db0b9617146f6860704bd193e008851d07f214241a783491d8200442e5805c8a1301741c4816106f7095c4e1823304760c0c1f28508814b0294765841508324702052d1bb1d92105c8dc405d84ae004428e870f06060f941a4839f250e017411d8233046e02940948089141a0dec32787152496097e33f825e8c9f095c181801100ba08dc11d80a502520f941198089141a0dec1a783090e1e0e7c1a4928704be492428e867f0c0e17fc925948b1b1e37b46dc85150ab605d412f82111f6a437c00489f929623a446708c3b0c9e105c8b7437b80221c3c1cf8349284a0dec593943093f327e44878a0493f3437c4fc89aa8007000c9f98f1a941b0f9412b830300ba08ec1198237014a04a4284c0890a11282e74c8b7c8297)))) (q (q (ReplayFast.packedGroup 6 0x19140358003025a049405e93a100d20c1c70d901280d3191405e93a100d20c2a092c089010e0af2044c00300d6518c092830d1f9a0c3418984df0c8e1824302850f11ee3c2c37e80891ad203d41ce4125800601ac2638135025a049418388df043a47ac3238f92824b000ca3181250c8e4412092c30b0d5a1b34a318633158e0b14970868281fb131c5de40a384aa4822035c06b0a61022617e8ddd0eb101ae001806b247e2c9c1cc406b800601ac189830d011208dc3238fcd15990226001830d05fa0c4c00f80890c8a258c04ec5f1278a1bfc9c4408980060c347e6830d05fa0c4c26f86470c0a143c47b86fd0e32398c3ac8785074101ae001806b0112007a035c06b060e0bec001899b013a1914096850b20260af204ec6ad0d46137c7e6850b2362479c6be8445160a43e42fb406b825a04d4001830b00d608dc323808911be2b32044c081017603145e181fb208901ae001830b025a04d400f88df00d3191426389630be20f8c7fc4067964e48fc76a40258d9a14e43194021804a2a8a008c9ad19f10026521858d1489000e1a4800300120044010838702c100860fa81f7002a0fcc0b9871d05b500560d581ad02c61c8c5f3401180220024001834f0a6204cc8788d2f05a900460048003069205841c4838725162c9c0fb817300221c7426582db10de06b428b8be680231ba40b0838702e60e240fb8b270e3a0b6c0d481af12c10026001834f0692004401081f50e1e14743c6809f2402191c09e8067001221bc28a867f08f2005424a40678022008404f878d000614740fa806708de11e443784950a2a00561829152801307d407c8009002a0ba46dc8e651fea034493d4067869e00440018021013e191c3c6834900ce4efc23a8ec080cf000c00880210f1a0fcc38781f3069e027c323834902560c24033886f0a221454a3488d080cf07d42dc847508c2490c93d8ff480430044001834f0042019c1f88530804300440018585069e00841c88d8700ba11e495a84948043000c008858507ca0d3c0108531256a092427884df02622e7c8198f0f0ede086497692b900d211e4233809c80d3000c008834f0b0a191c0bc834906fa48344678395092a04f423890df1d9e40240f494591fd20dec01b943503c1017641a85308023000c1f2801107220e4c02e806b0112492c034857f216e31fc43785110a2a166c2cb80fd260d01a6001801107260174035806901131d3c3038d9a80d70d3c1f28003002201741c88349014631fc035886f0afe40fc28885150b3603f49df81a12626315c04440fd825604bc18288810d61028e11b94a110cd01ae1a7800300ba019e2e7853080bb00441c8800300ba40c41fc8d870266250202ec0110722000c010857f207e01749df81a1054603c49898c7f05d221bc0688019299d01761a78003002200843238391207e0d24097931300ba0b8c09e867f0afe132c24e94251b9225da02ec66d207d0086001883500d1004600183490042004402e851d07e640fc649932b0c02181c468405d80220084001817907ca0d3c1be805d06060c2411d8233046e181430385ff0a624ae42c18bc5278a366c467851500660e5407e81a72726036403382631491019e26390df1d9e40240f48fe900ce4aac1bd405d8042000c1a7874f0a61004601080030692017403581f50afe1c3c1f9903f034242dc48c8089060600442fe886f0a221454358408986221a8c721811480d7000c01085cf00d30d3c298405d800600842e783e5069e04ac0978309060a232444088bd0c1e191437f88a50a620174288886e80bb000c1f981f5060a04ac097834f0c8a3a5402e402180060f941a7834900d240c41fc8f7f1a3604cc0358089072a1c040108303111622241528515013b381406740218c8e0fe40998020811301ac1a4834f027a191c001806920620fe47bf851d098e04cc68d817907ca0df40d381a1124e0224181888b054a145446790df1d9e40241bd81e91fd2019ca2c92ab14a203fc829408986920d3c323800302660c447e6901a80d70d241a78647000601a41fc813322260086188903d004101a6001834f069220d429881f50afe1c3c1f980690ba2145c288851528d2191c33f8f5f0a5a281a034c003069e20d429883f303ea0f944dd866d00d24efc4e382a509ba230c18886ad23cd01a61a78003106a14c44dd83f30cda5094323870f03ea0d241848ecd0062392c6dc897701e62c9c6ba405d825604bc49640118612514c9df400380220e1c0b0800280ab191c16a400380220d3c001805d011204a402a925100d50156001801107260d3c034801100060174094808900aa0e1c1c8834f069204941818309263a014c787823d1cf2086497692b91c0a04f40ba809d03d2028c50041258022000c02e808900aa0e1c1c9839107ca0d3c1a482490afa1e3428e85d108f2221445b85170a2214542cd83111d761f440b782630422049478389fd0ce227fa124d2b5059904a6233846482333594089c2111e0d022623794ba80bb000c0088393069e017404f8bd90a610176001801107260d3c02e8069a40219ac6af853080bb015402e834f06923b0202ec00300aa00441c8834f069203e4004801525c20ba4a2080d1057e0b1428e85b91b724b0409e805d06123c3c0a4809d03d228047988a730796296a02ec349069e04f47d783e5069e) (q (ReplayFast.packedGroup 6 0x24bc1ff805c804304f4001805b002203f40108647013a01aa07ecd8b045e08d45c4409d8006016c0f8813d002200c4017801d013a23c480b8d7501aa09ea04ec64701f901ae0018e0b17790086008805b000601ac1cb802080d714c490c82a11b35008629885830266224c90c4011813a007c02d80030fde177c2ec81250e1a1b247e386b100420e841cd81eb002201ac1898605164e05d2035c01f00b6000c04e87ef003a0494386824100420e840f880a100620e6c67484c71f8e18d40cc92e30c022c9c68888571aca3dac5a3402180b60274092870d0482131c0018fc7003e1fbc00e802f25c201ac18986030c0a0bbc9718579025207ac008838d032616842228127154605bc010406b813a049400f805b00061fbc38682411f8e18d42ec86c90bbe019412b81eb00220e3498886011f6a131c8f3851b0856162442b806b18a23b74627425780061c3455d42498bb61b12092c09d00b6000c0328530813b016c0018125061a04cc12b805b00060494186812f02560c2c04e801f0c8e1c341cd86411cde1c7401241258006049412482579f8e14c2124c09d003e016c00186470c821c3475f839b03e251b459382b91e1505d600e86ad0d461abc8f3851b083616842bc843d2081049e4998174813b007c04e81250f42016c0018127061a04ac09785310e1a3f1c32080251ad207c455d4127813a1e8435186ad05fa0bec183823d04c6247c025812682eb28fc7c7902a82df01bc528412780b6000c09386470c8238dc6b481f1025353cc76a4127850e3b02092c05b0006405204ec00300b60c2c35186af243214c414382570c8204a4785406b96763172034ced51a06146c0e4806680b7000c02d852500d21aa4185806b000601a4354830b061a016c3878fe50d1a3412035c23700a901a602d870f000601a403583a10da20be428e8d13160213aca52406b80d2016c001809d03de01aa04ec06900b61c3c001839d06de01ae28e86d105f23beca0594071a2631a4580802706864e542ee87f1052e1664439406980b61c3c001852500d2027411b8e6f0c8e4824001805b0a4a01a404e82370c8e1c3c90082a125b60fe4092806b073904962e28dec813b016c3878003013a0e840f78011024a0c3435786a329490496001805b013a1c3c00f8069060e013c737816f013e049c28e93e31bd604920b7c5251f7d0276001805b0e1e36dc04e8003061a1a8c357805b0e1e0e740f7801129490276034804f060e007c02d8003013a027c0938c7f024a181c96d93e2824b14943228ff8813b147454e406b827a37d45af406980b61c3c0018313061601a4900806b07423d6416482ae80d701a4001831300b61c3c03590b7157a143460f406b80b6000c292864700d501a6001830b0d461abc189805b0e1e027403483a0813b000c02d870f1b6e000c189830b0d461abc02d870f073a01a64d694a480b7000c1d88003013a1b24290828700b6502c77d82f9255a31a458093c3155e0d0a033c1751d7d016e001809d0e1a016c2908abd0249016e001809d00b61b2446a405b8006027436482870e1a14840348635049219ac92d8067061a0c2c8a992ad046a05bc0f2805b0bc648cc12f8ebf15b60a443a34067813a000c364870d0d5e393412482fd0d5e1b243868f0b00ce48d473982e1073509263868125824a19dc55d409d813a14c20b7c07d057a400a04ec09d280e0c5c11b8647045e01a433586d105f2502c00184df0b0224840968fad27b22ecc1248e5915b61a840b7931d263e482218bc09d1df6502ca0380690da20be429884df025a085c754897b04790b3603e80830176032474242bd810602ec064862508f90a5e17c8a9c852303bc23e427f8c0a190a131d2e12881097e98e8d0b08f907468f08c411de504c631e8bbc813b14c40348003013a22ec0e8800300d2027445d8645025a13640018069013a04c43ed825f0c8a098c18b86450b02482498e944125c212746e04263862e19fa12fc6451f56316c4538b848493085c754888b0d6223ec33583bd08f504c6322800306260c2c17588fd117604f409a86a305f600cc18b8de70cfe43b40a4921b159502762c084df0d9a027410b81310c8e3f341869487026a2ecc11e866b200504c687883070439027618582eb0c8e3f32034c00300d2501ca058efb05f21b4404e870d0a420d346348b010686187c7f8409d898e01a4098940b0c8a02740018645035308447f9416f867e4e541cc413180d2502c001853105f2131c490821d1766191c04e8970824b2d2c55d406980d21c3400181311c9e1c3473786c9050e14840928abd05c20b8c150823507f21904971858709ce05bc28d85b70b3e05d697f8ed482df4e8c5808ab90f9d049636482870a424e840928641047617642fd86030c0a1ac497182fd0f9e161c8f385471bbe146a092c70d1cde1b2414385210c6a2a7435681250c6504c600180690e1a148448a9029026239fc001870d0a422aa436482870c823c9443d8313122a09e481484c7025214846a9801d0886012442b8ae31806230449a8a0a82630c2c35686af0e1a148448a86c91e22393c18582fd0d5e1b241628e7282531c34092cd6901ea2aea05ec8970a350276043867e81130fe4760406980d214c2035c30b220a0bec6764069800601a404488bb0626191418682fd013a03f409e40698112) (ReplayFast.packedGroup 6 0x22d416a88d10ab61cac9cc84e10b5e076405b830f1b8e510c06a8d6309ba226c0f48db914211cae494900d146d1c8e04f94070da64762306c6450c191c0e76f91d88b3705846cc9372813f1b4c38182eb0026000c458860b0d4a1ab404f831102361c8c2cd8a9b116a3ef45d547238d761b54420882307ca1c14391912b0e191c8e5478bd123ad1c363608bfc8e0b1aec36a883b0f463b5a00fc01f00251c0e38280130d76000c3c588390f321c8c381859b0e561c3493f82f30d9a1d1e713859f063a19bc2c48139047e146c35586328e571e2c41d88170b9e2a1c3958ec716411cae1b5889f079a2a9a381c7230d762d3c9ce87030e562e1c28e8a988e571aec9ce855b0f1620e43cc883b0f464d2493f912b05e6389c18e81550cde162411f92d3146e08ac90385d30a3e38b455847038a461c0a391c78b10721aec5468723169e4e72391cc63146a2a941d68a9e8e0b004c2e787230e0a3ed438688b5170e44ac558470d8b3644ac54747058d761b5442088231076004c2e787230d661c1438688130b362a443608a8e8e47000c36685dd1a12151c38fcddb0dee31a4188470d8006148c57547059f764e143954703955a2f3237ec2d922b11b666c0854f0c611b165b2856516ad1af606280bb018e032449588d08d7333bc31246a1843e220406382528d0319a495686810db231f2340d2ad186a1a04344c7911e851a1633385dd1d62183a340c2a9054e19a40248b808c9f020403e80bb018e5392305c6670c9e182a2d9ccef0b6519de9748c3085170d9c145464f9a1a1912325c8212565189610b8da087db43bc820422d85f608b21edc92f026613941f683db0c231a3c019460996aa453c65445d9965a2fdc9e38bfa8ba31af42e8836316ee2db45ab8d9716b917467da8c652739173e28f80028b673b84a4c831089a32fcc55a84d11459167e35f82f3276905a65f98bd517ee05a45f0459ba0a20d8c53f4599846e05fc32288e08b17096c18e45878c6e51722bfcbf306ca2c1a2a3c6371f9914b635689028a2b2e945ca8ba102d22e32288cbf517bd14361a88abc8a1309543ed946089b3457c26c88148a0f198463644ef908e0c2c1178ba889bb3fdc9ce85671509053e847900f029e3a2a26cc79922e9130e73a87c6892b04d446f44778d9a38ca21bc43715920d945df44739d6622846a5446599b2196c669445fa3563f448d0435985a6391209dc35917e5049e093813a80bb017464844459152220221bc36906c22ada217ca5114910fee1fd86bd15610fee359939d0daa36ac35c883b26de254a1fbc91d1cb236e21cec1dd07390fce41c91f907ca15b45888e41161d0f96131927e87bf29bc2b6855f15f90f2e5ea856b17c10f1e2b28bee877f2fcc2b28be08743423465a855f19410e760e98a8a873350642c784f4871b198437940bd817a0e340ee8b08871b28f405e8ac885cb39b4863841905c90dee62f8c3f085e31321aac56b190d0d369a28ef6864f1fb42c543178a162772189cfd51d92054485e42ef937616e42308550813b027450141e983d2407471f42c99d9e430c0a88fd885230b2414842e987ee2bba171ce67214e105485240899cd2022485742c986c60d9c5df42bd947a0d8451742979d9e47148e191c716b63dba148cb2f06c22cf2143c2630aca356a131cd571959097e5b989f50e0a319212bc5e3077e18a20f9c6e91ea107ae618836117fd05d60ba8cd283270074018808309de11120bac661192104a6a3f82a8824f049c0948ca682df2dec64c856315e904a61e383cb1911049e1e483cb18dd0496476826b1285047635a86b714ad02f60ea81d3184d027653681d71479022620a90b080d7047451840698d0215b42af89f680cf329488b8cba80bb0f34657405b8dfa0e5c0d140239d8a42e40a7903480432dc466c8bff199a2eb44418cae80231abc28d40038006016c00894071df601740fa88ad0afe1c3c011921d06de0db401086f70f1203c417780d7098616644374021a43a0dbc0119407207e0a84010405d8022016c001941500ba14c4a05868d0dea34140cb8ebe80cb144c1a1405d8022502c08d9407044e1b4402d8003282a0be477d805d046e35240328083017603248c58d7510ae25644b2895d0e3e25a2032c01105f2016c0019415280e017411b80fd21fe19041a6853080bb016c008940b02561b440019415280e01745dc93a10a621c341a68ebf06aa180c0cc900680bb004477d940700ba00a411e405d80223bec17c86d100b6000ca05812b280e3aa416f86ab25720d0a008c05b00060044011868d00b6004428e8003243a008c38785250afe40fc0f98021240242dc3238df5011100864568023243a0b0c17480f901e221bc9df8e650a22145481b83071d51004600180110d520c2c02e823700410176001805b00221aa418681330a623f1c18586f51cde190437486a50d3a1a9c716876b1a5602f2010c00300b60044354830d0dea2aec0cb89da8023016c00180110042019411b866911521764189830b0d4614c4971819900d10086008805b00060084290870d20ae131c1fc805d10ae020c03e893312b1017602d80210a420044386905707f2000c7e386c901fa00c4017801d09d2190429c8f1123ce129402e81eb03e20ae4439839a80bb1b2475f8ed500ce0b8c32592a28043016c01080170056))) (q (ReplayFast.packedGroup 6 0x1ee40e985b106b206321e4c13502d2027c6038c290cba050e5db88b4826b050c09a81691761050e09a816902863d9c35d8ee50792147c2a2427b84f6395a0a1c13502d2050c3a444e1879a13f209ac169026a13842d788b5180a1e2c41c91f912fe49bc2d28a4d15bd138628e85af0b2d04d6350868f05f2198435e868910fe158435d878b0dd2138441d88291c521444772812d026a114c5148b6716051af628e86a19a8a1a22347c16900251a2633088b48ca7046c36f461d80361a3a112c5e50449186e11b88668c17138c30e418986ca06222e8c56d0c3514462ba8cb6876703ac1d943059052194a0b4c003280e174404f860b1c7614342888689000638ec04f94070d9a175c3c5883b102e1aec0b483050d322e5ca3d8b8e8d3327842cf858929650c1635984d309ce4d0418246898f1620ec40b8841104605a4a69947b171e1b0464645118ba2182c28680031c76501c04f83e5280e000c71d809f0a2a1e2c41c87990d761b34288927f05e61d1a1f2c9f50a2a1c5c35d83e50a2244ac645468584c643aa305c09f0ba2000c28f87170c150f968b183e48c171e2c41d88170d6635143058685248a2ff4a3d8be08d0b2c44a3d8af28d0300bc09588c289a32fac2c684d08c1b1aec5f58be1156a34c4516460b95ce50245ea45d1a80e14342e880030a3e027c63d8b8b0f1620e48fc860b179e44ac4f08c8327b616243668e3318e5182e04f89810f1620ec359860a8ba314343c5883923f2027c2e88bf7198a11de5d3860d22562784667858908ed18365d393db1975174604f87170ba1182e5708bcf0e2e50222e8cb0d248a2fda2d7c09f0e2d16661e685f48a8f21ac58d912b16451436291800289bb1ba49e684e1110d11160a393ea87df038469343eb9c522b94a048bd284f7012413d42ff81aa1e7a112c2ff0449004600881e4879709e41368f4e860b2e5c5d58b8f174635cc5ce42f587d60bae31b8c7085d3464c8ca84171d710a5e87e912f04b645c204fc01f1152027c433825f12620a5c2128002852f007c00982f91b06027c3fd88a904be24c436988670e9e0a5c17486370d9e363c0b0832923fd0ba600f809f0026360c454825f12622144433429785f21fec454825f1372161404d86390c16073c0308f8903460afc6c082ed112218c405f842c84f71a24094409f8da6007c04f8c1f0cd224c4355869f0bba1ab418885e10d4a09ec9ee8049117a501c083829709ea278450f8baa852f162428d427b8cd22f8c188850d0d020a5c1a38107026e01244128c3482ff371c17a92ca813f007c04f800302fe245433483ef07ce04a49ee8c3304f5027e369801f23b20144334809f0d4a1ab434f85dd088a17842cc810700262f8c3408347052f349499e8d5d0ecd027e369801f23b222a49d9809f0c6e0a5c17582e90a0a004c81781610d1a34947a180ae852f4764286891527c61b3c3428161267a07663468766813f007c9d986d3084a191200fc09f0e9e007c2ee81d905f2501c6c186cf06220f2c30786590dee199c3c5883b108a1fb43dc8297060a38f21e5c3c1013e076417c83110236007ca03874f0796408c269859b205d0f2e3c588450f72304c197cb5713222f8214bc78b108a1ee459888b518260f2c4c88b5683b3007c0ec8c71002618dc00141d9803e027c0bc8013000634242a386ff062204ac2a38ddb116218dc309872f1d2a101c7d88dbf0e3a4e4c14b401f8da6076404f874f003e501c26e832e89f724742ef887089bb1614333860b27b2097a197c78b108a1ee41f2821d060b15ac60483cb05fb26445a9421d9f6a373c45a401f813e1b4c00f825f0c16087212fc6ad0bbe17845c8421d83b23ed404f801300061aec3a7860f0df61bfc10e82fd04be148c36a939d1082208c182890102923ffc2c489e116ed0c165bb83f30ba20bc61b18b6a84bf1abc3c5883b10721e8c41491f904be1bc4178801303ea2aec18283e5034215ac0aa832f079651c4647432f96324d24590421d813e004c001874f0622046c1f28523065e08721f9c70d17f50cbe2b28704843b1aec36a883b0f463ed41f288390f321fb427c88b50d322ddc18e824717f62dac1ab8cd483b30764a03859b0782027c0ec82f90622046ca038d830f1620ec3f6874f07ca13ec269821d0ff604ac17384dd0d620cbc1f944dd8bf21af444043f3884a234210ec1d9280e0b9c04f82f9062204ac3698645043a1af4349421d813e1d3c369864503b20be418882d527c20ee483041d98026027c3a78003003e0f741f787cf06221aec36a883b07ca1fb41e0811b2002148c382409f87e6177404f86cf03b20be410e871f1a11087604f94070da6076441584dd07ae087226ec09f03b20fcc26e83c1280e20ac367878b10761fb4391811b0d0a392437483df11691376a0384dc8b2f351445a43f383b2027ca0386d309ba199c30586ab0d4a1a7c3c5883b0fda0fcc81289b51f9e15dc2d787010b2e1c422d7d4c70a350fce3c5882b07e622d226ec82b043b35147da88b483b3027c17c81d909ba177430786f70439137604f940705d613747d9882b116a14a464044dd813e0be40ec8311026a04b4a0386d30c1a1a84173864511a1076604f83eb05d6501c17c86d303b21b3c2ee859b0e0507663c588450f72027ca03882b07d60bac46c83e30d761b4c1738fb30c8a) (q (ReplayFast.packedGroup 6 0xb5c16e81af24fe126c0b2882d0b5219f4959822704c2360c46883291d9d16a63098d64823314842928c53188a1594001852518a6292460081dd0232315435a8bcb0f1216a4678479197961e261b082968233046452442978006300208cc7891706000c6008bcb06e60d8408c82d305ce35c411b86692846316208cc00318021e2408c917105b22d1c11b86692846142414b47898006300408c85e1168e0b9c16c852518a60774850938122e10926361831d234a498208cc2490dc60462124c34b170618d462c8c5d1aca09245e5411986962e0c361800318021b2452485210a4a311462986b703ba1594862858d18961ba4273878927f2046411b8b471aca24223c4c00318021774a2e8d35168e499432c8e868f0b08dc04f417782ee23c23bad1671ab918263048c2a8ee70b645ae4239847208c4019476f9b5a01c23b5c80102911d9600183508eb3017c03d8491261d081e67281d5040e309233cc6fb05ce4e1c33c82ac890301f404184808eaf161c0014751844e47623a7c6b71d451d1e12f86671a19136e395914509b516d6a2982a50b691cbe0258d230479037e06f94f08e571224226884e8967104c2594497a5d64b3c24b949512b50fb669183ec8e471c8c50482d914311c9e5ab82d918251c8e16c8a3a8e3f44248bf82611d9d0a2e16c828a8e37395c15480f11ab91c0e1738d8101f21c0a389c0d51b451c364c98e4a8e17169c52245af834e16bc0d24705a6d603446a8470381aa35aa37ec019208d1b9e4c984408dbf26cc6b746bf817e36f235ec0c11ac1131633384c48d434a4411b86ad12611a667b18e19082a3d82347c30124ad1a268998497227104969b8808112aa23b437e812513c51746936804f046617443f546238c8602da30ad1ef14f60aaa306c5270c821b9a304c2d916d1178611b8d828bbf084421a44a3894616822ecc727006623fc47983e48ba31aac35285df088b1b443938445006516c633485e10462183a2d7c1b726d51446368851087cb0c041f245ab8d961c2c373459f8bb63dc22cbc3f107ad15fe7508c2c873f0e7c65e43f587c20fd43934563842252c48c745618d6a2b5a2a3cccd0aca32ba29fc94b0c620f04215853e8a8b073c31c83c1057e36044a54539984a159460945158a26351a288c30127a9135e52e8ca303aa2bd2268c993088d11f61ec918a886333345b18c6082534e3409440118da214e412680108453402c11443f38f7a032a1f4c6e912e90f9627594ea821b020403e82aa800f1b3c17c8d13160204347498341049e188c30f83330c2a001a1d7d28306850e5ea42861f08610d6699e9345067d005e00b802b07fe4f62178c08129dd09be0af8012812f161404b83e88453302c2ae8c0c82bf1434001851f0bd2057c0b482270f1620ec40b92b30a2a1aec38b8cfd0d2e174c41c879907ca49fc366826e82bf010c0af800305e20d641ca839711e20b1c114920886b3415c11482d485e3026c2c2800308220df40bc93010346249c17886f506b208a41d641f581361c3c90081f51f110bc69ac905682bf000c29180030a3e17a47d7878b10761e8c40b815f0d76391c76b85651eee2ddc36682f128d60ebc5fe42f1965a2db434c84d31351057e2f48faf0f162104411883b0f46205c35d815f1dae3ddc5bb83f305e217621f9d12b07e50fae709927a875b42e47628023206a3da40d68912873f35540b94399887611f20aec76b02ba34b431843598cd616146c383090c7108a621284271295082637d839e82bf151c30440b381ae1c4c802404782be40b2021c0130006147c0218359016619ac13e83ad0f1620ec40b92b30d763b9402388291bf2196c421881108961ad41f58e17102650242bf893917c2134411483c50a660e6410489a887d717ac1ef94090c190eb6059878b1082175c4118aa10d822c3c55a878b10761aec35a93410b3e389c26981391165082626b871b0fae0822059c04306b22c4405983ad04fa000c28f89fb19961e2c421881107322ff41b283ea875b17a405983ad06ca2dd2059c0030cd61aec38792010bd602cc2948cc102be28ac6988bde875b2e84a6c8ff686b31ad42f48faf0a220eb42a2878b10760d64a048b2c8a8b000c2a28510892b04b424a45458f1620ec2f48faf0a521e8c7358f911c8d0eb635d8eb50a221e2c41d85ab0bd23ebc1b58f910d6a51f400188390a8a14346598c9f075a2e822a2cbdf0a522fc2288ca93229e2c421f5c78b10721e6441d87a30d7649fca2882f3225609cc18e43c9879215742b18b06879332d42b48afc86b32d942b48a928287445c816817b2549010e09a822706b21bbc2f4804302861ad435d878b240e20ec2eb83ea86b317a409a822702860f241ac8e38879317a438b4359826a089c6808e28808704d411386610d76010c2eb8b11248a2ff20a1c013000614a40a18135044e1c5c35d92070d2a175c6358ae50ba2293a0a1c01302861afc0018661026a089c02186d50bae20ec40b85f5079a0d6471c851d15e20d945ef43598a5236aa0a1c003026a089c33086bb0f16010c41d85d7102e17d429483cd172904d604f81350286321a091c123063d050e1ac83c9013e04d40b481430a3a3c621e4c135013e2a941ac816902850d660b4801305f20f2409a809f0dde1964376865d169e2c2c3c5831110762114538811b0ee6) (ReplayFast.packedGroup 6 0x9f414083591cfd03e620c8e8e81ef00946ac40df81fe33d2012c0d91b3e03e407980f7224a3d1c8488e8f00ea00d402c8265004a098403890dd082207cc902913311a605b430284230e7a191c890879f056644d4248934a804b009489e8e8f01ee42440798f4701f2449406c87330e6a1cf415f81f3069e3ee41d084111d1e016401a88d30d12142c02880df227644bc89083bf21ba24ec29b844b02f205f4925936920d50efe3c486050896186413e808c87433a3c01a85b911a6014489d92c5089624ec04690dd04fa0a0430283758c3244821accdfb22410d3e399873d030610144cb8fa721ba09f4182c2cb22410afe899873125d60994012913d057e124434491350b72145c808943d083641aa15fc731259e10246a793f7074644c489a845d19f5099674780f9224a099474780f721224e5c05f81511f72144c083815d004a44f406180bb1b3e234c028930511223442132d205084e0462012ce8f01e63d1c01a80f701b2009415f913911a6099403882e18a2e4e5a132d13309320afc89c80f9224a0adc747805901e63d1c03a80f72122036439882650fa606ac83542bf804a03e4892866f1d1e01640798f4701ee424424d81af13324c3446982938b5244ca132c7330e7a1cc4012913101f2449415b8e8f00b203cc7a3803500ea03dc84880d904ca1f4c89781ad2022043c1438455226a153494b4287a856022a132c499226505b60298035240a18140b68ad104fa02344cb844b1f72142c3c4402581ee424401281f3835e06b489c81b38a2e4042012d133093203e489282b70cde3a3c02c80f31e8e01d406c934b0e7a108474780f31e8e03dc84880f9224a02ec9028e7f0c0a014c0b6802f004a19020b6c3fd1cf6112c4ab8fb882bb4244747939702a2225c7dc41058916039c25887e5261a1cd4205401f82da0efc082815d04d6007c16c8796803f3b0c1d083bf003e14e40ae810505b2385c61e827d0dd2007c173826b03661c441208547229e0afa0d9c6cb05f20d2c8bb915682db14e400fcc3d003e05b42ad83a1274e385c1a482f924da228c48e416d82da057c00f82bf1162000a00fc01f020a05b437682bf04563a5c8a78cd4803f0efc2ad8e1707421ba41438e7d02da041413e81b3199244ac76184f50b12410c5dc801e83670a1c082816d0dda1594655878b02ba20ec13585db060905b63de854682bb32b42b28cca820b0e842ad93a71c2e099408286e9187a1b1404d866b045a07cc1a4815d0d561ab434f8a27042e0d6447882e100b63634224816d18ae28a472c415d987a262c2ad8e17020a1b1461e826506924e9c0ae822d03661b444f2887311e24d147168add050e46da132c265020a385c61e86c5045a06cc3a0815f11b509960d9810504ca057c2a34265820a385c61e86c5045a06cc2ad86f107c22e4c35d86d510761e8c13283c717b50996374866b28a24d24133815511e236342b841b38d8a04140d98229869e156400141b3987a04142ad826502c20a1c1ba4105987a0414362866b1c2e06cc08286c5052615441144293820a1b142a282930aa31ba4335853b1c2d151636286f11c2e10fe3c5897f107621140e687a30f7215c41bf82d302aa3cec47844358cd614ea1f0cca70aca331a0d9c7410dd214ea09dc3150025041636283a11c2e30f404882bf086a385c61e86ed0a720efc08285650d8632b42eb83e1102a207c8fc87b9262e1c22082c4351c2e30f41df82f30a6605e437686eb0de21b0c66585d7020a20541f04105a3f24cd434d87070e1204ec0828675036510d670b8c3d0ab64e9c761809b248e1ba4365936505f20d2c117888b01fa10f48c543e18bde17b41138544857f32942b28cc482bb0afc162815c857f18e4a5b88f08527272c5eb42398f724032118c6cb06961832103cf07283623420ecc20729a9056e352815b046e4eca0adc6f90122112c334827d03b24d1411c82310526181414c933d288e121469b84a919be4c2c66e942d02e62e6c21a8499008210fc0ad423983b219a465e82390d1a0aba11cd34519b60a5412d817283b308dc0ec4015802a07da048c63b260215c4084809120ae299c9b1816081231f4404886f50c764c042b8810900fe026c15f823907c252b48c589931be2045215fc63b260215c4084822d0c721f7431c82bf0c7615c404886f5045a1b64a1c40918c764c042b8810900fe1f5c34986db012111262c28631089215423eed38724f51f5e3e8863b260215c4084807f013608e41f094ad231637c493d47d18c764c042b8810900fe08b404d81cf11e208e49c394ad24f518ee116823700c108b630d822d0122183e31d8002845b020c05d80c9115a18c48c583e7099d024604d8669046e27244dc8c35039e097c307812f057e0f9c1f0800300663604176822d012220046bb44e58b0604cc27247cf82c21c023e3c55d29691f1697293da842b0be41a49407042a1b441ac47bd8a4e000a3cfc45d098e14ac1fc479181c6345a3c4c60507f119f601a803d1c7d14062a69410874f0e9c22a911b21ea022a1ffc50107fd185e33984328b53353c20691a30c2e44c216ec17d1ed10a5e001837282cb000c3884119852e059408c8c610f1621143dc811918c240343c28b4682cb1e4408c8c610f1621143dc883923f220ec40b896f12d631547d58647179647f44bf926f05a6))))) (q (q (q (ReplayFast.packedGroup 6 0x5447dc9397020e038c02c8d9f02ba1b4428992b900563d1c03e8049110201f48998d9f0616085c9318d19053e222c89091252262234c07794f08057367c08392b90a261b44835913901c6073401a817d01ea0214835830b025e505407b81a30056020c2c2913522760e9c2fd8401226103de6cf821711f6222c1de9131074e44d207ac0f5160244e4285851d0a3e234c56740f58bee2c02078c1cd05c21a2406181511f724e5c08380e3037e263c7a394b90a26249c08380350da201fc8998d9f0616085c0278bb91116346489888d304fa36a46a740c385f2030a077d30d1a9d030e0e681511f724e5c681912e804b0714897400b81863d1c74780f1224a042c89c800b2122009489b80f701ea448407782991cfd03d602c807905660eca077c14501820442061c10b2272002c8488025226e169c24680f701b2030c25887e30e7a03bc04580351d1d03be07a8fb90016424407780bf02f205f40b840c3804a44dc22b80c3226103d60129137021644e400590910b4e123407b80d9007a060c15f9131018643dc04540c381de009489b80c3089611444d391348017051406180bf0182193407a8f47224a002c13e82812242044611082748017002c39f80bf0182030c3268f471d1e00d40778025226e03646d98fe3011a44c489a844b134d002e05f80c1018619347a3810b227203dc986913302ae4fdc00540ef8a6604440b6906b01de3d1c0be818121223ee407a81f1009e39fa0f8c1450a6604440b6906b01de3d1c0c08fb9021617dc0bc86ad0d46367c63440ef82160514357853302da154c2bb86ff20d604440bc80ef212205ec7dc9465060e0bec13d416d828a04440bc86be8223042c0f98111212203d40f88f47021644e40b691330017002c89a4111804a44dc0859139091a051406c80bf039a169c0d7912f022216544048783272e078a15fc45721ee26720f8c145017e07c4897811182220cd20f8c025226e042c89c80ef2122169c07b80d920224e5c957877b092e44ca085c025226e042c89881f11d1e0a4ea3a873105134b3c134d267226507c628b810b2262009489b9133018602fc06093970c9a3d1c22b82be821705140129137225e145c899901102163a3c13289d9212248ec2de943d20d643e40f893808217051405f80c11d1e0b840a68fb902160144285813703e20be41b84265851244ca0b8c17120d50516899814501ee030c05f80c10176367c7478293212216f4332912504ca481473f82bf226209a489a85a10a6637f215fc025226e036425987e5261a499a134c3b5084a16f402986051da239ec1ff83fd0836145c976860a84cb02ec0618145018244cc1348293212219948928e8f1e8e009489b844b08a2115c132913485273a3c0128289226d0a1e8359437226909a60a280ef05c209a489880f1050e4822144c5171f424042143c0f7084a0462134ce8f226603dc06c803b00e21cc40129137259e499a0a2c14503e744cc0abc0bf0182030c01291372272169c848864d1e8e3a3c07a912502ae44d40f9844b08ae099689883b5240a39fc30284251fb507ce05f80c10186009489b85a7212219347a380751d1e016407a912501ee07cc13e82890502437489082cb227a164440141f3817e03040618025226e169c848864d1e8e3a3c07a9125091a03dc417873f261a481473f9267081a44c43098605084a19020abc025226e169c84880f5224a02fc06080c30c9a3d1c74780f702ae520c7f14157818209f4144828106b243720a2d139226605147a38157212203d4005816d2269002e74780f5224a002c0129137091a03dc06c81f309621f8c73f873d105e09f4140830483e7009489b80c30896115c1a741579d1e06bc0129137091a03dc06c80c302ae1f9440284b10896114422b91352262532c4d34157839a03dc0129137017e02ec6cf930d0e6a509c9cb815102ba3ee408386d10a26202c1d188fb1b05002e02f8025226e123407b80d9227a055c89280f52122002c89a83ab08a212c419187e50fc607cc6fb8616801744f40ab912501ea424402f80f7004a44dc005884d0fca19ec0f9c0f7261a52ba005ce8f212206bc03a8025226e123407b80d900164c3c39887e1261a44eca1384b102a2112c7dc829300a2142c1da937682af01d402f8025226e123407b80d9018602fc6cf82d3056e03b43f187e10e7a1f4c42d8e7f036a44bc8358e8f02da404401a9135021e0a1c2258457029244c419c83bb042e22220a2d13300be44e407b8025226e03c40779125212207cc89a807b028a44f415b83b2828b44d41d580ef212203c48928e8f00be009489b913901ee19bc0a281572261051601d872b089a1f943f1832304c21f046fb82b307aa192c0a24157a26a03bc84881af01e244947478025226e09a489082b304ca055a134c04d01e239fc14c86190c0a48220f9c0ef212206bc078912500be009489b848d01ee036406181f3096203b4225913b227a09a489094f107424c3415f4269927e33ec134862103250e8606183a5069f3f8489842bf81ee009489b80f1224a03b489e8e8f1062099630989ae83e703bc848805f004a44dc24680f70fca1f8498681f30faa002a0f9c0f1224a030c15b82b3227a44840f984430062511a0f9c0f1224a0acc89082b7227a024c1658e7e82db3a3c01a9125004a44dc07b80c107de) (q (ReplayFast.packedGroup 6 0x39c01a80050b4600940058de527c23d1c1da9427226a1ce422894c08077022c01d9131006a51e47a3850b00a200142dc91390b9642442e18025010e23e409b845d20d6512c89a817d0a7a27da01dc0050b9642442dc8e8f01c61a248998025082a00ec0388731259e353a045d13301ea3a3c24580c3009300d400285a3004a032ca3a8283109d00d60249131006a3d1c0cb9091032a41ac0d5800502f2168c0128e8f0076038c0f1877f0e6a234c0384049806a3d1c0cb9091032a41ac0d5804902f200140458e8f0b4600946cf80e303c61e0407890dd04c2449445c89ba81e333cc2388d9f294e0a642da912522421a24a2b408b806a3d1c0cb9091032a41ac0d58179000a168c012913701d6078c3c187e72266122c6ac84b6806b00140bc85a301e244c474780352122022c89b8d5901ef036c012942702161cdc89c8781106d022e0789131000a367c2858421137611bc1fc86010c0e441201ace8f006a03c4898805102f20014012818f20d6022c80889ad20ba172c89b80f71ab200242258451088e44d2045c0250362022c2e09139287a1d6c96c943b0a6614f490a91348117040c0d880251a7244dc747803501b61cec9a6808b226a112c1da931481e303c406d8e8e81e300140a29011078205e42d180251d1e259c89b85cb212203c49574145878200140bc85a3004a145c89c8e8f12ce44dc2e59091035e078c078c77f0e6a234ca134009a84e036c6b64005801203c4002410b81d6009401a94270e661cdc39e878101164d3474f844b050d03e6a3a8e8e8197002c22584571e863d1a004d137000a0024061d13100d7109489d40099d1e00941494005804a00148988e8f00120a4c89b4009801201ac848800522623a3c01d913301861cc49678d4f19ce1a22061c0251b3e042a035c009004a030c001806b13e5030e0029131018644dc07c81188187002c74780e3019641ac06181450e621eec91084c7258e44e489a913308964f4a0a2c00522623a3c01d8025001201c2061c00522623a3c01d8179004a030a065c00522623a3c01d8179004a0654061cf470186022c39f87350012509a061c00b0896115483c86bd111e44d2004c8d3000b001401284c7085e44da002c0cb0012367c7478005226e11bc89d853100a21b848fa4005a266009420b8005212209943859138800b009489989d92476039c20b848b019601440048005026e1f340cb8739284e3d1a002c44b22660144004802500164fdc2049135000a4afc0388f470e66030c39e906b011650f40bc92272021032e00486fd0a62367c364919f0bf217fc88240c3831e000c0ff4041a4ce010422b83f28013002489b80c30896032a061c009226e142c89880f909e20094747803b018651d2065c50b2262002c22b8f4702663d0a004c0250016032c28581450a3e4a8489c8e0511a600220a2c0cb0016127426640ef86a6509a065c44b09e200946cf850b1d1e44c401d80ef2266234c06587c30e72042ea1380711e8e03942df912481df44c4747909111a6038c01d802500e2030e89987330f7e032a012c0c3226e03c40129091018644dc2e5810b004a424406191370b9603bc7a38e8f006a036c0058d9f02f2051436f84cf098e0354243849d0942112c2c29133226a022c1d5873b0f7610cc89d88c104ee08b47e04145818603d689b80f1884e44ea077ce8f018644dc0788475004a424407781971f72066c6cf814d20220444a5f40f181e2030c89b84c7004a424407781971f723a3c0a69011018644dca5f936d018644dc213920881e3009484880c30b9644da077c0c3226e0094848800b01de172c0fd40ef804a03d484840c39d1e03bc07880252122002c06185c503f5030e07780f1018600948488d9f037606e40ab901103fa053438c8d9d1f7103be00580f1004a42440a2815701de07e20abc025212206e480880c31b3e3a3c0a685cd1f723d6490092f081df05142d180f12266122c06184a9004a42447478d5901ce055c88f8ea508960134258913101de1f920abcd9f0016009484880c301e205140f7870f1a4606141518e7e828b0094848800b01e203d40fd40f181860094848800b1b3e065c7dc8e8f029a40440dc80f1040244bc0cd900713a20e3c28c8513241239fc02586031a463462088d007225d03c606180252122066c0058d9f0b9a1c040789131009a2de423c93131cfd03c60618025212206448358e8f0b7a44e42e685a301e244d429e84da81e3367c01290910186066c3808197032211ac1f680f11cfd042e00181fc81eb06ec89740c381ea030a07bcd9f076e0ee48c440c38952356473f81110216030c8988e8f224a03dc89a8083076a4814029860501fa36d207bc10b02f23d1c747803508a2122407b41118222404408581791e8e030c8988e8f006a12a401290911b3e041c4d680510a32144c6c18217226635644319477226904460858179018644c4747814d1f7248242128e8f1e8e44cc0888e7b0c820ed43098b5b226904463028e7e8217030c898913b084a44ec00580c322623a3c01290911cfe181418b8fb9029a40440dc800303f103de07094970115030e07c80c301eb009484880f1a59a44ba061ce8f224a3d1c01584570e7e1f94417893b27f609f414090dd060a44f2015d30d04d1009674781cd272e009407881cd05c21a240619139035e) (ReplayFast.packedGroup 6 0x3e6a008cfb71995003e0088e1f00120ec42e880111c3e00d4002800f0192031c0088e1f0d0d00d604180c90102274c90485c70e8900460048411042600443098271062a00d403f8083235e46ac84194290f9648ec4299035066e465a01ac0110bba00241098271004b0ec43f5401180121f6c9c580c707621742004c00905d6149c04f80250d9a3bf42ee8e1f080e0b3c1ee8d090dee00ec275803505ea365429185130022008201dc8871329002601d8527001100ee01d8211007100ee01a82e725c2171c6a08f068073463c7798261223900d62938669095a4ecc2ee8be30057027ca588112804b020403e80250cd20ab2012c07d01024e8405b88ec801f50048db400b998216346654009813e52c2002c0390012424401a81b91b3e3a3c00288d32666002c236846f0221002e0049091007244ec2e592c4800b00147dc8037001605e4007913522660eac0049091004a03bc0568f470ea6064401540399ab244dc01c800f226a44cc9fb87cd0e7200147dc80251e6a3a3a005c0350016002484881b9000a33e2005c0092122002c01a81b903f20014a054035a02244cc0079135000a3ee40128e8f006e00d401d93f6806b00147dc8e8f006e00d480880ff001e44d489983ab0922017c004909100f600942088d5922761da489e808b227206d44ad8d330eb61d841028df70f9a10cc20788c10ce64adc07280db224a3d1c14a8de2806b00147dc9011001e44d48998491004a00d48988e8f11a601146a7803b8f961f3491d873901524cfa01ad011006a44dc2258009212210846c940358896003c89a80092122002c228844d1e8e44c402694bd2726107c0bc906b006a00e60738e8e806b06c40028fb901fe44cc0049091001e44d401a875b25f24b643ac8167056214f489c81bd0c9a129c89e82b70576449414a9120806b06c40028fb9004a4cfa004c025001600e40d7803b226e002407585a71e8e00d48988049089637940bc81e300b21dfa024c04900b300ec8998d59001e44d41d5930d0076202c89b4049807600e489b85a701d6003c89a87e5245500d601d8039226e169c0079135004a00d4747403b807644cc4698059007206bc007913500923ccc3ac406b88ea35ac9614059815600147dc803b226201140079135004a3a3c89988d300d500ee01c81af000a3ee4012803b00b240449b392f90efe01c415880ab016901c601c8059202200147dc80ff001e44d424981af00f6009402492b680b302e483580590a664a5a02cd133017241ac0e680c3001e44d40388e8f01c60164208803b0072124c0d7807b004a1e449a585a31bee3a2422584c68187043c0df807f000a002c15880d7094244f415b82bb224a44bc89093690ebe271205cce8f01c600147dc80590076003c89a8039092606bc03d80250a7a416c3b6859301721dec15880b583c20df416b8d81224901c6747800f226a00147dc8025006e038c0388731259e4fdc899403b800a3ee40bc818328f23d1a01cc0391ab244e401d808b8016127c6714039807244e2004c0051f72060c004404981c63a3a01cd133001e44d400280391f7100ee899800f226a00147dc84110073145c9fb803b2021003e00780491e8d003e01c8463001d00ee91e93668073003c01d8039212100ee00580491e8e003c24e84630075003e89b800f22620094045873101f1022e0078289226101260428e8f01b63a3c0079131000a3ee4012913311a61dbc39892cf25d6353c05a8689267e06ca007c049001e3d1a035c35300e100ae69e906a801300249048009224a3a3c015808b00a600943028d59107e09f4140837480133564061827d1d1e00ac0028fb900d604048359137007a0094004844b08a244d41da85012272032c8488d85225d022e04580c39d1e00946ac883e811709f4042800b1cfe4d7c142406ba26e03840028fb9007a0094747806b226a33d49a6406b801e00ae89b9131133a00ac39f4049801611a46f28083076a03f49c9400f80d6003c89b849d08ba00e49ff9090801f3a3c07080492266122c0028fb9007a0ed401280710e621ce496787e70812003c04590110a2e44e406580c32121032e0028fb90306169c07b40c3876a44cc02480e1004a00147dc803d00e21ce43f3848b0e624b3c204800f0116404428b91390106002c06184a5057244ba061d1330916017c89e912f004a00147dc803d01c201c439c87e70e6a4b3489280ed0b222662045c02513b248ec245943d12b641ac89c81cb0a0101262548d588077172c26640399d1e00e489980051f72038c01d87310e6e4b3c3c0804902f2060c7a38fa928f2153489888d30d12353a024c49d0016133401285a30b72078c0d791388077038c0028fb9006e1274012800b00e210442654039800a3ee4012906b020205ec0d58e8f006e038c01d877f0efa1cd496c807102ce00e4469403ba2663a3c07180051f7200dc83581ab02f61274012800b03c6168c2648411084201c489887310e6a4b3c975803b287a353c80881c70d1100ee005888f00764494161912e8077002c447803b227a44cc0d5807700be126409f403b85a244ba01cc533242900d6a3a82830e5500160028e8f0b4600946cf9133011600ec89b8d590916039c02491310a1600d422581050962184c3f287352276509c01c8f4721ba11e42be8605254e190a01ac0492262))) (q (ReplayFast.packedGroup 6 0x14841a8851d06e6375c06280bd0cd6026c98085af1a3a33ac47840c58a4214743888534817b02942c1852106a2137ca24851d0a3e0ff405e8eef0b5e3c7c73f40b18b06148400983510a3a137ca2483c1124e138c1f181750162069c4d98d1d10aa06dc1bc82e9027902c604281911d0204645298a7514da159c35a84af057a116a054c08700862b0a052c51f014a02a4058852105f21b4426f80c501761ae2062c13f018903964c983bd02ee064a062c00309be1b4417c80b10152029429080bb0d7214740fe89210ba6089c3218163016e046205dc64305a90296054823505f2039436880a51c3a02ec0948147068e19ac2c08511119e03ea05dc0e5014a19ac2c084df05f24c8436880a9042e237c91c80bb090235d44f840a58252137c17c80e526421b4405480b10a420ff4052850f025a031418482a11f7d058e0438ac3177633f2052c4df05f20394990812901521b4437f80a5025a031647d8309018a04340018a7b067d029607286d105f215d42c184df264202c41fe851d025202a410b800302c6237c91c80bb290a1324052811882c71b440a383e51f2a0d1a094c4df05f2039499080a9016204a42c08fdb09be1b4405480e505f24c84490861f025216042ba81630af6187c186832d0fe24904950867f0231058e10b804f06122ea4001814082530be407289210c3e02a426f80030252143c24a8309028352148cb412981ca02a426f80b11dde000c17c932107fa489407dc5210a3a1c42072c52101621a9436883b101ca0ca40b040e58c8e18ba054c51f015102f6462944881530be418880b10a420be436884df017a1bdc3358921015249e4072863d0bce0074677851d098e19aca76928f0cfe4c4c6b2803881cb000c05e82f90dee193c24a40a9817a19ac29080a90a3a131c072862d1b7e441446882c505da4bec90f81691e0a3332072c0b10a42191a054c0b105f202f437b89210da21484335863d0dfe04cc0018211026a03940bf8cd729621c0ca0981d1015102f628580fb05aa04fc28e85210da2137c05e81651c3902f605e827a82070ec438a816081f714848d840b185f24a4417c80b1124219a411b89ef175d02c61d880b105f203ec0b083290656056c18a814125222f9c4ed8cdb0d1a01ec9148f5902e6058c00a9329056a040c3a682db090e344207dc15b0dd219a411b93468163147428f852105f2184c1d8831502c20cac194868d17ce336c0b982b525224ad491485b102c64cf4125820d016102f600d8128813b18f40d44083803202f404e808307ca1b4427588f30602346418840bd828e020c1f286d109d6146c05e8523013a147c227852711e619aca4987d8813b020c04e8019005a009c017817d0bb10276041802f0032009c016809c817b020ca05409d8bfe1762043c0bd0139020e043851f0da213ac0a3851b0a46020c0c28527280e1094004844f003e162408d8301005a0f040c38347031e094c1a680fb032e066c377865903560b4c0c692bc83571d9c7d740fb810e147c29184eb005a051c36883010a3610940418185030e0d1c004818f04a60d3429394070b12046c1e080fb0b42065c0cd86591f5e1c4c154418d9cae02140d584ff0fea1fb43dc8779101a0e140c685ad158106ae377801f1942536c2d68259101e48bc60a419b9ef6007c0cd84030dae32820cdc43703362eda0cbc01f15862eec0cb84370337397c3a44197803e22d420184d681f7021c28f852309d600b40a386d10602146c2128421010606140c3834702120024227818f280e07f42ce8577274a21f4234846701f6395c173418f849e05843474187a80e07241948a7b11a10616a038147060200bc00c88e7276249d2041c0870a3e108418083090762051c00c84eb084a04242089275001e1b4428d81c91a323bd4041866b25aa1f248d98ec5206a42e47d091aa810719ac1d8931d228e29ec1be80830759021e00c8027005a061c18b8087264606120c3c02f030e04b45234187803213ac0a38301005e1b440c388e70a220ec479f8d06830f009c017802d1336492ca03834b256a061c0ad859a830f13142dd8d42830b0fd42ff88fe83034ae493a417d8bf200220bdc46527be02447e4417181824dfa0b6ceff0d2a042a0b3c60512f905761138cfc82af08a431a945e829b1e6418d4145828a27ac50481d7142105161ce8321150104fe49784e4825f0d9c3318793030e4fa2093c17302b60b9a092c661102e15ac1e686531c41044e11782ae80e3197c03841118ba217743f5410f8cce23aa01ac6c3006901062098040821715ac2704105804e1a02080c58307b503e62f2898681ef157c9de40f580521872079c1c1022903c62be82ee81df196c4bc40ed8d960be41a5904f26ca04bc16f83b100cb019468c4007800e08c2024c7ed0ff20122075c1e906560b22073c5cb0dbd039610894b10ac6447412d915481c70fe409394b123a90166284805881b722d406bc51f003d032e31a945c81870d2c36582f9076233dc6a440b986e63ae205bd0d12196105473b40b58baa1eb48af40ad8de21bb41fd40ab8ce21b044308dba8153317c61f837b1dcd022e00191d88107420c16e90b881033d3412e8e2480e309ac145406ba0323ae202fc1a321f603cc0354059848e0012026d4850249012626a81de808b1424002403b8c1e3af201ac36705b2) (q (ReplayFast.packedGroup 6 0x2ec4be805301c203ae26f8d1881c30be405d80d7814a25f2064c053001a0d2c17c80c901ae01546a440d7819200340528053069608f432380f881a7014c001802923d608f433589f0819317fc30293ad049e18a406980c90d05034e00685ff0c0a4eb419481610bfe1faa006c2f90006034c3678e9306825214185824d0d9e0ec417c800d01ae044437e40d785f2275401340d385f249d417c830b05f24a0c368834281a30ec447f40c5869603ac53e80bf80d222d205ec1e50bba08f2057c0af02c102d632d8671016902c69aa9287265622dc638407b80f607540e98c1680f728cc0eb8a5e80f31dcc60e4077a7660ea43224049809214fc4068e0880eb1fa440d947a80e7197c8934001800201cc1be878b10761e8c03d4073800201cc36a86bb000101ce4a8883b105238ac49e8001107601cc3c9807500f21e14a03822711d20d8c147865f13bd01ce00087850f4624f403b8073118d01de03b807906c60d74179891a80e701dc03c835e800300040588950800301cc05e89e70002149446e400180e602f4000807700f237cc3b893352592232a05ec00106d201dc03a807905b202fc05e828d0dda062c3bb87b7107902fe00081d3113902f63ca87b51079000600088be814f1ad41c6407393be02c4039807b80ee01e449e92c912a101ce03d80790f4e209c6fc865713ae279c06589cc8003279c058852500020d2c000807300ee01ec03a8f6501ae41fa000c93d017e01cc05e837300ee01ec03a807925921eac8428f6d1bd221940ca81911fae430400092611235000603b807925921ea43fe807b0b120004485854324862412000c58900ee01e496487a90ffa1e943ce817900f61b0c00088dd0a86490c46b400185e6029c00080c5003e16942788122818b4e3c4ef40bd80ee01ec4668923129223d41b193490f521eac3fe88650a8649844a38589248501ce05f807701a2162403980bd119a248c47a8363269234a493040bd80e603442c480bf00ee01e406280bd24d61b0c48d40c580ee01e406288ca80e7034c068841b0d962234039807700ea413c095834b05f24d9479389930be2498a069c0d1083601dc03c80d3069641ca069c07700f20dcc83a40d180f2038406980d100ea3d5c0ca904f06e645a2070c0bf00ee01e407088dd119a232c96487a30f62538c43c40e1927a270403b807906c60d6c3d187b10f4e209c3d580f301c2277a079c5a507022542070c07b00f2197c32a868b0de5035e0ca904e81a7034405f935101ae153c364895e81a302fc068827704f20354018937c81a301e403b80bf05ce41c447482d912a102fe068812f017e3cb403a807b00f23d547b68d2511c50346070812f017e01d403d80791eaa035479680d302b102fe07080bf01aa034c1bb811701e502fe05f80e1025e045479180d101f623c49c3810881f701e403a8f231a2a03ea084d27b005e04246a893010881034606883ea81e704bc791807500f234540708131185e0dcc07988f10d961342098c12f02790456070811523de045e06b812f00ee01d4794411581c237c205fc12f00ee01d408a80bf038606f40e38f2d03463c7478a8f2b0a4e3abc7068fa11e5d0456070812f09461b2403d80751a423cb493d8115022e00b435885a100ea01ec03c8f5501aa129ca17813113ad04f603a80791ea504c66e682531e910386070812f027a15e40398571034a3cb4030843d026104f603986e9248e19ac82b816b0c2a04f42a7843d01fa1b745138217100d04f603d80751ed904c618480fc825f026c070c9c101c204a6293811881f74a5c3648fff0a361b9c069842c81c32624257856700ee01ec03a807912a2277c49e865d259211643ef87a881af37c4701927a818b231c361926a817b248c7e288ee81631ef44f34027804e00bc2778f0e81530be40c08515075d028e05185cf0151028e05486630da6028c3c5883b102e160c09991d9044e4432051c6bb014602c475a8ac481631e2c42287b90d76028c4c88eb5156502a600f866304fa17a413786d10162501ca058efb044e507c08d823d043202a474b83630f1633f441d86950fda13e48ff8bdc816302a48a7827d167102a600f86631169028e115817906d6198c13e85e91c7202a405180d7000502a6021836b0cc638e42b494070f1620ec42288170f724acc0548c2281470dac33180431c723a5c568878b0ad2007c331883b108a205c3dc85ef0ba602a47ae80a3184102a6097883c81473c5c26e408d86da3f4a020c36d12e500f601e809d0a3a07f201ec0a506a200f404e80a50a3a02a201ec03d0146147c28e8f37013a09f426390b52162079c18b90ae807b029428f809d0a3a0d440fe80a91f3e028c79b90b1008242cc1d5803d04fa131c85a80e108a2023439f930d2192202a020c0a50a3e027428e80b1015207f41a880a321623cdc2788fb1215e010482a90b481630d4447b8d1b14d5028e05283510a3a027428f80a503fa028c05480890279028ea3c8de522ce0ba408c409d814a137c2c180b10266147404e86cd0b9e11fc8cc851a813b147c29080a50eca02f405885830266147c0d08521014a02743348645076212b46c680a2813b160c099851f0162069404d851d0a42131c098809c817b04cc05885830a3a1484052835108fe46647ff830c816304cc28f8003014a147c05880a50b06) (ReplayFast.packedGroup 6 0x1acc409400180021c8200dc0011345003e31b800e801b0464003c00d000e0d2c013805100360c2401589bb0b92013402994250c8a000c38185c30b9616e417c821100ca021409a878b00ae04ac41d87ed0da21c34921927b12ee017c14e80d5169a234401c825304c6087c63a8e3c810b084432294b100710196336809f0cee158a029c0030e0611d423084c52402014c03284b511a101961088623169a2db2026c00300a2001c00d8027005626ec38185b906120d2c006804d0976014c0328089010a18b2044c62711a1019636793ad178e18a2026c6cf00a2001c00d8027005626ec32c80030e06172c184811b0696003417c80650d62140c2699101123a0224323809f0cd20f2c53e8677009a31e4148822505c603348678af503a63052044c02b00a2006c367800706960c2401389bb00ca4eb45e4862880cb000c38185e50bc61774336864705e20d340668e71054d00ae003801b06120d2c006867f0006191c8d8809f0cd219dc1738472803701440138007001a0be4001801b005626ec33f8d2f0d42177417384730e46022438085cd00c902262e28065a572052a015c01b000e01941a5800d0056191c006802700ca006c01586ff0df61964003834b0da2089c02880030cfe03e42dc85cb0e061cbc04480b71ba612845e493ad0d061aac2e980c12986132c6b580f1011620ac67e898d116900ae2ee8603275a19fc5e4854a80370034003834b004e1b44032805105f2000c00d823b0466191433f85b91376350c2fe8bb920c24ae4a4280c9068d006e013800d0a3a001c1a5806500a20be400186430cfe26ec2e585c30cb202a4056801b043200ac48e8dd310560312056c00700ca009c006834b0c8619fc2e185cb015208f462b8ad1016e000c02889bb0e06196428e86d105f2022c1fb86250a2620ac0f480be8117022c53e40a980a2001c0328027001a0d2c321867f137619642e5851d0da20be4001822f0cd60a6c15282110e1a0fdc6e980e3169a02b47b388b48117000c33b8fcb02a23ada044c62d0c52021619687f080cb001c1a5808a80a3009c0068c370b721a743538d430206146a013c0070696003400180270d4e1be42988835014a143c0fe830900a207da013c0070696003417c80030a6220d4052892103fa009c02880b705ca131c029c3d70c8d0146043809f0229009e0018531106a07f4184841d098e19fc17285fb0229001e006800310ae001c0738088800f360c936804f001a0ec4013869900fa001c0888054800f360c1d8800d10ae49b4013869900a2026c0034051809e0674263802b8b9226ec6919326804f00ac028802b001a1494013402ba4da001c042802b1b06013c006885707620be4368805300aa000c6c084c7059a462c07e849d01c9015636882f905be0192029c111059a131a003c00700060762003c051001a215c93685c90006009c2d5852b000d01461d8800d10ae360c4dd860308bd00ae00688570762030406a802b02e226ec6b584cb001a215c2e483b105f2131454e852b004d00ae06a80c1001a215c26780d50182003442b83b1137635ac265800d10ae17241d8824101da009e323845e801b003417c800300561b3c01385dd00a20d2c195832d1bfe0584302902f19de027c0298edf0a0a3ac4048812680a7009c01586cf001a000c028832d063237fa028c5dd0d9e0be41d8902f24da0be467785051d62360c3f786050281009e01586cf001a0be40018055004e014c1d8830f00a2041c8a985050d620e5c514405380a60152013c02700a70d2c323402780a61b3c17c83b119de059c2a080271e9e034c01940558056003417c80f901521b3c02a8cef01860cb49d68e7b0176035c07d40bb8d560be405d40c39cf60c32054c521018500ae17c80a906220be4015864105aa0034070833112fa0294029864105aa03aa070d26d015300ac32082d5001a0be4070833b015103860158641001a000c07081c5065629ec90440e185f20d14006802b0c820b5417c8331015333bc73d402b801a038407980a9065a045c184802a822f038400680f301520cb416a82f90006507417392b90bfe2342054c0030bc20b9c07083b1001a03cc8bc8677013e17fc36880a881e70d2c2d58bbd0aaa041c82740e18c8a18149b240bba2060c42006c00d069603cc32280f3017600341a582f900061b3c07091d9022e51cc126861f00a20be400186470c9e05848cf8c48822f0d2c00186cf0652191c17f85dd246a18ca070c00305ce038400680bb01e6045c17c8e010d9e0d2c001812319de454c04f8127809a03347a7826d0449048e17c86a7073e048ca39411780a21b3c1a58003022e04b44ee93e3026e027c2ee919f0cee049a096c0510d9e0be4096850502460d1ca42839f1451048e36782f9096a187ca2d86b0822f000c1734115810e04260a280a3158503ce05d82f901e61b3c16a8cef06220144285933681f733bc001945d23b2454c7a5899b0cd627ba079c0bb05f203cc285831081e702ec00682f9116e1b4416a80fb068e094c06380f281f722dc17c8003290a03ce188834b0da214c417c80511156146c2dd9153098a46f2070c0bb041d0326687825281771b44006834b05f2032413f80bb0bfe038405d800301e6521442f40f3819202ec2ff82f9068e4e2c06381610fd5038616a86b081770be4064800d0696)))) (q (q (ReplayFast.packedGroup 6 0x1b4c137878b1076205c00b803f008a210c408866b1cae0194101801f007615dc005c0411472332c00585ac8083001c3c5883b0106502a01dc66b0406388c242925b007613043888349008222ba032c027046a00a4026405b94b22f7c8bd8c10807f104417c866b089609f42f481790b0a026c07e8ef90692016c2d184bf245a407c1e080650dd2496c923843b0c2200cc1848113039e018433c9387268a088c0d180d9085a1dac7c0863f007e17d40a78a68807f3974040803f011e1d0c3f384b1091e081a02dc3490136276c21a4017809a147c013878b1076205c33585e900fe01f44f7810d002e089c4ed92b3113224dc4de94c5129a502c9e8805b2419020e08d87ed222e32b2014c083026e1842013c029004e057c3c5883b102e028c9598b6c8147089ca0340298146009c0af878b107247e42f4804d280e3bec0658f0f047a0dbc1b68029097a494c1a4886f0a52344a065c70f280e0d2417c839b283e3c3c19e929f2955009e01380a3012f148c02640279b9e17a4359804d004e168c3c5883b0a3e007c0694027809a009c2918b32804f009c5b280cb1b9e2cb43c588450f720dfc026851f16ae17a493f82b712fe03a4713849b035e162441c883b102e073435d80cf097e243445a80cd0df6001c04b80172306410c019820516da244427983c507a20bdc4728000819709bc065878b108a1ee441d82f901ae304c0928c0881af035c092832e81af0bf45ea40cf8bd23eba013c0cf009a14a43c5883b102e009c06b8a8128d62b1206bc02715261e2c11c884481a73ebc40940cf9b9e17a40518b33021225fa013cdcf0f1620ec2f48faf004e205c2b680cf141e51ac52c40cf9b9e1e2c41d85e91f5e009c2b68c13108a1ee40e98727070903362af88b4819714a402640c98cc2166200ac3b1002a0582062c309019d00561c48387002a05cc16d83490e39016618a805919ad030e01880f4817f1c4470e40bb82aa099c02d88f081631aa48bb8db081570294652407983ba29f2022c22f122900ee25c8398806b117c08c40138aee001e00980071839004e05d8002800f001c65d803b0026032c5ae80bb00261484022837d015600ec292801f019601e40ab85dd0c6a1b1c1b38035201a19bc3d8862b0162370c81340bb8a4e004a022c0ab173900ee0558b9d197e091c01d8b5d006a19c4660403b802602ec01d80ab008a1b9430d40bb800e32ea055c01300d3149c0064007802604a40348411000e2e72034c06916ba1ad400980690a4202ac8068eeb192e1ec400f852f102e44a408c406980260df418a806918ee0dcc293803b017204640098a6500de1b8c75c40b982c2415a034c44b00d2159c009856f0a5632d2034c0130a421b0c64b83cd00d20d845f540ab8cc62d72053c11b0ea1004e66180b90f0a32ec05d8cc11986029c009878b1076205c05592b28177330c35d80b90f1620ec4148817007603bc66040b99986029c3c588450f7230745ae899117d502de1b0843e8157089c01d8c7705f2003471d8125192d029e66180a702be1e2c41d8817280e089c9598cc0814f32ec5f58cc30f1620ec41487a3014e2d74660826b06ae000c0398b9d197e02a61a4800e814f1e146614043879a17cc085403b816e149c021800d000600ec3b2805080d31ad433080a72422253c91b872d0d2e162a01dc52100060464054803b15f230645308c9503a601bc08f81532102503a01dc521023200ec055806914aa206453140ab8a42000c08c80ab157e304c5bf8c1a815702ac0e98afc81570464290803b07021ec440b80ab15d2245c57d40ab82321484037803b07021ecc3b18153023e325a054c043198602e400680a9019632fc5ce80ab198102e629380b78086330a056c003001a191463340a9808602a46614009844e0022054c527008602a40568f750a3a05ba056c0a9079214ac1ef40a98006307402180a91986148464b40a996ba1adc7e78eea8087010c01d80a91f9e22d2054c04d079214a41ef407b8a3e0132021c04300f61e2c42287b917d602a457e917b14c901ee021803b116a01ec1ef85290019010e03d87850076010c5cc8be50276000c93f83d328a202b445a8529131902b63248cb880f71e1413e86bb007601ec0218b9917ca2be42618cb105e644ac78691f713c249fc41d88390b1e1e8c3cc9451063a1924139407b815a0df43c588450f7200ec05c807b267602dc5f940b995562bdca6289f6816f075c4bf40ad801a00ec06d80a98046307201dcd91016e0d945da803b0f7a2fb201dc0b706ca00ec5f28d91176a02b4021940701522fa205bcd9100762afc57c87bd15fe010c3c594071076089c40b92b315f500ee6c880b70f0a08dc05c8365157e00ec57f40b9976a00ec5f640b7815a2a241b28b24815b0d8c1b58aaa81531e2c41d8817044e4acc5f287851649022e1b1896c8113196c2eb815d280d008ea0382372736502c77d8023001a147c09b4023a80e08dc117834928163bec32c82f9020e1c5c10a931907621e3453488ff24aa4f0c9f7836f0c3e07ec01140858a3e0032032c1f5013619ac25f8631087237843898a2280bf0d84856405787ba22f2029c5790cd6026c21e83d90905014653e8119001a01bc05c40498b1a0122026c003001a004a01cc2670b3d00ae0158b2c802f15f400b84bf090100ae32f8bfc804f) (q (ReplayFast.packedGroup 6 0x47f499d82d3039a01e42148113260200ac059c9bf06123c8402840af882e0462055c419023101be0378118814f14cc2d040a58a6649ea003c553000d028e2ab8006814310f4003409f8a92001a04cc579000d025e2b980068127139c003408f8dd2001a021c6610085023600c81048117022c28e80250ada00ea045c03b0ad200aa044c58d070501660e980828003000402c40878002334a03cc00100f1014600080508107000453e4081800205ea03fc001010d01f60008cd680f700049744077800210c202ec00100b9019e00081ea804300040104065800219da031c0012961016e0008fc880a70004232404d800227a2020c001186100fe0008c9080770004589403380022dc2015c001199900a60008bfe804f00045d64025800232ba00bc00127bd004600083c1079a334c11b85870b62097c03b400f80023362005c51f0c8a310a000c07b001e002c000804d013e08cc138400f812e007c007801717a222d44d28b6a801f002c04b80010f0a1e2c420883910461e640078b6d002245d458e400f801e2ff48958baa801f1e2c4208823003e197c00788b480231b0458a400f8d822dda005c0970022000400582f90692502c08d8027004a003c27d8006801f0134007878b107247e441d87ed222e1a1465040258022502c013812b00020d24005809f012e161473e88810049009e008804d00020d24007940b0236027c119800b0f0a025c3c5883b0fda007c3598e6b10263ed49dc9025222e13e400384d30dd2379c2224011812e004432c802901b60132008c0270002025c008855b0f0a0872014c0010f0a373a008c55b0f0a1e2c41d86b30b0a15dc00380111056204a008cd3f0021009e0008785009a1e2c42287b91076025c35980270a3e007c4158813002215fc01594e113222a4a013c0970da6009c69287110f9d009e01380010f0a002c05080970da61c4417380af0e01009e000804d012e1b4c013853b084e0b52013c78b10761e14359807b003e20a402688b107ce3f7c2158027102621143dc80290afe00cc5f98b2b1d5628b2019c991130500a602688b10f0a1b4c32f802916c22cdc50a94c5165100a645886710bbe14ea013c6ef16722d9c5ac40178f0a000603d8001004e005c5468029006622d401380010ada2c32019c001194900a67d780178002334404b8027005200ec3c5883b00021b4c586803f09e2005c00380330e223a9c92d87168067000458685690f1620ec3598023006500fe0148027000202ac01dc0010f1620ec3d186b3161a2e9c2b48bf706ca26c4a044033a8122fda014c0011989009e0148027002a143400086d30f1620ec3f68cd1139e2fdc019940728163bec1a489a1042a08bc08d812b00ce13b41f49189042218fc72c874480670004662878b107247e423b4027804e025c00080330f1620ec3d1800119a20d5c5b4403399a22da45d3808b1342007a014c001005218243c588450f7200040198c2a805300040148c2b016e009a019d1fd004d00a638b8001009a00a47c68101004e30ac0008361116a0d5465240298e2e1e2c9b780010d6600cc78180288067013438b878b26de00043598529166a00a63928001004e0d84615402780022fda00bc78b1086204441d87f90fda050a005c23b013d0006005815f004e0294000400b801600042f486d3007a009a000c26f0016005c000802900662f52000c0170f164dbc00585e90d661c5c0148033191e00043928361181100063c5883b102e24441e283d125661aec41c800b09e6082c17b8c090f1621143dc883923f249bc99d91fd24fe126c07481af056e261400040338f1620ec3f688170da605b405380c88053002c00b878b1076205c0449407044e03246474017801631b400b800b00520be40138ef90a0e1e2c41d88171ee60054a038227045e4acc2f785d3133e23fa014c2f9002e009c77c800b0a0e1e2c41d8829102e4dbc35980630ac2204c0038ca10a1a3e3465689112566114c1138dcb0ca2193c1338263044a0fa200bc00b026a1e2c41d8817044e4acc656400b84de002c026851f004e005c01f80310f1620ec40b882905f20f64019866b007612fc8c1800700522c4201dc02704de1e2c41d881710520be4026851f00160f640198017007e00c472d940b0d66007c01d403187b200bc2c2809b00a6462c06283bd003a00c417c80d0807f00c428f82f90cd60c4472d809b1cad00ce32d85d72566089c1888d3b1cb5002e1378017009a147c17c80270f1620ec41488170cd617a4005865b0bae244495983c1044e34ec18889151cae0264019810700824d1499e803e80830be418881070cd6395ca0387670e3635ec160803f82c251cc5a240298d7629e46988cac80171b4c013826f0f1620ec40b804d002e00fc28f88450f7219ac359800b005217ac7b3803b0dda2c447c8805a80773d9c42287b926de17a439294d714d22c448bd8bfc8053013400584bf0afa009c28f86d304de1e2c41d8817002e00fc022803b013200cc335802908f648cc6a14029809a00a4013400b804e013428f86d304de1e2c41d8817002e00fc01d809900521b4c013804d0a3e09bc3c5883b102e005c01f80450076026401980270126013428f866b0da6002c374925b0aee1c44a03940b06924c74a25808d0b6e5034059400b803e1e2c4218811001500ee013804d0a3e) (ReplayFast.packedGroup 6 0x450400b8a768083010401a802704fa0044010802b0002010c14f8f6f1fb240ec861867d132e060c06f40438022008476d4041806a0044010801d1db500d60088015252500a601580288007000400880030fb60c42019c4c7008900ae0078011002a01bc76740258e3e00747ec4003864a000a011c3030005006e01180028003000c012801100020034021802b10da000c00d804327061c7a015c00d008600cc70a40018016000c006802b0066010c0008023005e004400d80b90082011c02485b3009a1a0c12b8034809b4c248e4403580060034015802f0066012477c8043007e1a0c0268199061204ac01a8b91054e086c64e404d801a010c01f80110036030c1289292809300447e64047805e110c7e68992808b46fc8e380ab1d9d0006006804300661a0c00040138dfe004a00dd28b0035004e00989248087004c68e4041802638d201fc0130e0900f600987128077004c391403980264e1a01ac0131fdd00ce00989b28003359c00040318d920002017c6c7000100ae00981fc8053004c51d402780260b9a012c6e50001008e37180008043004c3ba401d8612000a00dc0131b4d002600086e500050016009801106e5000e00080690002149c14b8eb9003600740018d81052e0074035800910da001200ec0010f7a0dcc06a80c1001a003c75c84cf0037464c0579194802f091c510401586e6004e3de8000802301a4000400f8a4e0002006c5250001002675c90fd04c245c2000c00b0001001e03b80928003001c000803b06ca00a2000c00d000e000c3788025009a005c01483630066143400a802b002600fc00480fd0f0e00bc04380110002501ca058227023635fc27f4001804e000488085e30d9a13a47e6842523222c9c91a8332801300340268025000e1bc40148363006614340158013007e0d24041802705e61b0c004858d01121f1c3e282490e52076c25583cf0786090c122801a80130034003800300520d8c019850d00560d2401386c305e6013401286f1002600fc00a8017001200bc00e80570022021c26c929900fa1e6c42e9101063e498409c85891ffd0026006800700520d8c019850d0056020c1a480270126026436182f3009a00943788013002a002485b8087001e013c02e80b5124e01f4366851b0b12498439490c5064e2172004c00d000e00a41b180330a1a013401286f10056004c37d839507160e4c004809500421d5c4dc861b10a222f2010c083010e100402e8ec9062645f41848261220d004e00a80030b0a19ac82b809b0092004c00480fc8027028423e4009802a233c1ca839300da0c240324007804600ac00f8009004a1adc00680170052008401d86f310261ffc3d5880d0fee011c009800702aa4d24013940b1df623e2003c02b0126001c2c49273010500860148023003e002401286b7001a005c37987ab0042005404d90570062009ca2880bb269100c60268003280e0d2401880fc8043008c01a8029003e009435b800d002e00cc007802104d601e4367940706923bec0588054806b00240488023003e009435b80170fd2209c004800d000622c401a40238a1a0032004c03f001e00940048087002e1adc2b580748013009435b8017007e15ac3f48827001a00e401e80330046000c01a92030c6e002201ec017004a1adc01f856b0de61cb40068757046e01f4a03802722ea00a201cc2d3001e005c01286b7007e15ac3f488270de61eac0068003007200cc01a802906ae02a401340238046003a01ac033006a003a01cc00d001e005c3348757046e01f40318039055100d603e8073004709ac014400d802e00340458025008200ec35b8023005100360128041009a00f400b800d005200d401f80610066010c113822b0e8e021a021c071001d00d601480670106010435b804d0ad61d3c425946f00be206c3f982d300f607740158045006a08dc04383cd0086241c27b40358d6e15ac42587f30e9e206c04691d90022046c0218034808b0b4c35b856b10961fcc3a7881b044e02348ec8011023605b401ac035010e065461a403d80520104013803d003e0d442918050807b0bcc1b08373002e020c1a88dd5102633c43cd81cd0d864f2c7cb403589fa03dc2698691012e2164003402380b2017a00bc01700a6020432c804d004600d4047801300b608dc380810f0e2200f429180ac806b010401d80290166046c4e4805a8047020400188b100fa016c0ad875d046e008c0228787005608440318255006a020a03bc0a50345019610482ae809f028c3c78006807b024c79f4035a80e00ec01381d5048e427c8738e9d07222bb2005c5cf0a421474005809d010a0d440fe807f1af200d2005c00b0a3e148404280030c8e0194173876522f100d60058521007a147405f400b8a42147c04287650a3e1484005851d21e201dc54a400b8a42147c04280b707e2002c3b28034801703142fd8307016e25ec290804f061208dc11983b1017a002a062c51f0a42165c05bc5210b9e04cc28f80850a3a131c03b835103fa01fc85a407980fa01e400740b38106074c0c4407980c6167a030c091010e1ad433580410052019c030802b0a7601e4047933b00a6157467f40618052019c04d866b009a02dc99a8061016607b430a81610e9502ce117809b0b0a19ac059930080c301840e793910ae102de3d7809b0b0a19ac020804d0052))) (q (ReplayFast.packedGroup 3 0xc0188011000a4e8c015803b1b8a508438f8023250a084c0a480190179000e00b80010022005438f81610046007494287db10da084c00680c701aa000c025800703ca1fc429680a7013e006c69140078096004443680c704261f6c01180bc8007002c008801700560054000871f001a007c00e8003004a28b4003803b2042370c75690a31eb603fc0d6803701ba060c09092ab0eaa51bc39f9454800f002c008801500021c7c3ed800d005e008c0b082c7055608dc33585b3001e00ca000c00b00220054163803d0072009c43487a119da2fe41608161005e0004009802d122a001c93c4017806a0044010802b0082) (q (ReplayFast.packedGroup 1 0xfc0cf8f391401001e00080051db5000600580070006003400f8001002208fc0158005145a04e438f8237023a29a401483610ffe053451040078002) (ReplayFast.packedGroup 0 0x1200ac0088003124e0014000800725260074013829f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39768 : (runProg 6 (evenMask 217) (s39768,get4 s39768 0) p39768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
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
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h93 h94 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39768 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,Z7194,(R u1 Z4 1)⟩,⟨(R Z809 u76 76),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1763,(R (R Z5595 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2598,Z6656,Z2598,Z2598⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3994 u76 76) u93 93),(R Z7357 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z4924,Z1079,Z1079⟩,⟨Z1974,(R (R Z5735 u56 56) u120 120),Z1974,Z1974⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6797 u31 31) u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4332,(R (R Z7524 u28 28) u99 99),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5036,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2164 108),(R Z6009 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6890,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z657,Z4534,(R Z7705 u99 99),Z657⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5450 u117 117),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2391 126),Z6328,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R Z7043 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,(R Z7239 u31 31),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1855 108),Z5633,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2644,(R Z6726 u68 68),Z2644,Z2644⟩⟩,⟨⟨Z296,(R Z4042 u76 76),(R Z7434 u28 28),Z296⟩,⟨Z1115,(R (R Z4963 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u71 Z2013 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R (R Z6820 u31 31) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4364,(R Z7568 u28 28),(R Z461 u26 26)⟩,⟨(R Z1365 u28 28),(R Z5224 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6080,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3324,Z6919,Z3324,Z3324⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4578 u56 56) u120 120),(R (R Z7746 u28 28) u52 52),(R Z701 u94 94)⟩,⟨(R Z1658 u94 94),(R Z5490 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2451 u127 127),(R Z6416 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3589,(R Z7073 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,Z7266,(R u1 Z42 1)⟩,⟨(R u20 Z918 20),(R Z4839 u76 76),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1919,Z5664,Z1919,Z1919⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6747 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4112 u56 56) u120 120),(R Z7455 u31 31),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z4984,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2069,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2069,Z2069⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6843 u28 28) u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4414 u93 93),(R (R Z7603 u31 31) u52 52),(R Z515 u43 43)⟩,⟨Z1390,Z5250,Z1390,Z1390⟩,⟨(R Z2318 u61 61),Z6192,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3376,Z6954,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4663 u56 56) u120 120),(R (R Z7777 u31 31) u99 99),(R u71 Z745 71)⟩,⟨Z1712,(R Z5521 u93 93),Z1712,Z1712⟩,⟨Z2489,(R Z6496 u28 28),Z2489,Z2489⟩,⟨Z3635,Z7104,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R Z7300 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z982 20),(R Z4877 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1953,(R (R Z5705 u56 56) u120 120),Z1953,Z1953⟩,⟨(R u62 Z2789 62),(R (R Z6777 u52 52) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4234,(R Z7494 u99 99),(R u7 Z338 7)⟩,⟨Z1210,Z5006,Z1210,Z1210⟩,⟨(R u121 Z2115 121),(R Z5956 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3114 108),(R (R Z6866 u68 68) u99 99),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z615,Z4486,(R Z7647 u28 28),Z615⟩,⟨(R u62 Z1504 62),Z5293,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2356 62),(R Z6260 u31 31),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3430,(R Z6993 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z779,(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z7832 u52 52) u99 99),Z779⟩,⟨Z1744,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1744,Z1744⟩,⟨(R u121 Z2542 121),(R Z6560 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,Z7149,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R Z7200 u52 52),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z4771 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u43 43),(R (R Z5605 u56 56) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2607 u122 122),Z6688,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z268,(R Z4010 u76 76),(R Z7370 u99 99),Z268⟩,⟨Z1088,Z4929,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2933 57),(R Z6803 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4342,(R (R Z7537 u31 31) u52 52),(R u65 Z418 65)⟩,⟨(R u90 Z1328 90),Z5040,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2175 108),(R Z6028 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6894 u99 99),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z675,(R (R Z4543 u56 56) u120 120),(R Z7713 u99 99),Z675⟩,⟨Z1638,Z5457,Z1638,Z1638⟩,⟨Z2401,Z6352,Z2401,Z2401⟩,⟨Z3510,Z7050,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R Z7246 u52 52),(R u65 Z29 65)⟩,⟨(R u20 Z868 20),(R (R Z4820 u76 76) u93 93),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z5639 u117 117),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R Z2660 u99 99),(R Z6732 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4068 u93 93),Z7439,(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R Z4969 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2030,(R Z5779 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2960 121),(R (R Z6827 u52 52) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4382 u93 93),Z7583,(R Z466 u26 26)⟩,⟨Z1372,(R Z5230 u93 93),Z1372,Z1372⟩,⟨(R u108 Z2279 108),Z6112,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3333,(R Z6923 u31 31),Z3333,Z3333⟩⟩,⟨⟨Z705,Z4624,(R (R Z7751 u28 28) u99 99),Z705⟩,⟨(R u1 Z1668 1),(R (R Z5500 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2469,Z6432,Z2469,Z2469⟩,⟨Z3595,Z7079,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z7273 u99 99),(R u65 Z66 65)⟩,⟨Z928,(R (R (R Z4846 u56 56) u76 76) u120 120),Z928,Z928⟩,⟨(R Z1923 u117 117),Z5681,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2723,(R Z6753 u68 68),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z326 71),Z4196,Z7465,(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z4989,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2078,(R (R Z5844 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6848 u31 31) u68 68),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4443,(R Z7613 u99 99),(R Z540 u76 76)⟩,⟨(R u90 Z1421 90),Z5256,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2325,(R Z6208 u99 99),Z2325,Z2325⟩,⟨Z3385,Z6965,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4681 u56 56) u120 120),(R Z7798 u99 99),(R u71 Z751 71)⟩,⟨Z1724,(R (R Z5528 u93 93) u117 117),Z1724,Z1724⟩,⟨(R u108 Z2497 108),(R Z6508 u99 99),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3645,Z7123,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3927,Z7320,(R u20 Z158 20)⟩,⟨Z1027,(R (R Z4885 u76 76) u117 117),Z1027,Z1027⟩,⟨Z1957,Z5712,Z1957,Z1957⟩,⟨(R u126 Z2816 126),(R (R Z6783 u28 28) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4243 u56 56) u120 120),Z7501,(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5013,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5968 u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6872 u52 52) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z625,(R Z4500 u117 117),(R Z7657 u31 31),Z625⟩,⟨(R u62 Z1516 62),(R (R Z5300 u56 56) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2364 62),Z6276,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,(R (R Z6999 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨Z784,(R (R Z4724 u56 56) u120 120),(R Z7848 u52 52),Z784⟩,⟨Z1751,(R (R Z5562 u93 93) u117 117),Z1751,Z1751⟩,⟨Z2560,(R Z6577 u31 31),Z2560,Z2560⟩,⟨Z3706,(R (R Z7156 u52 52) u99 99),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R Z7217 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R Z4777 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,(R Z5613 u117 117),Z1818,Z1818⟩,⟨(R Z2612 u122 122),(R Z6717 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z288,(R Z4030 u76 76),(R Z7413 u28 28),Z288⟩,⟨Z1102,(R Z4933 u117 117),Z1102,Z1102⟩,⟨(R u7 Z1990 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R (R Z6809 u31 31) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4348,(R Z7547 u99 99),(R u65 Z427 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6048,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6899 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z680,Z4558,(R (R Z7733 u28 28) u31 31),Z680⟩,⟨Z1649,Z5466,Z1649,Z1649⟩,⟨(R u63 Z2411 63),(R Z6368 u31 31),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3525,Z7055,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R Z7252 u28 28),(R u65 Z33 65)⟩,⟨Z897,(R Z4826 u76 76),Z897,Z897⟩,⟨Z1893,(R (R Z5650 u56 56) u120 120),Z1893,Z1893⟩,⟨(R Z2664 u99 99),(R Z6737 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z309 7),Z4092,(R (R Z7446 u28 28) u99 99),(R u7 Z309 7)⟩,⟨Z1129,(R Z4974 u93 93),Z1129,Z1129⟩,⟨Z2052,Z5817,Z2052,Z2052⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6832 u68 68) u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z484,(R Z4396 u93 93),(R Z7589 u28 28),Z484⟩,⟨Z1377,Z5237,Z1377,Z1377⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6132 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3351,Z6932,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4638 u56 56) u120 120),(R Z7760 u28 28),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),(R Z5510 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6456 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3615,(R Z7088 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R Z7281 u52 52),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,(R Z5689 u117 117),Z1928,Z1928⟩,⟨(R Z2740 u61 61),(R Z6759 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4210,(R (R Z7472 u52 52) u99 99),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z4995,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u120 120),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6856 u68 68) u99 99),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z557,(R (R Z4459 u56 56) u120 120),(R Z7625 u52 52),Z557⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5264 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2342,Z6232,Z2342,Z2342⟩,⟨Z3412,(R Z6972 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z768,(R Z4694 u117 117),(R Z7810 u52 52),Z768⟩,⟨Z1732,(R Z5537 u93 93),Z1732,Z1732⟩,⟨Z2504,(R Z6528 u52 52),Z2504,Z2504⟩,⟨Z3658,(R Z7132 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z163,Z3967,Z7332,Z163⟩,⟨Z1044,(R (R Z4890 u76 76) u117 117),Z1044,Z1044⟩,⟨Z1963,Z5725,Z1963,Z1963⟩,⟨(R u63 Z2836 63),(R Z6787 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4316 u93 93),(R Z7512 u28 28),(R u71 Z363 71)⟩,⟨Z1235,(R Z5017 u117 117),Z1235,Z1235⟩,⟨Z2136,(R Z5984 u68 68),Z2136,Z2136⟩,⟨(R u62 Z3193 62),(R (R Z6881 u52 52) u68 68),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z647,(R (R Z4504 u56 56) u120 120),(R (R Z7688 u28 28) u31 31),Z647⟩,⟨(R Z1600 u93 93),(R (R Z5310 u56 56) u120 120),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2370,Z6296,Z2370,Z2370⟩,⟨Z3451,(R Z7016 u99 99),Z3451,Z3451⟩⟩,⟨⟨Z798,(R Z4738 u76 76),Z798,Z798⟩,⟨Z1755,(R (R Z5568 u93 93) u117 117),Z1755,Z1755⟩,⟨(R Z2584 u52 52),(R (R Z6596 u31 31) u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3712,Z7173,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z7222,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z5626,Z1831,Z1831⟩,⟨(R Z2634 u52 52),(R (R Z6721 u28 28) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z292,(R (R Z4036 u76 76) u117 117),Z7418,Z292⟩,⟨Z1108,Z4955,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5766,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z6815 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R (R Z4358 u56 56) u120 120),(R Z7559 u52 52),Z436⟩,⟨Z1361,Z5211,Z1361,Z1361⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6064 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3320,Z6912,Z3320,Z3320⟩⟩,⟨⟨Z691,Z4568,(R (R Z7741 u28 28) u99 99),Z691⟩,⟨(R Z1653 u94 94),Z5482,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u107 Z2432 107),Z6392,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3572,Z7069,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R Z7259 u31 31),(R u1 Z38 1)⟩,⟨Z909,(R (R Z4834 u76 76) u117 117),Z909,Z909⟩,⟨Z1898,Z5658,Z1898,Z1898⟩,⟨Z2700,(R (R Z6741 u68 68) u99 99),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z317 7),(R Z4105 u117 117),(R (R Z7451 u28 28) u52 52),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z4979,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,(R Z5824 u117 117),Z2057,Z2057⟩,⟨Z3018,(R (R (R Z6839 u28 28) u31 31) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z493,(R (R (R Z4409 u56 56) u93 93) u120 120),(R Z7594 u28 28),Z493⟩,⟨Z1386,(R Z5243 u117 117),Z1386,Z1386⟩,⟨Z2306,Z6176,Z2306,Z2306⟩,⟨Z3359,(R Z6937 u31 31),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z736 71),Z4652,(R (R Z7769 u31 31) u99 99),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z5516 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2485 108),Z6472,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3619,(R Z7097 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,Z7294,(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R (R Z4864 u76 76) u117 117),Z969,Z969⟩,⟨Z1948,(R (R Z5699 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2772,(R Z6767 u68 68),Z2772,Z2772⟩⟩,⟨⟨Z334,Z4224,(R Z7488 u52 52),Z334⟩,⟨(R u20 Z1193 20),Z5000,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2100 57),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6861 u52 52) u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z603,Z4472,(R Z7634 u31 31),Z603⟩,⟨(R (R Z1470 u31 31) u61 61),Z5287,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2347,Z6245,Z2347,Z2347⟩,⟨Z3422,(R Z6980 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z775,(R (R Z4700 u56 56) u120 120),(R Z7820 u99 99),Z775⟩,⟨Z1739,(R Z5544 u93 93),Z1739,Z1739⟩,⟨(R u57 Z2515 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3666,(R (R Z7143 u31 31) u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3983 u76 76),(R Z7346 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1969,Z5730,Z1969,Z1969⟩,⟨(R u63 Z2842 63),(R Z6792 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4324,Z7517,(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5030,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2159 u44 44),(R Z6000 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3198 126),Z6886,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z652,Z4524,(R (R Z7695 u28 28) u52 52),Z652⟩,⟨(R Z1604 u127 127),(R Z5439 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2384 126),(R Z6312 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,(R Z7029 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R Z805 u76 76),(R Z4744 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1759,(R (R Z5577 u93 93) u117 117),Z1759,Z1759⟩,⟨Z2589,(R Z6632 u99 99),Z2589,Z2589⟩,⟨Z3735,Z7183,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R Z7195 u99 99),(R u1 Z5 1)⟩,⟨(R Z810 u76 76),(R Z4749 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1764,Z5600,Z1764,Z1764⟩,⟨Z2599,Z6664,Z2599,Z2599⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3996 u76 76) u93 93),(R (R Z7360 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1080,Z4925,Z1080,Z1080⟩,⟨Z1975,Z5738,Z1975,Z1975⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6798 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4338,(R Z7526 u28 28),(R u1 Z398 1)⟩,⟨(R u90 Z1316 90),Z5037,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2166 108),(R Z6012 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3228 63),(R Z6891 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z663,(R Z4540 u117 117),Z7707,Z663⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5451 u56 56) u120 120),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2393 126),Z6332,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3475,Z7045,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,Z7240,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z4813 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1856,(R Z5634 u117 117),Z1856,Z1856⟩,⟨Z2646,(R Z6728 u68 68),Z2646,Z2646⟩⟩,⟨⟨Z297,Z4056,(R Z7435 u31 31),Z297⟩,⟨Z1118,(R Z4966 u93 93),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z5772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z6821 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z462,(R Z4371 u93 93),(R Z7569 u31 31),Z462⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5225 u93 93),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6084,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4580 u56 56) u120 120),(R Z7747 u28 28),(R Z702 u94 94)⟩,⟨Z1659,(R (R Z5491 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2454,Z6420,Z2454,Z2454⟩,⟨Z3591,Z7074,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,Z7267,(R u1 Z43 1)⟩,⟨(R u20 Z919 20),(R Z4841 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1920 u117 117),Z5666,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2716 u84 84),(R Z6749 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z322 71),Z4114,(R (R Z7459 u31 31) u52 52),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z4985,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,(R (R Z5835 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6845 u28 28) u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4416 u93 93),(R Z7605 u99 99),(R Z518 u43 43)⟩,⟨Z1391,Z5253,Z1391,Z1391⟩,⟨(R Z2319 u61 61),(R Z6196 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3380,(R Z6957 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),Z4666,(R (R (R Z7780 u31 31) u52 52) u99 99),(R u71 Z746 71)⟩,⟨Z1717,(R Z5522 u93 93),Z1717,Z1717⟩,⟨(R u108 Z2491 108),(R Z6497 u31 31),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3641,(R Z7105 u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R Z7305 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z4879 u76 76) u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1954,Z5709,Z1954,Z1954⟩,⟨(R u62 Z2790 62),(R Z6779 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4240 u117 117),Z7496,(R u7 Z339 7)⟩,⟨Z1222,Z5007,Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R Z5957 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3116 108),(R (R (R Z6867 u52 52) u68 68) u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z618,Z4490,(R (R Z7650 u28 28) u52 52),Z618⟩,⟨(R u62 Z1509 62),(R Z5294 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2358 62),Z6264,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3434,(R (R Z6994 u28 28) u99 99),Z3434,Z3434⟩⟩,⟨⟨Z780,(R Z4716 u117 117),Z7834,Z780⟩,⟨Z1746,(R Z5559 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2547 121),(R Z6568 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R Z7150 u52 52),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,Z7207,(R u1 Z13 1)⟩,⟨(R u1 Z819 1),(R Z4772 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1788,Z5609,Z1788,Z1788⟩,⟨(R Z2608 u122 122),(R Z6713 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z269,(R Z4018 u76 76),(R Z7375 u52 52),Z269⟩,⟨Z1098,Z4930,Z1098,Z1098⟩,⟨(R u7 Z1984 7),(R Z5743 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),(R (R Z6804 u52 52) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4343,(R Z7539 u99 99),(R u65 Z421 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5043 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 Z2177 108),Z6032,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3302 126),Z6895,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z676,(R (R Z4544 u56 56) u120 120),(R (R Z7716 u52 52) u99 99),Z676⟩,⟨Z1639,Z5458,Z1639,Z1639⟩,⟨Z2403,Z6356,Z2403,Z2403⟩,⟨Z3512,(R Z7051 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R (R Z7248 u28 28) u31 31),(R u65 Z30 65)⟩,⟨(R u20 Z877 20),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1871,(R (R Z5640 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2661,(R Z6733 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z305 7),Z4074,(R Z7442 u52 52),(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),(R Z4971 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2032,(R (R Z5780 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u121 Z2961 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4384 u93 93),(R Z7586 u52 52),(R u90 Z472 90)⟩,⟨Z1373,(R (R Z5231 u93 93) u117 117),Z1373,Z1373⟩,⟨(R u108 Z2280 108),Z6120,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3337,(R Z6925 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),Z4630,(R (R (R Z7752 u28 28) u52 52) u99 99),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6440,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3596,(R Z7080 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R Z7275 u99 99),(R u65 Z67 65)⟩,⟨Z943,(R Z4847 u76 76),Z943,Z943⟩,⟨Z1924,(R (R Z5684 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2725,(R (R Z6754 u28 28) u68 68),Z2725,Z2725⟩⟩,⟨⟨(R u71 Z327 71),(R Z4199 u93 93),(R Z7466 u52 52),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z4991,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3048 121),(R (R (R Z6849 u31 31) u68 68) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z547,Z4450,(R Z7615 u99 99),Z547⟩,⟨(R u90 Z1424 90),Z5258,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2334,Z6212,Z2334,Z2334⟩,⟨Z3386,Z6966,Z3386,Z3386⟩⟩,⟨⟨Z754,(R (R Z4682 u56 56) u120 120),(R (R Z7801 u52 52) u99 99),Z754⟩,⟨Z1726,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1726,Z1726⟩,⟨(R u108 Z2498 108),Z6512,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3647,(R Z7126 u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z159,Z3931,(R Z7322 u28 28),Z159⟩,⟨Z1032,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1032,Z1032⟩,⟨Z1960,(R Z5713 u117 117),Z1960,Z1960⟩,⟨(R u126 Z2818 126),(R (R Z6784 u31 31) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4244 u56 56) u120 120),(R Z7503 u31 31),(R u7 Z343 7)⟩,⟨(R Z1232 u120 120),Z5014,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5972 u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3189 62),(R Z6875 u68 68),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z629,(R (R Z4501 u56 56) u120 120),(R Z7665 u52 52),Z629⟩,⟨(R u62 Z1520 62),(R (R Z5304 u56 56) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2365 62),Z6284,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3445,(R Z7000 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z787,(R Z4734 u76 76),Z787,Z787⟩,⟨Z1752,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1752,Z1752⟩,⟨Z2566,(R Z6580 u31 31),Z2566,Z2566⟩,⟨Z3707,Z7158,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7218 u31 31),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4778 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R (R Z5614 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2613,(R Z6718 u68 68),Z2613,Z2613⟩⟩,⟨⟨Z289,(R (R Z4033 u76 76) u117 117),(R Z7414 u31 31),Z289⟩,⟨Z1103,(R (R Z4934 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5761,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z6810 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4350,(R Z7549 u99 99),(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5054 u56 56) u120 120),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6052,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3317,Z6900,Z3317,Z3317⟩⟩,⟨⟨Z682,Z4560,(R (R (R Z7734 u28 28) u31 31) u99 99),Z682⟩,⟨Z1650,Z5467,Z1650,Z1650⟩,⟨(R u63 Z2417 63),Z6372,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3528,Z7056,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R Z7254 u28 28),(R u65 Z34 65)⟩,⟨(R u90 Z899 90),(R Z4830 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1894,Z5653,Z1894,Z1894⟩,⟨(R Z2665 u99 99),(R (R Z6738 u28 28) u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z310 7),Z4098,(R Z7447 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R (R Z4975 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),(R Z5819 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6834 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4402 u93 93),(R (R Z7590 u28 28) u99 99),(R u90 Z485 90)⟩,⟨Z1378,Z5240,Z1378,Z1378⟩,⟨Z2295,(R Z6136 u31 31),Z2295,Z2295⟩,⟨Z3352,Z6933,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4640 u56 56) u120 120),(R (R Z7761 u28 28) u52 52),(R u7 Z720 7)⟩,⟨(R u1 Z1678 1),(R Z5511 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u108 Z2481 108),(R Z6460 u31 31),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3616,Z7090,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R Z7285 u52 52),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R Z4857 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1929,(R (R Z5690 u56 56) u120 120),Z1929,Z1929⟩,⟨(R Z2741 u61 61),(R Z6761 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4212,(R Z7477 u52 52),(R u71 Z331 71)⟩,⟨Z1182,Z4996,Z1182,Z1182⟩,⟨Z2083,(R (R Z5860 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3071,(R Z6857 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4460 u56 56) u120 120),(R Z7630 u52 52),(R (R Z572 u28 28) u44 44)⟩,⟨Z1455,(R (R Z5265 u56 56) u120 120),Z1455,Z1455⟩,⟨Z2344,Z6236,Z2344,Z2344⟩,⟨Z3413,(R Z6973 u31 31),Z3413,Z3413⟩⟩,⟨⟨Z770,(R Z4696 u117 117),(R Z7815 u52 52),Z770⟩,⟨Z1734,(R (R Z5538 u93 93) u117 117),Z1734,Z1734⟩,⟨Z2507,Z6532,Z2507,Z2507⟩,⟨Z3661,(R (R Z7135 u28 28) u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,(R Z3974 u76 76),(R Z7333 u28 28),Z194⟩,⟨Z1046,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1046,Z1046⟩,⟨Z1965,Z5726,Z1965,Z1965⟩,⟨Z2838,(R Z6788 u68 68),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z364 71),Z4318,(R Z7513 u31 31),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R Z5018 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2141,(R Z5988 u68 68),Z2141,Z2141⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z6883 u52 52) u68 68),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),Z4506,(R Z7689 u28 28),(R Z649 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5419 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2377 126),Z6300,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,(R Z7017 u99 99),Z3452,Z3452⟩⟩,⟨⟨Z799,(R Z4739 u76 76),Z799,Z799⟩,⟨Z1756,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1756,Z1756⟩,⟨Z2585,(R Z6600 u31 31),Z2585,Z2585⟩,⟨Z3713,Z7176,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7224,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z4782 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5628 u117 117),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2635 u52 52),(R Z6723 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z293,(R (R (R Z4038 u56 56) u76 76) u120 120),Z7420,Z293⟩,⟨Z1109,Z4956,Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z5768,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6816 u52 52) u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z440,(R (R Z4359 u56 56) u120 120),(R Z7564 u52 52),Z440⟩,⟨(R (R Z1362 u28 28) u31 31),Z5212,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6068 u31 31),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3321,(R Z6915 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z693,Z4570,(R Z7742 u28 28),Z693⟩,⟨(R Z1654 u94 94),(R Z5484 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u107 Z2434 107),Z6404,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3574,Z7070,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R (R Z7263 u31 31) u52 52),(R u1 Z39 1)⟩,⟨(R u90 Z910 90),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1899,(R Z5659 u117 117),Z1899,Z1899⟩,⟨Z2706,(R Z6743 u68 68),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z318 71),(R Z4108 u117 117),(R Z7452 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z4980,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,(R (R Z5825 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6840 u28 28) u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z496,(R (R (R Z4410 u56 56) u93 93) u120 120),(R (R Z7595 u28 28) u52 52),Z496⟩,⟨Z1387,(R (R Z5244 u56 56) u120 120),Z1387,Z1387⟩,⟨Z2308,Z6180,Z2308,Z2308⟩,⟨Z3372,(R Z6939 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),Z4654,(R Z7771 u31 31),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2486 108),Z6476,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3620,(R Z7098 u31 31),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,Z7295,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1950,Z5700,Z1950,Z1950⟩,⟨(R u62 Z2777 62),(R (R Z6769 u28 28) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4226,Z7489,(R u7 Z335 7)⟩,⟨(R u20 Z1194 20),Z5002,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2102 57),Z5886,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3102,(R Z6862 u68 68),Z3102,Z3102⟩⟩,⟨⟨Z605,Z4474,(R Z7641 u52 52),Z605⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5288 u117 117),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2348,Z6248,Z2348,Z2348⟩,⟨Z3424,(R Z6983 u31 31),Z3424,Z3424⟩⟩,⟨⟨Z776,Z4702,(R (R Z7821 u52 52) u99 99),Z776⟩,⟨Z1740,(R Z5545 u93 93),Z1740,Z1740⟩,⟨(R u57 Z2518 57),(R Z6548 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,(R Z7145 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3984 u76 76),(R Z7351 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4899 u76 76) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1971,Z5732,Z1971,Z1971⟩,⟨(R u63 Z2843 63),(R Z6794 u68 68),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z386 u68 68),Z4326,(R Z7520 u52 52),(R Z386 u68 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5032 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2160 u44 44),(R (R Z6004 u68 68) u99 99),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3201 126),Z6887,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z653,Z4528,(R Z7696 u28 28),Z653⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5440 u56 56) u120 120),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2386 126),(R Z6316 u31 31),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,Z7038,Z3469,Z3469⟩⟩,⟨⟨(R Z806 u76 76),(R Z4745 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1760,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1760,Z1760⟩,⟨Z2590,(R Z6636 u99 99),Z2590,Z2590⟩,⟨Z3737,Z7189,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,Z7197,(R u1 Z7 1)⟩,⟨Z811,(R Z4769 u76 76),Z811,Z811⟩,⟨Z1768,Z5601,Z1768,Z1768⟩,⟨Z2602,Z6672,Z2602,Z2602⟩⟩,⟨⟨Z247,(R Z4002 u76 76),(R Z7364 u31 31),Z247⟩,⟨Z1082,Z4926,Z1082,Z1082⟩,⟨Z1976,(R Z5739 u117 117),Z1976,Z1976⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6799 u68 68) u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4339,(R (R Z7529 u28 28) u52 52),(R u1 Z405 1)⟩,⟨(R u90 Z1317 90),(R Z5038 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2171,(R Z6020 u68 68),Z2171,Z2171⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6892 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z665,(R (R Z4541 u56 56) u120 120),Z7709,Z665⟩,⟨(R (R Z1632 u28 28) u64 64),Z5452,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6340,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,(R Z7046 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3792,(R Z7241 u99 99),(R u65 Z27 65)⟩,⟨Z859,(R (R Z4814 u76 76) u93 93),Z859,Z859⟩,⟨(R u108 Z1858 108),(R (R Z5635 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2648,(R (R Z6729 u52 52) u68 68),Z2648,Z2648⟩⟩,⟨⟨Z298,Z4062,Z7436,Z298⟩,⟨Z1121,(R Z4967 u93 93),Z1121,Z1121⟩,⟨(R u71 Z2019 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R (R Z6822 u68 68) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4374 u93 93),(R Z7578 u28 28),(R Z464 u26 26)⟩,⟨Z1369,(R Z5227 u93 93),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6104,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3327,Z6921,Z3327,Z3327⟩⟩,⟨⟨(R Z703 u94 94),Z4582,(R (R Z7748 u28 28) u99 99),(R Z703 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5495 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2458,(R Z6424 u99 99),Z2458,Z2458⟩,⟨Z3593,(R Z7075 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z7269,(R u1 Z44 1)⟩,⟨(R u20 Z922 20),(R Z4842 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1921 u117 117),(R (R Z5669 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6750 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4116,(R Z7461 u99 99),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z4987 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2074,(R (R Z5840 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u57 Z3033 57),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4422,Z7607,(R Z519 u43 43)⟩,⟨Z1392,(R Z5254 u117 117),Z1392,Z1392⟩,⟨(R Z2320 u61 61),(R Z6200 u31 31),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3382,Z6959,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),Z4668,(R (R Z7785 u31 31) u52 52),(R u71 Z748 71)⟩,⟨Z1720,(R Z5524 u93 93),Z1720,Z1720⟩,⟨(R u108 Z2493 108),(R Z6500 u31 31),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3642,Z7107,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3886,Z7308,(R u20 Z155 20)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R Z4880 u56 56) u76 76) u120 120),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1955,Z5710,Z1955,Z1955⟩,⟨(R u62 Z2792 62),(R Z6780 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4241 u56 56) u120 120),(R Z7499 u52 52),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R Z5008 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5960 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3117 108),(R Z6869 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z620,Z4492,(R Z7651 u28 28),Z620⟩,⟨(R u62 Z1510 62),(R (R Z5295 u56 56) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2360 62),(R Z6268 u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3439,(R Z6995 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z782,(R (R Z4722 u56 56) u120 120),(R Z7835 u52 52),Z782⟩,⟨Z1749,(R Z5560 u93 93),Z1749,Z1749⟩,⟨(R u121 Z2548 121),(R Z6572 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R Z7153 u99 99),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,Z7210,(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4773 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),Z5610,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2610 u122 122),(R Z6715 u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z270,(R Z4022 u76 76),(R Z7404 u99 99),Z270⟩,⟨Z1100,Z4931,Z1100,Z1100⟩,⟨(R u7 Z1986 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2937 57),(R Z6806 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4344,Z7541,(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5044 u56 56) u120 120),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2180,Z6036,Z2180,Z2180⟩,⟨(R u126 Z3303 126),Z6896,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z678,Z4546,(R Z7725 u52 52),Z678⟩,⟨Z1640,(R Z5460 u117 117),Z1640,Z1640⟩,⟨(R u63 Z2404 63),Z6360,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3519,Z7053,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7249 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z880 20),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1876,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1876,Z1876⟩,⟨(R Z2662 u99 99),(R Z6734 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z306 7),Z4080,(R (R Z7444 u28 28) u31 31),(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),(R Z4972 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2035,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2035,Z2035⟩,⟨(R u121 Z2962 121),(R (R Z6830 u31 31) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4390 u93 93),Z7587,(R u90 Z476 90)⟩,⟨Z1375,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1375,Z1375⟩,⟨(R u108 Z2282 108),Z6124,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3339,Z6926,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),Z4632,(R Z7754 u28 28),(R u7 Z710 7)⟩,⟨(R u1 Z1674 1),(R (R Z5506 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6448,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3613,Z7082,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R (R Z7276 u52 52) u99 99),(R u65 Z68 65)⟩,⟨Z958,(R Z4852 u76 76),Z958,Z958⟩,⟨Z1925,Z5685,Z1925,Z1925⟩,⟨Z2726,(R Z6756 u68 68),Z2726,Z2726⟩⟩,⟨⟨(R u71 Z328 71),Z4203,(R Z7469 u99 99),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z4992,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),(R (R Z5850 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6851 u31 31) u68 68),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z548,(R Z4456 u117 117),(R (R Z7616 u52 52) u99 99),Z548⟩,⟨Z1427,Z5260,Z1427,Z1427⟩,⟨Z2336,Z6216,Z2336,Z2336⟩,⟨Z3388,(R Z6969 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z758,(R (R Z4683 u56 56) u120 120),(R Z7806 u52 52),Z758⟩,⟨Z1729,(R Z5535 u93 93),Z1729,Z1729⟩,⟨(R u108 Z2499 108),Z6516,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3651,(R (R Z7128 u28 28) u31 31),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3947,(R Z7325 u99 99),(R u20 Z160 20)⟩,⟨Z1038,(R Z4887 u76 76),Z1038,Z1038⟩,⟨Z1961,(R (R Z5714 u56 56) u120 120),Z1961,Z1961⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6785 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4248,Z7507,(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5015,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z5976 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3191 62),(R (R Z6876 u52 52) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z632,(R (R Z4502 u56 56) u120 120),(R (R Z7671 u52 52) u99 99),Z632⟩,⟨Z1584,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1584,Z1584⟩,⟨(R u62 Z2367 62),(R Z6288 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,(R Z7003 u31 31),Z3446,Z3446⟩⟩,⟨⟨Z788,(R Z4736 u76 76),Z788,Z788⟩,⟨Z1753,(R Z5564 u93 93),Z1753,Z1753⟩,⟨(R Z2581 u52 52),(R Z6584 u31 31),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3708,(R Z7165 u52 52),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,Z7219,(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z4779 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z5615,Z1822,Z1822⟩,⟨Z2630,(R Z6719 u68 68),Z2630,Z2630⟩⟩,⟨⟨Z290,(R (R Z4034 u76 76) u117 117),Z7415,Z290⟩,⟨Z1105,(R Z4952 u93 93),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5762,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R (R Z6811 u68 68) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4354 u117 117),(R (R Z7550 u52 52) u99 99),(R u65 Z430 65)⟩,⟨Z1341,(R Z5208 u93 93),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6056,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3318,Z6901,Z3318,Z3318⟩⟩,⟨⟨Z683,Z4564,(R (R Z7736 u28 28) u31 31),Z683⟩,⟨Z1651,(R Z5469 u117 117),Z1651,Z1651⟩,⟨(R Z2423 u43 43),(R Z6376 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3531,(R Z7059 u31 31),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R (R Z7255 u28 28) u52 52),(R u1 Z36 1)⟩,⟨(R u90 Z907 90),(R Z4831 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1895,Z5655,Z1895,Z1895⟩,⟨Z2694,(R (R Z6739 u31 31) u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z315 7),Z4100,(R Z7448 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u56 56),(R (R Z5820 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6836 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4406 u93 93) u117 117),(R Z7591 u28 28),(R u90 Z486 90)⟩,⟨Z1379,Z5241,Z1379,Z1379⟩,⟨Z2302,Z6152,Z2302,Z2302⟩,⟨Z3353,Z6934,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),Z4642,(R Z7762 u28 28),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5513 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z6464,Z2482,Z2482⟩,⟨Z3617,Z7092,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3878,(R Z7290 u52 52),(R Z87 u68 68)⟩,⟨(R Z967 u84 84),(R Z4860 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R (R Z5695 u56 56) u120 120),Z1931,Z1931⟩,⟨(R Z2744 u61 61),(R (R Z6762 u52 52) u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4216,(R Z7481 u52 52),(R u71 Z332 71)⟩,⟨(R u20 Z1183 20),Z4997,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2089 57),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6858 u68 68),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z599,Z4464,(R Z7632 u52 52),Z599⟩,⟨Z1464,Z5272,Z1464,Z1464⟩,⟨Z2345,Z6240,Z2345,Z2345⟩,⟨Z3415,Z6976,Z3415,Z3415⟩⟩,⟨⟨Z771,(R (R Z4698 u56 56) u120 120),(R Z7817 u52 52),Z771⟩,⟨Z1735,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1735,Z1735⟩,⟨(R u57 Z2509 57),(R (R Z6533 u28 28) u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z7137 u31 31),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3976 u76 76),(R Z7334 u31 31),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R Z4892 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1966,(R Z5728 u117 117),Z1966,Z1966⟩,⟨(R u63 Z2839 63),(R Z6790 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4319,Z7514,(R u71 Z368 71)⟩,⟨(R u57 Z1253 57),Z5019,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2145,(R (R Z5992 u28 28) u68 68),Z2145,Z2145⟩,⟨(R u126 Z3195 126),Z6884,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4514,(R (R Z7690 u28 28) u99 99),(R Z650 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5427 u93 93) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2380 126),Z6304,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,(R (R Z7020 u52 52) u99 99),Z3454,Z3454⟩⟩,⟨⟨Z800,(R Z4741 u76 76),Z800,Z800⟩,⟨Z1757,(R (R Z5573 u93 93) u117 117),Z1757,Z1757⟩,⟨(R Z2586 u52 52),(R Z6604 u99 99),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3715,(R Z7179 u31 31),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R Z7225 u52 52),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z4801 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5629 u56 56) u120 120),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2640,(R (R Z6724 u68 68) u99 99),Z2640,Z2640⟩⟩,⟨⟨Z294,(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7421 u52 52),Z294⟩,⟨Z1112,Z4959,Z1112,Z1112⟩,⟨(R u71 Z2007 71),Z5769,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2954 121),(R Z6817 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z447,(R (R Z4360 u56 56) u120 120),(R Z7566 u52 52),Z447⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5219 u56 56) u120 120),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6072,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3322,Z6917,Z3322,Z3322⟩⟩,⟨⟨Z696,(R Z4574 u117 117),(R Z7743 u28 28),Z696⟩,⟨(R Z1655 u94 94),(R (R Z5485 u56 56) u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u107 Z2438 107),Z6408,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3575,Z7071,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R Z7264 u31 31),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R Z4836 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1902,(R (R Z5660 u56 56) u120 120),Z1902,Z1902⟩,⟨(R Z2713 u120 120),(R Z6745 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4110 u56 56) u120 120),(R Z7453 u31 31),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z4981,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,(R Z5828 u117 117),Z2061,Z2061⟩,⟨(R u57 Z3020 57),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z499,(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z7596 u28 28),Z499⟩,⟨Z1388,Z5245,Z1388,Z1388⟩,⟨Z2310,Z6184,Z2310,Z2310⟩,⟨Z3373,(R Z6944 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),(R Z4660 u117 117),(R Z7773 u31 31),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2487 108),Z6484,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3632,(R Z7100 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R Z7297 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z973 20),(R Z4866 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1951,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1951,Z1951⟩,⟨(R u62 Z2780 62),(R (R Z6770 u31 31) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4227,(R Z7491 u28 28),(R u7 Z336 7)⟩,⟨(R u20 Z1199 20),Z5004,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2105 u43 43),Z5890,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3104,(R (R Z6863 u68 68) u99 99),Z3104,Z3104⟩⟩,⟨⟨Z606,Z4476,(R (R Z7645 u28 28) u99 99),Z606⟩,⟨(R Z1472 u61 61),(R (R Z5289 u56 56) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2351 62),Z6252,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,Z6984,Z3425,Z3425⟩⟩,⟨⟨Z777,(R (R (R Z4710 u56 56) u117 117) u120 120),(R (R Z7825 u52 52) u99 99),Z777⟩,⟨Z1741,(R Z5546 u93 93),Z1741,Z1741⟩,⟨(R u121 Z2535 121),(R Z6549 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3675,Z7146,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3990 u76 76),(R (R Z7355 u28 28) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1076,Z1076⟩,⟨Z1972,Z5733,Z1972,Z1972⟩,⟨(R Z2848 u56 56),(R Z6795 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z387,Z4328,(R (R Z7522 u28 28) u31 31),Z387⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5033 u56 56) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2161,(R Z6005 u68 68),Z2161,Z2161⟩,⟨(R u126 Z3202 126),Z6888,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z654,Z4530,(R Z7697 u31 31),Z654⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R u126 Z2388 126),Z6320,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z7040,Z3470,Z3470⟩⟩,⟨⟨(R Z807 u76 76),(R Z4746 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1761,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1761,Z1761⟩,⟨Z2593,(R Z6644 u99 99),Z2593,Z2593⟩,⟨Z3739,Z7191,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3754,Z7199,(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R (R Z4770 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z5602,Z1771,Z1771⟩,⟨Z2605,Z6680,Z2605,Z2605⟩⟩,⟨⟨Z267,(R Z4006 u76 76),(R Z7367 u31 31),Z267⟩,⟨Z1086,Z4927,Z1086,Z1086⟩,⟨Z1977,(R (R Z5740 u56 56) u120 120),Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6801 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4340,(R Z7531 u31 31),(R u65 Z415 65)⟩,⟨(R u90 Z1322 90),(R (R Z5039 u56 56) u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2173 108),(R (R Z6024 u52 52) u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6893,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z667,(R (R Z4542 u56 56) u120 120),(R Z7710 u52 52),Z667⟩,⟨Z1637,Z5454,Z1637,Z1637⟩,⟨Z2396,Z6348,Z2396,Z2396⟩,⟨Z3503,Z7048,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,Z7243,(R u65 Z28 65)⟩,⟨Z864,(R (R Z4819 u76 76) u93 93),Z864,Z864⟩,⟨(R u108 Z1861 108),Z5636,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2652,(R Z6731 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z302 7),Z4064,(R Z7437 u99 99),(R u7 Z302 7)⟩,⟨(R Z1123 u94 94),(R Z4968 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),Z5777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z6826 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4380 u93 93),(R Z7581 u99 99),(R Z465 u26 26)⟩,⟨Z1370,(R Z5229 u93 93),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6108,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3328,(R Z6922 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z704 u94 94),Z4584,(R (R Z7749 u28 28) u99 99),(R Z704 u94 94)⟩,⟨(R u1 Z1666 1),(R (R Z5496 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6428,Z2463,Z2463⟩,⟨Z3594,Z7077,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7270 u52 52),(R u1 Z45 1)⟩,⟨(R u20 Z926 20),(R Z4844 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1922 u117 117),Z5670,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6751 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4195,Z7463,(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R Z4988 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u120 120),Z5841,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),(R (R Z6847 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4439,Z7609,(R u107 Z535 107)⟩,⟨Z1393,(R (R Z5255 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2323,Z6204,Z2323,Z2323⟩,⟨Z3384,(R Z6961 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z749 71),Z4674,(R (R Z7789 u31 31) u52 52),(R u71 Z749 71)⟩,⟨Z1723,(R Z5525 u93 93),Z1723,Z1723⟩,⟨Z2495,Z6504,Z2495,Z2495⟩,⟨Z3644,(R Z7108 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z3895 u76 76),Z7309,(R u20 Z157 20)⟩,⟨Z1023,(R Z4883 u76 76),Z1023,Z1023⟩,⟨Z1956,Z5711,Z1956,Z1956⟩,⟨(R u126 Z2815 126),(R Z6782 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4242 u56 56) u120 120),Z7500,(R u7 Z341 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5009 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5964 u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3119 u122 122),(R Z6871 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z621,Z4494,(R Z7654 u31 31),Z621⟩,⟨(R u62 Z1515 62),(R Z5299 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2362 62),Z6272,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3441,(R Z6996 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z783,(R (R Z4723 u56 56) u120 120),(R Z7846 u52 52),Z783⟩,⟨Z1750,(R Z5561 u93 93),Z1750,Z1750⟩,⟨(R Z2556 u117 117),(R (R Z6576 u31 31) u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3696,(R Z7155 u99 99),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R Z7213 u52 52),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R Z4774 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1791 u43 43),Z5611,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2611 u122 122),(R Z6716 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z272,(R Z4026 u76 76),(R Z7409 u52 52),Z272⟩,⟨Z1101,Z4932,Z1101,Z1101⟩,⟨(R u7 Z1987 7),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4346,(R Z7544 u52 52),(R u65 Z424 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5048 u56 56) u120 120),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2187 u122 122),Z6044,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3306 126),Z6898,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z679,Z4548,(R Z7732 u52 52),Z679⟩,⟨Z1642,(R (R Z5461 u56 56) u120 120),Z1642,Z1642⟩,⟨(R u63 Z2409 63),(R Z6364 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3521,Z7054,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R (R Z7250 u28 28) u99 99),(R u65 Z32 65)⟩,⟨(R u90 Z895 90),(R (R Z4824 u76 76) u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1879,(R Z5648 u117 117),Z1879,Z1879⟩,⟨(R Z2663 u99 99),(R Z6735 u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z308 7),Z4090,(R Z7445 u28 28),(R u7 Z308 7)⟩,⟨(R Z1128 u94 94),(R Z4973 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2041,(R (R Z5786 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R Z6831 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4392 u93 93),(R (R Z7588 u28 28) u31 31),(R u90 Z483 90)⟩,⟨Z1376,(R Z5233 u93 93),Z1376,Z1376⟩,⟨(R u108 Z2285 108),Z6128,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3341,Z6927,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R Z4636 u117 117),(R (R Z7757 u28 28) u52 52),(R u7 Z714 7)⟩,⟨(R u1 Z1675 1),(R Z5509 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6452,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3614,Z7084,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,Z7278,(R u65 Z69 65)⟩,⟨Z961,(R (R Z4855 u76 76) u117 117),Z961,Z961⟩,⟨Z1927,Z5688,Z1927,Z1927⟩,⟨Z2735,(R (R Z6757 u68 68) u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),Z4206,(R Z7471 u99 99),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z4994,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),(R (R Z5854 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3059 121),(R (R (R Z6854 u31 31) u52 52) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,(R (R Z4458 u56 56) u120 120),Z7624,Z551⟩,⟨(R u90 Z1433 90),Z5262,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2339,Z6224,Z2339,Z2339⟩,⟨Z3390,Z6971,Z3390,Z3390⟩⟩,⟨⟨Z762,(R (R Z4684 u56 56) u120 120),Z7809,Z762⟩,⟨Z1730,(R Z5536 u93 93),Z1730,Z1730⟩,⟨Z2500,Z6524,Z2500,Z2500⟩,⟨Z3656,(R (R Z7130 u28 28) u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3955,(R Z7330 u52 52),(R u20 Z161 20)⟩,⟨Z1041,(R Z4889 u76 76),Z1041,Z1041⟩,⟨Z1962,Z5715,Z1962,Z1962⟩,⟨Z2825,(R (R Z6786 u68 68) u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R Z4315 u93 93),(R Z7510 u52 52),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5016,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z5980 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3192 62),(R Z6877 u68 68),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4503 u56 56) u120 120),(R Z7680 u52 52),(R Z646 u93 93)⟩,⟨Z1585,(R Z5308 u117 117),Z1585,Z1585⟩,⟨(R u62 Z2368 62),Z6292,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3449,(R (R Z7007 u31 31) u52 52),Z3449,Z3449⟩⟩,⟨⟨Z794,(R (R Z4737 u76 76) u93 93),Z794,Z794⟩,⟨Z1754,(R Z5566 u93 93),Z1754,Z1754⟩,⟨(R Z2582 u52 52),(R Z6592 u31 31),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3710,(R Z7170 u52 52),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R Z7220 u99 99),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z4780 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,Z5625,Z1825,Z1825⟩,⟨Z2632,(R Z6720 u68 68),Z2632,Z2632⟩⟩,⟨⟨Z291,(R (R Z4035 u76 76) u117 117),(R Z7416 u99 99),Z291⟩,⟨Z1106,Z4954,Z1106,Z1106⟩,⟨(R u7 Z1995 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z6813 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4356 u117 117),Z7558,(R u65 Z431 65)⟩,⟨Z1355,Z5210,Z1355,Z1355⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6060,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3319,Z6909,Z3319,Z3319⟩⟩,⟨⟨Z689,Z4566,(R (R (R Z7739 u28 28) u31 31) u52 52),Z689⟩,⟨Z1652,(R (R Z5470 u56 56) u120 120),Z1652,Z1652⟩,⟨(R u107 Z2428 107),Z6380,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3550,Z7068,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R (R Z7258 u31 31) u99 99),(R u1 Z37 1)⟩,⟨(R u90 Z908 90),(R Z4832 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1897,Z5657,Z1897,Z1897⟩,⟨Z2695,(R Z6740 u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z316 7),Z4102,(R Z7450 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z4977 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z5821,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6837 u52 52) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4408 u93 93) u117 117),(R Z7592 u28 28),(R Z488 u76 76)⟩,⟨Z1384,Z5242,Z1384,Z1384⟩,⟨Z2304,Z6172,Z2304,Z2304⟩,⟨Z3355,(R Z6936 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z733 71),Z4644,(R (R Z7768 u28 28) u52 52),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z5515 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,(R Z6468 u99 99),Z2484,Z2484⟩,⟨Z3618,Z7096,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7293,Z88⟩,⟨(R Z968 u84 84),(R Z4862 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,Z5696,Z1937,Z1937⟩,⟨(R Z2745 u61 61),(R Z6764 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4223,(R Z7486 u52 52),(R u71 Z333 71)⟩,⟨(R u20 Z1187 20),(R (R Z4999 u56 56) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2093 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6860 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z602,Z4470,(R Z7633 u28 28),Z602⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5274 u56 56) u120 120),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2346,Z6244,Z2346,Z2346⟩,⟨Z3420,Z6979,Z3420,Z3420⟩⟩,⟨⟨Z774,(R (R Z4699 u56 56) u120 120),(R Z7818 u99 99),Z774⟩,⟨Z1736,(R Z5543 u93 93),Z1736,Z1736⟩,⟨(R u57 Z2512 57),(R (R Z6536 u28 28) u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,(R Z7139 u31 31),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3982 u76 76),(R Z7341 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z4895 u56 56) u76 76) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1968,(R (R Z5729 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u63 Z2840 63),(R (R Z6791 u52 52) u68 68),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4322,(R Z7515 u99 99),(R u71 Z369 71)⟩,⟨(R u57 Z1254 57),Z5029,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2157 u44 44),(R (R Z5996 u31 31) u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3197 126),Z6885,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4516,(R Z7692 u28 28),(R Z651 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5428 u56 56) u93 93) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2382 126),Z6308,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,Z7026,Z3456,Z3456⟩⟩,⟨⟨Z804,(R Z4743 u76 76),Z804,Z804⟩,⟨Z1758,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1758,Z1758⟩,⟨Z2587,Z6612,Z2587,Z2587⟩,⟨Z3733,Z7180,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3783,(R Z7229 u31 31),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R (R Z4809 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5632,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2643,(R Z6725 u68 68),Z2643,Z2643⟩⟩,⟨⟨Z295,(R (R (R Z4040 u56 56) u76 76) u120 120),Z7422,Z295⟩,⟨Z1114,Z4960,Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R Z5770 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R Z6818 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,Z4362,Z7567,Z453⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5223 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6076 u99 99),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3323,Z6918,Z3323,Z3323⟩⟩,⟨⟨(R Z699 u94 94),(R Z4576 u117 117),(R Z7745 u28 28),(R Z699 u94 94)⟩,⟨(R Z1656 u94 94),Z5488,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u107 Z2440 107),(R Z6412 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3579,(R Z7072 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z7265 u99 99),(R u1 Z41 1)⟩,⟨Z917,(R Z4838 u76 76),Z917,Z917⟩,⟨(R Z1918 u117 117),Z5661,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6746 u52 52) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4111 u56 56) u120 120),(R (R Z7454 u31 31) u99 99),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z4983,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,(R (R Z5829 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u57 Z3022 57),(R (R Z6842 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z7602 u31 31),Z514⟩,⟨Z1389,Z5248,Z1389,Z1389⟩,⟨(R Z2316 u61 61),Z6188,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3375,(R Z6950 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4662 u56 56) u120 120),(R (R Z7774 u31 31) u52 52),(R u71 Z742 71)⟩,⟨(R Z1706 u99 99),(R Z5519 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2488,Z6492,Z2488,Z2488⟩,⟨Z3633,Z7102,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R Z7298 u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z976 20),(R Z4876 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1952,(R Z5703 u117 117),Z1952,Z1952⟩,⟨(R u62 Z2781 62),(R (R Z6772 u68 68) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4228,(R Z7492 u31 31),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),Z5005,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5918 u31 31),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u108 Z3107 108),(R (R Z6864 u68 68) u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z609,Z4482,(R Z7646 u28 28),Z609⟩,⟨(R (R Z1473 u31 31) u61 61),Z5292,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u62 Z2354 62),(R Z6256 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,(R Z6990 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z778,(R (R (R Z4711 u56 56) u117 117) u120 120),(R (R Z7830 u52 52) u99 99),Z778⟩,⟨Z1743,(R (R Z5547 u93 93) u117 117),Z1743,Z1743⟩,⟨(R u121 Z2541 121),(R Z6552 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3677,Z7147,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3992 u76 76),(R Z7356 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z4922,Z1077,Z1077⟩,⟨Z1973,(R Z5734 u117 117),Z1973,Z1973⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6796 u28 28) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4330,(R Z7523 u28 28),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5034,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2162 u44 44),(R Z6008 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3207 126),Z6889,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z656,Z4532,(R (R Z7703 u31 31) u52 52),Z656⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5448,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2390 126),(R Z6324 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,Z7042,Z3471,Z3471⟩⟩,⟨⟨Z808,(R (R Z4747 u76 76) u117 117),Z808,Z808⟩,⟨Z1762,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1762,Z1762⟩,⟨Z2596,(R Z6652 u99 99),Z2596,Z2596⟩,⟨Z3742,(R Z7192 u28 28),Z3742,Z3742⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39768 ok39768)
