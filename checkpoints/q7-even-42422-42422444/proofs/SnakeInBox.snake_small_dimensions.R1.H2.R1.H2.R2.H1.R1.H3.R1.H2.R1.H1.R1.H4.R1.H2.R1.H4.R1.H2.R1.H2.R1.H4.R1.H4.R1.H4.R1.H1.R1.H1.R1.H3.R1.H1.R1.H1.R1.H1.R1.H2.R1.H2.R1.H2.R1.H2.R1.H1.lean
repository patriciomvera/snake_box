import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s33269 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119856096297012) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 8855355999663247949896) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 6493929528659879837704) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 7969759139746015428640) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 614411) (lf 16107266160) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 9150666041026793046100) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033081294923) (lf 891787499989942280) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856913457) (lf 891813892698193962) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 1103500665357533196) (lf 12953460881) (lf 12953460881)) (node (lf 1080977173958426768) (lf 7969903243938975268876) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 140204243271870) (lf 999906876395864132) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 18143888236557) (lf 1144030862041055284) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 1103486374122078256) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701915) (lf 6493992586751244533782) (lf 69825498701915) (lf 69825498701915)) (lf 3309887))) (node (node (node (lf 1204359) (lf 1035930178205564986) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 136352864600136) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 7453178234893030866952) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282160193960349040712) (lf 8191246169420499304480) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093893) (lf 1080989263955099748) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 139653278580836) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167988804) (lf 7010429357724455305228) (lf 5167988804) (lf 5167988804)) (node (lf 2023669) (lf 909828291610361904) (lf 2023669) (lf 2023669))) (node (node (lf 3556941829) (lf 9150449846254446313516) (lf 3556941829) (lf 3556941829)) (node (lf 29140413874196) (lf 1103466581167652886) (lf 29140413874196) (lf 29140413874196)) (node (lf 46734747664404) (lf 7969687075554907602964) (lf 46734747664404) (lf 46734747664404)) (lf 3293449)) (node (node (lf 720662262378037388) (lf 1144046255204073524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575583) (lf 1103503967247908926) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161129118) (lf 891813891356016662) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162463))) (node (node (node (lf 2483134469) (lf 13422911560) (lf 2483134469) (lf 2483134469)) (node (lf 1892519) (lf 9150620998433449492552) (lf 1892519) (lf 1892519)) (node (lf 12027736546106338197510) (lf 828753600028393480) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974509) (lf 999900283352629284) (lf 1974509) (lf 1974509))) (node (node (lf 1433745) (lf 837755296490618908) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 9150666049822886068324) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 6272586616372495335436) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 972885284000301124) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675913) (lf 139649520484396) (lf 1543675913) (lf 1543675913)) (node (lf 16577257623) (lf 1103473178908606496) (lf 16577257623) (lf 16577257623)) (node (lf 5973385289) (lf 7969786154746709934100) (lf 5973385289) (lf 5973385289)) (lf 3227927)) (node (node (lf 10805829787) (lf 123157785346106) (lf 10805829787) (lf 10805829787)) (node (lf 4362469408) (lf 134705073422430) (lf 4362469408) (lf 4362469408)) (node (lf 6913040483) (lf 7969903249436533407766) (lf 6913040483) (lf 6913040483)) (lf 774704907143184412))) (node (node (node (lf 73735) (lf 14228217940) (lf 73735) (lf 73735)) (node (lf 101166882275464) (lf 9150666036628746534988) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259986953) (lf 792708308187611144) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114734831) (lf 972878685722574886) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731785) (lf 8265042150715703230492) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605713) (lf 134702523547656) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174932173) (lf 7969759128750899150860) (lf 16174932173) (lf 16174932173)) (node (lf 1121531563521802424) (lf 130854232637544) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102815008792731) (lf 981894675969933364) (lf 102815008792731) (lf 102815008792731)) (node (lf 34088820228122) (lf 1103500666968145956) (lf 34088820228122) (lf 34088820228122)) (node (lf 1117015867454554312) (lf 8781541973183208931348) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3227943)) (node (node (lf 6509830161) (lf 9150503900445091135552) (lf 6509830161) (lf 6509830161)) (node (lf 4765294659) (lf 6272559592575707807752) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 7969786158045244817434) (lf 125909316706469) (lf 125909316706469)) (lf 11543830572)))) (node (node (node (node (lf 548871) (lf 126453166161972) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 8043735289215570313288) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 7305586267904576503816) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 891813892027105312) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 16644137080) (lf 1663115) (lf 1663115)) (node (lf 26391299309604) (lf 126458467762266) (lf 26391299309604) (lf 26391299309604)) (node (lf 12175256455500821782538) (lf 972852293282758664) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7584153648) (lf 7305766430581369323562) (lf 7584153648) (lf 7584153648))) (node (node (lf 14161191059) (lf 8855464061865049227292) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 1103472078591655956) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728595) (lf 5903633724897170210836) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 8781560015069509140550) (lf 3187075) (lf 3187075))) (node (node (lf 17594132414476) (lf 15435874356) (lf 17594132414476) (lf 17594132414476)) (node (lf 69823350956091) (lf 1103500667773452336) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424664121374) (lf 828753600967917590) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342661))) (node (node (node (lf 1335435) (lf 900825487919087680) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 8486484168583169130568) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182341) (lf 6125039683181291503624) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040960203) (lf 972865487422292000) (lf 16040960203) (lf 16040960203))) (node (node (lf 7526974222789667537028) (lf 1117019160485757030) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 136355548954736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980293) (lf 7969660049559096819724) (lf 13758980293) (lf 13758980293)) (node (lf 2023651) (lf 7305766433879904206896) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670547) (lf 8043681230626878980140) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416606359) (lf 1103475377260806166) (lf 12416606359) (lf 12416606359)) (node (lf 117112149942421) (lf 828750302298767380) (lf 117112149942421) (lf 117112149942421)) (lf 3244301)) (node (node (lf 846764701413179532) (lf 7527172404258653405242) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819325103) (lf 1103503967650562116) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018337) (lf 101165136936982) (lf 53332690018337) (lf 53332690018337)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 1026930675532202056) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 9372062992111659581512) (lf 11208532105) (lf 11208532105)) (node (lf 127007486173379) (lf 747672311913824264) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177957) (lf 7969885242734605287460) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695883) (lf 1035913683047710748) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 9372026979807314968678) (lf 11879702695) (lf 11879702695)) (node (lf 1695947) (lf 6051252709085342334988) (lf 1695947) (lf 1695947)) (node (lf 2040055) (lf 972886383511928902) (lf 2040055) (lf 2040055))) (node (node (lf 5972877321) (lf 9150611975841031946284) (lf 5972877321) (lf 5972877321)) (node (lf 1107986675349635222) (lf 1103489671583268896) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8120967257) (lf 972878684514615316) (lf 8120967257) (lf 8120967257)) (lf 3162395)) (node (node (lf 10671579287) (lf 9150593969139103825978) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 5682227753418909384712) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 972859989864153110) (lf 15369789603) (lf 15369789603)) (lf 954848892238331932))) (node (node (node (lf 1122439) (lf 1080980467862077524) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 125358553464916) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745161) (lf 972878683709308936) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058031) (lf 7969849215037097885734) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805715085) (lf 9150485866255372320796) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 1103492968507588616) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101173961) (lf 792710507210866700) (lf 15101173961) (lf 15101173961)) (node (lf 1941693) (lf 8781541996272953114686) (lf 1941693) (lf 1941693))) (node (node (lf 120409073885339) (lf 1080973869248479284) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399583387) (lf 1103489671985922086) (lf 103916399583387) (lf 103916399583387)) (node (lf 51683154083866) (lf 972858890352525332) (lf 51683154083866) (lf 51683154083866)) (lf 3162411)) (node (node (lf 106113677910173) (lf 136352327729216) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713411) (lf 7231790284410349322248) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 882790196339834906) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1035922481355735084)))) (node (node (node (node (lf 286739) (lf 139647305891892) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 8855392028460266979400) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 675614717875765256) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642343) (lf 101165808025632) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 1026940571136852058) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 125359358771296) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980291) (lf 5534689831825006821388) (lf 13758980291) (lf 13758980291)) (node (lf 132507124990128) (lf 7453376411968333201450) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12013756563) (lf 9150666010240467468316) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 134702523645972) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 7305586274501646270484) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 999907975907491910) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638235) (lf 1117015860944044084) (lf 103914654638235) (lf 103914654638235)) (node (lf 11732417495893935505438) (lf 134703463465030) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025195679) (lf 7305676347593705472022) (lf 123710025195679) (lf 123710025195679)) (lf 3260743))) (node (node (node (lf 1597603) (lf 1035933476472012864) (lf 1597603) (lf 1597603)) (node (lf 1324083581831888902) (lf 8855446071655795523656) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8412670170696942895236) (lf 7305631303900850290696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040878251) (lf 828755800930730020) (lf 16040878251) (lf 16040878251))) (node (node (lf 253969) (lf 1144050653854679160) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 9150612004428334268512) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 5903633720499123699724) (lf 15906480325) (lf 15906480325)) (node (lf 1859763) (lf 7969885249331675054128) (lf 1859763) (lf 1859763))) (node (node (lf 116558232961156) (lf 9371846803936382615596) (lf 116558232961156) (lf 116558232961156)) (node (lf 12416508055) (lf 1103489670912180246) (lf 12416508055) (lf 12416508055)) (node (lf 9002984002601856041108) (lf 7969714097152671875092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211535)) (node (node (lf 4228128799) (lf 8486403096093294919738) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866527) (lf 134703462809670) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332622901280) (lf 7453367393773962166294) (lf 53332622901280) (lf 53332622901280)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 1080973871060746312) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 123158993305676) (lf 12416589989) (lf 12416589989)) (node (lf 1035941177416278150) (lf 7453250292487068925960) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906676909) (lf 828755801064947750) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 7379535384781250838556) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1103463281693196296) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 7969714092754625363980) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 972888582535184458) (lf 2039929) (lf 2039929))) (node (node (lf 5972959241) (lf 900822184887795764) (lf 5972959241) (lf 5972959241)) (node (lf 16711688377) (lf 1103503965234642976) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930389) (lf 7305766418486741418004) (lf 136904298930389) (lf 136904298930389)) (lf 3293467)) (node (node (lf 14966579351) (lf 109964048269376) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 7231754255613330292744) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859779) (lf 7305631313796454940698) (lf 1859779) (lf 1859779)) (lf 1035913685262712860))) (node (node (node (lf 1122313) (lf 14630871130) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 139652204838996) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512009) (lf 7305793433487435923464) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 7969903258232626429990) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456905) (lf 8412670146501176623132) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 1103463281961631756) (lf 12953460911) (lf 12953460911)) (node (lf 15101173905) (lf 999900281742016524) (lf 15101173905) (lf 15101173905)) (node (lf 69826908110942) (lf 7453376426261984362564) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 120409073868947) (lf 1117004865827602484) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844155546) (lf 1103512761730449446) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 828750302432985110) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 123705863938193) (lf 9150666030031676768320) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161600707) (lf 8191020976244990836744) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 972862188887408666) (lf 61029942616135) (lf 61029942616135)) (lf 1116987274916986924)))) (node (node (node (node (lf 1138821) (lf 12483354682) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 6272586614173472079880) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454227529) (lf 8191237162221244547104) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95118293082253) (lf 1035951068926492768) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059277) (lf 139653010145376) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504387) (lf 6124985642184786214924) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 972870984980430890) (lf 811091) (lf 811091))) (node (node (lf 3556941843) (lf 1116987273641361452) (lf 3556941843) (lf 3556941843)) (node (lf 12550824099) (lf 1103492969312894996) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 675621314945531924) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 972888577166475338) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 1080990361923141684) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405487) (lf 134706147819630) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202699612319) (lf 7453277321781414592534) (lf 140202699612319) (lf 140202699612319)) (lf 3195211))) (node (node (node (lf 1409359877) (lf 1116998270033264704) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 8855464086054305038408) (lf 1368227) (lf 1368227)) (node (lf 12027628456416746422278) (lf 720650714149552136) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857723248810) (lf 792723701350400036) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 81605370723245044590002182) (lf 94568469331996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 9372063005305799114848) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 7305586270103599759372) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007269) (lf 8781623053369664536624) (lf 2007269) (lf 2007269))) (node (node (lf 1252017190627065862) (lf 119858310889516) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819259543) (lf 134700241584150) (lf 12819259543) (lf 12819259543)) (node (lf 53332287332425) (lf 7010501419716539875348) (lf 53332287332425) (lf 53332287332425)) (lf 3326223)) (node (node (lf 6375596059) (lf 8855355991966666555450) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 1103512764146368586) (lf 1581121) (lf 1581121)) (node (lf 15101321377) (lf 7969885235038023893014) (lf 15101321377) (lf 15101321377)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 954875280248963148) (lf 13221666949) (lf 13221666949)) (node (lf 828759099600830600) (lf 8855464088253328293964) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259987013) (lf 828759097586614280) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503521126143398363182) (lf 855785095410728998) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187857) (lf 7527172387765978988572) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1103472077786349576) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 828753600296828940) (lf 16040714439) (lf 16040714439)) (node (lf 8121024600) (lf 118759604682840) (lf 8121024600) (lf 8121024600))) (node (node (lf 85231410240267290920763402) (lf 1116998268757737524) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115739) (lf 134702523777060) (lf 34638576115739) (lf 34638576115739)) (node (lf 123159866671304) (lf 7453376399873705295892) (lf 123159866671304) (lf 123159866671304)) (lf 3277089)) (node (node (lf 4362346525) (lf 9150485886046581620800) (lf 4362346525) (lf 4362346525)) (node (lf 869299194305052832) (lf 5534689829625983565832) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 57181383442500) (lf 7969759136447480545306) (lf 57181383442500) (lf 57181383442500)) (lf 94567328546860))) (node (node (node (lf 900799099506311300) (lf 15301959780) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550791339) (lf 8855464092651374805076) (lf 12550791339) (lf 12550791339)) (node (lf 119310502109321) (lf 8781532959386884407304) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773452495) (lf 7305703380186586021930) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1450129) (lf 9371900838335818137628) (lf 1450129) (lf 1450129)) (node (lf 11879686289) (lf 1103478675124649996) (lf 11879686289) (lf 11879686289)) (node (lf 16174882961) (lf 7969876222341210996748) (lf 16174882961) (lf 16174882961)) (node (lf 140204310388927) (lf 909834883848290372) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8043618171440365453450) (lf 1026937269984591924) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 1103490771766001706) (lf 12685107373) (lf 12685107373)) (node (lf 122060489179290) (lf 7969714098252183502870) (lf 122060489179290) (lf 122060489179290)) (lf 3309873)) (node (node (lf 1008894837821505680) (lf 8043699260418551283784) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8338874188302428700867) (lf 5903633718300100444168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 7305658338692754096160) (lf 131407143526599) (lf 131407143526599)) (lf 109960491499572))))) (node (node (node (node (node (lf 155653) (lf 123154631229492) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 9150503904843137646664) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 828744803935240200) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071983720075411622) (lf 7305703374689027883040) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155211) (lf 16643981319) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 9372062998708729348180) (lf 26941055131661) (lf 26941055131661)) (node (lf 50032947060803) (lf 7969903241739952013320) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584202856) (lf 972878685991010346) (lf 7584202856) (lf 7584202856))) (node (node (lf 10134659219) (lf 9150566931048665137180) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 134699570495500) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069697327248) (lf 8191327223218675843084) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 140204243140798) (lf 7969903275824812474438) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 15944730714125) (lf 14630469684) (lf 15944730714125) (lf 15944730714125)) (node (lf 864795044787617948) (lf 1103489672657010736) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 69825498701903) (lf 7305649325995941199894) (lf 69825498701903) (lf 69825498701903)) (lf 3350935))) (node (node (node (lf 1335431) (lf 1080966174479351866) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 139651399532616) (lf 15369281699) (lf 15369281699)) (node (lf 125908377247941) (lf 7969687068957837836296) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196226605860044872) (lf 891800694129475616) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112711552835717) (lf 1117018060974129252) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 131956831289446) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167988748) (lf 7231790286609372577804) (lf 5167988748) (lf 5167988748)) (node (lf 2007267) (lf 972878686393663536) (lf 2007267) (lf 2007267))) (node (node (lf 5704687637) (lf 7527172396562072010796) (lf 5704687637) (lf 5704687637)) (node (lf 3557064724) (lf 1103469879702585366) (lf 3557064724) (lf 3557064724)) (node (lf 48384216432660) (lf 8191048004439824875540) (lf 48384216432660) (lf 48384216432660)) (lf 3326217)) (node (node (lf 846764701413228692) (lf 1144050653250650164) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 17114341567) (lf 134702925938750) (lf 17114341567) (lf 17114341567)) (node (lf 1144037465621381278) (lf 909828289865531414) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3277151))) (node (node (node (lf 4630618117) (lf 981894679258415176) (lf 4630618117) (lf 4630618117)) (node (lf 15503515811) (lf 9371981927318366765128) (lf 15503515811) (lf 15503515811)) (node (lf 113812943986883) (lf 7231871349203642138632) (lf 113812943986883) (lf 113812943986883)) (node (lf 1941733) (lf 101166076461092) (lf 1941733) (lf 1941733))) (node (node (lf 1695889) (lf 900805692213329948) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 9372026978707803340900) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 828747003226963980) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 999906881764573252) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972877333) (lf 8486511174787770613804) (lf 5972877333) (lf 5972877333)) (node (lf 855785096216887446) (lf 1103478676466827296) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8120901717) (lf 855785094202769428) (lf 8120901717) (lf 8120901717)) (lf 3277079)) (node (node (lf 10805829783) (lf 125356808634426) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421881) (lf 134706147213416) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 8191264178321450680342) (lf 15504023779) (lf 15504023779)) (lf 85770967089180))) (node (node (node (lf 188423) (lf 1026937272333533268) (lf 188423) (lf 188423)) (node (lf 101166882259080) (lf 9372062994310682837068) (lf 101166882259080) (lf 101166882259080)) (node (lf 57730333745221) (lf 882806691161735176) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194319) (lf 999900283486847014) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473609) (lf 8412616103305648078876) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 1103486371437723656) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101190345) (lf 765688909446594572) (lf 15101190345) (lf 15101190345)) (node (lf 136905573990584) (lf 882809987549134910) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 120407194837147) (lf 1008916274136809524) (lf 120407194837147) (lf 120407194837147)) (node (lf 32438948806682) (lf 134701181108260) (lf 32438948806682) (lf 32438948806682)) (node (lf 1794139) (lf 7969903248337021779988) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 6510092321) (lf 9150539929242110165056) (lf 6510092321) (lf 6510092321)) (node (lf 5033730115) (lf 6493920521460625080328) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 891813891624452122) (lf 130307497435301) (lf 130307497435301)) (lf 981879286095626284)))) (node (node (node (node (lf 155659) (lf 131950724382772) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 8265096218100487585864) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 7453160220494521352200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 909828290536620064) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155085) (lf 17046757502) (lf 1155085) (lf 1155085)) (node (lf 24741830492172) (lf 131956025983066) (lf 24741830492172) (lf 24741830492172)) (node (lf 12175256455500754599946) (lf 8781623031379431981064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194349) (lf 7969849217236121141290) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403111059) (lf 9150611967044938924060) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1103473178103300116) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 6124994653782087483412) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 8191327255104513048646) (lf 3195139) (lf 3195139))) (node (node (lf 17594132365324) (lf 16107044916) (lf 17594132365324) (lf 17594132365324)) (node (lf 69823350956079) (lf 1103503966308384816) (lf 69823350956079) (lf 69823350956079)) (node (lf 12913288357932668928030) (lf 7969741119849947774998) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162439))) (node (node (node (lf 1597579) (lf 954868683447631936) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 8855419050058031251528) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 6493974564656153624584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960171) (lf 8781623044573571514400) (lf 16040960171) (lf 16040960171))) (node (node (lf 7527046280383705464964) (lf 1144040758250029158) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 139654083887216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906480331) (lf 8191020978444014092300) (lf 15906480331) (lf 15906480331)) (node (lf 2023635) (lf 7969849220534656024624) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670533) (lf 8265042159511796252716) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819308711) (lf 1103478675795738646) (lf 12819308711) (lf 12819308711)) (node (lf 119311307415701) (lf 7231844334202947633172) (lf 119311307415701) (lf 119311307415701)) (lf 3260685)) (node (node (lf 1302559) (lf 7822320309438543102010) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 134703328591940) (lf 12819325087) (lf 12819325087)) (node (lf 6510329944) (lf 7969849206241004863510) (lf 6510329944) (lf 6510329944)) (lf 3342697))) (node (node (node (lf 10000343173) (lf 1035937874518523976) (lf 10000343173) (lf 10000343173)) (node (lf 12416589991) (lf 116561923440716) (lf 12416589991) (lf 12416589991)) (node (lf 927851487757353094) (lf 828755799051681800) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175177933) (lf 8781541981979301953572) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302663) (lf 1080949679992504348) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 9372063008604333998182) (lf 12819243183) (lf 12819243183)) (node (lf 1695943) (lf 828750301761896460) (lf 1695943) (lf 1695943)) (node (lf 17114783975) (lf 999907981276201030) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214764553) (lf 9150620983040286703660) (lf 2214764553) (lf 2214764553)) (node (lf 1107989974287171734) (lf 1103490771094913056) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8120901705) (lf 999900282278887444) (lf 8120901705) (lf 8120901705)) (lf 3195163)) (node (node (lf 12819095707) (lf 9150666026733141884986) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 5903588682303826657288) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892579) (lf 8781623039076013375510) (lf 1892579) (lf 1892579)) (lf 10470088732))) (node (node (node (lf 1237127) (lf 1117009264881107028) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 126458065109076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512069) (lf 999900281473581064) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735759) (lf 7453376409769309945894) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879456909) (lf 7822338307344378200092) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333661712) (lf 1103500665089097736) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16174915785) (lf 882806691430170636) (lf 16174915785) (lf 16174915785)) (node (lf 16376496316) (lf 7969903271426765963326) (lf 16376496316) (lf 16376496316))) (node (node (lf 102815008776339) (lf 1117002666804314164) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 1103490771497566246) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033282596890) (lf 8781623037976501747732) (lf 50033282596890) (lf 50033282596890)) (lf 3195179)) (node (node (lf 123705863954589) (lf 9150593972437638709312) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 7305577260705321746440) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 7453376403172240179226) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1080958477897957420)))) (node (node (node (node (lf 548899) (lf 900822189115768890) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 9150539933640156676168) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 8781325793804024987656) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243913) (lf 7305766425083811184672) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000833945388945089052676) (lf 1080983766665396314) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 126458870415456) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698520779) (lf 5682263784414951669772) (lf 14698520779) (lf 14698520779)) (node (lf 974947) (lf 7969885246033140170794) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 9372062967922403770396) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 1103486372243030036) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 7453160227091591118868) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 8781650087062056714310) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 1035953265466703924) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719620923834398) (lf 134703731900490) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202833862863) (lf 7453250300183650320406) (lf 140202833862863) (lf 140202833862863)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 1035933476740448320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 9150593976835685220424) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 7453205256490795139080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040681643) (lf 7969759141945038684196) (lf 16040681643) (lf 16040681643))) (node (node (lf 647185) (lf 774704901304713244) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 9150621011627589025888) (lf 3288719403) (lf 3288719403)) (node (lf 13758931085) (lf 6051207673089068548108) (lf 13758931085) (lf 13758931085)) (node (lf 1728691) (lf 8781541988576371720240) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 112161729380396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577405095) (lf 1103490770423824406) (lf 16577405095) (lf 16577405095)) (node (lf 1098995421161226388) (lf 720657311219318804) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244303)) (node (node (lf 6375612447) (lf 8855337977568157040698) (lf 6375612447) (lf 6375612447)) (node (lf 17114325167) (lf 1103512763877933126) (lf 17114325167) (lf 17114325167)) (node (lf 6510280736) (lf 8191237156723686408214) (lf 6510280736) (lf 6510280736)) (lf 3309935))) (node (node (node (lf 11074117765) (lf 1117002667811340360) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 136353133035596) (lf 11879620745) (lf 11879620745)) (node (lf 1035941177349128326) (lf 7969759126551875895304) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 828759099599880230) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 9150422815860589019164) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1103464381204840456) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 8191075021639542636556) (lf 14966972619) (lf 14966972619)) (node (lf 66528373178456) (lf 111063023288394) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1269787) (lf 1116994970222805044) (lf 1269787) (lf 1269787)) (node (lf 2039993) (lf 134700912672800) (lf 2039993) (lf 2039993)) (node (lf 136903762026697) (lf 855765300040679444) (lf 136903762026697) (lf 136903762026697)) (lf 3178785)) (node (node (lf 14966841503) (lf 8265042170506912530496) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 7305541231908302716936) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859747) (lf 7969714100451206758426) (lf 1859747) (lf 1859747)) (lf 1035913685531148316))) (node (node (node (lf 9740205138888510980100) (lf 15033491552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 9150593983432754987092) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 7969876220142187741192) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911023) (lf 972868785957175334) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187977) (lf 8486457122796149047324) (lf 1187977) (lf 1187977)) (node (lf 16174686383) (lf 1103464381473275916) (lf 16174686383) (lf 16174686383)) (node (lf 16174915729) (lf 101164465848332) (lf 16174915729) (lf 16174915729)) (node (lf 69826908110910) (lf 7969885260326791331908) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 6862900449933387776138) (lf 1144026463994478644) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 1103478677137915946) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410684874907) (lf 7231844335302459260950) (lf 120410684874907) (lf 120410684874907)) (lf 3211569)) (node (node (lf 123708011454621) (lf 9372062987713613070400) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235342531) (lf 666607518621007880) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 7969732118148251156512) (lf 61029942616103) (lf 61029942616103)) (lf 102263909990452)))) (node (node (node (node (lf 1204357) (lf 981886982677020730) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 125357748158536) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 828747002958528520) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 882793494874718240) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112710479126669) (lf 1080987065200279648) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 6272559594774731063308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 8781623050071129653290) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 7379535393577343860780) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 1103503964429336596) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 6051225691885624573972) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 8781623067663315697738) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 1117019159478976564) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691405471) (lf 1103489673596534846) (lf 106115691405471) (lf 106115691405471)) (node (lf 1144037465621479630) (lf 7969786155846221561878) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260747))) (node (node (node (lf 2483101701) (lf 918844284206678088) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 9150611991234194735176) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 828752500516749320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857723052202) (lf 882806693040783396) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1187979) (lf 8412490002516081475612) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 8855473108646722584676) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 7453160222693544607756) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 909831590682116158) (lf 2007253) (lf 2007253))) (node (node (lf 10671546515) (lf 125355869110316) (lf 10671546515) (lf 10671546515)) (node (lf 12013854871) (lf 1103512760656707606) (lf 12013854871) (lf 12013854871)) (node (lf 66526963769429) (lf 828753600833699860) (lf 66526963769429) (lf 66526963769429)) (lf 3227925)) (node (node (lf 4228112407) (lf 9150503897146556252218) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1103503968992739416) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101272225) (lf 8191246163922941165590) (lf 15101272225) (lf 15101272225)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 1026932874287022156) (lf 13221798021) (lf 13221798021)) (node (lf 101166882275492) (lf 9150611993433217990732) (lf 101166882275492) (lf 101166882275492)) (node (lf 40136939708425) (lf 7231916385199915925512) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332299202606) (lf 882806693175001126) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1140957193) (lf 7822320292945868685340) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 1103473177297993736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845519) (lf 7969741114352389636108) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437720) (lf 1071975470918910040) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85232590831888008332066826) (lf 918844280247222324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 1103489671851704356) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007636) (lf 7969885233938512265236) (lf 136354476007636) (lf 136354476007636)) (lf 3195173)) (node (node (lf 6509830173) (lf 9371846814931498893376) (lf 6509830173) (lf 6509830173)) (node (lf 869299194036617376) (lf 5682263782215928414216) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57181383442468) (lf 765696606027989018) (lf 57181383442468) (lf 57181383442468)) (lf 837764098019508268))) (node (node (node (lf 106507) (lf 15436144742) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 9150611997831264501844) (lf 12550758563) (lf 12550758563)) (node (lf 14564270217) (lf 7453376393276635529224) (lf 14564270217) (lf 14564270217)) (node (lf 140203773452463) (lf 7969786166841337839658) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 119857237147676) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 134702523580428) (lf 16174686381) (lf 16174686381)) (node (lf 16175079569) (lf 7453376395475658784780) (lf 16175079569) (lf 16175079569)) (node (lf 140204310257855) (lf 8191327254005001420868) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8043618172539877081226) (lf 1035944469373550644) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 1103500667370799146) (lf 12685107357) (lf 12685107357)) (node (lf 120410617757850) (lf 8191075027137100775446) (lf 120410617757850) (lf 120410617757850)) (lf 3162431)) (node (node (lf 1008911880453079196) (lf 8265060189303468556360) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613893) (lf 6051207670890045292552) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 7969741125347505913888) (lf 135805726941383) (lf 135805726941383)) (lf 116557292929076))))) (node (node (node (node (node (lf 286725) (lf 125353654517812) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 9371864833728054919240) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 7010438362724686807048) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108012517094375590) (lf 7969786161343779700768) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1269899) (lf 16644104312) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 123159932829786) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 8191264170624869285896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129789796400) (lf 999900283755282474) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 10403094675) (lf 9150593952646429409308) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 1103464382010146836) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069697294480) (lf 972854492306014220) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 140203706269886) (lf 8191264204709729747014) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143888187405) (lf 15033172020) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1103490772168654896) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 7453223278585886048278) (lf 69825364451407) (lf 69825364451407)) (lf 3178821))) (node (node (node (lf 1597575) (lf 1116994971229945914) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 8265123239698251857992) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 8191047997842755108872) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196226605860028488) (lf 8781541979780278698016) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 112711552966797) (lf 1117018061242564708) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 136354877866086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336164282380) (lf 7305577262904345001996) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007251) (lf 999900284157935664) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 7822320301741961707564) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308723) (lf 1103472078725873686) (lf 12819308723) (lf 12819308723)) (node (lf 119311307530437) (lf 693635713455046676) (lf 119311307530437) (lf 119311307530437)) (lf 3178765)) (node (node (lf 846764701413228684) (lf 7379562422871689527354) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 140200686117039) (lf 1103490773510832196) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144036915530023070) (lf 972878684648833046) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 1026930675263766600) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 9150666034429723279432) (lf 11879637157) (lf 11879637157)) (node (lf 127007083520195) (lf 7305658325498614562824) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941709) (lf 7305766427282834440228) (lf 1941709) (lf 1941709))) (node (node (lf 1302667) (lf 918820090991247388) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 9372063007504822370404) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 7453178237092054122508) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 107764488405060) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214780937) (lf 9150593961442522431532) (lf 2214780937) (lf 2214780937)) (node (lf 1107989974287270054) (lf 134702523744288) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769417) (lf 891813891221798932) (lf 66526963769417) (lf 66526963769417)) (lf 3293463)) (node (node (lf 12819112095) (lf 131953878499386) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421873) (lf 5460866824533992112136) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876195) (lf 909809595080851478) (lf 1876195) (lf 1876195)) (lf 85771235524636))) (node (node (node (lf 319495) (lf 1026937272601968724) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 891813890416492552) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194287) (lf 101166210678822) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288604689) (lf 8486403079600620503068) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 1103489669972656136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174932169) (lf 828759097855049740) (lf 16174932169) (lf 16174932169)) (node (lf 2007277) (lf 7453376422963449479230) (lf 2007277) (lf 2007277))) (node (node (lf 102814874558611) (lf 1026930672914726964) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559979) (lf 1103478676869480486) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909840411) (lf 909808495569223700) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 53330676293649) (lf 125357211287616) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 828743704423596040) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 972878684917268506) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1008900883859898412)))) (node (node (node (node (lf 286731) (lf 136348502523956) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 8412670170690432434248) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 7969669054559328321544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 972878685319921696) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42333143965709) (lf 17046683659) (lf 42333143965709) (lf 42333143965709)) (node (lf 26391299260428) (lf 136354072559706) (lf 26391299260428) (lf 26391299260428)) (node (lf 13893214411) (lf 999873891047030792) (lf 13893214411) (lf 13893214411)) (node (lf 16175194289) (lf 7969876238833885413418) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013723795) (lf 9150620974244193681436) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 1103475377126588436) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 6493929535256949604372) (lf 14698586323) (lf 14698586323)) (node (lf 3219847) (lf 972886378143219782) (lf 3219847) (lf 3219847))) (node (node (lf 88521223397525) (lf 16643981364) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956063) (lf 134701986414640) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195727) (lf 8781397859094644441110) (lf 123710025195727) (lf 123710025195727)) (lf 3211591))) (node (node (node (lf 1335443) (lf 12886007872) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 9150566955237920948296) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 828750301493461000) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906463915) (lf 999887085186564128) (lf 15906463915) (lf 15906463915))) (node (node (lf 7527046286980976582794) (lf 1117024658043895920) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 139654620758136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980237) (lf 666609717644263436) (lf 13758980237) (lf 13758980237)) (node (lf 2023603) (lf 7969876242132420296752) (lf 2023603) (lf 2023603))) (node (node (lf 85771907383428) (lf 8486403088396713525292) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819308695) (lf 134702523662358) (lf 12819308695) (lf 12819308695)) (node (lf 1098997070630109380) (lf 7305631310497920057364) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293453)) (node (node (lf 2214846491) (lf 109963645616186) (lf 2214846491) (lf 2214846491)) (node (lf 17114325179) (lf 1103492972668338246) (lf 17114325179) (lf 17114325179)) (node (lf 53332622901280) (lf 855766399552307222) (lf 53332622901280) (lf 53332622901280)) (lf 3244399))) (node (node (node (lf 11074084997) (lf 1035937874786959432) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 8486457149184428113996) (lf 11879637129) (lf 11879637129)) (node (lf 8486430125394151096454) (lf 7231889363602151653384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 7969903257133114802212) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 1116978477548339228) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 9372063014101892137072) (lf 16040468655) (lf 16040468655)) (node (lf 1827023) (lf 7231844329804901122060) (lf 1827023) (lf 1827023)) (node (lf 2089207) (lf 108864000032838) (lf 2089207) (lf 2089207))) (node (node (lf 5972959253) (lf 9150666019036560490540) (lf 5972959253) (lf 5972959253)) (node (lf 1107989973884518550) (lf 1103492970118201376) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691900407449987481672) (lf 101165002719252) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3244315)) (node (node (lf 14966579355) (lf 9372062984415078187066) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 6272523563778688778248) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 6051252716781923729434) (lf 15504007363) (lf 15504007363)) (lf 10470121500))) (node (node (node (lf 1368199) (lf 1144030862645379156) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 131955623329876) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119310502125765) (lf 101164197412872) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203907735727) (lf 7969885243834116915238) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187981) (lf 9150503880653881835548) (lf 1187981) (lf 1187981)) (node (lf 11879702701) (lf 134699302060040) (lf 11879702701) (lf 11879702701)) (node (lf 13758963857) (lf 891813890684928012) (lf 13758963857) (lf 13758963857)) (node (lf 2089087) (lf 8191327250706466537534) (lf 2089087) (lf 2089087))) (node (node (lf 120407194820755) (lf 1144024264971190324) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221098) (lf 1103500667102363686) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066955) (lf 999880488116797460) (lf 122610245066955) (lf 122610245066955)) (lf 3260715)) (node (node (lf 123708011454623) (lf 9150611986836148224064) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 7453151213295266594824) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 7969885237237047148570) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1116987273641295879)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900822189384204346) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 9371900862525073948744) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 5903651732698609958920) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755017) (lf 7969849211738563002400) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 1026943869671735392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 131956428636256) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 5903624713299868942348) (lf 13893198019) (lf 13893198019)) (node (lf 974931) (lf 8781541985277836836906) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 900814488306352172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1103489670777962516) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 7969669061156398088212) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 1071965570348154950) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 1080989262411497524) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732696719070832476190) (lf 134704671424600) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202833862815) (lf 7969759134248457289750) (lf 140202833862815) (lf 140202833862815)) (lf 3342663))) (node (node (node (lf 1089541) (lf 1080969473014235200) (lf 1089541) (lf 1089541)) (node (lf 1324114368157466630) (lf 9371954905720602493000) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8412670172896167501956) (lf 7969714090555602108424) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15235375275) (lf 765702103586127908) (lf 15235375275) (lf 15235375275))) (node (node (lf 647199) (lf 7527046286976412385308) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 9371981940512506298464) (lf 3288719399) (lf 3288719399)) (node (lf 15906480269) (lf 6272568601973985820684) (lf 15906480269) (lf 15906480269)) (node (lf 1108019663920054450) (lf 7969903263730184568880) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 116558702747780) (lf 116559775957036) (lf 116558702747780) (lf 116558702747780)) (node (lf 16577405079) (lf 1103492969447112726) (lf 16577405079) (lf 16577405079)) (node (lf 1098997070629994644) (lf 6272631656766815633428) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3260687)) (node (node (lf 2080595991) (lf 9150485882748046737466) (lf 2080595991) (lf 2080595991)) (node (lf 17114325151) (lf 1103500669518282826) (lf 17114325151) (lf 17114325151)) (node (lf 15101321433) (lf 882787997316579350) (lf 15101321433) (lf 15101321433)) (lf 3342703))) (node (node (node (lf 13221601413) (lf 1117002668079775816) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 9150593979034708475980) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 8191120055436793167880) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 7305703377987562766374) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 7379562406379015110684) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1103466580228128776) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 7969732107153134878732) (lf 16040714443) (lf 16040714443)) (node (lf 8121139304) (lf 1071967774337515594) (lf 8121139304) (lf 8121139304))) (node (node (lf 50031738724379) (lf 900825483422728244) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 1103475378200330276) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930377) (lf 7305793440084505690132) (lf 136904298930377) (lf 136904298930377)) (lf 3211553)) (node (node (lf 8191210140627843104918) (lf 8412616123096857378880) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305118384) (lf 7969624018563054534664) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 8191075029336124031002) (lf 1876069) (lf 1876069)) (lf 1080949681804935196))) (node (node (node (lf 13490004101) (lf 15033524320) (lf 13490004101) (lf 13490004101)) (node (lf 11611234467) (lf 9371954912317672259668) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 8191237149027105013768) (lf 14564270277) (lf 14564270277)) (node (lf 17114718415) (lf 8781623047872106397734) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587985) (lf 8855392004271011168284) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607919) (lf 1103472078054785036) (lf 132504104607919) (lf 132504104607919)) (node (lf 16175079625) (lf 7305766414088694906892) (lf 16175079625) (lf 16175079625)) (node (lf 69826907979838) (lf 891820485338775620) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 8043492070650799079562) (lf 14227767348) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 134702523826218) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489244874) (lf 7305631311597431685142) (lf 122060489244874) (lf 122060489244874)) (lf 3244337)) (node (node (lf 123708011454609) (lf 7822338331533634011208) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 8781316786604770230280) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 8191093047033168429088) (lf 57731273252903) (lf 57731273252903)) (lf 105562444922932)))) (node (node (node (node (lf 1335429) (lf 1008908580441292858) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 126457259802696) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 7010456377123196321800) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 7453376406470775062560) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552868493) (lf 1117015861950873696) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 131956697071716) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 6493920523659648335884) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 882806693846089776) (lf 679987) (lf 679987))) (node (node (lf 3557007381) (lf 9150422824656682041388) (lf 3557007381) (lf 3557007381)) (node (lf 3557179428) (lf 134700107366420) (lf 3557179428) (lf 3557179428)) (node (lf 48384216547396) (lf 828747003763834900) (lf 48384216547396) (lf 48384216547396)) (node (lf 3211529) (lf 999917871512141912) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638221) (lf 1144040757645852724) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200686117051) (lf 1103492972131467326) (lf 140200686117051) (lf 140200686117051)) (node (lf 1008928926708908190) (lf 792716004769005590) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 954873081494143048) (lf 4630585349) (lf 4630585349)) (node (lf 1433767) (lf 9371972920119112007752) (lf 1433767) (lf 1433767)) (node (lf 12027736542807803314182) (lf 7969732104954111623176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 129757540335786) (lf 891813892295540772) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1187975) (lf 8486276978811053899804) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 9150621013826612281444) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 7969669056758351577100) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 972881985465417790) (lf 2023543) (lf 2023543))) (node (node (lf 86871553228934) (lf 131952938975276) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819161239) (lf 1103489671180615706) (lf 12819161239) (lf 12819161239)) (node (lf 6510288981) (lf 828755799856988180) (lf 6510288981) (lf 6510288981)) (lf 3162391)) (node (node (lf 6375596055) (lf 9150539925943575281722) (lf 6375596055) (lf 6375596055)) (node (lf 4362584112) (lf 134704670769240) (lf 4362584112) (lf 4362584112)) (node (lf 123709958062240) (lf 891795196571336726) (lf 123709958062240) (lf 123709958062240)) (lf 126452897726475))) (node (node (node (lf 7231862348606289805445) (lf 1080976070084001868) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96768164659336) (lf 8855473095452583051340) (lf 96768164659336) (lf 96768164659336)) (node (lf 57730333745223) (lf 7305703361494888349704) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503584176538181550126) (lf 891813892429758502) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214731789) (lf 109961632350236) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1103475376321282056) (lf 1450033) (lf 1450033)) (node (lf 13893214409) (lf 828755799320117260) (lf 13893214409) (lf 13893214409)) (node (lf 136905708437688) (lf 122058139566174) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85232590957989897477251082) (lf 954873077803057204) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34088820293674) (lf 1103490771363348516) (lf 34088820293674) (lf 34088820293674)) (node (lf 136354006204616) (lf 8191246162823429537812) (lf 136354006204616) (lf 136354006204616)) (lf 3162407)) (node (node (lf 53328528777233) (lf 7822338327135587500096) (lf 53328528777233) (lf 53328528777233)) (node (lf 869298094524989600) (lf 5903624711100845686792) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 55531914428452) (lf 828759098794573850) (lf 55531914428452) (lf 55531914428452)) (lf 900814492802809900))) (node (node (node (lf 221195) (lf 15435874315) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 8855473099850629562452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 972888033719779464) (lf 7969885227341442498568) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9372026984762097385646) (lf 792726999885283370) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 1103490769752735756) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069697327304) (lf 7969885229540465754124) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 140203773386943) (lf 972885278631592004) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1286173) (lf 1080980466318344244) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 134701583761450) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 720658410730946582) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 1008911880453079184) (lf 8412634141893413404744) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 42336097181763) (lf 6124994647185017716744) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407143297191) (lf 8191102054232423186464) (lf 131407143297191) (lf 131407143297191)) (lf 116557561364532))))) (node (node (node (node (node (lf 548869) (lf 126452897726516) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 116561655005256) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150469) (lf 7231799291609604079624) (lf 55530505150469) (lf 55530505150469)) (node (lf 1108016365720617126) (lf 882806692772347936) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1400971) (lf 16643981323) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 125358956118106) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175202411205714526218) (lf 8191327221019652587528) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7584202800) (lf 101166479114282) (lf 7584202800) (lf 7584202800))) (node (node (lf 12013707411) (lf 8486529180390187106332) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 1103469879568367636) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069563076752) (lf 8781623033578455236620) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1148553160883421374) (lf 909835983359918150) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 17594132414484) (lf 15301640244) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356244511) (lf 1103492971191943216) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756454942) (lf 7969732112650693017622) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195205))) (node (node (node (lf 1204363) (lf 1116994971498381370) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 8412697192288196706376) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311429) (lf 693629116385280008) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040960227) (lf 7969903254934091546656) (lf 16040960227) (lf 16040960227))) (node (node (lf 6346382602072256233604) (lf 1144039659006836836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 139653412798566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167939596) (lf 7453151215494289850380) (lf 5167939596) (lf 5167939596)) (node (lf 2007219) (lf 101166881767472) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371454885892) (lf 109962706092076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416606375) (lf 1103473178237517846) (lf 12416606375) (lf 12416606375)) (node (lf 119311307530389) (lf 6051252713483388846100) (lf 119311307530389) (lf 119311307530389)) (lf 3195149)) (node (node (lf 846763051944411276) (lf 9150449853951027707962) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140200686117023) (lf 1103500669115629636) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 999900282413105174) (lf 1843297) (lf 1843297)) (lf 3342687))) (node (node (node (lf 4630814725) (lf 1026930672914726923) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 9372026963314640552008) (lf 12416508069) (lf 12416508069)) (node (lf 127007486189767) (lf 7969741112153366380552) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941677) (lf 7969849213937586257956) (lf 1941677) (lf 1941677))) (node (node (lf 1433739) (lf 1026906483658752028) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 9150666050922397696102) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 7969687071156861091852) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 909835988728627270) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959255) (lf 8486529189186280128556) (lf 5972959255) (lf 5972959255)) (node (lf 1107989974287270038) (lf 1103486373048336416) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510288969) (lf 909828289731313684) (lf 6510288969) (lf 6510288969)) (lf 3326231)) (node (node (lf 14966595743) (lf 136351925076026) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421857) (lf 5534653800828964536328) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789635) (lf 8781559988681230073878) (lf 15369789635) (lf 15369789635)) (lf 954848891969896476))) (node (node (node (lf 581639) (lf 1035944471588290644) (lf 581639) (lf 581639)) (node (lf 25841543503907) (lf 123159530176596) (lf 25841543503907) (lf 25841543503907)) (node (lf 57729259970569) (lf 909828288926007304) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735783) (lf 1071957877524906022) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731940489) (lf 8855337961075482624028) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 1103490769484300296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16175079631) (lf 7969786150348663422988) (lf 16175079631) (lf 16175079631)) (node (lf 2007229) (lf 7969885257028256448574) (lf 2007229) (lf 2007229))) (node (node (lf 120407060603027) (lf 1035937872303685684) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916399648939) (lf 134702523793446) (lf 103916399648939) (lf 103916399648939)) (node (lf 51683154083914) (lf 8191327227616722354196) (lf 51683154083914) (lf 51683154083914)) (lf 3326247)) (node (node (lf 87046201075363972919820304) (lf 131954281152576) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 7010429355525432049672) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260004) (lf 101165405372442) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1026915282369413164)))) (node (node (node (node (lf 548875) (lf 136348770959412) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 8486457146985404858440) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853827) (lf 8191029983444245594120) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498697) (lf 999900283084193824) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 42334217805837) (lf 17046790270) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 139652607492186) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 1071931485487693832) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177905) (lf 882798992432857130) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161207443) (lf 9371981903129110954012) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 1103478675661520916) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 828744804740546580) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 8781623065464292442182) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 17046683700) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216705583) (lf 134703329247300) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862875) (lf 6494019608349008805910) (lf 140202833862875) (lf 140202833862875)) (lf 3227975))) (node (node (node (lf 1597587) (lf 1026926277485690944) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 8412724213885960978504) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 7231844327605877866504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040878283) (lf 828753601907441700) (lf 16040878283) (lf 16040878283))) (node (node (lf 7527046286980775231620) (lf 1144046256076603504) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 8855446081551400173658) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 8781316788803793485836) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 7453376415266868084784) (lf 1859795) (lf 1859795))) (node (node (lf 116558702747794) (lf 9150485875051465343020) (lf 116558702747794) (lf 116558702747794)) (node (lf 16577454265) (lf 1103486372377247766) (lf 16577454265) (lf 16577454265)) (node (lf 1098997070630109332) (lf 7453205263087864905748) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162383)) (node (node (lf 2214846487) (lf 8412616119798322495546) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866543) (lf 1103500669249847366) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510329888) (lf 7305793441184017317910) (lf 6510329888) (lf 6510329888)) (lf 3260783))) (node (node (node (lf 13221568645) (lf 1080973870792310856) (lf 13221568645) (lf 13221568645)) (node (lf 12416508041) (lf 9150539935839179931724) (lf 12416508041) (lf 12416508041)) (node (lf 1035937878814244998) (lf 7305676339897124077576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 8781623046772594769956) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695879) (lf 1144000075715215388) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 1103458883646619656) (lf 11745452199) (lf 11745452199)) (node (lf 1958095) (lf 7305631306099873546252) (lf 1958095) (lf 1958095)) (node (lf 2023655) (lf 1071965575314260038) (lf 2023655) (lf 2023655))) (node (node (lf 5972860937) (lf 9372062976718496792620) (lf 5972860937) (lf 5972860937)) (node (lf 1581241) (lf 1103500666699710496) (lf 1581241) (lf 1581241)) (node (lf 123709622493385) (lf 1071957876316946452) (lf 123709622493385) (lf 123709622493385)) (lf 3277083)) (node (node (lf 12819095703) (lf 7822320312737077985344) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171361) (lf 828739306377019400) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 828750302701420570) (lf 15504007331) (lf 15504007331)) (lf 1026906486276390940))) (node (node (node (lf 1630343) (lf 14630838362) (lf 1630343) (lf 1630343)) (node (lf 10994520702000933650442) (lf 136353669906516) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14564270279) (lf 7969849198544423469064) (lf 14564270279) (lf 14564270279)) (node (lf 17114718439) (lf 8781541983078813581350) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715081) (lf 116558702215196) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 1103512759717183496) (lf 106114751783085) (lf 106114751783085)) (node (lf 16175079629) (lf 972878683977744396) (lf 16175079629) (lf 16175079629)) (node (lf 69826438225983) (lf 972881980096708670) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073901723) (lf 13690830900) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221082) (lf 134701315325990) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066907) (lf 7969687076654419230742) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 106113677893777) (lf 9371981922920320254016) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 7969660047360073564168) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 8781541976481743814682) (lf 1892455) (lf 1892455)) (lf 1116987274648551468)))) (node (node (node (node (lf 1106053) (lf 954865384912748602) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 119860189937736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 6051225685288554807304) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642341) (lf 7305793446681575456800) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 86321394720901) (lf 1035951068658057312) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 136354475212896) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 6051198665889813790732) (lf 14698537163) (lf 14698537163)) (node (lf 974899) (lf 7969903260431649685546) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 954857684640104492) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 1103490770289606676) (lf 1466515) (lf 1466515)) (node (lf 981901281160872082) (lf 8191029990041315360788) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326211) (lf 8191327257303536304202) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186381) (lf 1117018059967332404) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575611) (lf 16443179112) (lf 12953575611) (lf 12953575611)) (node (lf 140202699612367) (lf 7305703369191469744150) (lf 140202699612367) (lf 140202699612367)) (lf 3162443))) (node (node (node (lf 872488965) (lf 1116998269764829248) (lf 872488965) (lf 872488965)) (node (lf 1324114368627269638) (lf 8486529204579442917448) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1630279) (lf 8191075019440519381000) (lf 1630279) (lf 1630279)) (node (lf 130857723248842) (lf 7969786163542802956324) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 647215) (lf 7822194192156302082076) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 9150666047623862812768) (lf 4228259887) (lf 4228259887)) (node (lf 130305886822541) (lf 6493929530858903093260) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 972874283515314224) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 9150539918246993887276) (lf 1237015) (lf 1237015)) (node (lf 12819259559) (lf 1103500666028621846) (lf 12819259559) (lf 12819259559)) (node (lf 1777753) (lf 6493992585651732906004) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 4228112411) (lf 8412634134196832010298) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588751483038) (lf 134703731245130) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025179297) (lf 7453376400973216923670) (lf 123710025179297) (lf 123710025179297)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 1144024265575612488) (lf 11074183301) (lf 11074183301)) (node (lf 12416589961) (lf 8486529206778466173004) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964805) (lf 765686710423339016) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574823) (lf 7969786164642314584102) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7600842271574581133446) (lf 9150449837458353291292) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1103469878763061256) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 738667311682322444) (lf 14966972615) (lf 14966972615)) (node (lf 8121139288) (lf 999917876880851032) (lf 8121139288) (lf 8121139288))) (node (node (lf 50031738740763) (lf 1026926274868150324) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 1103478676735262756) (lf 1531963) (lf 1531963)) (node (lf 1117015867454554312) (lf 882786897804951572) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244321)) (node (node (lf 1318945) (lf 8855337980866691924032) (lf 1318945) (lf 1318945)) (node (lf 869299194305118368) (lf 630578721601978376) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731139018789) (lf 828753601236353050) (lf 57731139018789) (lf 57731139018789)) (lf 1116978478823964700))) (node (node (node (lf 13490069641) (lf 15301927012) (lf 13490069641) (lf 13490069641)) (node (lf 12550774955) (lf 8486529211176512684116) (lf 12550774955) (lf 12550774955)) (node (lf 13490495625) (lf 882780300735184904) (lf 13490495625) (lf 13490495625)) (node (lf 17114718383) (lf 828759099868315690) (lf 17114718383) (lf 17114718383))) (node (node (lf 1319057) (lf 9150539909450900865052) (lf 1319057) (lf 1319057)) (node (lf 12953460909) (lf 1103475376589717516) (lf 12953460909) (lf 12953460909)) (node (lf 15101141137) (lf 7969849200743446724620) (lf 15101141137) (lf 15101141137)) (node (lf 140204310388959) (lf 8781541999571487998020) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8043618172539944263818) (lf 1008922871206674484) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559227) (lf 1103489672254357546) (lf 12953559227) (lf 12953559227)) (node (lf 122060489244826) (lf 7453205264187376533526) (lf 122060489244826) (lf 122060489244826)) (lf 3260721)) (node (node (lf 864779649745649808) (lf 112163608428616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235375299) (lf 5682272789415183171592) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 828753601639006240) (lf 61029808136231) (lf 61029808136231)) (lf 109960223064116)))) (node (node (node (node (lf 1597573) (lf 1026922978950807610) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 131954818023496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 7305604282303086018568) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196226605860044900) (lf 7969885240535582031904) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 95118293049477) (lf 1035953267681312868) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 136354743648356) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 828743704692031500) (lf 42336231399437) (lf 42336231399437)) (node (lf 64877763379250) (lf 891813893100847152) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 5704491029) (lf 7379562415175108132908) (lf 5704491029) (lf 5704491029)) (node (lf 3557179412) (lf 1103512760522489876) (lf 3557179412) (lf 3557179412)) (node (lf 48384216547348) (lf 7305604288900155785236) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227913) (lf 1071975465952804952) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 1117024657037197364) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 1103500668712976446) (lf 12953575599) (lf 12953575599)) (node (lf 1144037465621479582) (lf 882806692101259286) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3277145))) (node (node (node (lf 1409392645) (lf 13422878792) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 8855473093253559795784) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106405347334) (lf 738665112659066888) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857051963562) (lf 972878685588357156) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302673) (lf 9150359765465805717532) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 9371981942711529554020) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 6051225687487578062860) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 104465953521726) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214780949) (lf 136350985551916) (lf 2214780949) (lf 2214780949)) (node (lf 16577454247) (lf 134700510019610) (lf 16577454247) (lf 16577454247)) (node (lf 66526426865737) (lf 7969759133148945661972) (lf 66526426865737) (lf 66526426865737)) (lf 3211543)) (node (node (lf 6375858207) (lf 119859250413626) (lf 6375858207) (lf 6375858207)) (node (lf 4362584096) (lf 1103512765085892696) (lf 4362584096) (lf 4362584096)) (node (lf 1859683) (lf 8781541974282720559126) (lf 1859683) (lf 1859683)) (lf 131950724382727))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (node (lf 101166211170440) (lf 9150621000632472748108) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166964745) (lf 7969786148149640167432) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194343) (lf 909828290939273254) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473613) (lf 8043681221830785957916) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 1103478674856214536) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101190349) (lf 7453250294686092181516) (lf 15101190349) (lf 15101190349)) (node (lf 1121531563521802424) (lf 1071978769453793374) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590957989897410068490) (lf 13422362676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820293658) (lf 1103492970386636836) (lf 34088820293658) (lf 34088820293658)) (node (lf 136354476007624) (lf 891794097059708948) (lf 136354476007624) (lf 136354476007624)) (lf 3211559)) (node (node (lf 53330676293661) (lf 8412634137495366893632) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 6124985639985762959368) (lf 1597507) (lf 1597507)) (node (lf 57181383196708) (lf 7305703371390492999706) (lf 57181383196708) (lf 57181383196708)) (lf 954857688331354156))) (node (node (node (lf 352267) (lf 16107233392) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 9150621005030519259220) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8191246156226359771144) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 882806693443436586) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 1103492968776024076) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008919579920498832) (lf 8781541968785162420236) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 140204243271902) (lf 8781623064364780814404) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18143888236565) (lf 1117009263874179124) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 134702523875376) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034767) (lf 6272631657866327261206) (lf 53332690034767) (lf 53332690034767)) (lf 3277119)) (node (node (lf 1008911880453062800) (lf 8486421118188385828936) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 46734412161093) (lf 6272568599774962565128) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846534) (lf 7305676353091263610912) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1105972))))))
set_option maxRecDepth 524288 in
private def p33269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1136037844c80f301a403c40a9810602a2053c083014d02b604180ac827b01ac09e45e58d7217922f6c6b90bd917a635c85e88bd71ae42f545358d7614d2298c6bb0a6114b635d852c8a671aec2994f2d810a3cb20bac08502e905ce042817282f302140bc444f80de113a228c06f08a1414636383069ec30fbc7b047a1809e1e82827c2d91fc51da63b4826ca09b193c375504b80fa03fc0bf8158a09317440195047896a1baa807c37d054d3ee615086ea8edb0adc07283bb05c91d2e03f87590eaa1ec43dd876d0e96403a3b5cfb90ed53d562dc8f54a08b16ec0fd50438b761412820c1c70b6e07e2229c06f08a540fe0e385a4a07b16dc0e385a2a0073dac2d14fa18cc21c123c0c0f70a011df63d287808ec30b0403281b720061d847d04395858206dc1ad8fa1072a1d863b087b70ef91e763c1879c8e931ee43a4503b80f6037c1438041012140e6127834ca06f00bc2195035820a00ca819c1c301ad3f7e7ef826e9e77013c79d5031850e40be06f8f9e84670194119473583a20d3205cc73501711c460328710a05b03e426580d6a05703e4814c4cd01ad22f645e8094a04f0bc406b502581da06a2811c07f0e8140863c5871aa0170184805473181721e64398501f87ca122a80ec0f901ad406e15d8fa0a03303e480a50178f1a1e663dd8798a02b021c16380d68e5f018405c872f0f721c6c03980051f451e3e07a81f88e670f4c0fb400781721cbc39987b90f6e1c6c3c780070871404e03682c901ad40460db807d2021001e0038072a02304043a0500f84de00440ac500d806e02527e4c0e3097a3f22805c2e91ee63e82804c0e3098617d47e447398e7202e234fc0b90e5e1ee438d807286b30d6434f4fc988c201847e450078e5e02e27d1cfa30465401602b812ca0070d6c1c850018e3e1dd27ffc3bb05d13ff637783928eff1ec43bf470d802a02e4386870a8edf1e943b74ffb82063fe603581d102793fde0db807d1fed1e563c187949fef0e440ac87810f4a1d4245ec8bd01711c4e1ad80b90e2605627fac08501f605e27f9c32b07b13fc638f872884d70d6c1354fef80fe09aa7f6c38907791cb63b787a50e593f4604180eb05363f4239bc73701713dc6186831e8ed31da47b882e486c70c341b14feb869e0f527f4c24b06993f9e0f983d89fcb091c1a64f9b81d23e6a7f1c4cf01ad1d9607387649fc30c3418e4fdf81721c343b54fdd8f721da27edc1d301ad3f663db87608e3f1edc38f474180c602e43a081389faf03dc2dd81fc9fab1dac7dc82e69fa7012c7b447278f761c9a7cecf9d05cd3f4602980a68e2302e439987110ec208da7e7c75f1f9b1eec3b54fc183e60f727d9c0651f81241e0d681810172024c45ec72f0f721c923b2c0830092029a3aec8bd1192087448347198092012c0d347158f2a02e438c87388e131d743b287090e2a1c6c3c98fb29f971ccc05c4fc981721cbc39987090e221c6c3c78fb39f6601ca7e3c0b908761ccc7e2c7b70f1d3f0e3b287a50f253f0610382329f7f0f942204fbd81ae009c09e4fbb81220b943938fb98f761dca7dbc0891f6b132406b47418e821edc39947798e2a1de27d9c00708753e6e04181991f351cf63dc873c8e9f1ec43a74fb188d610ba7d3cfa701713ea67d4875c9f5f1ee43ae479b8f761d2a3c5c7b90f151c4e3a5870d8f761cc2004c15b0e961d3c38687130e621e6c05c800909093eb61e583b69f571d3c3d8879a9f4f3e9c39b4177810a05da3a1c7430f621d8a7d4c7b90e353e9e1188fa58e2a1d927d1c76501721c5439b417b810a05ea7d0c207046105ee085817a9f3f0b947cec0b90ee21ee43974f9b80a2029a7ccc6c30de53e5e042817a9f2b1afc36a4f938cce1c027c8c6bb083214b204dc37f01353e3e0ed85ac9f1b05540c346dd8d920d4635b83510db93e2e0e983b701aa168a36fc6c90dbd3e2635b86dc9f0f08340194f8583c60efa7c1c1df077d1b7e35b83550dbd1b6e3628700860f1adc36d42f5860e0bd406b409b83de026c0d24f818d463cca7bfc2d104f9141e35486a30aa21b6a27ec4fd0186141a7bec6b90a593dee00d802f08593de6105829504f93dde1ce836e9e83041c0964a5d87de3d0252cc103025926e64dc8a590c16185c52f4a5994c2183452e49b994b629643088a56936f26dc4dd861713713dd61738f738eba3dc63dc87709edf0de41b9477b8f721dea7b6c37d0dd53dae06180d303f1112e037844a9ed301a407780789ecf1e447b2c7b10e853d8e06480cf00650836106820f0d693d8603784d108953d7e03786db0d8e114a7aec94d06f2272a7adc06901ee11ec03c4f5989b6035a7abc1090a2d3d562668f53838e1672370c6c70dc13d462c085ae9e9f03bc7a6c1c303f11e86077806908f201e20ffc7b90f4107ee0ff80bf03f51b8e2aa86e29e971adc3714f498d6e1b1436f4f478b723d1626685049e870b3433e4f418112134424d4f3981120fa479c459f899601bc23583e70899166e2cf80d30b353cfe0e385b9099a168279ec069099611c42264f3b80d203cc23b80789e7312a4264849a9e6f132c238844a9e6b0e043754f3386fe1baa108c21104f93cc635986ab0392072c1a34f2f89c613dc06b4f2d822605d2795ca950a7629b2794c50f0a2200ca793c6d71e4b1a5c18e4f2385c61a22790c2e30511) (ReplayFast.packedGroup 6 0x46be105827ca35b013403c51ab8c36185c51f51a98c2218543068a38a34f185478f8e730bee3c3242dc50b0ad121168cc80d7010a0dca41dc8451076100c42d4845880a0ffc42251a585c60ef28d1cca9029232428d0c63f0c8a126a8cfc56509093fbe1418feea33b015c0984fef81221cb47f7519b9fe202428ccc08705a2035a8cbc6450c7103f607e8101192546560888f96a3271c2c38e519180b600ca8c7c5cd231b1b3c35a476b85660b943b58feea3170acc102828104d9462626285f1087545ae268916aa30f0dac7bf5185811e129a14fc29f230703ac0555181872e0c4c1b6517fa1460f728bec5c10bb545ee17b83dca2f31b247c44135820a05ca097c135003604ba8bbc6c9060d45d635785e4a2e71434296517185a63de28b7c6410dd545b60768502a2d70fbc2264435843a0a2a215c42b003e10d28b4c0ed0155459e1f4842ca2cb143429751638d3617628b0c50d0a65457e0b481a6a2bb0c0c348515b883a14d28acc6bf2255455e35785e70bca016c1f5842ca2ab108c2f5515384ee3dba8a8c5c50c6d453e0f983d6a29b1afc8a5c5490dad45260b48576a28f0c2c18f51458b9200ca8a1c6bf0dad450618183dca27f0b441db513d8a3e1a5436b513b83c616ca89cc12b0a6544de2e485c7006544d62868574a2671aac2ba51138cda19ac88951318cda035a897c6cd0e0544b60f881eb01ad44ae29b86d6a253124c2ba51278a9e10742965125870a0efa891c6a30c6d448613b8638a23f17142f3511d84ee0db288dc6bd0dad446617b83d4a22f1bec1b7418983be062288ac4cd222713ec06b511180ca1e4c7e28fa51f960034119510f810603a406b510d81360dfc06b80830349442e1f3846d0895442602a80a8a20f0f9423091058876440e8108072a203071c07b90289ecf018c3db8f67027143fe0c28090a1fb00f4071846700e543ee2e58636a1f3037c24f8043012943de02480a8a1eb194c25c50f38ade3cb2878c105038206340b94fc38c863f0a877c17302ee044c2ba50ed850208147ea50eb9f360664028829f053a04d4874c6bb0dd5439e26c83f8a1cb11bc86b9082a1c7073c09e50e1807601ca86fd08f0cf941262e99048a1bb13342d150db8bf217ec35a509788de425a86cc6cd0dfd435e194833521ab0fcc1f886b48e2701fc15e87129fbf01fc15e835b1fbd434e7d4823287a30f4437550d1803604f2867c19d0dd51dfe237845087231dfc1c850cd8cd61bfa399c0f50e6510fe21f8234a19716e40fe50c9879a1baa399c1c30e65431e322863ca18b19d437f50c38b8a1792860c641217f198431d50a7876e0dec85350bd85ee1d92819c06b206542ee06881f6a1731a3418450b78b82177285ac0d509fd42ce07a850121631a3c37550af86b60af43a48fdd2156004413750ad8c961baa855c35b036e0562854c1c503ed429e1898372a14b0e6c06b50a38596074c81550a183a63d6284fc67d213b172c31e509b87c210e284cc66301ad413e0e7806b209d425e09e802f089541de26d9076a12b135c2295093856a17cc34086589eb30b647ac509189ae11427e1c5c50c7910fe7e1843ea11f172c302508d8c8218f2845c1cf202142261f384d708953c5e78d84c71e2d41de37e9076a10f0c341ae5085899641fa841c4cb089542067d7901aa0ff0f9c225507d87ce10b283dc031085d41e635b86ea9eeb0ad42f986811eea08ca83bc2d90cf941d60be812ca0e718f42e285d3045d3ee62da859c85470a8c7dc5071841a08ba837c07320db3ea480d506b8e3e01ca834c4cb08a5419e16c82a989b2035a152c2a90dd20a927eac2b31faa09b2832c05301d20a840ce80a6a0c71bf42d150618c8a1baa82fc02d02794176016822e9f03106c3278f810bc9416e07684b3015541661f384309f7703b4053476985060acc03f8fbb000a1da282bc6470555415603f8281040a1da2829c3ed07d61ad2818c2b5205b037c02082871f75407e07b84fea023040c09e5005820640121a5c4550abd0d0e1a186ad0695403611b900b9f8610ea804c1c301ee07da004c08100111da615987689f7701ec7dd500780f640c245ec07b11793e8e0328fa2920f03744834fc981023f227ffc2b520113efe15a900a8e13019c384439580ca0e52135c07f04d53d7e15b8ffe8f77020480f47b9858240423dbc4bf1f7d1ed635b8f5e8f6701bc81647b180f64032371c6b70dc501ce030807282b301f40ac423180ca08c204ac07b012909b603f826c82b701f40ad415f80fa057a21ec067087910ee033843a812301ec04844878102121a21cc067087111060338440887f019c21f415d80fa057211ac065046908de03282368273018c09c448581021212244c0810911024e03d809284df01fc137448b8102122a387c7b70e1d1cee3db873a8f571ee480347978f721e5a3c1c7830f691ea63c187aa8f4f1e0c3d347898f061e223d2c7a50f651e8e3d287a88f3f1ec43d147878f621e7a3acc7b10eb11c2e3dd870a8eb71eec3c347178f761d6a00ac71700291c3e38780148e171c2c00a439186b606dc15e8390a037019480d504b835a412a7bfc0871efd1b8635b86e09e83015c7a04f79810e3de279bc06f1e6d3d1e07b8f468937022424d40af810602ba055c0830155179e35c85e684fb021c13e4211810e0842297c6bb0a5d)) (q (ReplayFast.packedGroup 6 0x792418c65500de01b42f8860303c6457441841e58c0e079422a92690abe476263ccc8f08b231e28ecc455019e02f40348021002e008c5758c3d191213fc936919d08b204b463986eb0b630e048ec41e5a4d2079494d85b083cb08643038455019e02f403680690a0a0794346825ca34f170c2f341e588aa49b406780bd09fe141410c806d00d24ad412f806d00de180c24e821908aa49a4034805f0042005c0f292930bda158435d86eb025a0bec0ca819f251e227c6248c8f184e2f5c26282c300fa0104483489f8c2a186c44f41e580d207943758aed08ba2baa0f2c06d00de180c0358069079a22142a291a71916303462387bd1062131416181af040607947d152b580da0864034825c9f4f0ad402f8fa69aab051470d46078c0e11540378d55256a11a423392b725762ebc95c8e1ea57749a40379293174a385c95cd26d25614ade233845524d201bc03592b7252605146d752b788d201bc03581451b714ad622a806f24da2ec40358dbd25624ace0a28e229aab1154934845b08c2117c6aa855f1df9355622f84610c0e11549349293177a49b46aa8e29256349c43754d5588be49a422a860708c201ac22d81451b924a4c6da460788aa033c05e860708b6118422f92ad1ada1414936886724d21bac6aa8d0b9a1649c46994d558db222a2433c0cf01964aba303c45524d2033c06580bd00de35746af850509fe11a42338d5b1aaa219c30392afa4c6168a433c4550c1e185445184230ac1181e454861b113e108c8f388668c07181c3548602a55b009400b86bb0d7210c458a52a980de4aa2955d26925354aa6954846908be3b326cfcd9f028a381a954cec9254f118476c52a5833e029a951d0b104c14a8674082831d3d35d6037806b1aea0504696529f8d7e1bc294ec4930c6d4a6e2a28884a53349a42af52978406494a94ac025002e192c324842ea52714ac2b052638d96498a948c37b076d4a3e3f7880d043a228a60ad28f1796060c60a528f830a05fc5e4528d843a177a882c013000a4412945c6490bc9102e205875b0e394a261be82ff07b949f6035806924f94a1e0378069191617dc63e5001a0020b9a942c8730a8e20fa941c6c30cae1bc2940cc69028e300a93ed27924fa2f94035806924ff04fc601527d80d649e40348c2ca4f7008400b8130a4f349e40a2814b1a1d49e669481411ae149de1198743027149d693686eaa4e705147075271819602f4937c1fd06fe07e2936c0cf017a141432584fea4d701ac0348c0f186e04fc5f8526986a645e2933c2dd04b9342e037806d00d605140a58d0b1a2217d468c526590e6078c416526380de01b43338606a4c30e7492fc37707b14976036806b075a0c4c1a6525b80de01b492cc5c30c09495e31986350bfd495615a9110a4a70ad47d147098e1208ca928c37906dd493e0e4813ca49b0f8422b8438a497080c924c2c30465491e2968130a48b01240738078a487136422652418b9618fa91fc0d3018607f291ec6710b9617fa7f7c3e909351dbe07f818302b51d4636687008adf15bc7cb472b86b60a0c3958159000600447f7472b8ea21d3c3b7872b04d60014048523b86f61baa7f7c2b31fdd48e60da8101027148de03181bd0e6d48d61fb86b4a46702f405d83e900b200ca918c1bb027148be21480570bd546060ca813492f30e040d281a9020a3e5a478c6c10d7a2a8c4788a8b0b1e25e2478c6c115461a5c34a88f1070a0eb44e291810afa1bf42e5835d0ace099423f863ea3031af44bcc66f0dfd23c635e86c11546231e33787008ff70ddc8c047c78f8e047409188f08f8f231c08f89788f871fec3e181230f8d1fee08f811d0ff53ef60358fbca45b1b14183522b86ee1baa914c667244f1b2c37f52258d821b4a834d06908f9488e36683a30e0548862ed921f8d261b5290ec50d0b7216ec2bb90f122c93f9e3748fe6a43707148cc52198dd206940d18051015545c62e28fc322e218da90bc493097148562e185e4a42717042ec51678bce179402d9166a2c7458c18f52118702194c05282aaa41f10442108032a06f006c81b520d80aa02ba84ec089010e4272905cc411cb6116c72e50d3a1a601ca904c57d0b5d481e7438cf305063a9a7c9c6cb1f2533761438cdca40b02240428578a4071b147c451f38112021c7e180830056006432291f2a17f190485f5201880a17628ffc6490dd547f610e8fe0a3f718f431f86410cf947e632a86f2a3ef197c34851f59a5234740c08c9ea3e712e42748430a3e3153c29651ef86fa020c04382ff23bd47a61bf8083010a47a28f6c21d197d1c366938181192d120e24084830e1947ae04480850b1e15e28f4c1f30349479e29d913c8f93022404291e08f8b1f1408f811d0ff91f163e281230f914796091851ea3c7020c04281a4a3c314342bd51df8c9a0aaa8eec037220f12f488350bf8112021c85f51db861a0d7a8ecc423045d45ee1be917aa3af060c66847158e2a10e28eacd491bca060c67751d380aa02aa8e8c213042a1ad28e7c07f05661cda8e6d169070202a28e5c5a3017e140a80bc4bd07ca110480b848aa39303e428151c789820f942fb8440a38b020425f87aaa3870b040df8fcaa3830fc422951bf81d60a4c05551bd81ea46ee0e280d6a37315dc79c51b781ea071c06b51b58a5616ec2ac51b389b211428d8c2c7051e) (ReplayFast.packedGroup 6 0x2f7a639c46108b6227c22a806b1aae31cc0a28db498e7216493692b11c352f7e0358db4913f16a422a80cf017a01ac012801718e6227c216852b17be118468c8d3309fd2f7e0348455004a005c216852b085e01b45ef8bf30bea21ec83ac6cf24b5227e2d4928f113d3bce0358069036606f45fc489f83ca31cc2d4889f20ea3bcc2308d338b7605146994ef3893a130c036806900be2f7c5f984a90bea2fb43db83e51de541d6034806b1dfb2f64736c4611a31227e0f28c7308aa39b4230889e9deb00443a0489f9cda12742618c8d18ea12a46b283e51de6227c2204ef38f1a1e642434e6d80d212742618c8d019601b402f802117be31d425484b317da0f945f985f50f6e1e343cc84850ac615945ed8e6d02ea4ac40d44c8b840608c2639c5a919164a3c03780690b7601ac5f58c731a2139b606580211f2e36ce1bd8174991716a422a928f191a31d4037806b1a2201a45f586eb24e231ce0a28d2c988f15e42b2886e8fa3077c2d945a988aa07942d48c4718e636cc22d846108be322c2be8efd1ad231d43e886ea9b67311c037806b1b6636e66dc84691b7936ce0f285a9188e31cc2be845500de05246ad8baf0fa21bac63a8d0a98e731cc22a80cf017a13fc24e806d00d6017c01080171cda11846268d691d6e39cc6e484a90966038c15a81bd1e3236cc6824e6d98e6115406780bd09fe1274037806d00d6017c01080171ab63ac46dc8e6d1a16038c0de82b5095212cc7818cfd1b67471401b872520ea024a639c4552509311e2d481e508aa36cc9428455019e02f427f806f00da01ac034805f18be31f46068c47098606f464484590bea31cc25484b319062f543db80df24a936ce0f2806f00d236cc63e8aeb0afa3bd43e88455191211647798c729b6707942be8ef50fa211546d98c7508aa36cc64686ea9f6711742318c708fa31f442de4ef580de01a477a4c3d8dd60f3c2de45a980de01a42d48c3d1deb2fac6afcbef08ba2fca61ec5a9187a318e230845f1ad130f60378d5b08d2357a2d4c1e5187a16a42be8455019e02f4037806d0fa216f4282868d0c06318c230845f1ce63c7c2fb887a98c701bc0358c8108d23eca2d4c57d08aa033c05e806f00d21f442de85050d1a318c63e8c310b5221ca631c06d00de180c0348c63188e4a1c43d4c6380d2117443985a9187130f622a806f00d230f49548c6518d22b8422b8c631de731d43754c3d987a0792685cd0b1de611a477a4d0b88ca342a61ec45500de30f46469293216731345d784651749313622d846108be3bf261ec57d08aa1bac61e85bd24d930f637580cf019a02f41e990b32162194c18446078042005c93345b1840e3e8a0f2c607189a16c40f2845f187a1f44230806b1c524a560a28dc8987b115422d845f187a322e6468ba6987b117c230845b08aa1bac63a8efc83cb079462685b1187a01bc03585b919163ece6dc81451c3d3c4615d8fb2991716c423481e5189a30f42dc8c8180de31747114c75819e02f425892950a013176035806f028a36f241bc8ad05c620da61ec06f1e1611a478847d18042005c0cd812c8b6307946268c7500d601a42dc85b1180631a40a38c2c8b6307943038c4d18ea16e4037806b00d216c43e88c3d08ba30240a38c3098af0de40b94c3d987a1f42629c7170ee530f62dc806b00d230440a38c38900f315c14187e08fd3320422b8c768fa301a405e8455019e140457592ad17aa32249578021002e499c0368069188e01bc63e85f5255e16e461a80dd00f601ac60681af0fa231743468603191609443f488070586131461e821b1f451f460368069188e01bc63e85f50dd2033401182dd0d221f841418c5304fa0da41bd865f184606043e852af80d22bac0378c7d08aa1bac644929508b231ca956c0bd002e47348b4929b8c9a1baa2d8cc4d00de01a42d8929b255731f4639845919114a9605e801725494a6e2d88db380de01a46d98c7108c632026d9c0691b654a4e037806915d62b9c22b8ae49b67115c22e8c768b63181c22a84b1191a1bac6d98021002e008c93d85b1025936ce30381e5189a12c422a8c8d191e1bac27780cd017a008400b8db318ba0c24933c38102593176037806918b936ce036806924cd31766308c5d08ba317a646c025002e1aec35c843098eb01bc0348c8718fe11746464c4d83ca181c03780691b6616d463f8c8d08b24a3c63a48598042005c42c4863819a01a40108017004649ec096852b07020dec13e8c4c90b31aec098483b907621642008862a4bb1b3492e4db383ca36cc22d846700de16d47884db383ca36cc303528f8a5649ea6d9c021002e36cc29581309b6701ac2da85bb1b66051470c51d998da11646314d0b88ce3c3244ec697063d07960f2887290cf033c05e84fe8c0f181c0f2806900de2fac6ae8455019e032c05e8d5f08d2356c2da9269113a141430a92af112d181e0f28455019e02f4303845b08c2117c9568d691ada16d4282926d10ce225c44fcd0b0dd5181e0348bf108aa181c93492850abe2fba303c06900d62f642dc8bdd028e16d45f741e588aa033c06580bd00d2169c3039269255607945f88bef0a0a13fc2ab859d0a1a14cc211806900da2f7c0378beb17e6219c2fa889f1151079695585a724d2181c22a806f00d207942af8c7c991f008400b86eb06fe04b20f2d2692536))) (q (q (ReplayFast.packedGroup 6 0x15c42d046078c8a174424886368b530e0494d448584ee0a9a0f0cf6d03ed065e36086d4832317dc924405f80d616a402f8191032e117c2308dc8832f01ac0348c0d08ba30420c8c1970322017c2d4845503c2116c242927483c3017c0cb819108aa49b4034806b15a61baa0cbc05f0b5201ac034819708b61f820cbc19124e201ac034805f0b52078422a80cf017a065c5fc8c0709fe181c24e84a9178e302c01f84bd07ca1ef41a5c7250f2e121a0cbc4610dce01ac22a8863032d064602f85a903c20d2c0c8448580d63234598434b88c216ec0358197829635f20c8c5b50b7601ac034805f0b52078422a8ad317f2303c77981910dd6065c3e5834b178d065e261806b00d202f400b8607239a065c603849d095a2fdc1f08c0b01fe05fc2b284851f56056a1a5c06b00d2017c56985a903221bac2dd85b5181e3bcc5fc81e10196008401f80dd18221164603834b04fe0e041bc90ff0f8605cc392852517ee1d248dc876f07fb1594605434b80d2017c035806d17fa16a42fa84c315a620ec06680bd06962fec10192971f46300416190c906121a34609434b80d2017c035806d17fa16a42fa84c31076094460082b50e21064622a8c75100d017e0f0814100be06440f085a9027e1a2c1a5845500d21adc4318c3108b230ba14ec50b0a39017e22a8c8d032220ec2d481e100da01a460a81411862017c14e8c290bea21ea14ec455191a218a02fc45518ea1154012801700be41d4217405f8bde1154646814124d2045c036806900be157c4318c290c0e12a42da84ef179630cc935829d097a1edc0de8c2b0f2a0ff2618c06910c630e260ac13f03c12fce3af823297d3197c3014bdf8ae205d25ebc3651ef12f3635d8bc98d6e155a3e5c07d00f601fc06680cb00d2008401187cb17922f341b4827d070205ca3e5c07d010202f40348017032e47342568c20853b033406580bd00d2008486486eb06120e0414e837902e630543e54607991a181a483c18502fe331a0c8c191028207820c8c1e10286078408b81910a6a217c09187fe913f1aac359834c832311540f08117107601a409f8c3500d22bac06580bd113e31d464189070b721bac6438c3d03ee06446238c22920f31d4958483b83c201a441d89070282050c6344907907616a403580691806117c6d2483b83c2045c93e845500d620ec5968862907701a40f0814115c2045c93e845510c5181e63a80bd002e12cc48345a98c0e078441d85a8920f4734375483b828220ea44fc025002e12a479c9165085920ee037806b1b71181e22a883b191a218c303483b8c0e16a403784551076218c685489785c60f02431cd550b764ac241dc45500de32345d8883188ce2e92303c1e10c0e045c6ba85a8832f032c05e8021002e065c62b80a68c0f16a40a581e08b5301bc03481e100d6302430385a88f7b06143de470b80fe081c38547bd81ba024a303c06f00d22b9c22a92b900d201bc30385bb18f9181e034806f00d6050c60445a9827e30c2150c6ab0a5d0796357853283c31154037806903ca227c5ef82a124da31740f08beb00d201bc9588c31191e49920f0cc5d08aa49b406780bd0a0a01bc036806b00d2130c0f08c43180e31dc95881bd0bea30bc2d48c5b0d1a180c63c8831112d16a62fa82b501ca4444220800f0026494a0f0c4550986317406780bd09fe1274936850500da01ac034805f0042005c1f0845917e6304495881bd187231240f0868d18c20ad43758607025a2f5c0ca807b0086241c61341e180de01b4034860318f2017c16185f7112e1ef42208fc503c23f2a150cbdf113e16a4037806905421a2c2dd8c308d1701a434585bb185d1a2e03484590b7630e21fec07b056a037c39c42a197be227c03780690542476463242a1988a2f7c44f806f00d231741508c7117d601bc034845507fa2f4c61f86eb0c0f181c95243fd80d201bc0358c0908aa033402f802300f60374021868b0dd6181c6ab817d06f6065413e8c1f189e040415d820704621d7c393870b07fa024a345c641019e02f443142a18b523114037806d054220ec2a88be90bea21ec44286030c3a1a2c43f4be988aa2f7c62e82a117d230fe06780bd096a4ab42804be997be01a461f8bd69077227c5ef82a100d249ec5f48459107612d461f8bc49077115406780bd0a02192441d42a183ca16a444f8bdf188a0a8462e86ea9077115441d4c5d80d2008400b86bb02622b4261fc0dd00f607942d4889f17be31140d98807098601a461f825118c20ad477a8fa6987f0a8422a80cf017a01b40348aed04ba42c45e8c6eb10c71914280480780d601a460387e188b23042150c4c303660a8403485f508b22fa46ab8863033e01fc15d8bd101ba1c42150c0cd00d2008c3f082a117e62f5c6ab82510c0e0dec630827d100d0a8603482a1254a2fca3f0c6e900d22fcc61f85ed0c0e1f843ff821d10ed31165ef889f00de01b40348c45188611646244bdf9a66119c5ef85a918ba16ec6404d578042005c0964c5d9aae34cc2338bdf00de31745d892b11c453176699846717be31726abcd3308ce2f7c2d4845500de01ac6de8d552565025614380949aab16ec9364d3380de227c5ef806b1b5e2e9422a8d3324da05149588e169a6701bc44f8bdf0b5201ac6d785bb028a385a639c64924292f7e2d48c730b76118422d889f1aaa) (ReplayFast.packedGroup 6 0x48c19153ad87f617729d5c58115154ea63259078a73f4e7c2d653a78db6136c77a53a588860fe29d1c4d30b3949b626e926c855301bc15445178062145a9d0c21d063947860b491e0a73f15f48928ef4a73b414c217539b834606949ccc05102614e5e9b1857aa66b05a41bd9334a72b034c27f538f85c64e3a9c9c6cb0e014e460698502a71f4cbc1de8655070a1b6a9c6c57d070a3bd29c5d36f271301540d353878ab248b29c2c2470c091a161718684a707048c18f53818186168a11dc23b0c094dfe2a192f6a6fb15f495d537b8afa1c0a9bcc649234d4dde08b936ea6eb19242f6537383c60f029b8c57d24514dbe0d181a701d202aa9b6c01d006210b28c6c04f04b936e635c85c3231929d611585ec92ef152453a45458a8a25ac4c8853912fd15164bb8db90a8a25724bbc9630a7e25da9b5c0bb019214129b4c05f107d4b7e18c836c9c374b7c70d93678a9229ba96fca6725be2a5a9b2c44b0c054d8e26985a2a6c3263c2c08982a6bf02f40678502a6bb15244c2535b8c3a259a9acc0ab03514d5e1b78371010e0c629aac085010e0dc29a9c0bb018a07f48f1431b8a96286218cc319063600ca9a8c0850106069a9a7c3bb1c4d37ce6f983bb1c6d4af695e9344906f0e741eb47ef906e1fba9a6c1a3034e03a40fe534b87f200ca9a4c59d09b61c029a3c6310d694d161ce8702a6870dec8ffc6b923fd4d0636782410b86180299fc5370a694cf6302860126771364225456b82a615aa99cc64f08464852974c2e325d14cde0a9933586260eb41b753339e420994998c313075a0db2997c2e30d0d4cb6211841d09f94cae1438322a65308742ee53278a6a14dc36c532580a2029a991c4232643193c2f2531f8c9a46a298ec55f0a594c6e32584230bc94c662c08a86a62f1b3c98ac5cf0d694c4e2c08a96a6231afc547530f822e2272986c3fb0a654c2e286852d22ca0fa402c842e8b93172411185e6913b227436b512b8d8244aa984cf610c054a16367824106990096012801f25094c1e08b9146a60b143402d930380ae14ca1fbc64907ed4c061898374a5ff016c21852fd8d821b5a621c24118854bee29d92f9843a3c9a97bc12322794bd62028520a5e71a8435185fea5e31e8c3c952ef88fe12820b7c16f076215dc976c6ab0e054bae29b922ca5d30f04974828ca28b17b42f3842722894ba60c28322a5cf0c0c1ea52e586264b8e3678348a5c308642f352df8a7e2862962c6cf25894b7610e8faaa5b70c8c18f869d0d2e14842eb86d4a5b31b1437f52d78aaa0c1a96ac053015d48d61fa9234a5a708648d352d1880a1282967c08f09454b3626a80d6a5970ddc189839706dd310e3678c428517023c14544a5811e1292964c05301514b069608320a58f0bec15352258c1a4892962c2410c094b0e09292b8a5831a7429052bf84c6201c1574feb872e3faa95ec6ad18b94aee1d6912ea57336f429052b787560db295ac12d0a5d43de1be90f6a5670224794852d0a5e0fa40948032a563185c30d8968a55f076c2d9528581124a140195035811214b429783e920694a161f49284a55b109489c52a9869e0d0a952c10502594a6e87885bca527017c429528f88324a12943c29705260962942c12d0a6549ee0e583b6a4eb045c7b852718a861b5a936c4ed01ad49ae17d82aea4cf09043015265805e007c0985255875a1c12929c0f70349493e0aa8362a3af04947b843f787ee475a83ac21520e946f618591bca49314ec29f8a30a3cf07240858174a3b303dc28251d787d217928e6c53b2397185c36c51c3913a1b528dec15324a146d60ef818aa357170430585d89ebf0bdc7af51a986f21baa147c261051e097a8d0c58114c945c61c29250a2a3077c2d6511f85fa0aba885c0d103f943fe1c489c4a1ef0bdc15750f3824a479a83ac20b0bcd3f7e11685ea9a9f350c6a786ef1a952c7e488812515012c6e58d8b130dde2c7a7ccc6571f313f160e080d69f7f049418f4fab824a0c8a3fbc05f0fed3e9e474861711cd3dde29c853b14753d9e11485e69ebf08a41574f5983be061a77ac6c50e053bce0ef89f09c3714e429d8a209c2f131c45e4dd38a3e36f634e831e9b7314e429d896a8e570adc3954713836e1c4a6dac1b71fbd36be30681969aeb01948e14d57899a472a6aac475236934ce0de8f668ed3037c3b44d0b81c63efa431c08310c512163238484812b010404a470b80ca1c2a626cc4d1a15323e3749170991b06f409c4c838c1a46aa640c2cb237909ae15e826a98fb03947af47bb897a1eea345c1cd0d152f7e0e68bde98f3070c09e4c778216493a63ac60b22f931c607691cc98c3192488f47b181b61ec262ec3771eed316e32191508adf07342b74bd785a22f5a62bc1cd21e508461678210989f014c1174c498bee1c22623c4db05a6035a622c4d72215310e1898344987f14b4355830698670e8c3a84c318d621812615c5c50c86179a614d1a10c713056359834898170f8421e4c0781da02b25fec2810ed91c26882870897f7015c0994907920e475c6e94bc78d9e113a55ec6190c26187455e4a5f94fe101452f48bb8c16186430b8a40916b28ec8d48a368adf044c2b7486380d2039c7ac483b84060b04118480781ce43da3f0c8b51176101445b47cb8a1a15da3e1c1cd02691ef62e780328f6f43641db468b89a6)) (q (ReplayFast.packedGroup 6 0x2f406581fd110a15240358069181a156c892949580da01ac1a694950d6621eca538532a6f70e149bd535f81c601ca7c0cf8126bd52b6445887324d2453444251178d5a1aac0b4914906f6445a939c21904b9369e6d3927318d552ae1bd836ea0171314101900aa953152443954a3843a31d2a50c87329465282a53c05f107e1074a52cdaf10ed528e2a4911aa94349a4442549f883a4a2aa4ec6110da9526e35886a90691526623a8532a327464c03954978c9a0bfc348549580de01b403586cf28c61ac41a6511d86f24472a49c06f00da180a890c64722414856324841d24293d7e1be8f5ea8771904a1d50f5814a43d28aac64f22a9218e0e98862890b0de4242409581be025290bc645242d52460818c7889070204241532b852a3de411782d318b5402e2fb900b03210bf699583c085df0bf417780d6a91f1aec2ae8b94a91b012c03c548b8d9619ec38054898bca1724907442d80b210b2a43c0f71fc552161869131823a0c7a335c66b2261520e08f851ea36f0f541d3c2cd236d0e961d383a501ad52061d28701059a3f9a41bc377106d51fe6a48c690282369288fc099223d4ef602a8059034140c67518e3f19de40c473043f78c920fdc9de8381014a08a4935547d8106022425c5473810a02242bd53bd8c924ef486152ab989a4aaa9dec5c527793c2e78e8f0b08c2321a7f2cfe5068d51c619786b4a77b19241fb93bd0bce12a470a546f84920d22213c649084e29d29dec3f70d724ef21fbc6490d723cd41fb546d8b86507636782412679039e07380aaa6a7171c20b85e4a52b0dfc0f991408e57037c39543f78c920fdc8614867829604fc60043f7a8da105ca1c886728e6192494a84fb09ce1a449a185c90b8a506c33285e707ee51bc10c947090cf51b4a1c9473268619242e493530d2250642e2941b18e2219c07b85e51e724acca20852b02ce06829a9d3430d721924a368f3326a65072a1cc649085229d2a0ec6490b8a17942f3841708520864111943928e25044019852b283951ee1a182450bce51e635886a9068d51de11c8216a8eb152c420547385e60c14a3693430c9217142f285e7082e10a48e98219044650e470a849728de51c63fb805f1fc2204aa37c7c92822510406b852b2802059c0e381a0a8db4d0ca22546b8a96281aa34c0c50b454fce35f93f2a8cf0dfc0f981a8a0fb19248d385c30482518c115907ca8cb074c1db54638d9e1812a30c50d0a223e5a885c0c12215517e0e08f96a8bb06a40d281052339516e02c8130a8b307140d050b5818242d2a2bc03302ca4d5aa2ac3350d6949fe7218cf3050a3a1a93cd279185a49fc5f25453882e143c299543b8cbe18e2a1cce1528720fdc105943aa61308449844e31810a021c1b94cdd9cee337471854519d063a8c1418ceea8830224a204e3383a60dba66accd51cf6339c1428e3699ab3354140828719c1335666a82831c6550060b39400a89f168c2bc544d858e0b3431c5445a88a3182a25c2c704f94e5605f9394a89338fc67782871d45511e32491f6a88b19242e291671c29510e0e58f96a8830fa4019543f87d250f6264849aa877035413e4c0d981a34c45f781451a2950e62e286490c7218f433183f787ee126a6bcc2ff055d303661a8c0d029635e261ac13f028230d21fac3f5093550de29986ab0d661444794820921c70d248718344a86b4c4c5464e7f9cfe312c22d8e80a7df1acc35893ee9fef0af47fb529589de45a27fbc35b1fed32267149295191150ce1c483be9c2b17143248c5b0c7a082ca0d4dab98de38540a28daaa863058c2bb542f9b4a31a4a16c1451c195066a0c8690a8571b3ca0b86b48a47148c54154298c92506c62d431b8a920c6a723ceab1c8e0a04745542793c60e244de54258692508e08786b4a843030405f83b6a83f3a8c71f82811d0550760b3936ea83718f4332827ca82f0c54a0b540380da0334a01505b80aa416a29cc92f128a14e449b5419899e13faa0bc3170065505626684fea82715ec0b190dca343468453354119e5200cc094852ea81f1acc1a2540d87120d72a05c1630af5041e08381090d69502618b8344a80f07141db54058b8a3d9e3238f669b6b081c6da540380d6032c1db834292f344b406b809912f1500628a8576a7ff1b0455350a58d724ff21ccc39921494ff63238f6ca7f7014c055454194de150451053f9804e4f9a49ac54312692996532853f142d12ae25586eaa7ef183430b8998a7eb05a42bd53f38d862a929f8c94b043a266a9f7c3f906314fb64cf861912d54fae13091ad04b52b1e3078ac692db450c4b653e98d7e2aaa9efc40527bd4f9e00c813126a14f964a6821d133d4b5e36492d6a7c713a42ae53e186f60ec40b0836ea7bf100c50153d9880a4f629eec3af0cda1c029edc5930e094f6620189f8a227444c37f44df89e2137c06b4ff781fe3fda9ebc2f507b94f56357850f26791ef62e687bc8477173c11d53d382d20dba9d6c21927594f462098532a79f0d3c97353cd843a0c8c18e81170d364eb429953cb8d9e09042e684450c094f262238604a78f05a496553c58a763c9c14e85d70db14f0e333922921461a429e0c7970e494efe1d68f92a77b192c91d49fb880a100c4fd53bb81721e7c2c353b99dea4e9c2ce53b7814206a29dac15303454ece02b905ca76314f40918dd2a75f) (q (ReplayFast.packedGroup 6 0x219c15b8283180a2ffc1978d5284cf303c0a994b123720ff2093c54f210a14940ff80dd1e7602e401f85a707720f0c03d86bb18ee46e409381ad03ce1d543a9879b0e4e52c48258093012209a41c780670f56099c633856518d50e3e63f856518f509a62408c85098631ea133c27f06ae0ac4134826718aa1594628426784fa0cd48e8412781ba3cec63b81ff078600fc0459467017201ec1dc85a70d7614646128c1f183630840d9806707ca079c3ab87550ea61cec39391c501220ac413f838f0e1e049c10082670436306460b827d29c2178c915438f98ee0464196922325963074460838f119d12c6264837724564a943168c0105062ffa1e1c14b03ff3cec0459467017207fc1e185870b1606b40d984b118ee348a2c5c0dd1e7602e4045946703fe0f0c01b83b90b4e079c83587568b0f05142da890302a234521e1c1d717b216f42a788dc83ff075c06e8f3b0116519c05c83b90b4e0f0c63b85870a6e15442da87a70962079c47d875317e207fc261858b2286240247dc7a708c231dc5f347a798ee11548428d188787115484281d701ba3cec045946701720ee42d383c3035a079c3a981ff11f62fac5ed85bd0f96357429b85511e72356425f87a697b716d40a88d5a97b316d44818bd892630f942b2848a91f70ee406e80b90b4e3cec1e181ad03ce1d543cd88fb12612f665f78a05828e2f62498cefd0202056c2b18f39126216d46318d5e91f702e479d83c30116519c48187cb1e7223ec498c93108c22fc42b28bec926335b42b28d64920716d40e8852f0a2204f23d3c5651206450c2c443c388aa421469240b9817224c422a8a05210a06040c283c31a3d12c60d981af1a2d0f0e0c28c7708aa42140a28e6d1a2102e64988a0503ae037479d80b902fa06040c286bb17b631dc5ec81af0b0e1544a818455210a2fac2da8bf1098614dc033807b0772169c1e183c90dd62f8c2588be10e723e7c3d3808f0b16450c5294be185660ae45f0862b17e9281605c8f3b02fa0604498845503ae1aec29585bd099a308c62b837707ba281408280590259354614182b305c9315e4988f3b02fa060405c81d70a5616f43e18c57078652cc6a88c1a9aa747447bf4d518302539422f8de298af075c29585bd02fa1f0c35d893108aa3cec0c080b9099a308c50283dc98470f14a8940b992623cec0eb80b907ae0ddc62b852b0b7a05f43e1852b08aa06048428c231bc5315e05c818503023ceca8145878b7a315c29740b99e7605f4498845503ae1aec6b785bd0a4a14ac8428ded01724324a8a80d3099215d4a8481748173075c6b785bd0b4e3cec498852b08aa42146f68c7702fa06141ec83770b0e02e468ccbeb028a344205cc0dd00f634645ec8bf117c6130c15b80b89a3311845f3c1451a31161e5f38d5108c2354a05cc067036202e43cf814517e2161c3a085631fe937b60c081851a4b2f6c68fcd1f08c234926b7c93108aa06140c0817d1e7616d46b7852f210a315c68f8bdb08be34826b7c1d70d7624c422a817d099a54541ec83770f863cec0be8181126216d422a8c2300b237b40a381511add37b68448dec984f10bc017812c9847308c22f845d184d308e61184611be154561e695138dd612c4952d0b101f21402502c32d140935be52c8bf6926324c4295805902fa3cec95280591add543e23590849adf06040be812d020628166b78a04a9cb05f4a724d6f82a2051c5fb4a05984605146b74931830a1aeca87852f0a6e153c2a8893124563db450284232a2624bc4b593cd1475544e44e895e940b061450289a91ee2256a502c08f12363dc448a4931aa1e14bc2da854f0a6e281425886472286488c4985511817e034c280550f83ae3cec0c2818102fa14942de8c5717b605446904a05940a154436f4a058962280c0478647125d24c6498808f140954360b9950b80365402a84c02f00361914321842eaa07540c63b8d1caa0f07340b94d0d9a1a219c5f155058ef231f2a81c1d724f1330603f807d19811dae10282810ed52fce15d8bf2a0ab327464b905519355406017842ea9ff03bca7ec1c303f94d369a681c3034553ee0258a58a9f3012c09854f781de07f2a7ac4d107de114aa79c5f324961d9c3d48620a9e3444421d94ef801e004c7d154ed8c924572a4ac64329291976263865c97e71c2c5f954eba48a0962807c64d201d53a6249857aa9cf163c2bb458d8b1a13242ba54e5830a06046a487c31bc9538e071900100e5538602d822ea9bf15448bb54dd89a6126aa6dc935127d53660e294d781de07e2a6ac5372395534e2f2941b09525112a68c241299f1b3ca66c5cb0c01532e794852ca993099484354c78992198c31b54c58cc618e27edc4f31fb5530e1d083daa98312642ba54bf80b651028b6c4ad22d952f62fb85f31d993ed60e0808501ee3ed2a5dc1c102e53eb60e28faca9731e5400a469f80c21a7a926c4c3249952de079806903a640a2a5ac4bd07ca10e2a59c46b211152c607f81ad02b5085613e82150c6d52be1e386eaa94f0f8422b851b0811505623d80f30b6a5052686c14b028a3432a49c66f292552562e28638a4eb19843484819a4d222143ff94ad294201b4035881924ea0e8c1a6830b063e048ca4a885ea61f10648e9527590e649a44428549261e1ffa40cd2690ffe52b4a50925d103249d4416887303c6) (ReplayFast.packedGroup 6 0x46e444d854922860d3c61088ae8ca3031405d81fd0fea020c3288f5e8feb46e406280bb03f207f40eb87f510ea0dfc00c80850a924ddc44e47f590061f8e2a485b28fb34f9c0eb91b9018a02ec3ec81fd0fea1f8c40188010a9216b42be8581244620423fac0871c62487c1ce86b10b1647ea3f1c7e305ba031405d87d903fa47bc0fc837f2372020c043834f07aa0e8c3fa881d0fca3f8410c828119b91fd62a49143111d1f8e06280bb0fb207f48f781f906fe4f9c06480890106021c0428303069e4b9c1d185a11cee3a846ee8ea519ca15943f1881b050a3f823ecc1d72372021c7ef95170fb20b741e0882f0c1a162c41947f3803200a4a3947d9818a02eca8b81f71fbe006401487d9045e1f6e1c08dcc8fb3031405d951703ee3f7c0eb8083010e0a944538117033651a43f987d91ee21f6a3f9d1b9274e1fd440287f3077e18341c4838510123e4c40853a7863e0c34191821d103d229e06280bb2a2e07dc7ef93a709ea16e413191b904ba0904199832b2a0e1c0c45388490a96450aa8cc54f0a5d545e18180191fbe00a48f7822f017613d403c9515869e098aa89c543053954268dc881f0c2e208aa83d1b90c36183442648afa37222bc30b88a68fcf46e43f586170fcd4f9e06280bb27ce021404481f90b7215e2a81c54310c14f9e90285b9018a009c3e480bb03fa0dfc9f354e58afa488aa58c083010e415aa53c37b28d151ce17d822ea89f03240628089010a513a69bc285050634da718c3771c613cd63298f34a04300dc81087a6a48302240439240a3bf00dc31287a70f521c8a6e6c083010e477a693d09f0c751c363868d1a999333246e681831a4d51ae20d947ca8d30c4c718543b84aa3cec2f6540f810e02141898f6ea5434a8467653f7849e1812618c6ad18614e9e00c80bb00f203140418085034213d4a7b53678502327298acc970bae328a847c6cf211d4b6617d82a4a54b021c04283ad260147ee06480c70112021c8fd508f8482423a940c0c928d147de36791f6a43f021c0428370a2330df488c51f784821814358834486e30ddc1b84c1b8d96172c60d51b9a4d222228a2c64f228946de17d864d23ed079621181e522a944263659314a1ff15eca838574a0f700cc0b893569fbf021c0448fc2890b19442148fde862309dc1bc8485055a03ac054411b8622046c18f506b81de46b2825c21904c5403626c90329feb1adc35d855c93274fdc4c9861113293bf680986009cdb080c11a4d178d360c72477c8ef0246345a719d21f0bb137b625680ed0992140268bc6b70a862632477c6bb12ea23bc35b86bb26cd23be35d8a6711de1adc35d946b14dd23be4778d170d721a8c35086e70d6e1aec3728143029a053c5378a69183e24d46f68a6b172e2ce45a98aed03e2070c12b824f04aa0a9ca318601088e0b4c7de4ded8d761adc5378d17032d356e0f985bc91df1aec6ad854311de04744ba4de388ca2eaa6edc4af0865373e23e8d6f81da12cc8844d6d88d62eaa6b2c7270125357e35c86b7132e04944854d5b8d6e356a6aec6e50d21356e4c686b70d7629bc09289009a6324140928a729a4b1adc35d8e1a9a471ae435d90589a431ae435b86bb14f9347e2a186b90d7629ac3068a6894ff23dc09188cc94fb29ec540860b14fd29e635c86bb14f2184430b8a7694f31ae435d8a790c1a29f268bc6b70d76345c68cc98d024629ba179c2f3047a098268bc5430d721aec53486170c3629b450384f51a2315245334d0d82462632661c045294d321635280c918f751cc2ce4c6b8b9618e2633c1c10f1d20de1ce93a71dea1b6c1bb91b7106d318e63b834c98bf1aec79a4c57876a04f262ac107006531461208c238cde172c6114c498d7630961a28349039e509409e4c238d961802610c37d074644623e1c57b0f8615d260fc21d2441307632a8682983719bc2ff4c19803a41ea60bc66f1865304e211852c874f136c1d34c0f8cde4b62604c4db09a643ea602c1cd1c653006219854f085d2ffe01b869e97ef0184031806718112fd61dd82b720592fc637481a481cf01240734bef80a645a25efc0590a592f66323827706e20db4358811117be18f22c5c5cb2875161e5ec85870b152fb632785ec97d712b4028916897cf0414084857697c7197c87d4be1810e0b4ca434bdb8dce068a5ecc1850b15240e160823691f71aaca0748c18bea0b04806486780fe01f46ed47fd898a3122205c03d07c6127c20587a781b601ca3bbc4cb08a11d661a787578482096a1d2c3a50e051d5607b85bc8ea71544183473b93ce43fc555470f995234840c08d308b17332c0bf8cc28b0f060c6e744b1914a1fc410e880e89031ff43ef821d10c907fe0f387590eed00fe79d803f0a5607fc1a783fda50205441e1c1451b490cbe1978151028a366a197cc01028e317a190c02d025909a6186832084cf1714321826683ff075c01f852b03fd099ea26902a83ff3fec2de412786fe069205cd1d104f900fe79d81d703fe053401f85bd1206303201fc5b50a4a153c0ff80dd1e7602e40459467007e169c1dc813f0786075c03d86bb210a049c6078c0924f206cc03384c303ce1d543a9879b0e4e1eac0498091093a099c5fb8269065e2ffc1c78c05058a0adc6098d0d099e54521c7c1cb06d643ba197c2bd050630141e48d0c84d309fc26495150962))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9423084670cb6329465185ef0b3d3e8e1258c9e9edf092c64e83bb1ed31a041744ce5838a339215fc0d3017e032c5e282bf058a326c650921b19cb073c629cc95028a3242006c06f0232035c8cc82b105aa0b2c64d8c99193a081c00682330ece1e0c8494c0b8bfa1ea626c84528f4303d4819462199460f843104793849a0f6a008c2350021187e16b900c846b093c64f4011995a03bc64c861f181632a43d08011194a11cc7b78f69235a326c00f8035192e4c5410387a88023302c6548ce519561e84651861f193232b408c80690bea11641f084c308761e4c7d28f1119360b4c0088c910386521a008cc99195a17d46058ca90f42328c22c83e119ca32ac261843b0f263e943c88f65046a00446464c0b8c3e3264656811901de01a479d8ca308c6133c6298ca507c2302c64d921b05a632848808cab09862302605cc99195a314c65285f51e76328c231901b0ece1e546054c5388e23e8a5b8c2070576328c64b9315008e0a045b88c53043d3e8e64c861f1ede326c1038cad1e7603bc8d68079192e4c5400f80350f53490c2f78f110ebe1c5c64f821f04ae4d9a30fcf3b195a32646578ca31f52187c654846311663e8a30fccaf1f5232b464c85f32032325c98a8fa3249611543b387a90b76187c833c6d10abd40660268f5a9f5332b43408cb69f47325c98a94f29ee71154233844d07ce328a7b7c4d901de01a4043921b05a6328406b90330582071c0e08c91195603f464687451f4a322c6ee400d823217d42f98ca520ce32ba005c1bb00c6002c7e587411fb20044119400b8016003493b4f5f85620b2464c820704661d0c91c4f37821a508a752cfa900e539de65394f5194938062308cac9bbb22cc64b4ddb80d203c406b4d819f5208da6a5c2b50576327480c8c9a9a8f0fbc79b4d23a0a64642684cc9f06623242672c0ef038e16dc82094f706fe505423d8f452752157a66fc5f51959232626188c9195532de64e8cb384ae327a5b8c28105cd2dae1988c9e8c4317c4651931508b246249788620962f0cac64f491780ca1ce47d1879d0026122a2d8c07f0b61241e7b98236919f046465648c9897a329c04494b6916f1a042f982b5116e003411987670f06196245bc2b500ca1cdc3d28658901317cc00088089167095464f48af865a327a000c001001a434a453c06f195a0464880867b038e135c2dc85a2913706ec63b8c9091330dec0d44895848e327a0c8c1911949224e2fb83e1098a1102448c76d03ff0eec0d881fe91030d941c08f7e90f313348664305860a03cc13148758cc21c02432c54314d1161e2c391f487e717f4a7a83f290bb0eec700484d9c1a30b40a48d70908705240a781511a1120d6592828515e51fae1bc87ea906720cc1428281196d20ce65982831b0120be56f83bb15c520ae4f188d7024a2562411c823116e048c4594823823a047c48b43f38bfa136422983f3211920865b088ef1611207e1f09188903b007c226481b97862ec42fb8b6e902f016c2194815838e15da405c0550d721aec405481180b204ca405c3e91bb52026161872e900b2ebc4778b169007200c2f985f51765200e5b885f116d5200602a8d228fe7197ca6647eb9ede072c1b647e791e6048c46447df8246047c46745a18b42513c06b47db81e652323ecc641289a199434847d586fe04ba3e9c0f1009e01e23e7d16708551f361118c2a8f7f11ac2f2470f848209821c3c019005208bc3f987da85bf0224043908c84370224043808506ea1acc2bd41199fbe086c08c91b91016185c402421b9fbe04648dc8087100a18342c588088243241c3874119823204748dc821b070e0064013817d025a22748dc8549024246e404382df10f218342c58898824313d4a3a4119843646e408c81210f9a478c1bd8083010a068408b85490a961efc7b8881c8f7f13d47b888148903020c04281268243086c08c91b901060214240812103423c9c97e821926f21f4a240c21b0232020c04284810342048608b8120890346e404180870f9e4be479387c104324b621c3c019004e04c47ef8119010602140d087c523721efc1c3831f061a4b6c40b8323281e12023dfd1b9023200640138131010602140d087c51139086e7ef821a8ca3047444e421b843646e44408617023222740418085022e04740d087ce843746e410d9502870f150c432421ba372220430b80270032086c096887905bf14dc8ad9474843746e444086110232020c0428bf10342478c08b837b063e0c34191882125a65422090c89d237104663ec888102324f9c8dc86170c3a184443c8121109a210c2e1932107f6108ca89883c8243193ca3541198fb246e408c880b0c2e3f7c40241198ca21f649f381d72372031405d87d503ee200408b935106f60e0408c86170c3a048444b882f1052048c3fa882a8243045c3f387dd02461fd43ef41198112020c04387bf106a224c42e88230fd60f0409081191fc20b7c17083bf05020a1c10d83870906337a400c7d90faa031405d81f71fbe0c7c18694a72a111f567ef87d48feb153c8ad47d58032009c32881f3025a1f649f38089010a1fd444987d5023a0d3c68e8d4702aa1594a848d4b243e0e7479f47f58ca207cc9f381d72372185c3e78891023a0c7c7c6830b1c62207a328c1d7237219443fa86170fc622523fac7d9018a02ec0fe87f50ca2) (ReplayFast.packedGroup 6 0x521c3a1c0d701e61cbe8068bc48e270644648807d036a03ec58b8740846b08d464c465d89961972118d35f000a08c2000c0010e2119760c8802f089611bc23891a31789114e3a18f10847f3e8c64c41dd8e9a3f641038230832300bc0c88caf17da1d3c0ee8191195e0b5c64c82d31936081c58b823f19be08ca11fc1dd032232bc16b8c990216324c16c8ca105a6326c1ad8207162e1e920c8c1dd047e327416382c91936326432e875f032217bc78841918cba1d7c0ee823f193a0b2464c82c71936081c0c881dd01aa00bc229465d8216324c0ee823f193a0b2c65082c719360d6c1648c99040e2c5c3cf423f8cba32943978c9903ba0354017823f08a519763978c990f5e2f14030810b1926077416a8ca1059e326c7b7865d018201f458b80fb01fa131439b87130ef205f445b83b9077607dc64a48b79ede3da465647af8216324c0ee872f19320b5465082cf19360d6c6508011192a0eec7b7876b0492325a397cf6f0cba042c649807d0f5e32ac263872f178a34247b792971bb920264048cac8f5f2c5c3d784c50982314c6528ca70bde52cc6a38ca3178a32b46c090fc8f5f19743d7472f8cba042c649807d162e077406a802f0e5e3294457c5f70e211cbe229844b0bde115439747af9ede22dc656465d83ba0354060810b19262c5c0108027016202d40dc81ad036e32ac64a8ca12142004416a8caf178a32642458ca51c021ff2245c0fd001a32b20eec1dd115e32820eecb6b193201940858c9300fa2c5c0db81dd0b12122c25d84d909b6135439c8ca51956329c3ce8930891707742c4810b192606dc5b58c9900fa043c0868b1701fa2bc424585ef21b632943d78c9b0cba18cc6558ca70986159448b47af962e081c1ad8f110f4b1d7c3cfcfcd04dd197631886330d6a15ec659448b804e008407e80d703ba16240858c9316d63264087810d005e197424587a5194d122e01781dd0f5e1ea465285890216324c03e8b17036e2dac64c8065021a043c013802101fa035c32e87390f3a0f9403280fd15e2122c2b18cb30d6a18c43cf4cb38dee16923d7c1dd0b12042c649807d162e06dc5b58c9900ca00bc086810f004e008407e80d70cba1ce43ce8cab0f5e329c2b2848b07ca1d3a3d7cc930f4b0194319879f9b6a326a32ec65d1956130c3a7c7a91949197607e8af10f52329432e84bd194d197632e84fb0cc2168a32ec67d0c5e1bdc35a45898042009c07e80d91fc507760858c93036e2dac64c8b1701f6008401380fd195e1e9406c80d7099613346528cab0bee1bbc0ee87af0cb907762668cab0992329c2b280b30e9e1e7c0ad858902fa169c0ee8f6b19291e966578bed0216324c03e8b17036e2dac64c806518a61cdc3d28cb319563394684c5f3195933963778b170cb932ce629802f212a32945b58c990bee042c649807d162e06dc3884c53898a130473b4bed8d9e043c0868af10b961ad25b8c5f119592c5e5b88fa3193a0adc58b4b71804232641618caf01fa133c6a546f98df24d1a460c6ff0d5218da423c1bd03723244649810b0f5703f409e4717862e043ca2a443d859a3f8a15fcfa51e21087e0a38ca881fb087c64e80fd19662f1210fccad01fa2f140088c951a1232640d582b501ca087c22a847108ee329465185f507c253c480c87670f2a10f210fc0d3017e0afca888d0919320ad465680fd178a3cec03c91ad262a2fb400f8035192e080c3d582330ebe1c5c10f82811936191425c8633195e4d943408aba8f5717bc2fa8b70857f03f45e28011192a03946848c99056a32b403281ab017e19fc4598c97057e080c79d8079262a4dd400f884711821dd43b88fd90f5608cc80c85ef16e33cf465248c1992a03946848c99056a31f41748ca103b2072c0d088e2857f19fc07e8bc51e7632b498a8d091932325c10180fd178a004464a80e5056a32b405f8ca316e2011c22c8c9b194a01e400e801f1e7a17bc119875f1fb21c5c3ba821f18fa09fc65083ab1efd03f66568d091932314c67280e1192a07146508013194a038c64e80d3017e03f415f8caf08de16ec21fc68d0a09004e2fa84611182004c21f4ce598a6342464c81ab212632942fa846129e20b046728ca0a127342464c8c530356424c653808122ce03f46578ce519420b0438885ef2365459e23782be90130b0c404515b8b9618cc3004c5398a632ac2618ca5097e329c849d0cd057d406605b8d09193217d411b4c5383a2071c6294d098356342464a8011038607040e381c5178a468c6498cab194203f403e8caf193e092c1238cad193a325c07182b70076424a684cd092031424e7d48ca508c2130c34f4fa98bfa11bc3bb4d09828a34227b7c0e501c632540088bc49ed30ae47b44b17962e328215fcca9234605440e18c9481fb0afc07e8cac857f131c8698cab03a2468a07ec2bf19320b0c2f98f6f1922051464a81c1038e03f465582370ec63d946464f6f858606ac0e18c9501c2424c40442bf80c201c40d58fa9057e33946488ca10392070c6498c9500fa03843d58c9f0ee23dba869c4c50982329465390cd88de3d82849c45508c2119c652908519453ea67d481c5192a051480cc23517893ea611a8bc51f5201f464981c1201b051464a4fa9978a328416281ab028a327c64a824b048e071c64e8cad192e32ac07186810076131c37792370d3e)) (q (ReplayFast.packedGroup 6 0x456a11ac003194a132c245823380222f140de91a3037a324425d8003194a01bc0088bc501fa434c6578233195612fc653846f1f6e45ac0a2866920863252119d0d3195e06f46488003194a0044237872f114e46ca001c00b01fa08cc05a813d000508ce0088bc500023dbc0c88c99056a337c11a8cac800700040c88c99056a00445e28f6f01fa324411985ef047e32bc65684cf08c208d42618cab0e5e16e400190631941000e48187631f5e3d9438d923100064d7a11fc0010322326415a8f6f098a1eba119c0010322326415a8f6f046632bc2fb84c510fa1c42119cc910002064464c82b500222f1465684cf0bea21f47e48fff194e32ac39785b90c66326c7888faf0e3643f48d18ca308ea12a427f4203807601cc38d8fdd231506460c882cf19360b5c65780011ede32b4340889521da325a0c8c06d01fa3edc653820303223292101c06d01fa132c101419180da03f40c88cab099a080e46780d6832301b4656800100222f1407e811901ae133c65785f10572211c7e44001993a32b411f8001023203f42f985f5195e329416682a8800300040088bc500de3294230806d193201ac0c881dd192e094464f41dd9cda00ec7524001840632bc08c8011178a03f415f82c91932180c1618233202a035c64d81dd059601fc7888ca11fb20e4c0de8c91234606ec8698000872700445e2846708d2328c6548c4521a635d465542c984820afe11f8203195e00445e280fd058608cc80a8c9b03ba3c447d7871b057e32942628234857f00445e28f7300222f14039803d037a328c8d183e708da1132119c2c3023200445e280fd01aa12ec11982350f66329211ac4610e1108ce00881dc8407046407e800e802332dc4598cad059232bc08c806901e603f415f84cb01ae325c11a8cad0d020ac47b78011192a17cc10182331eea3f641408775193631f41688ca0859332b408c806901e603f415f84cb01ae3dbc16e8011192a0b4c16c8ca1077622cc82a42bf81e632b408c8011192a01a407e8ca5057e0b2465784cf01ae0b5c16982d91932326c6508f111fb21dd45fe8ddc85933294656868111663cec31042bf81e632b408c806901fa17d42f88c99195e0b5c7f1423187e214ca10fc2b50e3e3f6411841dd978a06440dec00b0f5506460708c951ede327407e8c9f07a63f5c8d141399f2e324a089c461231102c6605825c801f03e421e400b95e20644648865d194a077464981110226002c26284c3097a32bc6558ca70ae218bc35a86f71e7e1a2c64a85b5043d002e0c88c910042009c07e800f1956002c0588caf09b6245a058c65d194a0b2464c85f7001e32ac00581bd0322324458b8021004e11040d791011929002e1648c990cba32940c88c91162e0e4c0588453195e17dc0058ca105a2326c78887670f2a471c4498ca71e72328a058c2c9193219746528191192203ec0588f6f193a0b341638139195e326c3a285f7057d114e0c88c91162e03ec16c82d31942326c0dd90228727003c65581dd192606446488b1701f615c465380810726114c65782d9194206ec3a0445383ba324c0078cab0ae2329c2b182c91932197465285f7202d0e4e0078cab0322324407d80b102721cfc3cc87128593003c6558453059e326c03f8b17059232747b781911922018c16a8ca103761ce43ce87130e6e1df406a80fd0b1232541dd81bb0b4a1bb41c9471383ba324c32e8ca50ac615c43dd8ca68b1300445e2845303220354060800f1956077464980fd234641042db81670b39114e0078cab03223244010802701fa44042668742837b008401380fd01b240a2007c4531932003c16a8191192206f40ee8c930226044458b80fb15e216243a0807f0102326c6538635067e1ad22c4c65d194a1624389400f88a6326432e8ca50042009c07e800f01b23dbc64e843d05921c4e6578b710f49003e650800f01f6064464881bd03ba324c0888b170e8222bc65783470d9a1bbc446400f8cba329407d8191192232343a3879508a632640de8b1704961c4c64e84391ede003c3a04713849e32b42308bc488a71d3c64e865d194a232465785f70e26064464880fb058e326c2298c8c8e271e9438948c98e9e32740c88c91037a2c5c07d82cd0b121d04457c07f0102326c3198ca68f5f17dc220474f9ede1c4e0c88c91037a19746528b1719be110688894ef088107760ee87af195e008401380fd059a40743d784cf195d077664e81dd0cba32940c88c910042009c07e874f19421c4c25d88c9115e035a389cc9d1ede1c4a3a7c1dd1ede1d3c64c819119221ee40c88c910042009c07e84bb122f035c45bc0f3115f03dc39741dd9ede1ebc657874f1932064464881b50cba329458b80fb01fa035416c82d31942326c1ad81dd0e26057c2618563195619dc2d247af8f5e32747b788ae8f5f1ebc32e8ca50e9e32642fb819119220b1c7af8c9a915f197465284c5032232440da8b1700fa1d3c4578c988f5f197465284c50e9e32642fb8191192206d403e8b170e221e9632e8ca50322324407d8021004e03f406c80d7099a13246558d33194d1d3e32e8ca50322324407d8021004e03f43a780d91ede32741649013087a40ac2648caf1956329c65685f11a651e7e2668fb88e9f01f40c88c91036a2c5c3a780fb0e811d3e32e8ca503223244010802701fa12ec2628caf05ae) (q (ReplayFast.packedGroup 6 0x29e653c8d2085ff0bfc8074c85818a32123d3c0370f4d37761658fac9b6b13248b64bed8c9a2fb2054c199015136ce23d87da9b1f190c8614be38c822f8a660c07b198105ee0e4817a9aff0deca2b4d79862e50926bac6412835352e36386009a8f082c9954d33a4c64f0a688c0e3220d343e00d905c986b050c61a4d098d7e4ffa5f6c37d1af115065f6854082df16640b74ce9862a4c5a118c3e70461232626588c88cb715c432d4ce580ae3e1a671c12d025e01648b94cdf80ae00cc8ce822f082e532a257c05507d212bc21742c5858a3ff21e2c3c50dd5207e22c881e982b1aac60a48098d521ac44044cdd825604a43de4cd787ce3ec265bc69d06bd32d62a991769967193462f4caf869e23d2656c6570d0532ae1bf830103de0f72629cc53292d32a60e39002994f0dfc8bf8588994b05542b44ca3822e4ed2650c2412551327e32991a8993b133c1194c9ba0fa31ca0ffc0e503fd122e1be848a99331d542804c97843a45f221fc4cf087d32562cc85790aea072c35587068b2f035c2cb86750af249548774c93811e0a3262bc66f21f618fc323821086931b341a28c570691324600f90829907156c27a855c98a7133c1be92e7228203dc1194c038a8629c25fac63d0c6e2fce169867c8913195c2444bed8a96150c5034be58a56232a464c5bb203d20ce464883319692f1607a81fc96e337dc6c4814518812dae1038bf2962f15447a548f591ea1c0a578c64524752b1e1ce88f526892b0632185ec957b19549048706957749a449f4aaf9a2e176a4c1c5bf0d2647e431c497d835206841bd946085eb0bd40c841ff83fe31f242cc85912fa260c1bf834f151d292630c861714912a3e18083dc950f015c12f4a85825614ac9a5485993060dfc0d486fd03a6136c42c85a294eb1b3c86f485986fe216453a806f00da1bf416c84db26d21b3c27a90de93070b640e986fd1306136c1db81690b4929d68b7907693070694093929092fb1bf40e982d909b642848cc8085024e429a4bdc4670bae477a49cc6b1062e0c54907928a9263007409649178a1a124c3e185328cf31b2c2c986790dfd23d61eb83d5074e1c02467c17302f207342ba48cb80b2499421848c9811620cc6bf82871b1d22ee045828319b922de86a844a916b030485d48b3805a00c49b6914508611f9e3f3811f023a25ea457c6611865229e077921a91371b2c381476b81ca0eec1ad876a912b116c4264893897e467a438c1a500a2068a437c05700a6069a426d10329691e4e3c992a8908f193487440a981d201440544809a1aa113a008c011157a1eb430d861515751eb655e87ad15811eee2c894308f5f191494e47ad8baa2af456347ab806209f416986068f4b124c860479d8c8e09dc1bc82ac8f331904630805b21851e56326822724d51e0e287941c8efb52242e49137241e29d23b3c66521311d3e21285328e7f1cfc542474183b20efa39fc98326221d043608a8926822a1c12086bd0e021bfc2ca887110de164c1d980d70e9e285c03b84f90e7e185c60f92211272086417c825c8e9f186c2a586d88e831afc3a08a8e8e8f3afc743835b1bcd1d166d9836c8e8716541da87028e831b043378a888e7f23c45574739805e007c09647378e6e047c09188ca8e6f23d408e897c8cd319a42a18d108e5f022403682d725991c462a18a6a82af055c6748cd70502338a37bc911023a267a345c6e907a919a654b853d14dd197634586690c420d0c37b85890cb91bde34586690c420d0c37b87108cd31a2c33486dd0ab6157c2d883928d171a2c082817502f20704389c37707ad1a2e1bf818d07ad197632e817706ee1a2a388c3430f261c260e094d68def0dfc345c24d07a919a636e85b10b1219a406981c107ae0ddc0bc8f39005e14cc9f1849a8cd316240ba8177062e0ddc3fd834707ae0f54350862d07a119760e681c10b79196e0e693a28cb30c4c8ca4621a8fe1884687814f180518860a4814317c916c635586b3068d16261bf914e89170bfc1ea44898c161a0a229c2bb0b6111061fe884c85b70c4c16d443d883214d216dc37b05b50e4ea4c852e85b745249fa8c0526c50b260e985a2857f191c13b863c8553124c863426f86f643a211fd4350de108d635886a9068908ce16c91ba843f04bc93c41bd830a2fd20c8c37f07b1055e0ab8e7d050a38e20abc287050638d209cc1cb28b103f616690b8802322d464188bb1489003633e84d50c79002e25680ac800306f464888b70001000e22a8f60800308cc0018ca500de00040c88c99056a00445e28f6f00c203f4265800b195a046406b82d3193601fc0068fcb0b621c7c2f790fd0b3e328a006c00b0006329403784cb01fa32b408c80d705b232840db889b1925002e0068003194a0aa411a8ca7195e000c65284cb01fa01bc006823f043e466464d81911932081c1198001056a002c788875f0ece3f343cc878304de19641ab867f0a021274244856302ae04e211fc235194e020411f8003194a0034154c5ef0eed08fe11980010322326415a8f6f0e21087e65084cb01fa06fc0d88cab192a42447a385b91f26168a006ccaf0006329426582330002064464c82b500222f147b780fd08aa087c4048cad0eea1eb434085f3001a3da432d838d194108d60018ca529ea064407e8003194a01bc7db800105ba32bc11a82db0d9e) (ReplayFast.packedGroup 6 0x85410986fd0cde1be435b886890bf0e14132827510be1adc375888111a2421c461485f8856217c35186370dfa19bc434c011176e2cfc5e08bab0aca289c9ec8a0890bf09d4375888111b9214e214922f0a65213e057920d00a62b02425c4db0b450e3e24982a9071e15e241fca1327be28ea416c0170a26530401948258b1e1abc35485750c5e1d4a40cc37b22bd204e97c892a901b1ad43ffc01720911f8e00b858f23d62fec3a9c58f0dfd196e32d86368e5b0ebc33b8700891319bc60d8f6121f509ae320927480df163c2de406d8c8e1baa035d45f035101a6209852c80bf02a40cc812d025e04247c8404180820a1410280910e5a09aa011c0f92025008679b813c802f017c1a7801700de0084098936900d61d4c02f82f7060601b4034802304be08bc93e81f31f0101be244936900de01a4409847c8913017c1a79369083a1d4c02f82f700da01a400b80230fc501ae3a9805f00da01ac0108017025a122493e83cb06851fde1f084088fdf0f8480547e3845e097a3a9c06d00d20984244c34f00bd0a861bf8fc0819f051409f8ad0819b1d4c2a882a08197086461540bd8ac6126a02fc05f019621ea02fc0bd2256017c05e916d1109017e065805f109602f4934805f2256214a065c0cb10d2206406580bd0aaa2212065c0bd0a6e032c93191431115032e06686cb24b621dc29b91cb10fd02f605e80cb29260336036806f0c06033c0668a74817b02f443d40cb817a017c41680cb24c648b442588a909ea21cc1a4c1e30fc5032e05e80cb06921ffc455434980be0d2427a883e8027130c009434990e602f43ff914d1151032e02f9051104a212a05ec0bd06a60d2205ec0cb109e017c41680cd017a01ac03488531146122442f81e310e613d418487ef065d1226034805f10a617bc03687f704ba08644068489115a209627a8818891312247f088b124ba20923fbc2dd05f622b43fb868890bf228c2e08069105a01b442f825d05ba0f0242fc8a300d201bc02f8853275a11f2065c84f110a21b4065806900de11f420d80bd019e4b5c28140cb90da01bc034847d083a213c27a88a1019602f40fe8873105a01bc036886b03c614f442f48a1a9420c1a436c84f10d349a4949484f8d8236bc434949d109d21a636086d726d213d4a54485f9bf6387c2fa8e28909f017c0378069109e228423e841d24e221a242bc381054d1ffe037806d17d11fde30b860b11510ff61c080a50ca60aba1a4d179069222140358069002e008428c81310c4214dc97b87fe8693217c1fe87f7102601ac0348621022e1ffc0368021063e0c2c1a448138a9e20621fec7f722f220b40358069102621ac43683fd2321204e3fb806b00d2204c42b844110db153ca564857819602f403587f703fa153c0368c15280614b4972841d294a21ea409c06b00d2008400b813110da456431047f78fee45fc8bc929324fa045c02f806b00d2110429b8f71102649748a18856a32301b40359125068545fe035806d06860e140eb83bf105945b62aa8818a2cf0e141a1515b883a363a1b9c6b30a2609ec1b9515580b24e22796c50d1e592b1e1bb839d26aa2b1a8a8ca330c322ada8a7cf430c71451631b863d05a602e265fc41b26411c3665f870c9f8b272c30c89b4999302147e24cbf999206140bf8cbe998b4d844c2453f8d76386c5de45398a7e14e2040c07b010233122b6c56d09a60fd23a2c6590e8a3e5a88fc37906d9444636b86950ad2454439f4fc78a9e14d26d6cf290a6536766be8dad077636726e1c067098a3f1a6dbcdc31b6e12fc6dd4dc3898612f46e1415d8f360572877c51b008a1032869c6b50a2714542898032a19717147d18bf497f71c0c64e85bc8bd72fec40885eaa1830afc26a91209393264413489c89ecb272c4f88f65159942ee7958aa8a173157c98548e793ae239c0ef8a3084db14ac0974207840e0aec13650a78c8e174c13a8638a13301cc3d3803900011d163a28374988f145408a4a57810e311a526c9ff149a100c52b500181c6400487e5093817e034c282507d8b02288a831c37706d914fe29f853b12553156034804b18a9417632086909a7f000469f82831a8134de69b8000958b2b2c566860b15894156541853d1571410ea0b9470a053252c4a6860b1291408e357863e874f1c041d38702a03b03e42824191873a06422a3c31b1442151c54b50198d5a1ac430050178186034c0fb500f84ea174ca3b500d8d9a163c38150038766522a7fec51102593f8e60986af22a93f5e11c825e9f9b0e044804f739ee6235a7e4c47f1f7319bc87d4fb1823a23527d6c1e31f0a4dec2d648f989aa126a3efc7df11f204744c04fa5804e04b27d1c67321f53e1e0088ed89ef701f42b284bf27753dd6110822700651cae0c1872a94ff3dec40847558eaa07dc2de411f94fe047c08e897e9ee7078c4824f6fa5624fb26dec11d1b7a520a7b4c30d27053d960ec943285830b0415e8e509de72adc77989109ebf23540f188e09e7f05fca194f3d83be50ca752c38923b539f635886ad0c020cdc3804c578b96315a64ec0f719390b160df82c49cef078ca194d5181be35425ecc37917b138e60e390ca9c6b1904a634e0186fe447a699cd331f251cae0db872a919311bc46448098d46202221fc0f9087d229e03488a681fb03e407e4d2183863f5a610c34f1841)))) (q (q (ReplayFast.packedGroup 6 0x5ba285d225277e28720b7c16f0a1623a44b585411b79142e9bf895e82df02bc168837b27f213bc0b7887b143622044b58a2d0246142c41f852082df005c2c7911702de444a440c54326fe48944b3487b802e1b2c91493dd0b2a4452439c11d23850b46503926905a11e962c792ba8b2f0de413b93308a7331dc1a3451d925e087499945178b1e44a2168ca1b1442287c30b851712bd02be93480af0a72147443980170cc242fc24987a505a2325413984f30b2d21ce057851d0a72147c1684869924e4be44af42d18c96198424987a50f5e085435482d110e9147628e8a069027163c911451d90d2286c70d88130a3a1a5436b8a2090d30a74057485ba2661d4a424c0170d9a1c0c1da9112902710144fb47e38d9a1d4a29cd2690a722882383c6531ed914e629c8a1e8d8b23c436b456b8d9a1b1229cc5391c3615aa29cc0af0a72286a37cc6cd0fc515ae8e58a1a8a731b34a6a87e2853b1b342ae87e2815f49a4057829d135614e450640af984202ba2a2d4e5194902be14e89ab141a02bc29cc92523fa25721a8c15524523e4c2be8385196e15a2057c0af06a20a744d589cf0a3e236c2a08a0902aa284c97e911126e2283a14ec29d0e0e14e45138a2d12c224a497d8a248a7302bc1a886f9053a1c1c2b585450a7247f47bb8a2e8ad715ac409896b23fa24ba409d22510924f14409484992c621ec4b3456b8c9628ec42492fd1a6628da14ec7070df20d4405788730a3e0a745168961144a43cc46f429d9c360a7228fc01707023cd417d8dcd24221a8c350866110ea38d41398fdb0dfd0a76285829d0a3e0fec08b856b10b60c347df88688ad70e0405290f5034e11fc2b5487f8fa228ca43dd3710b5521ce3258a3b145e14ec4b290f3227a238c08b8381014a0bec0d382ab06c7054c132836290d7198486c486991d23c9c36c85d70a39216e285896b118632942be92252452259a37cc6f913691c1e05784ef06a11be69bf895086a349a41a846db843a2aba362c017074632ba244c645091115be4d7861713650d461a88a06855b194c05282ac8a2f38cc8e1851b23950d4650d8351145628b430b8517239a1cfa28bca650da50d461a88c5100210d764eb861713b10d4628580af143626b432286cd0a2e15bc52085cb1f7219bc31c847f04ca159c2be8707070a0d441ae456f8ade1b1436d92490db11b6e70d91ca8d8b005c8f9875107660ed426f456f8cde287228bcdaf14410d46186896a8427005c88a40afa4d227dc50b8213135a02bc1a88a131b5e283c9148be31f26162c2be847f070a09942b3869d06b90d461098405015e4bbc00b86410cc209ac85f88c10c6e428c3548874842702bc3308849032f09ac00b86cd0ea2428c37f40af815e065c28b821313ea27e40a9885b0afa3bd41c291db12b5084e0cb86c50ade084c1a889ce842715bc05781970426284437c938f124915be057819704261b6a28bc0af032e084c43489a884271b1435b8c0f0b9615bc0e691950d6902be10986af032e2214057866f18ae352a057c9f7032e21a410988850d4a21ec36d8a091422283437c8925271e273c28b89250cee18ac8d7827d0dd600741bf895d015e21ac46d46db832e1b6c43986db032e222c5154873880a222c43946db9102065a28bc6db1efe00b428b4869935e21a44d54197832e21b660d8c2314ba315a0cbc011032e0044436887e910b1aac1fa856d218921b60088a1b080a21b48d58a1c90d3101443489b2910322045134873a35628a2109d269042521ae047815523d91be635b86470dd60e04435421393ee084c52e8c1b0426004443f847f25a2286a109c21310be1be4439887b1402248c4ff89fd18ea08744ad487b90be21cc43d885f110a222c5088925141e31d410e895c91171014975829c910b2834440c50b245a259429b91e490e71adc32386eb070227dc435ca171436281c2858405143e46ac4b388e5024a1482434d1ab13611be6109885f0022065c42f842b0df221ea42fc5cb0cde18fa37cc011143621fc2028e8f10d237a44d6835b1dc61bf431f83598b7e17620cbca03032e27fa109c265042621cc1ac86b70d8a1b6c77a91d10cee18ac2be827d0dd60e0437c89f91352256c92788d88df321ec37c88dd10d6142c202885f194a26ca42fd1ab194a26c237cc6f911c50d664fb821306b2217c439c6cb118d217e0088a1b10fe101442f886da42628fa42fd1ab0bbe24b410e896686b309941ac886d06b2191c7dc887b04ca21ca1acc6471f72004442f89f9140626a44fa89fd11b227fc28583810d8217043758b3f06b22e8a43dca27141228ac51493d92355217e3238fb911020044215887b10bd22061c088dc90f7191c7dc887b10ff284c0cb8a0e90f7191c2028bab0dd5217e0088a3911c60e0437586a1183a1c02109c265070a217c10986b70d8a21fc6a9486d93f226a4927895a90d726ac927895c8df326bc92789648427217c168838504ca21b4440827d042621ac37c887a90d744243728fb88df30b4413e85d30426004437c86370dca21aa37cc6fd0df22cfc5db8565178122061c2887f90da191c7dc887310f7289c5048a2b145221de20291aa90e7257c439924f135521ce285812525ea286a436c9f9135205541b0485f85a2217c372864710d71b3405c48699e023be42b28de890bf0b44215885f04fa) (ReplayFast.packedGroup 6 0xd761bf86bb0dd607cc1ae812902561f4c28e85951f2e45a409347d38b1e1d4c31491348a3b07cc38191692886049a1aed1e906fe1aec37594810a3a164c2c7835c8a3b1bfca888675141d0d762ca885085df02bc04b837f0d761bac8f483a324463f9c2c9859505dd025e04b835d0a3a0dec18983ad27c24f4c9dc4685a616478228ec68506bb287c3e9851d13aa27641ae891f183e255228ec0970fa614723eec55f0a6914761bd8a1b12be147430b8c1f124d1f4e04b837b015e1e0e35d806c8df731dc9424097a4d2025a197c32f1c091a16a6f80ae812f025c3428a1b06ba151c37d8617227628c237dd13b22a11a1604b85470add17364da8f7112d515be36c8a2089e31a144b542ad87020ab225bc25f096e096a26ac25f0fa6096a25bc0f100f10d6663b934c842f15bc4da4097815e1aec50d84d50b26025c08b8841042e00447b786cb145209043029147116d085e42083590ea219dc50d80af09aa025c42083590b1e16540948f97027a164c492821706863afc6d48211096e1d1c4d242178b2a02bc08b88410b26035c2c789250d9a04ac27883270472148410b44f18b2a02bc42085930b1e24943668129027a04ac1a68315045e22043ed825c896f22ac70883bb1d4e376c0a28c6c86b3135437e86fb012e02bc1ac8011048228a43004359943613542ca85930b1e0ecc49280d711561bf4057809702523e5c095811706b21abc26f80ed07ea2fc410a863c86b316542c983b301ae0364455858f124a1bf437d8f97015e04f435d8d5310ce085c19b8325203224a47088e651b523b8484883df035e0b0ca5e8dc31d99085e05786bb0d6a16fc27882170a6e4e742964217842e176c10e8f711235085e36c896a812f13540578a1b0fba085c04b81190ff1025e3ee86cd09aa16542c980af012e0044a4582411156035c32c852f0a6631143028c310b9a0d3463b84b6812f1f7426a8a1b015e085c1ac80968cb31abc3c143598ea21b342ca80af0d7608f416683590d5e1acc010834c86b31b34057853306b23cec18a8828812f1b3405782170b2a163c2c986bb10a222ac06b86e90cb21abc35985110a1e25f40108097069a08e401946598d7614cc05c83590d620c5418b86590c7a4ef44ae44b789e24ef460042178b2a163c2c9838118be20dc9a884b70d561c0416b82d3042d1f7626a85950b1e164c50d86fb0dfa290405786bb0fba004412086031cfa22da3eec0af076620dc5098029010e006404187dd045e49fa509c3b3115638445098d4d06b20ce4563c13f1b51085e35d838118be12dc35786b30a1e51840d181a70b6e0a8c04f82171259290626a86fd0df616542c78593015e286c35d832b07660c9445b8603002220dc1ac8a130ff321543fc8c1f0fb9284e45580d701da25f21acc6bb0a661ad41fd835890a31aec3759351096e22aca3081a2906f0e049a889248d0b087449744d5a25e02bc34284d5033616f429586e90d9a1bfc41b84cf017651f42804837815e1a1426a87db02560e0437f80fd106e09841318239045d20de05786bb09aa1a14094819b0b7a149c095832510191a1626a83810d9a1bfc32a86850d9a1bfc1d983b509aa0e0405784cf1156035c079800f09be03b44be853318325384131832b1156035c079800f09be03b44be8533183220a6a70825c89ab02bc35d86eb0d9a1bfc32a864709aa1a1608c882910a21a143ee44d5815e1aec3758a130c8e20dc09586cd0dfe0ecc520852b0a4e2f8456386b1062a0cdc494822f17d213548734be981ae03cc07e825897c302bc36686ff1482149c35d8325158f189c35a4a13815e1aec37588370d9a1bfc1d99351099e283e455902501ad20de0e581c52a2212d45f844b78a5e14cc2db81a9034612dc02a95011f2d0d561aa8836941b0e749a49344907b487c168c301139d05be6ad816f0b260304280416f9ab6165444040af815e14dc916816f141a0b44509883d1b5e283c3208d328a1716b49c68f82815f49a405740ad81d602b2057c0af05a205bc5068a13244a4efc507416f82de4e1c285437382a60c2c8b84017802e0dca557c0171b59295e00b8a56950b005c6644a75802e434a289c0170a25299600b8ac69483005c5fd4a39802e33921d3c017074d28de00b8f749457005c8214837802e20da514c01719b9289e00b8c9c944b005c65348f5802e23d2508c01718a5282600b8cde940f005c5424939802e24e2459c01711651ef600b87bc85eb005c17a4767802e1d9a500c0171f6d27fe00b8d2293fb005ca5f400f802e003a119c017046527e600b942a93ef005c83d49f5802e44da2d0c0170b41273e00b9026874b005c1d24267802e099a4d9c017299526c600b8be09357005c96f42ef802e0bba4d4c017290d25e600b8fb48cd7005c335477d802e1df24b3c0171afd258e00b93ee92bb005ca204951802e50da1ccc017073124b600b941089bf005c26f4929802e505a492c01712f1248e00b926c91cb005c9eb4319802e0c6246fc01726ad236e00b903491b3005c95948d1802e486a463c0172029230600b9198908b005c42248b1802e3202456c017221d22ae00b912c9153005c88648a3802e4402450c0172141222e00b90a29103005c81540d7802e035a43dc0171e5d00ce00b80328a43005c794450b943605bc70d82d1015e142c510416fa4d2)) (q (ReplayFast.packedGroup 6 0x21a4a4289c482f304140bc418788da05f412086cf124a025c30b861b143e279c08e81d90ca2150c536818715163e344e283730ad224f2236c925012e185c30d811908da23fc48d8a1e88db09043678925012e185c30d811911fe287c4ab85370a8629b423685950caa185c30d8a1f12aa046446e861715561cec37949578c2e1b5c4aac8f127d1165633c90031156165246ec8dd07520eac43d4927a446136c6194925812e249430b89270ca2262a49dc6b3125224ae20f9138924b249404b8617124e450a236c2410d9e046493386010d5e28a4297846d0a65249604b89250c2e23fa492c0970c2e0464492835d1555249604b861713ce025c30b8925124f152454a4925812e185c89d8a94812f2a7430880971535247e0fa8851869e196e18083da812f314404b865b11fa21a44284713872e1c4a41ec5bd0b2221ea32dc6cf012e23f44f28aa104820764a1989c3112e24ec2b4d12506260d3463b9250830f1aec2a7916519c6172c0834097812e20f454e4097953a18740c381190ad219e480180971156196c2ca854f14d116562de859510f5196e9bf89868ad318740c386d10232196c1a7856f0a6e246c8a1856892370dfc0f9834f11ce0f5a35fc39f10f5196e4f282410d9e2a8435f891b11ba0e1432d83bc9237450c4c389c307120c341df814d063d24262b785890aba239e1cf88e1874221ea46ec31318c652aa0c3c1871521235612194628ad7059c62343498b9627e20c3c349030e15241bf81190ad6450c550489d88f214ca43fc6bb260a41c21a4c34913c9061e0c38a9090d30e5c1a78c4290ab2a1c096418790aa061c48448678d82452a0c3c1871329215647e88550c22219c1cb834f18862a6a433c867030e255a433c5490fa1215647e8851938652144c3484985c63fb241ec61115351ede0fa8a8e8e7f126431b4705942e160450c46958c9a0e04963466d870202940d2466785ee53ac87b465b8d021bca2b7c1f323d228946ad4569842e28f45248a468a8b19c433980d68a1719c491e84d121f5085e934821686a3542c55742f98cc2190443a8fa10d5a1aa432d836e842f025c45780ae82ab1aec79940af842e02bc0aa82f913b228cc0ec896b023a0d44497837385fa062a1a8c11d0e823d641b9831e85f3055410b80af05f2274c0ed854926fa16b217cc217012e142c50d4155842e02bc0aa8a3313b2076404b85470b5a15f44354155842e02bc04b81550a1625544e98187823a152444e4155842e05f417c89ae815f02bc10b80970d76286c0aa931f06a213c40c3896a86a3142c48f8955043a061e08e832282ab085c057835113b225ac4da81d9023a05540c3450b83b20efc1c28daf1f2628721a8c2171436025c6d789ad143a0d4436586670ea6285a177c66d0ea1085e10b850b11aa1c1417788e08a17151c05780970a1632cc366886913b23eb4519450b93aa28bc177c6cd1f59085e46e8a1b012e02bc35d85a90d9a0bbc38187010b2a19b410b42ef87660ed410bc21705de51d442a42ef8426212210bc8691441025e04b86dd042d05560a9815505de28b21b8c3fb022e4cfa10bca1f1436025c0578371042e25ac08e8323184213c210bc61723961b5429b86930d2a1af42ec83fb22e6085c2a289ad06ee4d142be93370ad1085e4398960812f274410b922d143e025c1b88a1b12be15bc0ec811d077e225c18f8187070a46f449740978a16269404b89551f623dc2285c217245a142a362c5210a5d142e51086c5042e025c28588dd143e185c36a86bd1432077c7c18385157a1a0a362c217012e142c51d8a2f0a921b12285ca1f015e142c04b8a1b11ba169c51086171b5e1b5434a86970e7e26b450e8155194a0d7c2be838511351c16474854911c11b1647187d1145d15be30b88728a1714348b294e70b1e4a6a1aacbe719c5085e04b80af0a6e085c4ea88d506aa154495789d286ab275ca6a89d8842f02bc10b83550aa2025c29b856f0a161c140ec83bf070a225c77a8bd9125515be05783550aa2025c362435586e2286c29b83550ade291432889688adf472c43f43558a6e15bc1b88a1b042e14dc05786bb2396076444b892f0c8e46a210bc3552406085a285c8e70a1628c2382c1df273d1b1629b88e11ebe4e7a2b7c6c514890dc604b88dc86ab0d4c10bc537012e15bc10b82f91ede0c348988fa685f3238ca42896485df1434a7342ed822a1d3c019419185da0be406b416f8e0a07143db40eb866e096204bc2ef015e1aec57880af012e0bbc075835503220e7490f837f0d761bac342816f06e204ac14f812702c21b3450643718a6a06a402a829e86ab1aec1aa8af10d090d561ce81f303de07a41aa818d257a31741b886ad14ae1c021aac52f0d562832075c09705de0e7490f835505de02bc35d8af1012e0bbc1ce921f06fe02bc35d86eb10ce03ac42881910352049c094812b0a56149c0b087ff12361ab4831855f0c564f6c41e491b873a487c9a287010d6a19bc314909112c503ae1ce921f06fe1aec3758851032203ac14f921923a604ac0b08533139e1aac33a870090cf0bbc04b886705ee0642433c09710a307cc2af4841a2ca14bc288806a906f0f94805482987960e9a177c0af012e0bbc3fcc37f0fa71aec830406b80d6069a177c2ef09f90d761bf856a85df025c05782ef0d9a0d7228ecf97024d) (q (ReplayFast.packedGroup 6 0x1848c94895807a2252459c64f2185224616e88ba8ffb00744594793869e1e4a072c0e51121086e10d89f68623191c18847118e222a92161c2c30ff9099e7ef826693574d544d545a58b4a1d52509c1d510f5284602c84328a531ad482985290859283e050805c908b10642af43b18cd2156c76c43af87620ebc42249ff812e1b624f7c0970da9276e11482f704c5275e0f99467020a049a0b1c0bf02c51836561860d1591270e082813093430a6c8c1499d8a8629b2206c64f1425005600a8789081926662a48a9084770464355823b0a4125de02b853492db04b4019840f155d25a698c8a908a7725dc29d8a988f2b0e0404f879482d70de4017801b1356237c138816b01ad160654485811525256e388860d10c9210629a91d3108124569ca89a88f870ffc52647438f8645922f3c65321d10fae097800085e7324403c40978232025c35c82f30d9a0fac2e286431b1e4d4c21489290d6a172429043b78d7217841db43eb85e61b3404b86b9023217143218c511856363c7b385c904560fac01783170d6a29d40878fe5075a3dfca4a8fc30cea126c20d87430bcd0fae32185c50d720faa2f3c6d10bcd243e360898890bb228c1ed47438d821d0a3d4c7a9212a1bfa20ac4152641187602980570351152e2e1925907ce4cf2279ce8b10ba39ea1d9c26306560972177c3b305dd0dae20b836a85e7025c279915b0a9613cc1798097121e1964a3684171efa14dc48a861d12d924568a189a0921f243c308935a921f25a430a89988a9713cc04b915b0a96187430884f3012e243c20b946d1439243e2a5861d0c22287404b84f30cb236e498385328a9713cc17980970232190c6158d8f26a6172410c841d06d6152c30a8a1e8a9728fc2a58f268cc7153c8f886630a1e2396288886689e713cc4ba854309e6450c4c744f3812e23943088c2b0432243c38884f2921f025c6c786cf0482543c92c48e5a6fe0bcc53648c38a2615d21f5c86713fa27fc1f583132289219e115822300651efe8d385c9045600ca36bc39f0685198e2f486af0a5913ce36b914309e514c606080d50a050dae2e1842912c50bce17984f5012e501404b864906d64d4c17983f70d72046427784fb09ce172429894390a4224a4019946d1a121efc1fd8c2b043217843ec916f01ae0e0c09d816b022a045c331854b0dad198e19186628f7f19242e49353023250e401989290a62139c27d86b90bca4dd455786a902061bac7f283a90705198e48a895b230a230a1b5c0970da20dac68485e78a821b5a298c119069e0c0ca7689c305b2289c1d089d707b90dae3678c730b86090464d841526790bce04b864902320bcc2e4877d0036179c20e852106d604a4299436b8bce0bcc04b864902321df400d85c90a421074331836b0a6214dc90a8a0e8cc7179c1798097023224e4324877d005e485420e86630f7d1fcea7f81a08bcf179c3688669141d1efe9ba906904aa19242f2937520d21aa4a3746978a762942331c537141d179e17980970c921b3c2e182410f7e4962279c6970d820c744ce44278cc63fba179c09707ee1fcc17984f30636450c4ed84271486219c51a44f38c9204641a7830329da28446309419272a133c80f80f310a2239438982610b8a363c6479445066e0cfc4b28fee884f185448787d115690ede29286b486d7040c0968057023217b42f3842913e90bce04b83f70c921ae4833831b1426172421382f303f627bc18b836b025e0edc606810f066a171435a43b78c9250ea1b5c0970c92172421389ef07ee419c50982f303f60c6c1b58103144a286427991ac86d7025c32485c9084e27bc18b83f720ce284c17981fb06362894114812f24f249148d682530492030405f8343182a0edc08a836b1a92514441149ef823227ba512cc2b012d0bce21386490b9204641a7830329da284426784f300f20bcc27085c52986534c54292ca943331a46a4814b1c19284e2119175182527be01989f5082a4a2a4f3d497144e122a270c4f309c2035a4edc9ef0c2a276a3f9c0970c9204643678c7326f2170c02d87f326a6090e121933c8fe7025c64d809718e6170c20a941c8e8729ac9bf8988832f1b343a1409793ce065c04b87f309ea2a6c30a8a1a93cf186c30681970fe6025c27a8a1c832f025c4f381190cc2065a4b5c96b10e9279e4f38a9110ce284a0afc0ff02bd284e4f387f31535279e3f9860d13ce2ad42a48a0f9a121b5a4f3c60d0fe6453454949e5881e24b24ecc377072e4f3a4ebc1190dd24574267895693ab006c05549c382320d3c18189c307b6133c07b84f503da035c16b93ea93a71f2c26987c293a352441a1416383d20dfc0b189cf90e202ac09349c583d20f5a4e1c68b0d21085610a863a8cb713fc80f865a936b4584a8687ca8f8714343e149af843a208a4d6c0bf27012696a3182438486258a4cac3a1073e21fa4b5c3b5076621fa4b2c6bb0a1a1ad24b1c6bb0a4227e243fc4e510fd25861d980d687571ba434843a987520eac06b48db924a236a4afc5a3039a15ea4abc4fb01ad255627d893d89ce035a492cbdf0a5d246e79d825c91ff016c8c648dd8a96288a45bc54312e921fe27c80d68fe7025c39dc6cf04821fca328c54915311656286887e8ad3132c45b446d83a6035a0c3c40f0065025e04b860d0c2e2a8c04b8617131611b404b8617030e) (ReplayFast.packedGroup 6 0x14dc8b9886d121d25d641191c2928738cc202897491e30994a0642ff85fe30ac478899913fd23c64788c1711e2308404b894292e70874144494393fe152417f8973183e36bc4a1497393fe0bfc9ae48f1812e3e544ff82ff0ca11d5e1a789e685ff025c61582ff0eae0e8c3669223126a211436a475785fe025c6158f9515410bfe17f80970eae30cc32a88f08cef19dc6194935869e090465094091ff11d5e04b893505ee1d5a49ac0970f8e22be7ca8c1f12811f1e04b87b79f2a263a369c0971f2a237436c42ff98560bfc369834f06060e8c9118197124e0bbc1ed81f50b6e13d47de85b1184d1b4e3db84f51a12025c52188dd0da51ede181875885ff0d3c04b8c2b025e0bfc3e38d4c85ff0bfc1a780970f6e04bc72189af1a991ede04b8f95115e24d217fc34f05fe0df488c92890f6e139c468493593023a2c4b948b7926a219460f88b6804b00bc0124c278a5e2494613852c8f9317543e44c238a1a308a61dc64318752b162e88ac497f717445fd40698a1e01a2699c08512ad0bb651282ec93ef04a44fb4ca783723dea02fc05100bd20b6902882c8a7f1adc29f4c3b81aa432a16dd33505b5080e071820286ab0d548b249b583821f2a2c6c7cb230226d2188d1e90b1a329a0bac27706223a94699801b003e458415f86b102ea454a15fc2bf2182126a50ac6bb27f92576323827722421fac2a2800c8f9310142008a148ce330ec22d8e3c890b1ae42e18485082e1f24338836a8f931f2428689f8918725744614f018da219a44ff48f18daa1a0c47849f58626318c1b744278b8a190c31e842729292216442863693ab1abc4fa85328eaf0d3c3ab891680d7006c095806a8a3b275428e49cf83e60dfc4e745eb820e17aa4ebd4091ff20d0a28ec1f313ae14723fdc1d10f95086e1bb83970ff609ec10d4ef983d2530a47ac3a30d9a23d20b9d51102e53bd62dd8e109dc707d43b34ec5a3a2354ca2583da8ce309d48538fc30ce2126a752c31100aa1e7274ec1cd01ad3a3e2678bf4822b09ec1b4811500653a2e90085430d261b4a742c47f094939f605f9390813302649294207a0363f3c1034e39907e3b020bac7eb02e938a6437936e8ceb19dc33a80d69343014c4d04e1f84ca11fc7e14dfb811e294a6f4c4e9287929ce539840514a9373608190e2891f144c24794130ae92a562af8a9494673b345198ec49b870b644454dbd817601e26d6d3f30de920fe52d883e95332a646214d7f9836035455e4d75847208f460d4d698d5e17442178532999b18f431b8677235d32c649b8a4f011e23da5e5c1d9011e32c45e58ccd029214ac6684d4b883e4582699c31100a21e72691ccd117aa051465e4cf19932034c3aa4ce5990611f266fc47d0fd2085a66ec0970761332623c852e996f1d9c31c4a7b8a2629ea657c5410da529a611e888a8f571ffc3d58032911749eca3285768e7f29a404387ff0e7e00ca43ac6cd0cc242fc43a86ff111609aa54dc097122f342436a48458d822a6a28bc917092621142958742871f163c4128517071e4bb2652c6cb0cde3292626cc4d1ee5329e3dd80d6994b172c8cb82110c01325607c8c94933b26745544c9d8a8a18da64dc5b50b76075426f4c538a5e1aac9ea4a77a2d6197c0188c528f8705b408a461594b629dc30a87c28c4f174c3134c95a89a0c22648c5cb1f4646bc31e4c81988e14ca313c7ff0c4e021c5344c73a40a31762898576988b30b46228e0698b30fc486d4c578ba21eaa607c0c1018619f2313c7ff0c62189c0638c0e98a717446214ac584f22fea53bc6150c3629da53dc49907f1296e5628a5b14f529ae32290c714d618da52dc3ff0806296a562c4010806293a306c60d158931360ed81d913d5311e35791fb0a41311622d8e088cbf1134921916b01aa08522c5c58b17c6197c9844c438c8235d431b4c23805e126487f4abf81a202fc18446118c16252a306c60d0c22185c55f45818b02293260ec5450c05306e13e800c89a3134431f4c1987aa09141a14ab58b362ad24e8c9d107b5303e2e88a691ec619f23d5c7ab17f712448634bf19a121b4a5f4d49107ad2f8623c826097bf4e5c2bb4ab597b23b5a548cc6d1c2205146d44581952216043059319154116062c08aa695232ad43058a90956b160455a4bd9a86a2ab2564c4cf2391282e322800c93f727ec5054ac3830201023f4d2ab189a3ecc3f4472b9d6e37c474c8eef1ad21cac6824abd9fde2fd2555c4cf0cf92a8e965839718ee0d0a54ec6450971279e4f392889533531424d4a958a8e3b62549c33f04c12a3e2a38f86951739840a48d889513191c87b4a87950e17cc2fa8ece950f39742f88e6694db33c472082851d090036006863894d70b4c13e4a698c7218ec04487fe93cf47bc4f34a359d3e3a7422d8c58942f030406881f88e0b1c1450b907d14691fa662687e8949b293454a4a4994923b02528ca9703b62402526d3ab15552926634845b1d91198e20e8662948f463c3de89f8908b45944229160948b3a9479f8f709487025c7ca43b7876e14ba520c0ff16d528fe2c7922683cb086408b81e493eb04ac09489f4947b15845ca4a338fb6116c6364a31916a22b250ac217142905ae013816a8ffb00a43fe4a2d81ee38e220ac5c70829020603e8080944b143c9e84a078c92534a4fbc527140d001e03380069177)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123e2478d7511f60d0c8088532892b1ba4248c48f1aea23ec1a1813d202200b46bf8532891f175435785bf28f2404429983fb1496177430693e525064fc2224c73b09fa26ac03b83010e1d0fe665489b4875f1664911435f8d160f5c7b582d081370e5c1cf83a10d761914a57809b06fe45bc1ae892314f5026e1bf87c90c8a1aec36782410b9635e46248f970d660c5424789291152068c3d5809b092211241fc40ab86fe0d7435d916f02c602ac1cb83a1092a0e7c1c284fd17b20d841af8239067e0cdc1d7892b101a1ad447e81290b7e14cc1fd8479209617721d7cbd928c21484095841f10e214d40eb85370b5a2a5a1afc35f00ba197462383ae8cbb0c543d743af91fa2f84299812904c21ffc0198077075e035a1afc5d506be305431386bd0dea253c4d18acd29462b2a313c92b0d7641c412d436186fe1aec17b830107960d84a309443020a24ac9ac44958d9e09042e58c4909fa123e9e5893a86c30bdc18083cb24320f12055c7f9015508fe35d86cf0b96008465040ab938a058c05586bb06fe45bc1ae84fd17b2123c34583db03ae0d8402e8495068608e447e85370b5a2ae455b8ab327e608fa24ac13d20221444299852f08f214dc13185ad04322adc63a8ab286c302ac35d837f22de0d742ea83612596059463b818d0b621974299852f125623144d9436186c20d7ca3c8d74891f0dfc168848f259631dc2d8947904f724ac1d7827a891f0b4417b835d17b202ac35d837f22de0d8411c835f0b6251e41eb81d7075e24ec1a3892b125a1af429b85ad15722adc559823f8cae08fa1d7c495081e4e921afc17b027a4044288835e86c30d0c47d817b20220d7e9c5853281570dfc367824110d23284a04817b027a02fc0f48ef9024e21c417b80aa82c71aec1bf916f06ba14340b192ad0c4e0d24674848e82c7058c2ea835f07420e7c9e386bb06fe45bc1ae87fb09fa2f941d7815302ce1ffc1b085a30c8e003413a882d20ee1cfa2d1c3af06ba0e845f281670ffe0e7c2d184971956035a2d1c35d07422f940b386bb06fe45bc89a90770c7e0f744cc818d13b90d861d083850a1a1aec17b83cb05a2125c89a857d20ee18fc76283610d7a1bd44e6435f87420e149e3835d0d9e09042e58c4906162f940a9835f138d058e28686bb06fe45bc1ae8163255a327431341638b463be417b81628b471aec1bf916f06ba1fec27e8be5068651e41d781670b45370e117825a9b5f1abca4d8d4b98ee2f7a64ec2410d9e328449a88fb142b31dc2bb46278c8a189c0e647d3942a07cc1bf87130fa60c424e2c37f0742271253dc0110abe151c618890f0ba61aac0e6859b17b23c722d1c239006620b42078a7b09ae168a1d7c12b1a950c46150858919560bc41d08311075d189ea7481670c4d309635786b318491fee63b87fb17c9314e97292e3068630546e1901892d71b344b54c3180d224b4212812b0a690f9e32c86cf121e09046298c9d0a5a2794871803307ce30c2651c2410d9e006c03a841f21c6097c359930293cb0c5c08189e4993b006c49286b321c5252e497860f1295266e4cf860b13352fee189911c935b3d8484284b88a7b264429e897e9357172c4d5416b875205aa3d7c221201d073689487af055253a44d681cd14ad292e525921312952f962868bde941f10945074a4ba51a484c4cd46778746249c0cb891f0cee035a4f2c24125c50d86132821122ce0d824eed16522c2157c20f89b3881e11e47eb80328d2f1a5c52549af80ae08ba4d5c6cf048215143004999a60a22ba4c0cdcd25c525d62a2919692df08e4110825a89ab135412f84b7009614ca04fc09f00d5259e0f694c292c3100c20089dc8ccf090436783db1942502463c46538ca6090433389e70abe4dac03486cf121e09041138a370a4224a4a04852f25c60e8480849438a42309a483c90705c912465fd841309220a5c25c43f985ee0e0432387ff1512380415383f903321254a6188c107b5017604f822700ea107c095805c921f00b418a823921c523f64f289b291e73e447fe843c91d72f9451948c5845e082c83948b7a362097a457c20b045d22164fb8491006521ce7f887a6905b5004416486d849618023e4c12b276d026e322837f1f2e069404d84af19391f1e45b8ed88f3b040c9cd451d85b2465a0b4cf711946476a00bc169229221c400b427b84f6259a188c50d06210ebe4e7851d1f2d09de35d837720c10276322837904ee1e74051809d17f6020c18c89ab256e0ebc33a848d0c7509ee13d89aa8f6f4a3c2af92b48ea3073486e472d83da3b8a057cc2b015e23f404b8873130d164e3578884875b11fc1b8c2650c7905d60cb86cd0cea1bfc3a8859312c102be0578175012e25bc138c6d91c660dc48e14175815e025c719817512de470c0928a4a82eb231447591c30a361b62057c271012e02bc8e18c1f0f8e05d408e88b8815f0bfc3db8c2b0da2025c7198401015e1f1c1d6935d0db10eb695286cd032e1cb443d427190da025c60f87c70f6e1bb471987c9115e3c0418983ad223e09c4952819710f522be04b897490db025c4a147b78f8e025c43687b7012e05d445747c7921e1f1c04b8e3323860fec2028117264e025c8e18daf023a3144479490f8f8e025c71991c307f6045c993886d812e38cc2028f9514e11f1e3e38097128638cc36a86d907f6) (ReplayFast.packedGroup 6 0x139c229cf870a82098c11794e112ed0af6074834f0b121b742ae82c507b60c0c15e86cf04823284a048235027a54442ce941c87cf39742618e62857b0d3c1ed82f106060f5c389855d2232247c0088e1105d60af48d6824d11f6135215ec34f1d7e0bc41dc82bd0686097c7328c771ef2379c3b08e8685d712ec228867d1d9a131477042bd84223a1c15e807f18da0914721803b01c206c434f8777029623ac6a642c58b7603a2147c34304be08de687813c81d31b741a7855f0a8e03a40be837f051e0e841cb82c51f0e17bc3678241121e08dc17592450f564b8c18b81a907ce53e2175c34f1c1a199c7308c6905d6038417b944b05a23a0c25d84528ccf06bc0d68da518ee3792175c37f07b908de1a78e61072e0e7c1dc83cb1d460ad411b8fd90eea0bac922906b20610bae7308ea3056a31a412c80e305ca09fc8d78c4f28a10b161d0839f06fe0d3c18191411956035c1758c69248a41ac5f682c485d73a8c33f8b950772038c162827f1966193479a82eb0856433c26487731d8233bc768872721f10b161cb8608851f0d3c1c892e71f0d03a636e85470abe0d3c1dc80e9248a33bc147839f07420e5ca6b8e0d01ba0b142f786cf0482243c730866704fe0bdc75182b5120d199e1a783b904fa3a0c7888fd90eea354475182531c7e3b641428097091d0b162af854729ae3e1c94480f30e7d0a3e1a785470abe491467783911f0e19fc1818ea307b6037c7a7828f00c63692074c6dd0a8e157c1a78c6900c203a47c3867f0606276475180e3051e0e7c1d0849522f6112486e8ed714ee0b141aa812f14310b163828a4908821384a85813c851f3a8c1dc8ebd07b60adc7b58ca905d2114476b87710ef23b240df877b238a130c1628ed1239e3b6c3198e8281d30d3c367824110d2243c1c880e91d060a3c7bf40e987220e841a782411cc231a41dc901b1fb21dd40748e0d02963524808844081d31e3c0fc80e91d4635446774391869e090473086cf121e21a42f783b91d7a3284333890318ee0bdca2587631bca0e4474149b58a6e15bc334484b9186502c4254995883a27542f24991946e0a92486ca03051623a21f8d09129ea113c1f885748daf23a448689110dae244a134c66304d20a844e282f110f502b63b280ad25aa098a134c6dd1b1e30ac1fd821904d22606965839706ee31dc60c4269823e09a4960898c8efb1ae4321922a8daf184c656465384322b02213c41b132110866c7841d0435106e324877d0036172427c94ed060627642758981132a4b9c1ed837f24de32a46c7842702da3172208cd750dae306a10dc6b91b1e30ac2e286430842104420d82230efa086c4da86cf048235e210dc55b0cd24b2c10d81650b36194a4dacd751afe306c28980d1073e352c1a149b38b8a00324c8c6490b922764a7689b307ee27644c8864926a653b42e489811166171454c49919322196a329c11f025e194a4d9c5c5140d26ae08f812f1a7d260631886332851196e324830313b253b4a0c84cf1302196c0798a9285df0bbc18183a310ba488a459c423116526661bf88f4892323d437484910d9a29941ae89808923249c91183a309223d4c0e8947b298526462af88e48a971b3c120854b1b1d23960348fe311ca304a4c0c50d0c8617144b28c2310a624a249dc6af0ff651e4534949a8a730c4c29c836e926308bca709302915b08bc627806a915300843578d4a8bb7177c2ed85c114bd2276367898090e32fa41a148519e6251823fcc937024a22fa3e4c47f0acd1ede3598315062e249429788fd025918264e2837f07ba0f540f7839f0e7d13462e5854501ae134430447aba02206a2118c73904611c360418019010e00a404284b10fe208bc3868d351a3634dc1ad83cb1a7119d608e88be8c2318444a6426992fe09a44de448d891a133c10a43af98660e8c1d788510ce9194e9118bd91acd16ae39c844e8b3b1ce45124517913a14ba11fc517047e0e842ce830309d6122ca6181c30b620d0ca3c823914d6157c79c852c8b3b08fc1d0851702763084366922318ae15f40e885b1068e24a43a78925022e14dc2d587aa827716741d085d517b2166c329813b08320bdca6181d7038616c429687af8a6e16b62d68ab9156e4a0c559413b8b3a0e8432287af027635d43578533022e1eac29685370b551eae4c88945043a272209dc0d1046a23ec1a18c1b0a6604ec49846538022157c2a38f1c8b3b0e8406986cf04821cec47d94090f6e199c651901c847f08fc181859d073e1382247c94503b622fa11fc517047e0e141d1848f0b7f2f642df448f8d7619141e286cf0482172c6bc8c490d660c54247865309da26aa247c7ab0e9e012c02b8262847f145c248823f05ee167211fc23f0a2e19143d78bd9091d1ebe2ea83fb08320044525451784ee145a012c3a101a6034433e80250c8e0bdca6181c30b6251e431b8abd0ba3126c39c8532804b034c068867d0742174437483d7038616c41a194790472084461480250c7d174633e8215093600c42e88c1a8e7f190406b876709920852224c6e907b90d7e224849117b20d7c1c285bf9b5a2ab21afc49106be0c0c2cec3db092b03dc0fc4491924e1674911435f889213f41af864705ee19741ed8a171ed622b45448219044e25b4623802f09362fd42df94790bba4044986435f97b2112424a835f0921)) (q (ReplayFast.packedGroup 6 0xd3c1ed94910d1601d411c852104921ce465487090aee05e487b847b00bd05e6965834f28f208e4108817909d62a620bcd2cb069e51e420841658d7601d405c823901d2145a05cc52119922aba032c0630dba0d3c03286cd11ea0e8c9118999126a02e4334855b0faa35243f392fd023d02e61a786cd0746488c47a86e70dd2243c4cc8a65124e308436e80b910520b441d781d10b6251e41a39145062e1edc4b68537003e53740fa92230afa0d3c4cc86cd14ca08fc5588f8f121502e61a786cd0746488c610892707b63d4c2ca826280cb018c36e834f00ca1b3c120870f121e0bdc12f89af045e328c0bc40658dba0d3c03282f701720594334855b18d205e40c383a1079640441e18e0c830f1f5443841798cd2156c6348aa3077235240bc83cb143105e673083431d7a31dc6f2876102963a0c706944b0386417a0b2c34f01722a8c03280630d7603a40b2817907420b44808949b030e46c40d784970aea136c31f41af87961b741a781ba830f02e41a7825e82c70d3c0b18a9e82f30d3c1a19011020627141a7885482cb0c0417b834f02ca0dfc18283cb03d20a3a0b2c2f7069e05941d083cb04be08dc93c416586060bdc36e834f06861fec0b281c30579059609e8533005a538412f40b980ca0c0c17b86dd069e091405c86690ab604ee76c8e3f012e2a7c308821d133502e605c80650472018c09d92cb072e05e40b0816482f30d3c13b413b8d7602e4032824504720bdc0318211027604ac094852102f20cdc19f880c82f30d3c4e28165825623f4094803305e20c041a782d12022110ca3c8a0113ed04ee178830105ee1b741a7932502760e840c3413b86020bdc99286dd060605940d7813b153614341a78179153e18449e6899a82f3384493f848e82770d3c09d8179012e3afc7088c6d1d0e390c6798de701c22b0a0d7c30105ee4c9436e82f1069e061e168813513a605dc49182fe82ef166c5ec8a6d127d0596181834f0f1e3daca4881ae8173019417882f70dba0d3c1dc81650cd2156c5ca8ed91a92025c08f817d143218841e581e918ee0d0409e8ebd1bca043c7fb92cb01723a0a0b2c0650472018c1a7817725960e5c1bb85390d5609dc0b285331256061a13bd2cb18ce1c4a0bbc065069e05dc1e5833d24f105de03282f7048a0c0418180630dba0d3c0bb837f060a07a41628276860b068c0d48851261e14ca13bc37f0d760b740eb827707a10b165f2816713b909de2cd8277012e3b743448a4c84ef2f6432287af108105de03282f70422091418186dd069e09dc0bb82bd0ff6277428683170f850af61a7813b012e384463682bb8296353209dc34f027600920bbc06300ca091417b821104ee0c041a781770ff649e20bbc2390dba0d3c93c8177027a006c64080a70832161c057835f121509de1788303069e1e3c7b587a1035f0fe47a19479069e465c0124065869e019413040e98d563092032c065072e0e841cf80630dba0d3c19e80e90cd2156c7518c691b4a1884097942d01c62e5422a90f100be07bc6f28cef01ae52bc03e81b5006e12ec34f82b905663b6c3158e8281d3019419f833704721aec0d780e9025604a4290880c81d30d3c07481af00ca0e5c19e83a10dba04d45f281bb837607d604b8a908377166c5ec8da6835f0194074833d069e49e2074c065078e0cfc1cb83a1092a05543238239069e098c2ca88ac80cb0d3c130834f07b6018c36e8455047a019407486690ab63af47518c691b4a038c15b81bb0c4204bc0f7818d1bca3be406b805f00fa12ec5ff8cee82770d3c09d8a9e81d3018c074837d069e1a2c87440e9869e01942d882391262098a032c34f07b61b7463b9491038604f40878bdf0b360194334855b1dae352403fccc5024646845384065869e0f6c0e1813d021e52441c9406380c619dc619843f069e018c36683a32446275c11e885c80c70d3c13b83a100c60904032807f060201e400d801f027a526ca0e407f80ca018c120807e80cb09dc1a780630d9e243c1cb806522f63dfc12083a1073e03a418084d081d30d3c387406580c6090413b80e9069e07d41e593ea80c709dc1d080e90dba0d3c15e806500c60c0c180801100f2384400d804b027a2b1c6a6406380ca018c03fc34f01e64faa032c063072e0e841a7826106060b4400884bb1cca097c6368e1100ca46c40708e8700fe406c15d8fd91f9606bc0d68da918ee379a031c34f22f60e5c1d0839f07720cf410882c5248a09341248063060a24f2031c01119e6384474382eb1d4e36a472182b300c606bc80342c5869e0cf41d0839f12aa004454842bd84ee03a41a781f507964fac13b83cb01d207d40f983970dba0d3c15e924520d63f4c03c804f003652ec2dd85350a823e1ca248ec123aa13bc5f687e0857b03a413b83a1073e07d406b834f0dba07cc1e583c704720b142738f870a82098c22982270bce250a13bc0e9069e0af413b83db05e216f444081d10f26110213bc0e9069e07b413b86cf04823284a04813c84ef03a40f682bd123e1b741a782771fa601e400d813d068616c411e824d0a5e035c3458541099e45747c3427781d207b415e834f2232162448f86dd0cce0c0c7c38541051e1d8c96582771e5a309a3b1c2d1099e0bc410884df1402408c6134667869e446448f866706861cfe11b82588ccf0d3c11c823d01ae) (q (ReplayFast.packedGroup 6 0x25ca02821a80c711ec296403f869e019403f80250dba018c04b854b007e3424657403f804a30ac055834f00ca018c04b8025154601dc852854b18563994115826118da46c4743901b1f5e1c6c0538311180e33cc3d3803f12a216ac519403f8d72178c01f83d11c21029e35c864f26460f1411a407780c6025c1a786dd1529018e1a780250d720194074807f00ee1b74053806309aa02ae07991ac814f15742a0856f025e047c6a440778dba0d3c2af854700ee279c21340778dba0d3c03b84fc80ff1b341d189d7244501de55a85c50399018e1a780250d7201940748aa30dba018c33b90a504c2097c181830105e208ac2a587d3014e1b5c03f86b901d214cc2f1807680ff17143218c1b10a60c8203bc3c507a20d0c63b858680c70d3c031801d044612da032c02500ca09246154065804a1b741a7806500ee276c8ad812f00fe025c48483b080ff0d3c134834f0dba26d41ae855b00fe026e1a782ef083501de03280250dba0d3c03b855d0a8204bc1ae856f07ee04ec66e807f869e15bc12086dd156a4f1c2e286431ae901de01286dd0d720d3c03b8097152a42943be807f06fe4134188407f869e009436e824100ee025c54a90a50efa084433b8065047a30ac122896700fe12ec4ab82ea80ff31b40308e870772259c7539011026a0acc6d48de7036a02ac7cd8a9080ef009403b80250472018c11e834f12ce255411c8063214a1df41088677048208f432189b280c71b741a7855f0a8e018c4728ab50a1a45cc4928417125a196c27e4065847a009436e834f00ca276c03f8165012e35341d8809b069e1b7404b83b1047a208c2748c2b048a26048d792d5240d05961a782690dba0d3c334855b1a92047c1ae8427084101fe012915b00cb009436e834f00ca15742a08d4900fe0d3c0bc407f8dba15042ae8241047a08e41a7811f06ba15bc1fb807f278e17143218c1b027713f417b822907f901961a78025047201dc0328337067e098c1158521076e2aba03bc245185501961a7802500ca08e41ed8263045614842dd852e80cb1b741a7855f0a8e45940b28063869e1242012c34f00c601940128077027604bc0c389c50d7d04ee032806311ce04ec1a7807715460094032867700c61b741dc8589223205dc18181bb068631dc47d8b111a9a06bca25802d19d204f47fc860d01a63d0c6a7417780ea0d3c88c834312ce04f40168dc2827701dc012806500c6239c1a786770dba0ee42c4834318ee04ec0bb81af0377047c52187de835f34ec6a18d1d0ec234f20bbc34f154622da09dc34f22320d0c4b3873e80ef00940328063069e08f403b812f0137271443d4077847a0d3c09d823d11c20d3c88c80770136025c3e3409b869e1624120823d0dba047c6a4871101360c0c5548d4d02c7182c54f409b869e026a03bc53713fe0d3c2c48241047a19dc36e811f00ee0c0c6a6860d10f6034c0f68f43043e07446a74077869e08f404d4025869e019403186bb0a9e15bc03b802501d22494096810311ce0d0a012c34f00c6019411e80250277093404dc96710f500960328063048208f41a7854f0ade01dc39c867720d2107c20c812d020a21ec0f6883d25960d3c27a854f0ade009203bd5191f8e1aac288841f121e25b2032c6dd069e019404d86690ab601dca7c812f0212040c082835d02c60d0c1d0813a82cb05e455a4163869e093477c813b9db2025c5ef8ab480ef018c36e809b0ab619a40328075069e352403b8c210d9a0e8c9118999121e275c3b28823049a08bca244077869e018c36e809b0ab619a46a4806500ea058c03b82f70606094c09d4163869e1b74334855b00fe2e5436793cb04820e444878929074236bc53a4077869e018c36e809b0ab619a46a48b9500ca058c0748165073e0e8443f86dd0cd20d3c2ad83a100fe01dc1cf80d71a9636940bb8179812e3b620bbc34f0cd2156c03f84970aea04fc2be85ac80ff166c03f8ed682cb2e5407483db068608d463b81c317be008488d8ab482c70d3c03186dd0136156c3348d49172a019403a823904923b6404b811f02c60cdc19f833d156a144c2b5880c82c70dfc0be8669069e156c71f8ea307723af41ed92e7056e075c8168cef031e16b42be8c7317b1026e031806500ea0d3c04d86cd07462664487896d02ca0c5c08183468137018c0328075069e026c9e58241125222740b2409b8d76018c03280750dba11541a7816501360bdc181824d04a62a8c074817706860e841688179035e125c89a84db09ae058c04b8e651c863b4c77088371d9906be178892306c105e61e583a1070a094c0968135217a00b45f28f7f0b7e025c6f38cf31c2249fc0c088b882ef094c22a8c7729224044a7d87fb02063fe409380d301ce3d0c20c8f910a6e11cc0bb8bd90b022fc20bbce631c823b7c76587ef1d85026e1a7806300ca05e403a809b12de06ba04dc17902ee0d3c03180650dba1aec074816513a2189c35e85a313de026a055cea71982481c8178cf281370d3c04d80ab153d05e60bb834f00c6019436e86bb02ca27441d0901129360e145518075025a04d40838be50d7a27bc2df4177869e018c032816500ea08e411e82490a4205e419f81af00ee0e8406b83970dba1aec1a78f6b026a11245f2817706fa248c95f41778eca354c24680af02ed05e611c807502f206be23d88fc82f3) (ReplayFast.packedGroup 6 0x267a183c1d906e505a60b483be860b0e1438187010afa19542d783bb0d0d0b6e7f08219077a421c16e826505b50bfe0658fe085f350cc0b4c1d702d10bd684e854485e30f8c24f88932782024a177c4cd08d90bae295945a85bf45a44e181a885b7193442b42c59336265a15ec01d06410a864318858842b158c2cd41779fbe00fa05dc03f054209a40148019004e00ac8f48fdf025a0af40bb822f017649a427a84ef05be10bc05786af0a661f5c41387c50e1905de1be94b0817709a415091e91fbe0064013812d057a0464044808700520e7c1d1834f045e085432280af058a490431f86af01761b8ca8c84b102ee229205dc0c901761402162c0c90eb219f210ac0c90112021c84f8214857b04640418019010e00a404283a3069e0bdc6ee822f0b0e49fc3e042a3830233ca150c34f0b1244641a78269007e021401480870032009c04480c502323f7c117813d28f229ac05786dd0e8e209a147c7f9123109de6c788ae84d30c4c718803e83df0bd40f780d684cf3c9436a425984b2099c50e86c113dd099e2a582171446290c12cd269144108b633c81972006035a112c0191b79083611682250065048635486b11fd251e2088c53b20a901360448649099217146c78c2b009a3fbc1f4811109ea13ec3e787d90f9628040b688668223363c61584c91fde0134044811109f2096409087cd13fa1aac2bb85c5041904866c78c2b00b61ae404485c5127213e4a4f84750c920c1c35a8a750a2a15cc104820b044a227ca4a8cb70d1a070c8ce866903421cac0908097135622fa12cc05b23a64b24112882c842739a46378ee71dda3bbc7ff8eaa841b05b43ec887e82231ae432485c51b1e30ac2648fef0f9e143402687cb01361b241fb855f06a9026e35a820d022227f2026c0890b8a013412c90dd0fb2084a026c4c91b1e3fbc2b88c2b00b60fa41fd85c50ada15f412c808901a2071c0e88591272a11dc23a949f009a099c32a863323fe31c48ff949f0d7224e435a86bd0d923d9c04d930104320e0c0d0811704d2322404b86f10a4509a613489c71fc214f2134d29f0a75099e0688d8f1856016c1f485c50c9218e41d588df1ece46ba026cd8f1856016c2e286490d721a348588639052a3de40268319025e045212cc6491f4219842698d8f0d223fbc2cc8266847f06a40d2810529f108de514853282ef48842ed413992d22a82026c17709ea08dc457805700a608ac40c817704f2007c1bd804d00b60864043943d17c641a429b887f02c204e40d0836f03ae0c2c2d9831d130908de35c8649247608aa0f8c147029230e20bbc17704560dec8ff88af003e015c029861d103213bc0f881eb010e19048b7943d0ece448a0bbc22b07ee05da11ac44f0fd105de1058c4f135e2064457804d003e49a413c823506f6021c30e886f0382461c17c81d729c21904a1e901f1352228c31b84cb0d5e24c42ab87e91c361c142d981771df508d61bd808709c20fdc0b0886f115d08ae105827d2362199482e421f8d3623c44c1421b9f8630ec8d741f5843a42da0e6c54f087906ee01c9106836b0a8c71441af981a210c0d78c35029a2fe20d7c843140a2f720c3d0d50f5105e62db94bb0aed05de4fd8a2e82cb035c81981c50b6104ee6768bcf08b633aa055c13b02ca31440b280ab24061f6c0bb40ab82ca02ac0bc8f490a8e2e546a480e90a5e34620bcd2030abd0596055803f253205942f786cf0dc2243c2a38e61156a2e54074817913ca2274671831302fa061c4658131233a4e6476080351c7e33bc41f849d035e53e463441af9cda036c6b2875e830f24940c3931c82f31b842a38ab51a92459408f8179248a314c63b87f282f31b842a38ab5172a03a48b28d49023e1b3c48781790e1e314c12f82fb18ee22a46278815034105e66a486e122ca047c5ca84fd1e6a05e462794e1242d05e612c8abf178a28620b2d299015600fc0bc8117035e151c0b28ab5172a03a41f882db036a232c2e687db149106d649287fb0686222ca1080d100f207f4a1741afa53245da0c3c7fb11863e2c1a14179a2ee151c0c38ab4815702ac09dc6d10abe0c6c0bc40ab807e02ac934855f0a8e04ec0b281af1966147c0da41afa4d2151c2af8241035e05de2af85470d9a05dc7648217254e31a20bbd09123661bfa09dc0ab24d200fc0bb82fb0c9a04ec1249245055e0e040b2413ba4d2157c2a382fb1d46193413f8ab50cfe090411e823918d2038c09d81650f2a0fc428982db11163af415b82e70eea1c7c0dd88cb1d82292401e8072837708e428982db22e604a446c893b109618da09dcab522ca352408f8381027505de93485470abe09040bb81af849a09249228ed92892252c4a44177a4d200fc2a3855f156a090411c817702ca061c0d781b5885638e20d7c55f0a1a42e43fd86850af643c42204187a2ca34646a441778a8e157c1f88165186229bc6868d49135e232c71f8a4909e228ea0b2c5470abe07ec6268e0c815709048bc80aa82770d6431040ab8abe2a3a053cd9f028a116c6d040778ce238ea032c12b141d00fe1a7802500ca2a8c03f803f08aa01dc33180a7012e02ac6158253054204bc6a68f950fbd02ae1a78e650d72098412f8c6d23623a1c80d8faf0e361e9c6798fd113420dfc82640a7869e09a203bc34f00fe456c03b89e7083501de1a786dd0762)))) (q (q (ReplayFast.packedGroup 6 0x179402687cf21d22f5c346949483f31a3462d41b98736497a0dbc91d129e0e2449041b587524c020cec6eb0d4e0db20cdc11f07d50636922823e8303014408281930259056e35785e10a6505361c080a5062e0ab2014c029010e0064044822f0c8e18f20a1c031003e08ba09fc993058904261238cee8203163c3a982d90e05039e83687a680ff03041668efc80fb257c2cd407b870201b2031c5631e71010608194f8802b1c743ad87f6801301046fb8015188204fc0048cd9002a31040208df7067e018c820807b08aa11bc23a8e5d07ce0d0c72d407b802a31040208df7067e16ec03181f9038a07ec50b800919b22d9c9ca9093093a192c24583d12456394c03d87b1012a0a0c71791af1ca101ee0208df7067e16ec03181f916ce07ec00a8c41038636240a08d3b21264e5432583d11ca604bc2958e5b06421ca2031c17d008237dc2dd800919b20054620803701b62d9c031818d0336375c6aa8e5b254601ec22a846f0f4e39941308e5d0e361c741f0878b0e4e46240498e67093a2b2203dc00919b20054620803701b60cfc7a285051cc613240c04063808237dc2dd801518822d9c69d81411b1234841bf806308ea01ec80f90ad23b101ee064803e80c701046fb8015188234ec0a08d89038634840048cd91cb6018c22a846f0f4e39941308e5d0e36046400782d107c21e2c54384bb087500560208df71e76005423d8db300c716ec03187dd0ac1018e2dd85591f121aac29940159e7601ec00a804b8a6a012c024401580f601046fb80150b72398c7308f3b1cb6018c22a847109ea1b8c7328e5d07c249343c6875b025e34ec39b90ef0c2e047a031ce61008237dc19f87db00f234ec00d814300c501ee0208df7002a398419f81eb00f634ec0a18d8900fa434403c407d9cc23cec72d807b1a76146c00a80411bee16e473185a708aa11c47328e5d249a1e443c380970a9901ee0be80411bee00542dc8e631cc23cec72d87db0096063423884e91bae399472e81b90232493403d878d29f249943cd80fb17ce50f4178815a802b3cec00a8d3b0fb6012c2388e651cba0464024807b1cc23d2c334407b808237dc0c68dd71cb60f840338e6100123364021807b11fa45cc1008f552922398c6c4924d020252e2024c12f025a04242964015822e01046fb8e61028636247a7833f038649bc0048c77034d00260208df70582066469d8015093a028425684b31cbe396c1f18009188249147ad845508e2398472e84bd19861e143c58438801300542568e5f096a12740da80411bee0b040c78dd7033234ec07f817d16ce05040a78d891cc234840db807f295e0f447318e591ca612fc2b282b701c6002200ac1b5008237dc16081991a76067419f8b67002a31040a780391cc2232472e804909fe13f426484cf2162397c7338e651ca617c46884049802a01244d0825e809301046fb82c1033234ec00a8c41029e39844648e5d08ea396c1f08e6508aa05046c481b51a4201fc1f3818f1bae06dc0e1803900fa03fc0418e5301c622ec34f9105056226a45434015836a01046fb82c1031e375c03e81991a7603fc0ce833f248a012479d80e708aa11ec2388e5b0a6a39847328e5d0a36050c03383e11b1200549a68e5313ce140c0a684cf0d02399a0dac0411bee0b040cc8d3b033a063c5b385bb208e1bac73081b5029e3104024829f04b50b060208df7067e0cf4620835903f216ec7308a8b029e0b0469d4359867a31040308d6f1cb601046fb81ab0382071c0e281c31bae398c72c8d8900fa050469d90eb0152394c24e84ad01c60adc72f83e3097e1cc4449433d808237dc9228049100e11ec2748e6111e604bc7a78d3b0286362203fc1c31ff2043c03f833c836f01046fb833f038607f40dc81b71cc639647fc83a3021e0cf66a5859a862b025c31142f18aca397a160c05103322962102c10305d505367958f4b155104fe7308a8b029e524469d40dd8f120c52031cc791b1101060208c4100c636240a3813f1cc236cc69d401584a646fc7178e51008e175c102801480c731dc0208c41067e018c69d814d1cc2037400d847b00f1037623d8ff91cc634ec19f82c11cb601146eb817f03ae46b49228cd9034203741788e5f1cca38bc72d85d71ec2397422c8ac111c50b0623c804f096e094c9f540638082310479d810300823104025833f29f201e484588fb00c501060eb8071029605445b88d3b1cc2040c02082c1027a2274069877e858301c40eb81511cc20cf40a58d3b16e2040c03882eb1cb6482c1f38e5d007a0384881909a83030bc472f404180e2075c0a88e61067a398c0a58d3b16e2040c07086b30d5a1ac41608cd9006e0ce472c82eb1cb60d7c0208e5d07ce0d62020c10316ce04f463b80c51bae06041788e5f07de53d451c86011c5e18cc0208e5086bf040c1758e5b006e01c422a920b1ec2420c63b8e5f0e72375c0be82f086b30d0c1758e5a86870f848108438862b1c8c3d342c180e2075c0a88e61067a052c69d8b7101c201841a181c91bae01f40e78e5901a201440418e630366040c1898315125204c41ef8c730a560d6472882c106b626fc2b28e5f07de39741f3920b0e290d66943827c86872dc4086813c867b37dc19e8c40867f03cc07c8260867b2dc40a58ffb1a750c8638f90fd1cc90c6e58e86ea862f0d8c0d34311963e) (ReplayFast.packedGroup 6 0x4841be86e918be0de404d901703f616ec90e87810b4a167406280a3084a05b45528097122e05b62e589a481470b7c0518a9c82430df43748c5f06f2026c80b85ef02122fd42e2801102421b5414e412181361ba462f837d116a405c2f7867d0c760a645fa85c5002204240908a9d07f61b548d58a9e82431ba462f837d202e1e0204dd405064a05b40bc826b211e02243748c5f06fa22d480b8121044e026a090c37d06f2501c3d08121052105e67e980ef0e9e01e204dc37d0dd2317c0fd816d09de197404481790b3a0de435d826304ba0c9c19886b50c6a0a940c784af05da14b404d81170a6e286c50f91cb0b99089e3748c5f06fa22d40bc859d06f2501c0fd822712523f940e184de82f31ba462f837d116a405c0fd86a9052219742778333052a282a0b6c6e918be0df480b81fb06f2309c19785b702f21f2c0b6858c86671ab419f8333066a0cf412e433f8d5a096c1318341067b3f4c0778a8505d909ae192837d0dd2317c0fd901700420cbc36686e918be0df445a81fb06f209ac31985b902dd0cbe7f785d084d71ba462f859d06fa07ec04488b5202e0cf4135832f038a137a197c6bb0e021c0c31785b7020e14ba192d08f01121ba462f837d116a405c0fd83790d561434287851107ea0c94197826b067b22c41d3426b811209ac6f68990865f14341fa86ab011209d4319852102de1c0421285b7114e337a192c50f0d5e0df43748c5f116a07ec2778a0b04ea148421285bb0a6a3f4c04d825885231ba414882fb229d0836288850f041a30aa138c325012e09c2192c0971f2a300c3688669032e150436a86c10a862184388900310f50c8604b8a9f154a182c55443198c2e2a9218bcd73185e050469543019a2e177217bc12325710b062938a3882ff476c0bf8f70831f0b040c7901685bf012429a42678432025c13342a7877a3f8416e821929920a9a160c1c10581027e1c0809e81330e0404c400b81da002a168c5cf11a904263608108822b0c6408a429d9eca244211ac423090908b6a3e8922843f17146b4421788aa18520e5c865153d067ea4a82651e4106561c4821e830f0ea45fd41738c9226541fb413b85160eb42524101843a4ba2075c2f706fa3faa04dd045046901be4e389e928662ab2010c021147e19ec8f5819710f601bc934829c80df163c01091eb104a08b444d86cb12ca0c9419b833e804349a43f182d10276008403791eb0b1e065c366900d001e0404412887b01ae03cc2ae86bb0a1a1f2c89a916112ca026c19280ea8277163c26484cf10b500862c782d100de2f9c010886b071e1e94097854f02e61f2a010c6cd05a201bc6d9858f23d604043a984cf004215d4a7387bb032a34cc43d84df22d6126431486eb20f243a435c8011085a085c053caed00ef2ec422d8baa80430b443a984cf0202163c381817d00de36cc5f391eb0d4a1abc359850d030e00840ca81cb03261bac43d84df001e035c29480d90c8618ac82b82170aba0b7c8ce803506a628d409d8077112202443928fdd231639fa010c6b30d4a061c28686af05a21d4c2c7817d17ce01bc40985790c66124c31486eb0702067c07e8301017e13dc2948db3004246742ae8ac1042e0d4c6228a35027601dc81d8725014e3f748c58c4a860304042c78579032e2802177c13f02460bba17ec0db23364262178c919024624da177c09714f90b462dd86f8858b047c6a642c1831e28c213dc0971549076e0ed85370b660b020edc553131a154c16081db04f63f343c1427b8582078c0eb85530a9e29442a982c513d20dec8f1854f0d7605541ce926115e20c0490c8161141a0b4435586a904f50b162a982c504323f844d38827007d0b162a982c505de0bc4240803e85e324848fe89a685df229401f89ec858b10742f685e90dd2478c4ea42c18aa6153c54b42ad85fa46d2151c11d06e50a7e08e8904842742fc4b542018b8a527a0ffc5c5263507e690b850d22c20604a7441d5883a1fd42a78057009106e60dc84bf098e3c220dccf0509823c4a0d7cde7054638420d5ce2507763ba2084c6c31559004e277879903f23f7c324869109f61d9c009872d037230ac35c916f0402323a009c1f90c921a447ef826b0b8a1f642f28c2b09ea511c71a86b90baa45bc63882010c7a323c83a829517ae48ec1b38369053e1ad40d7926909f61d9c0d5826b08a219fc2d381d503ae40cc2dd807917ee07fc009833302123b5c75e8ea31da2379415b80df194d07fe2a0852f022e07fc52188dc83ff02040c58900810324fc6fd89008027020410981ff012e004c6438d031e16477a009c93f1202294c0478bd519fa004c66d41ff9be23adc78c8d051ce6372478680df097a1ee20eac1d51e760d0419a8260835f1ae42e2916f0c92080431e8c2b191e07e427a944704d641d414f86911fbe13ec3b3829518e248ec5eb82650caa179410c8e3508a219fc2be85b90b6a49a40e881af0a5e3cec08b81ff055a4a7c46e42ad92020b0415689e903e23672160c90d125d0ab622e8469127e37ec5e941ff8b4e32246918dab012e0cbc15688cd117e235c0ff82fc855b0ab449989e112e2076417e42ad811e0c8c48c41af94fe0ab412a81ae855b3cec310429f988e455a100c1f90c921a447ef84fb0ece17143ec85e509ea01343e7943f05de072c3e541f989ea07e42e286491856)) (q (ReplayFast.packedGroup 6 0x3dc71383bb065a3baa103d04f20664d3c77541f7976a09fc14182811a02393404180ed17de413c25a8eeb0776389c83286ea812702cc13f81f71d6e024c82d84ad17de3ab43198e3708ce39ec870871b21020cc472b409383ee130c25f81f1077209fc2be8ce7006e18cc3148e7b19aa081c0be80931a82052c70280f703860bd4a7a4093811202cc0818a09233a082472b90810e4a024c24e8a5d18ee1f2a103d0051a8240240a58e0483ef130c25f81f10afa081c1f7863301120ee431781f7095a0aa41968cf70776334407b81c303fa25d46f4916a83ef09fc31983b914ba089c1408229065a33dc1dd8cd101ee070c0fb94010279057e2b18c77065a331c67b835b02bd08a6044827f01da02b45f7904f0036391c63c8df2844f022467080ed015a413c00d8c7909e5081e26184bf03e20fbc31980b3016a12ec1418e990c5e060c52e81f308d6112a0f9c08b19aa0a0c746917321fa1c6c3a481f31a7e040c8ce41f38ac61dbc63b8dd88307022c66a8283006e127425482a91d1a43f438e8727012605f48f390051bb2060c69f41f19e063ac40f88cfd050618cc74941f184fe02b402986331c920a04749415d83aa0ee425f84c31a4205740f8832d0c5e3abc77283bb1c3907c623785f9101105761dc8d21097e07c40ae846f0eee3d8419485fb169a15a20aec3b91a42130c7018d21065a130c70984bf1c3a09fc63b8dd1066218cc6fc8dff05060574667817d001507c625f81f103e60cc4a3141e9877607a477241f3865a11bc062933b07763d845ce90d683e307c423791b283e30cb425f84c303e23abc1dd8ee483e30cb426181e918ee130c6ef8ea9066239543198e7903b2057605a835b072a406c2c2815d0ebd07a61dd827f03d233d405680530c6639141408e8883d30a0c3198e8883c343f42338721143e1e8c0d741d5877209fc07e41af8cfe17bc18a40c588de3d847508b8721c902e60118d8d1cea425c7374075818a157c03a80b8831f025c08f414d899a3a7209dc11f0645041e08b814c81471954a68404d92e2233404789188093063c02b8049025e0af42908f7c809304bc2f082bd0a56012402b812d020a1aec802818f0e72041c99685e3083a1784211822904aa1b342a385210d7604ec91581fb14562f1c051804d012e15ec12c8bd90b363c2a09dc5210d76310c515804c8093012409782bd031e015c29081af0a59012609781d500261aec29584230bc6012461e8cf08093015c09685e1025e1aec00981d504aa108c08385e307f607840249005027635bc37585b9099a14043668c0f012e18e455282950c2605dc4a68a6112222f2c4f8413b8bc204bc0ea84230bc60fec0248219012e08a4474892f0276280a024c1af009107860978057057a063c2908f411b71012609782bd031e015c2908f411b72015c096812f0d7601242f081070bc6103412a8013031e401401f86cd014616e480b8355157906be1368d8e814b179c09780a528b905be0b789ef0d8221f4628816f148622320cbc54f11f905be934888682ab3aec70583bb1d4102b625691688157074c2d0409f873a4e4a00cc6af0a221434287816f057e027c019400593b202ec00c926902ee001405580cd152902ae4f3830309d602b405580cd823200fa064c21107e502ae0648f3b015601d416f8049058903261308263041208444d79207019a3532002c9e724d20c0c33f80971d4e2a5422a84eb015a02bc679822b01be481c74382b31faa081c002800929c6092463640ab88f6157a00cd26906fe45040bb83030192279c3048019070e3d6c055825a81930dfc8a081e925ce0c0c0bb839f019221fc1c3826281930dfc8a0864102aa4a540be8303077203242ac8e1b219e3a8c67787691d06021c01f40c98d7603220c7c0191f49032670d8a3c818f021c04480c70192349a0bcc8ed13c2077c52a416f8062191c2e9816e82db021c0b6416f84ea05b631c88f90c7905962eb8a1a814732240f880a282af3f844de40ab849a05b412486df02ca05bc0f981e9049e09a44f383d5042202ac041811902ae3b643f885490fc902ae16a82491e764dd443f80aa82df05940b6816f049e0f520b7d4d902de13d4112416f81de0b540e2893d29b1059679d816d079e0dfc1d583c705ae133c0bc80ef0b620594a7d853502dd05e6296803f02df04bc08c87c51a9905b61dc816d06fe0eac07982d7099e0ddc1be834f04221d94a6180d7010a04640d78ea719e61da4743416d9fe60f72090cb110dd5033633a8918818b14d402786c4814730440a88d7c8137133c5f9406f902e41a202cc37d0dd2317c0fd9017013601bc2a8922d06fa1ba462f81fb202e026c037855106f203143a180a31fa622d481f80cd00b2004c2118c9880b31ba462f809b019a016409687390d7610bc2778d270242141c31b4121955618c43638106819b15443f440c58dd2317c1be81fb202e026c0378551018a071c1aa8f39187d03163748c5f0d7603dc0f040a386fa1ba462f81fb202e026c066806e813708c4225406f8dd2317c1be81fb014613bc04d80a306fa1ba462f8379018a07ec00981d70b76309c357908d052a02bc03740c58136028c1be86e918be07ec33084ef0189028e051837d0dd2317c0fd85bb0b72065c3aa40c586fa1ba462f81fb004222d41bc8c5b02de164c2db8c268147) (q (ReplayFast.packedGroup 6 0x2de41418b84805718cc74f827f1d024a84140815d1c79009e03880271d8e3ea4130402780a63abc0158027003603ec086810f021637ac19a8bad04fe1ad43188e91050633ec076905b1f76413c778817d1dca42ac783874d0e3e43f2015c053175a0cb4772802b016231dc1948c791bd6387419883351cd6052c3b08d591d2218c435a85791ead02d69cd812e8163014c1968ee5175a31dc1948c791bd6387419883351cd6052c3b08d591d22149c9a3402b80a62eb4018802b003e02c42908329066a2032058c053003e31e470e814b02623562029c46f1fea4392011c4bf098607c40118eb5016612ec13f80b1010e014c68082871c9a082c0348e270296358c0818a0880d3070c4d8405385a6021c076905b2066389c0298e4d0296358c0289169020604c492380692382302c84185ef1ce211540ee405380a609da058c27f1f863a5c14182811a0239340298bef0c8a2312011c6290c5e18cc26184bf03e201c425d857d016202dc1f78089004602d205bc62f0c66022407b81c30172151452e91c1142902d673d8cd528a238140a58d3f02060cb402b8eab0066082472b8c770ec23782058c3ef04fe05740584023816a15f4a2880b71a0a008c254849319f243f438d80b919a20314663810b03920cb43a240c599c233540a58d3f065a401467b817d215d02e604480f7038625d4a7a402399c2341466a827f14ba31dc3e5802319f2363c87e81650e3634fc3a4815e816f02cc05a857d05063a640c18a5d18ee07cc3e5802388d61f3a005c003097e130c26380b3097609fc2be8155018a008c05b8edb1e1e3ae405c800b1a0e0a0c0ea8e9b1c5618b41e786ea8017002c6ad81b883ab131c2618f0f097609fc141814b050e3a6c6b58e4f0206083c10589fc837341746da40b99db6022405c8e2b01ee070c8049033221604f41f794011bd23d8205cc0b90206052c6b540b986620ca419a8e7501721abc30091c08173022435a880d0b9618d401a81b922d502de05b84c709864334767827f1a42389475981d5011201c41988329066a48d405c8cff0357057412e40b9898e130c0a582871ac2392c160919c816f131c86684c3069e3b3a011c4c70986000c2be84bf02aa09fc0d58ecf1e1e008c33f8f1506063484712814b1ac22fac67f8251040a392c77b809712f5008e00184c7098606ac7678f0f01f215f425f8155018a024c05980b5016e12ec13f802307a60f341e48e2509563ba428091c908ea169c2aa86eb1e2a363c63b83290c5a37bc4e783751d2a0d6c00589b719fe023c3a581e68047131c2618ecf01f215f425f8155011202cc25d8abf118e008c05c8251292a3a5460e8f151c9600ec04b83530f5a41ba0d5c4c70986000c2be84bf02aa43340d58eda83733a6c22a906e8357092ca6794f482ab06e478b40c5977e43345d94003897e130c26380031b8e372c8668dbe800712fc25d827f0afa000c6d18dc11b6e11bc0628d9902aa09fc25d857d1b6e11bc25f8da3018a366459a8dc5023207dc0d5867f03d2078465d41f7897e09fc25d8da30afa36dc0628d9901ee03b46bb8cbb02960a0c6898d9300ae543c13b41ab88de06ac28285010c8a41840fb85f9218e32441b48365193507de2cf844d1b1e050a0d5c0c10ce619942268501158a315a0aacd85050e0a0465d8d9320b607da062cb3501fa1a3407c83cd17a1000e261827f00062ccc6d080c51b2e03f41e686290dd5000ea7a80b30bde17f40aa8039219a362c00180730e363ebc78881aa82ab05548668da482ab09fc8668d1517d632f40aa8d9b050606ae3198d9482ab0944319862902a905969d9919c82ab09fc41980fd219220d45944093812612fc26184c702aa059478d8f0f1ec2130c26381651e1e3b6c25f8f1b016602dc25d827f08aa11ac77f803d00e61c6c7d781ab02062fac683820f1c9e0a1c75c824b191639d2107c3ef0112467450491730416083c61441ab82ca131c2618f0f1e3e11ac25f8f1b07de3b6c1dc84bb1ad6052c71580f7038607f427a87b51b1e0cc4a67832082cb0ee426184c7016602dc690816508aa11bc23a8ecf1dee00f4039871b1f5e0cb40d58eb3049639bc64582511c95075626184c70206052c6b04165897e130c263857d02ca06e676a81b9177243920b2c4c3098e09fc7b081d519fe416c6f6815d0c8205920eac4c709863d8476783b91a4238940a58d61065a07540d582511d65075613f8e4b050e0a147598e9501f20b1c184868f040a059677b8e4b1e2a17b40b241558126131c6e584c3098e36fc25f90cd1b8d024e25f84c304fe15f40ea809302aa366c6e086331b2a0a0c1408cbd02ba361a0aac1551b2e43346cc4155897609fc17181551b6e11bc0f48cbb20b607846c282811b2607de3188d851b6217a46e2816588ce05920f0d05b1b6211bc5f78dc503c211340188415189d07a6237827f050e0a0c6c28d932a1e37146d8827703c220720aac227018b03143198d90818b09fc1418281197205746c1409383aa12fc261809303ee05540f480c51d3d07a631981e882ab0ee469081551d8e2e4c23782070eee0ce462c41e983d24a84113c3ef040d07a604483b91a4209fc07680ad209e007c10381e91c11081e237933a83ef09fc768863328a2507c0aec0530159024e0ea84bf097605740498eb503ee3a5c04382d3040e) (ReplayFast.packedGroup 6 0x1a8437386b70d7603e40078ae516b62e9c1268557291a16ec3028b69162a06a45a485f5030a1d72007c0f9058e039c00e86b90d461a8435386e70d761b9421587fd0952512c31b80c3001e1a3407e843f073207b460283d70496009a078c08b003a096435c86a30d421adc35d86e501e210ac4d6813102b211840bd824d0c0a063e0088097154a1a34401417b95ba0a1456c40f18116007412c86e501e205ec4d6813108b205620bdc01d0d721adc35d883f012e05665b1828516f904c65ae828516f103d635b8023107d03c65ad828516ed039e37280870d4602d6044863c803b02d400e8119172d02d600e80870232020c22a824b04ae2dbc5768b7d01ce2c0a03fc1c502f5007622a86b70d7603d403f824b04a2095c05a801d025e063c5848b0b160e2b4401d80e1028a01cc0f9871b065a3ebc41d8b12803b03d403f8257016a092c00e8ad7026231dc078413180fe095c125801d01ea2b5c05a8bdb033e03c6569814715d62b6c35186a10d6e11bc0788ae6803b03d403f8257016a092c35186a10d6e00745a08131033e2c8c0a48b4f08de03c45a541318dce2c1c0d1814118ee2c8a00ec0f50dce05140a5801d034631dc582401d81ea01fc0a8814501c205f412b80b504a2092c22a86e70d6e1aec932819f166e2c942ad803b21c21c6c38e87490e4e0564082819305d604c45798b31003a02442eb840b04fe20d459a8b290b6a37a400b944a82b32c9c070817d0d421a9c37386bb27360694590802d01f606b40ac8357069a41bc1658b29052609f20cfc6e70d7631dc3ce40b58dce1aec3728b5315da07dc0a58b39063631dc05a407f81ea01fc0cf81c595c22d1437386bb0dca07a40a581c9024202d608180b4833f1adc5cb86a30d4209340048471172203c62fa860504f501fe35b8b9701ea01fc0bd80f1049a00240cf8aa503ce07120cfc097172d01fe07a817b00fe1a8c350824d2792376a0bdcb450dce1b9457081e90296404409040f581ea05ec0cf81c503e2111c26792f283e303d40bd819f172e071406a887f0d721adc19041e78bea17cc5c884d91731071606b901303e1067e35086a7038a070c1a3417b81ea1a8c35086a70dca092c1e981e7033e07aca26817502f622aa0cfc0f50d421a9c5e2910b033e07141a641e787a603d435086a70e6642a41a6417b89ca142c184800d12ba44fc0bd40d38dce1b945768b53177a052c0a2831b040a2ce2061c0d30186035435186e5001e079a103c21d1abd07a60f48b2c83ef051412b8aec819f07dc23380ce83ef0c5c572814b162901fe35186a101aa01fa0f9c6b70d762ce40c78b0483e31a8435382cb068907a657081451689079e5008636834f2b6c57385f715dd033e56980cf15ad05ee17d86470d4e447435186a10d761a940d3926503d207c40f3824b0482034c3dd834717ea05ec336849a83e31a9c35086e70d760d3408181f1273507a635086a703d6079c808834c83cf1a84353824b20220d1a0d3c2fb0c8e031c351944d0d721b9c35b86bb03ce22ac0f4800d0526069c0f8824b02420bbc5cb41f18d421a9c63141e98d42142a0f3c2fb0c8e1a8ca2686a70dce06a40d182930df600320f0c389054d075e0ef85ae83ab037c14382e480df050c03741b98d2e294a0dac29f130906ae0ed855a833f48fc819418398fe36ec0a28e20805721e463d802a82df1b341da87350e05057e934815780462a9202ec02324d2278a015c87901ae19ac34882cb0e01008e4f786c100ba008c4c48157130d008e0118c5100ba27bc015884482af008c337934080bb01744f780230d8231444c4405d812e09c436c4023812e1b647ca8c03012e3e5401186510db1008e36980971f2a27bc4c781571282057c55086c1154e172c447922104324f2c32e802300ba258a0afc9ef0d82025c7ca8aa7111e1b6429b8235041a14b20abc0971f2a307c0158aa082ab0c2c1ba413b82aa25fc10c813a82ab08644bf934302ad049e35c85ea800f05bc003410f82de1a7a085c16f1f3903160b78f9e817f136c37e82c88173170c96293410b861ae436784450bfa35e43218fdf0f7d02de49f8aa901722a7c05b8643017d02de2e2889703ae0b8c65f8c2b14a6086464980b6817f0b8c05f802f0d1209642e28613283a2a9205fc2e30b8a363c6158219044627f41b8828881732aa449f889703ae0b8c080821d016f24047f08323051a271c08b808b113102c69978c2b0caa08640cf40ad98d62a92049c00f0c0500c6a4a826518560864144402b84ce30aa011c4e9015d002e0058285050e2dca005cb5505062d5a001c071097e130c25d827f0126000c00580230d1a03e401580ad01623b1c23782070a0200c400f8415045e3ea412f40b181f209fc16680fd0112433450087a1039238240a58d4502062fac6768127025a015c71e8633050a3a02056c0f9059a03f40388ec91da2022450083ef0f420724706814b1816352412f810317d6015c093812c805709fc1a780fc804f0e9486f4023897e130c13f857d0046009c866863300562de45c280b1050205745ae402b898615f425d84bf0046009c866802b06520cc4319862f066a02b419680890d6a04f463b8c7901a202fc0da80b70e0612ec8b790de816f09fc1a78071070602dc0d581a0816f149c8ce825c815b09fc00d810d021e02b435a80b195fa))))) (q (q (q (ReplayFast.packedGroup 6 0xadc0d88073021e1c8426284bd0ef22efc5da8bfd0c662dea023c18515ca011c56c40298b3e00740078aed171a2d8c5d18bb101c600ec0138f47114616e422a853100e61274259871d16061c9c04a402795da00ec0078b8d056e1ae437386bb0dca2d4c0d88027097a2edc40583e909522c0c50881bd0635009e576800f171a038c052401d801e1ae435186a10d6e1b9400e802700b601dc01782470c0a008c552807f099e00a4462863d17ea09fc139809117622edc5768b8d16de019c25e80e3056a034c3818ba311462d4c0d883bb0189034e00e8027048e1a84351805b00ee181401186b7154a01fc35c8029005e1b94462863d01222bb414b8b03006e2dbc0078b8d056a038c5d88bb7097a41dc5138bc116a606cc052c10f08be034a048c3fb14f21ae435b82f7027d01fe401881a80a71a8c3728e8f0c6d009e00e8091004e1ae435b807f064100d62fa8aa4804f014c0488035003a11bc5758027174d02660a28b4e804f00f422a86b90d6e0c842f7800f1712091c0138b6c80a7024401a801d0a6e11f42658053013223bc5684099801e1ae435086a70dce1aec3728247233a05940978103020a2b4c04c814715ae066415588d10699014e00786b90d7605240298247233a0594081827f16562c9c15a80a480a7053c0a484550d721adc35d8b15160a00f404b899d02c6014a07cc00f029e2c3a052c0a50eea1c7c87e80e782922cc2052c0e302321a8435382e70d020d340a481511676289c5914091806a1b9c35d86e5012211bc5768bbd014a0c6c8ce8103019f052459c40a5806a02442378bbd029e2bb2048c03508aa007437386e515da2eac5d8803d07c2024418d81411672091c0078b8d01c62ec45b782c3178602948378b7c814b01a40a58b528123003c5c680e30d721aec1238165025e2dbc8ce827f02fa4d7c07d871d0e161c9c5be8091052e2c0a03fc6a30d424e12029c00f161e0cc40138b0a806b09640ac801d04b200d457681a303261adc35d8053167215842dd814516a500d601a84cb003a0964233846315d6014c12c86b90dce1adc35d85610b76033c8ce8165025e029408280990a0100d600e82590d6e1aec57281a3174e014c5988561028a16ec5a4402f8d721aec1f484a90865007600e800f0d721b9c3728ae1171e016c01a8209172e538403b8b9108c201fc2f88b9901ce202c01740e795c2003c5bf80e30d461b945c9863d052e2bec061c037109901fe5c7805b00ee2e440078b7f01c61ae437386bb0dca01fc40b83e9172606ec932812080ff003c5bf80e3171e12a409891dd172501de35c86bb08d6416201ac00f04c1009e15a8d8126bd007600e800f0d721b9c3728b7f15c22e6415c803d04c22e5c104868121fa119ca71871b04b209fc3c589af103e04845c8846f029e2e5200ec00f04c2007435c86a30dca08240138c4f052e18f41fd8ded1b6a11f42dd807e804f082400e83fb001e1ae437386b70d761b940138077045e18cc4d7803516fe2b845cb8afb16ea0484038828305fa05f404b828e80ef003c37386e5005f18cc155402787f61b9425c86b90d6e09045cb8afb1726127c4dc401d801e1ae437386b70dca09842fe8209003a2bec5bf8ae1172e43f40088a790e3a11bc3938b950a3604844d7827f20ae43e43198b92803b082435c8c4f01da020c16b85fd15561a8c37282970c7a05d46da400f803a1adc35d802f004e09640618077001e136483f81ad15c901de03b80c3001e007435c86a30d421adc302868d002101de0178076818700bc07e400f805e003c03bc24d04962b82007c077003a1ddc03b800f003a096435c86b70186004440182fb154a186c4a340c38186039c017809715d9039e03b802f003a1adc5528777034d01de0bd92f2805f007435186a100ee1ddc017886d003a096407f846501f100be00e825901fe119c03b86e51ec2050c4d68801210600bc35281a521ea039c26581910d4e0a4c3f588cf0536061435d801f02660f7c3bb85ef0dce17f45b7831b167e29045be40ff80ee00743728f61028626b44009083005e1a940d290f501ce132c0c886a705261fac467829b030a1aec00f813307be1ddc2f7819f16ee2c5459e85fd01fe2dac5b441a580ee00743728143135a022c0d2419f80ee05ee00e86e51ec2448a0a1c6b90d760074215819e82632e3c2598afa81f3007435b948e80ef007412c86b70d7601dc5d8845f026101de35d801d04b21adc23484610aba2eba038c07101f201da007c01d04b21ae435186a10d7609fc007814304a64bfc122933d089e0562007c27f001e009c0bd950f034a2b9400e82590d6e1aec57681ad88c6157457541a582f6543c0cf41a388d2378a0cfc01d04b21adc35d85410aba064e5d3818f88ce2ef20c2c03d00762d6a0bdc027003a0964078c0f120b6056605380f981f220c457340f988b2118457240f196062bf42308ace804f093412b80270d421a8c302801d0d721adc0c78b96804f03e400e82f2801f03c4045827f004e05ec00e82590d721a8c35086b70d7605640078ba508ce118c5738baf049a155c302801109de085a0bdc02701162ec40acc2c701ce007437289ad1ec21ecc3bb8be32a2104c62ae8bbc804f007412c8437004e118422d800f1755009e01380fd95da030e12b8b96804f007412c845d08b210dc04586b90d46) (ReplayFast.packedGroup 6 0x7f49fc8b7d0772187c6858b6e80cf011c01e8017001e1b9434884eb09ea13e422a811900ce2d0c034861f01f22dcc5b280a900e241ba033c03d037e19fc07182b721fa043c39087a3035e1ae435b86bb0222256c2c18a730c49016e235800f1ada2e0c5a48119038601a430f81fd16ee2da41dc8d0a80ab11ac02a8151174d0156007815117122ef408c90fd209e1c84a828b9e80a7005c01c80170d6e1aec6418b94808f005c35b86bb0076320c575403b802e00e635b86bb0cd213d42a040278d761ae421586e5004d00be35d812e804f20044d6401d801e2e345b1828116f9005e00e800f04ba090435b80170d76267401386b7005e00de3058318805f00dc0134017803a005c5b08027005e2e9c2eb80378d721adc04b8a9e805f00dc22a8017004e046400e800f08d6011c11e803916c22bac5c48baf00764d7c38d878b005e2ed41f28d1100a6044c2f788a3177e41dc02d402f801e2e245b086b90dce1aec37283e9101612a40178a11055e2c0405780c480a700dc22a801700722bac0078b89003a2d8401d935f0e361e2c2358baf008e009c1f28d11022617bc04d8bbe807300dc235800f00ce015403b8039012a03840298b428073007401b846b002e1ae435d8077206e015403380e3007200ec05388050d76516a01cc0e308d61aec5ae80a70072516c58440a788aa213204ac01d006e11540078b8516ae00ec426407780aa019c00e8027006e11ac22a800f0d721adc35d849d09d212cc0388077170a2d5c01d91072176182c0e5407780e201dc5ae80c315e901de01d935f0e361c743cb8727012a2bf425e83e5090d0156033803708aa00740078055093a12a42598b5f170e01dc57f405580ce0074013803708d6011c11e8455002e046400786b90d76029c0768dcf101601545d68b5f170e10cc01d935f07be1c6c3c581131772133c28188ab02a22d32053c6b90d7640dc033801d006e11ac023823d08aa003c37386b70dca0abc0538811015e02d40698b5715f22c3c658804d040e0a3a069c01d015e1b9400786e7055e1adc35d819b004e0074057803708aa005c41080c58d721a8435b86bb04060a1c147902924ae2c3205ac6e5001e1b9c15786b70d762d7c5c38aff16320a1c14740a780e2003c0be802f16be2e1c57f90e11fe240ea017c6b90dce1aec1f4802f1422029a033c01d008e08f435c86e70d76019c57483e9101612a40178a11016a029e8aa89790351019e0538027001e2b7c01b801708d6019c08c80c501da373c82d850301ae05f413f85a711562b5c2de80e503a62b8a062c01d15b2003c56f86e70d6e1aec37282af159e0a1ca6d40b595b2003c56f8acf050e1b9437382af0d721aec81b86b7102202bc1478ad0814f00dc2358ae707ca12f400e8ad9001e2b7c24e84b3159e0d2c04a40a588c6119c5754037804e1ae435b80370021005e00b8ff481232b642eb8ae4802f005c04880470482026a005c00f00162be457a828115ed026e16b801d001e1a84555826306561c0a00bc09108de011c0138119003a003c35c86a30d421b9c35b86bb0dca17fc37f860d04c608f400b82af07660bbc1988b1b025e06042ad81991425005e00e802708de011c35086a30bfe08f400786b70d72024437f860d02321a9c37386bb0dca18e431b821107660bbc1b78b1b12f24994097855b002e37a2048c5b50d6e1aec2ad4047803a011a013c01d004e003c1d940678d461b9426484cf0c6d01862da8556804f009c01bc01d001e090412e40298996096483f81a2804f00740078029006e2bb45c68b6317462f0407182b7007606fc03384e904b2009c5de80610346167c5d8402789d216ec3bb8b5315da00745b1803b004d019e00e803715da2d8c01d8ba3001e2e3437380910b760f645a983bb0136009e5d8802700cd026e35d805d0d72167c2378bab04b20ffc4b089de812300a400e86a10e062f045d181bf15da2d8c01d800f171a0adc0718bbd00c22ec42cf81a3014a026c1018b7c80c3117c261810e80a7003c0718071015223bc58740378d4200a4381801d006e13f429884551556029201bc6a100521c0c00e800f0dce1b9401b82af1b6a014a01bc49d0d4200a4381801d0dce1b9401b8091033a2fcc0308455014b003c5768b8d16c62e8c5e08bc301c600ec15b81bf098e043a030c029003a003c28280d901da2bb45c68b6317462f045818bc300c200ec15b81bf050e385a048c0370d4200a438186a30dca2fd462b84a90122096432f80a681231a8c35080290e0600dc3728bf51b6a127400e800f08aa2bb45c68b63160601de439809480e3003c07180db15f1011e007825c806f1274014801d001e12ec26584dd04b203c45768b8d16c62e8c5e0803701be0a1c03082b7037e22f2014c6a30dca00a404380b48053133400e800f0052011c5d58aed171a2d8c071807101ee3d1c2dc850308aa1274039871d0e4e1d6c04a8b031b6a2edc1f1840900ee11bc44a8bb080ef1b9c3728bbd0a36017c18d4071801e2e34576801d16c6038c5d18029008e2d4c03380770e421de4038825c80ef01cc22a909080e3003c5c68ba307760adc35386e717fa1db40ea8b7d04fe2c0c167821101da05341b740678362003c5c682b701c62ec40388073021e1c8426284bd0ef22f0c5db8bfd0c662df202dcb6115d62e7c5d78b4f01c6)) (q (ReplayFast.packedGroup 6 0x49c00040038016000c003847125e6003c372869100121adc35d899d0e2201fc1278b9916fe1a045cb400b800e000c35c86bb0016005c027842b0c0e10c200bc017000e000c35c86a30d421adc013801d0021009e00b800304b2002400386a30d422eac22b8bb10eee00761278600802f09640048017172211745cb401784b200240138b8f08c62e5a005c00700510026001800908f63fd2004c00301e6002423882f280132ef40038bbf175e4bcc2f8815e800f000c0038255002e000c23d800911de2ef401180070006002c015824f003900ae005800700061a8c35093f70d721adc01c83208017005c23880028013005c011800700060024127800b08e200765b68bbd0d461a8435b8baf0c0a00d2005c00308f6005a004c003001e1b9c35b86bb0dca0024157801d025e08fc33494db03d626c4005401d8dca003c3738009055e1adc35d801d29b5002635b80230d7200bc015803b00122c242eb8a9e8013000c29b80170d6e1aec097805f008200242de86688077000c29b80170dce1aec372831b00be01045a98147167100be79d80028057000c29b80170d762c5402f80411692051c598401d801e2c2458782870001005e00e8023000e000c00786e70d6e1aec12a9245031a047c017824f1236005a00ec023000e000c00786e70d6e1aec37280ef04aa3f4c03c8225248a013c157801705e2047c005871905a607044d440178dca003c37382af0d721adc18d8b09161e2c5400085d7050e2522004c00700061a8435382a12071001e35b86bb000e156c5ca86b70d7619a2003c0030d461a8435b800708f611c45cb8b951722005c00486050bea347c55240178006001c5cb8477171e11ec5ca86b90d6e1aec1248b590bae072a003c003000e3cec5c740078d6e001c35c8b970022000c0798259001e11645c885fd27d5001e35c86b70d7613d42778259172e10ac5c7809714b5000e00b80070d42007400186a709f213d4642802b00761c040b7866a80771a9c0158017000e13d4001801d0d421cd486e402b8006005c00384f5001e1b9405f86908053003c6ae401d800e000c00b84f500561d44003801709f2003c372803b003a1cbc348401d8076007456a800f15be005c00186a10d4e1b940e981d1038e2b8c56b8347048e1a44319802915b100ee0158017000e13d400184cd0d4a01f2015c0070426005a014c76b15b9007600b800709ea13e400184cd003a19fc00786a10d4e1adc35d86e50d4a08f43488047005216840e88fe500fa00e46418ce5101618cc5c48b6100e243b45bd40298d76000c00b800709ea13e437286a10d6e1a9401581d1038e00e46418054803b003c00184d7000e005c35086a70dca1a4427a84f90052011c1a6801d15da046400184d7002e001c00786e509f213d434880470052543c35c86a10d4e1b9c35b82d711462b5c1ec882f1fca025c04889ec803b001c014846f08d600ec0738029000e11bc235803b001e00740a48b2a803b00f400184d7002e001c27c84f5001e1b94348804708aa038c00e8072808f1bf416c80aa803b1c843bc80e30052001c237846b0076011c00e82b702922cba00ec0170cfe0b9c00b800f0dca001c34882d709f2000c26b827f00a6035c52b808302320074123920680a7000c00b86a70dce301406440478d421a9c1a6403b802e003c3728691000e13e4001867f174e2e245de90fd01c6046439088a10ef22e7c15b8c7d05d22d3c1dc8a2c8053000c0e88007002e1a8437286a509f213d401590dc800f001c0298047002e13bc01d4007800e00a402340539a4a001a023c0070a6e09640238ae5014a2bb2023c007002e1ae435b86bb085613bc70d4007800e011c57540078006001c029804721122e9a029c259002e014c2778bcd031d014e35d86b901e9001e003803b84b21ae435d842b007642ca023c6bb0077000c35b8060800f000c35b86bb000e01845d74007802e13bc35d825908c22f245de4003802e1ae435b86bb008e000c12c8007007642cc21584ef1c362ebc230853e8077001c0018259008e543c0d18192800f3fd4001c0170d6e1aec6418017007200ec0018455008e003c5dd8b89173e2ebc07182b7037e130c003403b8d76005c27a86b7007619a45de403b802e139427c8047001e1b9408c8691209e08cc01d80548007011c00b846b0006014c02d8b3102922e9a02dc4eb09ea1ae435b86bb00b62ef40e581b9080a019e0118a6e80b7003c372869109ca13e408c82330072015604c8b3680a7005c0298039173d014e00b846b00a600e45d34053808e000c02980cf1779014e00b84eb09ea003c35c86b70d76014c5c481cb0372101404b8a6e80a7011c01e801700a606fc35087030d4a13ac27a84550cfe1ae435d80e3056e43f4800810f0e4209fc25f87a3035e01bca7a8b5f0aea175c09c405380722eea001c017001e11ac27a84f900a6011c33f832d00062e2c5d48bc11742038c15b90fd0e421de41748c7d077253f45a84003802e19fc02384f909ea003c372869100aa11ac27286a10e06000c5cd8b81168e2e8c07190fd03863d3408c872103fa07bc3bc83b905620ba2001c0170cfe011c27c84f5001e1b943488055026e11540df805b007a019c5c480e3056e538c001810e80cf005c00786e50d2213d427c80470cfe1b9c35d806716a62e340e18f4d00d2) (q (ReplayFast.packedGroup 6 0x13bc217807107da018419d9462821b3cec93c8c77036201c4a88813c80372c5c01c809902f2004c09540158b7614ac79d8b1724f231dca87852505a2005400d813d039e47da00ac5bb023200cc08680150b8605e460081a909de06c62598587034203c20d5cf3b036a06ac63481b32a1e3b220d5cf3b036a06ac0d8950f18c906d679d8c6d03763b640da950f1d9906ee79d8c6d1dea14ac15d40bd899202f20a0c14101a106e607f86db126506de07f8013005205e204bc01309de13d40bc809701fd01de0418076836b117c12c41b388c209620d8c45d04b106be22c8258835b115c12c41ab88d209620d4c61904b1003e2bd800e834f124c00741a58932003a0b8c171001d061e85a891480b3016412c416ba81e061a09dd26902750456a07816a810f021c08a41a39c2a086a03fc5c30d9e01fa0cfd33902ad027e337809e807b191c01e417581fe03dc07a80fb02ea0ab20cec38524bd066e87d815683330784056419781de077c06f419381fe325c49941378802096206dc17901b602d48fe81368323052c423418f81fe0874499418d863a02ca0c2ca6700ba3e0c04d4103820603fc9d880f6830704840eb80a082cf059c00741818db605e20bdc1df0559008e0118d3082f3008c54f401d80460072022c023008904ee011813a809b008c02640b7804602da0bac02302f10206011808082df008c626416d804606da0b2c0230621058e011899a82c3008c9f2415f804619d20aec0230ff105660118b1e82a3008c14e414f80463f120a6c0231de5047e011811e8297008c7e6414980462aea0a3c0230ded0516011882a8287008ca13414180464c4a09cc0231eb904de011880e8267008c3f6413180462222097c023110504b601188388257008c55441278046271a090c023152d044e011898c8223008c4d3410f804627aa083c02313e1040e0118a4e81ff008c4b840fd8046294a07dc02313c103e60118a6081ef008c52a40f5804623b2079c023120903c6011891081df008c45f40ed80462562074c02312a5039e011897e81cb008c49b40e380462532070c0231289037e011892081bb008c4a740db80461fc206cc023156d035e01189f281ab008c53140d380462732068c0231559033e0118ab88193008c54140c5804626ea061c023123902fe01189ca8173008c4de40b58046209a059c023134502be01188d6815b008c46940ab8046244a054c023127d029e0118918814b008c46640a18046240204dc02311ed02663078258812f023c12c8401094d025637d83748123500400740838a1a003a03fc31300290066286850f0d5e191c0b6801880f745840074079846e005203bc575001d01d63e5800e80e707641514071805a0d42037c023150101b6934802313d101ae7f08f710432041a010c021001d000e001807a80d3000c1a44065800601b2030c003148d017e001871680b7000c7994057800616a202ac0030e0d014e001914480a3000c8b7404f800627e2025c0031e69011e0018ce88087000c91d403d800646a2013c0030dd5005600186b4801b000c5784001804613a401e846f211e00f4237847b09d61064322947d000200fc0fc8cb509ba13b4013915b002a14cc357800d155e08e432e8c9504ba076c46288af02ba010c505400d883214cc357847b09d607e403280a100d6076c006804381a2442c4be4015822e04a409587ff110a08e432e8c95002900f620c800103f232d4322947d007e1374296843d18621edc28486af008e045c11c865d09d6325401e816f001e2f643e48bf4807b08e41688471002b013c12e4001883213a40fc803d196a1914021800100a62a9420c947d007e31340fd801517b206ac20c80530b3a012c834403d80a6167420c803d20d232d40d5859a807b106423d804a802b106400a804b08e6093c7108e2d0bea37f200ac4191c32146424e8455186e00f400a818100a2375416f8a5908de060c6bd87f70f0a1cf491c40159c3200f424e84b919a653d43d380151c41014e0018001057a167420c864528fa00fc65a84550bde172c3678c510482258c62a84e90b362f6402b8051189a07ec61b8dfd1bea334c06d81dc8003106429a846f196a1914029841928fa00fc0e68c4d03f600040228d2c80a7106423d8534800332d420c864528fa00fc0e68c4d03f6146422a80451a560f8424e8bdd007a1fdc3c287890f2e1c8c3d38073000202cc24384ad1a5d01164c6811d1201010e00784190c8a51f401f8cb50a32127422a80430a6a07342998c4d03f61aac2888e071a52243c0da804500ea11bc93c8e09027a07443fb8e0f0f0a15fc3c5909a808732d420c864528fa00fc2ce8519093a115402a854f189a07ec703804300a224a409680fb020611bc704847b185a00f46b887f70f0a1cf46468da70b361e7c0e986cd068d010e20c8e070a32127422a8ccb08f611bc0218c2d00a6382202ac0030b3a1064296804b01d20904834405381ba1fda027c21906462632023c4ed0c8a1abc20c8047045a035411e889f11821472023d011027a144429940418e72514a01dcfed05025032006cf79001900e63098258806b0e2416d402f9256065a015c21d060100a620084f504b1009e1bd831307520db4a55827902c2035a00ec6550cae02b200bc40304b1003e93480231519002e0018c9e80130d3c05c854a800f) (ReplayFast.packedGroup 6 0xbe010802f0092010c43a80b301d239dc27a89848093005c1fb8178805f21d40108043005e19341c0804900b6021a024d40509d60122043c0d503c20312017c0210152010c1fd802f043208749ba8178805f3f840934021805e021c04c83fb0152022c089802101410266043801302f2101400b802f023e02640098179064613bc0c7409989d603fa045c98501e6038496e8fab02f208649ba4087805e039404d807301cd00be43a803d022600bc06480b900cb291404d402f807a049c0898f7110ea044c326802f024a0e240a582a680c71cec0ab40238242049c05080d11e7a01b2010c12502f500667f080990645002e00c80bb0046047c003802100160284036830701510086011811f00423dc405c402380ce001c00680219ed2049a00cc067024619a46e9400790ea044c07e812b0032028400380810152128c23f80b702f210d4a51826510be055a003cc21000d0066003813106b9001e00380230042022c0898f71022e0114036913b03c614dc44b852f003202a2011c023000e169c081405b87f610140a8402380ce008c045800702260c3418f80210d9a0bfc0bc93a102721ba4323830502d20572011c05d0116044c7f0802105fe05e409c821d0c8e037a010c0070b4e21d44c5808b061a0c7c01080030065008643a8146800f001c43a80211316022c7f0821902c2021a010c003000e21d4045898b028e3dc2003c113000e022c03294850295001e01080630176038409f802100c602ec43a864300b6043c07080f701e6023c011800680c702ec4c2402180c62614045835710ea03b405e802102f1018e0a680e102ca05e4a51811c8043190c2e280211856363c0318ccc829b05340b2c2ff01150536045817918a2055c01b94a3032646ac7b8887707f604dc08b8fc701c904ce02181268117053409988750115001e36685c50c86213c00341519b1e05e20a6c269024d04fe0bc86db182e00da09ec219043a021a09cc40510ee12847e481568267165c093411d98a2055a07ac09b080a03d208acac102f100be01780c8821b04dc90940cd81ae0b8c06e4033806603e407180cd02f208747f080bf008603c40a6808f028e062a066c10d019a03c2086c033020e0434071410fa2b613f2086c0d903be05f427e915b02ca0ab2019c1770066038c085d1fd02f1033602182ff017d02f62ea898b014e0b8c628813f0d11014e04180470d9e172c321885300a606944b140b7985608649678e1f0515026605681250171024e036812b234a02a2021c00304d2010c320808a811b0224007408b809a01b2043cc2b02f101c600180a880bf195432b847f0335013605b81128093005c0bc403384d202fa017c0b3024a02aa002c34f000900569348015006600bc20f84252a22543c1208119012623fa017c02f083a00542e1841702321b3c121402f82f200bc0d4846b009900be0388033002a017c00080f908d60fec11d808701c6012408c82d1005d021e019805f04fe0054235823b0726045c4c584f709c604647b880bf02721b3c12083a913e901c600a811900e2542c66b87bd258901c600a8119082601c42e5896280e3173ca0e405f8066017c9968179035204aa02fc46b083e013600a823b002a107c207811900d100ce39d8014804f029c8c280a4802b49a400a8027265a0c82013c02724d221d4059815702320fec0198173003605e423a841f0b82017c99480dc806721d4013926902ae0fec055804d02f221d4059803300c35214069404d90ea02ac1fd8423280a03548c280dc806721d4059809909ca13e40b581f501b9009e9348157002a04641fd8027009a11dc23a841f083a103c0bc803701b2139427c898500e20bec3ab810f00be03cc0308a45006604544e04071930a07d4070404d804e49a40ab801507f600e400d80d908460fdc07b940501e646140704027a4d20054013804d0036108c9969405003604641fd808700e205dc06f4087803605dc07d407187ee055c36186ed230a02bc25094ed0606318423f8655030e068c0ce86f2809b009c93483fb08ee1074026815702f2170401b807102c21772038c1790b8201c4076932901bd01c60bc85c10606177410c9514809b49a420e8179004e00dc20f8475002a04641fd804d1ade01c43ab806c80e3055c2e081070bba08645444061844208e412e404d91fa088402682750d29013600086ed0a622aac8534027a4d2055c00a811907f6009c23b8475083e10740bc80370b82013403084a70bba022c10c805f02560ee432682fb055e05bc1bc9433024d018600080fc80bf197447e404d82f217040008119009a23f40bc85c10bba08e493982dd26e501361dc81790bba063c253804d043a03bc09981971f0602342d783c1071a0e2c2c1810a804f0ee493480150036108c99683f7280a009c07a80ff126604740ba4027a4d2006c00a932d07ee50141fd80a1230a052200fc0830a5d005600a84f5083a11d48bb8320802b537c08c8157003600e40098429082e108c066801f0a4a14ac2da80150c861724013803300be008403a809102e2054202fc0bd043e3f0c615805f010e351a024d18501e1007e00d81ab082e10a408c86430b9224b436280491855006e0ab809902f1005658b801b02ae018400f86cf0029018658b81190b7614ac79d92790036055ca8782d106d605e40d48525021a)))) (q (q (ReplayFast.packedGroup 6 0xfc07f81b7004d00fe0bc803f0016060400d8659279900fe01e8065002e05e44998137007e484c031403f807e005e00b803d008600dc053815f009d00de03a80370095013e032817901c624cc0d4813722c5005e027801700ea05e4053898b03523c8a00bc04f00c205e400b817900ea06a4033cf23015101860328179018603140a781372519013e089804f00be049c089806f00e9017e00880d0809f004403a804f00c201d40328179148a03140a780bf026e1a0c250864700bd0196002806d00ca0284033801100ee05040eb812080fb01d403cc0d10712049a03bc00b00ee00f4089808302f24f34054407780220344093800500ee0e240364077800a0194033806d01423e0c090406b802200f40358075800a01b2033c075007a002c2f3811300ce052a03ac0a900ea0194005800102f2087427786db064606a40a34075800a019405280ed014e025c01d406580ca044a038c07102f1007600e8003003a00d60218035024d01c60ab801b22f900d6054810b022500760088035003901ae0278067a90a049a02ec17f077d013e01e80ab029602b432381e0803b0014022801d015201b401bc011070a05e401d80ab01e202941c482e30db602b44b980370626099404a403b83b2225c039898a803b02a4050803b003a03f201dc1790076002c8c2802907f6023c027818b022e01ec7a88120809f00140b7403b808a0074008817901aa02ac06e803b009e004405580dd01aa023c01d800501ae0e140bc8029019e0a2c132818902a60d6c0698155031900ee00880dd007605e2027c04f216e055a027ce8517c50116002806d0e82028201dc21d0165007601d801d008a02a4025c00500da46940954045803a001403680a11f0613bc090401d808a00ec0058001009606b400e800b000213bc2a3404b8096011401d8179009e1b6c0544055800a02cc076838901d1013e00280a501da1f4427789848097011401d81790096038c36d898a809700ec02280a9009632b434180a302ad012e00280111e46035a00ec1790bb2177c0b0800500221a2406686990c8a1a0c377801d08fe159c0d340458076002c0008179035206bc022898b02c20c02022c00b000200fe39d801a8077004401ac03d01a202840938113000a29140364011800e00d402580110076044a008c011024d00d60bc8875006a055c089812b294602a201ac011000e32940938113006a00ee0228f70806b00ec00340238abe007a008c00b000e000424480070016000443a817902ae0044089812b18ea1b6c10c809d01510016002800700aa008c04f8ca4800b02ec002402f810601dc604807c80130204253400584d20d3c0048023000a002c0178083008e1b3c27e8d570a6239f41c9807700ea041404484c9140204d487888db2466472451483db08de01e419b9462805f0d3c0a08215007e046476e40258106013c042928100e900260118009000a002c000936b0049008e05d800b0046456c0bc8001000e00d43ab802f0166037410e8fe113b2034a017c035005e008c8ae865500160004003815702121bc42be814100ee022401f40358016008c000915b005e001c0638024805f002c011915b02f2000400386410c8e00bc059860d0db60372017c00b004600048ad81790c82191c0ab802f02c6182c019402f995a038c64b898a8047008c005802f0eae07fc00d817902ae044c64b8148805f02ec9b5803e8047001405d84fc8017002c089401d8caa195c0cd400b803a002c07580a9027a4ebc033401d824e007408f8f70803b000c00e4021807232b200ec0210196010c00e40218086008c00ed3af1fc202e200cc98b002f05847f0400b8042002c4c58017005e008400581591ee200f405f4017804200bc00580f11316038c03981068017002c00b80df022600bc057805d25864b747d583fb0ca605e200bc113005e002c0a28f71007a0442005c02f0226005c005803d0031002e00b8067005e044c0358179001600747d583010c8a03d2005c113005e01ac0bc800b006901ae00b800b00ce044c0178643003a3eac055401d805e005c08980671f5603bc7908265003a4cba01ac0350155005e0898219002e032c011c06b02f1005e0058113005e00f432380170156052c0cc4017822600f40338017024a3efc8eb92b90d3a03141fd92f50229005e089800b00ce049495c802307f62b040bc84e9002d008e01e802f004500d608080dc805f00d4003802f0086034c0388fe1016501c601a8007005e032403880dd027a02ca038c03d01a63da4059406f87020e2417c402f80e2010c01780ed00b70444024c13d1fc100be021802f009200d417183bd0712050c062805b05ed01260178043109203a201ac02f001600d4024806f01da02cc42480a680df01942e280350c8a4b847f04065809205e4032806b843a02a2032cfe10069012601a803b80d6044a01ac00d024d002e0058112805f00844c5802100de010c7b480be8043044c0248021005e3f84186887501a200ec05440218266008403392c3014100be01082f710ea00f40178049019202e40a18035030900be0248875005e0324073808701ca00f405c803500c9021e01780e7002605e4010802a805f00bc089404981da0174017c2f7004301b41fd8021008600bc05c80e7006a0124072403590ea00d406440498172042c324813b0bd9) (ReplayFast.packedGroup 5 0x92008c0010226000c0058033002232b48ad80388023001c00180b101b9003e0018c2b0016000c00784170b8e00442f2400f8016000c0048083003605cc00080070032007c03d815b0bc609bc00e802d02ce024400784d3207a06849fd80c100a6306a00ec00b00060024041801b10cd006600580090106006400dc08501190066005812910ce000a00bc00b1166000a004c0a90012013408981190016000c0b980730141005601d80aa8023190c001400d85c64cbc00186550061002605480091e4604aa004c0090002001c00180130282010c0c14001801a0004054400d800607fc005400180120004006803b01e10006791800b0002000c01c819e8013002400a80dd0186029c0088006802b00240938015009202ca00ac0070226049c008c30d0006002c18f81e51fc1002609380050006002c1c481310226024c02e81730141000e001803500ea017c022838b071a000c0bc800900ca004409780fd0152028401b8113043a046c0158c93063a101c01482e10d3a0c3c0a084830acd000e089800300d50026004801509ea017c03a8005002e00f400c812702de50ca00cc01700ae005200bc0a902f2002c04193cd0225005600a8017006e02a200bc015015204cc00b801900be212403a401980ea017c73b80d8802f00540058083001204cc021892b02f2153c8f8840f01b624b400c800b0106017c03a83891f32011c0ab40158036005c090800b0012020c8f883fb00be01d40bc8647002a009a00dc01702f200f40058083001202d44e080bf0a9e47c449283fb081e46ac0348156802f00f4093807500be0e247c2807480130044068806501fa005c00e807502f204dc004803d0bba049c3238194802f010c00b801b02f206a401f858b0255007600b801b02f206a4032801d01f246dc0c7401d805e010c0bc80170bae007401f84a7024e02a40898285210d00fe021801d02f2005c0d48075022604ac16d8126805f05e400b801b035200248db812a803b007403280fc803b00bc00e8043001100be01e801d802201f200bc011005e00f403a8079007e004400b801d028205e42ec86930dea034201fc06502f204dc07e402f80ca005c0bc81b9021a055c39d84fc801305e409b80650011007600e800b0106005c98e83fb00ea05e490985df02ae1cec0338160804f06542ec401d802e01940088179001603f409b810d0942055c23f8647005d005e0058017004e06440288075003a1cec273801b08a2076402c8e22804f009c0028011007e015400b817902da08742c58070807f044c01f8017008a01940bc80fd026e01d40bc802b05b602a201fc127004f00f40218065002e)) (q (ReplayFast.packedGroup 2 0x4c00780ef001a03c2000c00100060044009800b0012020c8938007014e038ca4280c300fe00840ab400780060044009803a8003000400180110026003c003801501b9004608980090022006400580230006045c06583228033002c10080028023000400580090106001c001801102ae170c321935310a6) (q (ReplayFast.packedGroup 1 0x37c00380af01da0014021805a800f0014076812d02fa000c0058041230a0fec003851110ce2b02003c003001614cc08b86530645000600080030022) (ReplayFast.packedGroup 0 0x24d20004a028002800300040028007002e03ea003c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33269 : (runProg 6 (evenMask 217) (s33269,get4 s33269 0) p33269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h90 h91 h104 h107 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33269 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4284 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5660,Z811,Z811⟩,⟨Z1724,Z6753,Z1724,Z1724⟩,⟨(R Z2661 u116 116),Z7430,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4612 u43 43) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5786,Z1077,Z1077⟩,⟨Z1873,(R Z6867 u116 116),Z1873,Z1873⟩,⟨Z2885,(R Z7645 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5027 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),Z6086,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2079 104),Z7023,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7815 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z654,(R Z5381 u90 90),Z654,Z654⟩,⟨(R u126 Z1546 126),Z6498,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2404,Z7204,Z2404,Z2404⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4404,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R (R Z5678 u43 43) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1754,Z6773,Z1754,Z1754⟩,⟨(R Z2689 u20 20),Z7471,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z291,Z4682,Z291,Z291⟩,⟨Z1119,(R (R Z5806 u43 43) u107 107),Z1119,Z1119⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6892,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2949 121),(R Z7691 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z454 12),Z5245,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6170,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7064,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3357⟩,⟨⟨(R Z700 u110 110),(R Z5416 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u91 Z1585 91),Z6590,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2451,(R Z7250 u28 28),Z2451,Z2451⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4480 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5700,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z1791 u43 43),(R Z6808 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7528 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4938 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z5860,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6920,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),(R Z7744 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5284 u43 43) u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1387 91),Z6298,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u12 Z2257 12),Z7124,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3425⟩,⟨⟨(R u71 Z733 71),(R (R Z5552 u43 43) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6702 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),Z7279,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4556 u43 43) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5750,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1828,(R Z6837 u116 116),Z1828,Z1828⟩,⟨(R u117 Z2853 117),(R Z7593 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4995,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1196,(R Z5990 u28 28),Z1196,Z1196⟩,⟨(R u104 Z2059 104),Z6978,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z3121 u116 116),(R (R Z7768 u28 28) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z628,(R Z5355 u90 90),Z628,Z628⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6386,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2294 u76 76),Z7157,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3501⟩,⟨⟨(R u12 Z776 12),Z5606,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u1 Z1663 1),Z6736,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z7349,Z2596,Z2596⟩,(R (R Z4218 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4296 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),Z5664,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z6757,Z1734,Z1734⟩,⟨Z2665,(R Z7446 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4616 u43 43) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5791 u43 43) u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1895 u53 53),(R Z6879 u116 116),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7653,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z422 65),Z5044,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1232,Z6114,Z1232,Z1232⟩,⟨Z2083,Z7038,Z2083,Z2083⟩,⟨Z3318,Z7822,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z5385 u43 43) u90 90) u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1557,Z6518,Z1557,Z1557⟩,⟨Z2425,(R Z7217 u28 28),Z2425,Z2425⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4424,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),Z5682,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1758,Z6780,Z1758,Z1758⟩,⟨(R u117 Z2748 117),(R Z7484 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z295,Z4702,Z295,Z295⟩,⟨Z1125,(R (R Z5814 u43 43) u107 107),Z1125,Z1125⟩,⟨(R u104 Z1951 104),Z6897,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2955 121),Z7698,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z473,Z5250,Z473,Z473⟩,⟨(R u91 Z1370 91),Z6186,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2171,(R Z7072 u28 28),Z2171,Z2171⟩,Z3375⟩,⟨⟨(R Z704 u110 110),Z5521,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u91 Z1590 91),Z6618,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2461,(R (R Z7255 u28 28) u116 116),Z2461,Z2461⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4492,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),Z5707,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1803,(R Z6816 u116 116),Z1803,Z1803⟩,⟨(R u126 Z2809 126),Z7548,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4947 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5867,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6932,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7750 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u12 Z555 12),Z5301,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u91 Z1391 91),Z6318,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u12 Z2261 12),(R Z7133 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3441⟩,⟨⟨(R u71 Z742 71),Z5570,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,Z6715,Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R Z7288 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4578,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R (R Z5755 u43 43) u107 107),Z1025,Z1025⟩,⟨Z1838,(R Z6844 u28 28),Z1838,Z1838⟩,⟨Z2858,Z7601,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z362 71),Z5000,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),Z6006,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2067 104),(R Z6990 u116 116),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3208 126),Z7781,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z635,(R Z5360 u90 90),Z635,Z635⟩,⟨Z1481,Z6418,Z1481,Z1481⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7168 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3517⟩,⟨⟨Z787,(R (R Z5623 u43 43) u107 107),Z787,Z787⟩,⟨(R u65 Z1692 65),Z6740,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),(R Z7375 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4312 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5669,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1741,(R Z6762 u116 116),Z1741,Z1741⟩,⟨Z2671,(R (R Z7451 u28 28) u116 116),Z2671,Z2671⟩⟩,⟨⟨Z268,Z4628,Z268,Z268⟩,⟨Z1104,(R (R Z5796 u43 43) u107 107),Z1104,Z1104⟩,⟨(R u117 Z1903 117),Z6884,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7667,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z5054,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R Z6130 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),Z7046,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R Z7830 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z681,(R Z5401 u90 90),Z681,Z681⟩,⟨(R Z1574 u27 27),(R Z6542 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2431,Z7231,Z2431,Z2431⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4450,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5690,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1762,Z6786,Z1762,Z1762⟩,⟨(R u117 Z2758 117),(R Z7502 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4730,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z5841,Z1129,Z1129⟩,⟨(R u104 Z1962 104),Z6902,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2962 121),Z7714,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5257,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1375 91),Z6202,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2186,Z7078,Z2186,Z2186⟩,Z3384⟩,⟨⟨(R u7 Z713 7),Z5527,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1595,(R Z6646 u116 116),Z1595,Z1595⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z7266,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4504,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),(R (R Z5718 u43 43) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1816 u107 107),Z6823,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2816 126),(R Z7568 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4967,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z5958,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z6942,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,(R Z7755 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z564 12),(R Z5328 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u91 Z1427 91),Z6338,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2280,Z7138,Z2280,Z2280⟩,Z3447⟩,⟨⟨(R u71 Z749 71),(R (R Z5589 u43 43) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1646,Z6723,Z1646,Z1646⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7300,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4102⟩⟩,⟨⟨⟨Z141,(R (R Z4592 u43 43) u107 107),Z141,Z141⟩,⟨Z1051,(R (R Z5760 u43 43) u107 107),Z1051,Z1051⟩,⟨(R u104 Z1851 104),Z6856,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u117 Z2863 117),Z7619,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z366 71),Z5015,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),Z6030,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2071 104),(R Z6998 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7797,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z644,(R Z5371 u90 90),Z644,Z644⟩,⟨(R Z1497 u125 125),Z6446,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2336,(R Z7192 u28 28),Z2336,Z2336⟩,Z3545⟩,⟨⟨Z799,Z5650,Z799,Z799⟩,⟨(R u65 Z1700 65),Z6745,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,(R Z7393 u116 116),Z2619,Z2619⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4386 u43 43) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R (R Z5673 u43 43) u107 107),Z864,Z864⟩,⟨Z1749,Z6767,Z1749,Z1749⟩,⟨Z2678,Z7465,Z2678,Z2678⟩⟩,⟨⟨Z287,Z4656,Z287,Z287⟩,⟨Z1110,(R (R Z5801 u43 43) u107 107),Z1110,Z1110⟩,⟨(R u117 Z1914 117),Z6888,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2945 57),(R Z7683 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z443 12),(R Z5206 u90 90),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u121 Z1279 121),Z6146,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R Z7051 u116 116),Z2136,Z2136⟩,⟨Z3328,(R Z7838 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z689,(R Z5409 u90 90),Z689,Z689⟩,⟨Z1581,(R Z6566 u28 28),Z1581,Z1581⟩,⟨Z2443,Z7242,Z2443,Z2443⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5695,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1787 u43 43),(R Z6791 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7520 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4928 u43 43) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5852,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),Z6910,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7729,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5277 u43 43) u107 107),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u91 Z1379 91),(R Z6226 u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2253,Z7086,Z2253,Z2253⟩,Z3390⟩,⟨⟨(R u7 Z720 7),Z5539,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z6670,Z1606,Z1606⟩,⟨(R u104 Z2489 104),Z7274,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4514,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1017 84),Z5740,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1821,(R Z6829 u28 28),Z1821,Z1821⟩,⟨(R Z2848 u53 53),(R Z7588 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z334,Z4991,Z334,Z334⟩,⟨(R u71 Z1175 71),Z5974,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),(R Z6961 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7764 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z620,(R Z5350 u90 90),Z620,Z620⟩,⟨Z1459,(R Z6362 u28 28),Z1459,Z1459⟩,⟨(R (R Z2290 u76 76) u107 107),Z7152,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3472⟩,⟨⟨(R u12 Z770 12),Z5596,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1656 u128 128),Z6731,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7339,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4600 u43 43) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u117 Z1064 117),Z5776,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1859,Z6862,Z1859,Z1859⟩,⟨Z2868,Z7636,Z2868,Z2868⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5020,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1220 84),Z6058,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2075 104),Z7012,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3255,(R Z7806 u116 116),Z3255,Z3255⟩⟩,⟨⟨Z650,(R Z5376 u90 90),Z650,Z650⟩,⟨(R u126 Z1535 126),Z6466,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7198,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3550⟩,⟨⟨(R Z806 u76 76),Z5655,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1706,Z6749,Z1706,Z1706⟩,⟨Z2651,Z7416,Z2651,Z2651⟩,(R Z4268 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4288 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z5661,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R Z6754 u28 28),Z1726,Z1726⟩,⟨(R Z2662 u116 116),Z7437,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4613 u43 43) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5788,Z1079,Z1079⟩,⟨Z1876,Z6870,Z1876,Z1876⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7648 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z415 65),Z5034,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1226 84),(R Z6094 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2080 104),Z7031,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7819,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z657,(R (R (R Z5382 u43 43) u90 90) u107 107),Z657,Z657⟩,⟨(R Z1547 u90 90),Z6502,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2409,Z7208,Z2409,Z2409⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),(R (R Z5679 u43 43) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1755,Z6775,Z1755,Z1755⟩,⟨(R Z2691 u20 20),(R Z7472 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z292,Z4686,Z292,Z292⟩,⟨Z1121,(R (R Z5808 u43 43) u107 107),Z1121,Z1121⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6893,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2951 121),(R Z7693 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z456 12),Z5247,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6174,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7065,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3359⟩,⟨⟨(R Z701 u110 110),(R Z5417 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u91 Z1586 91),(R Z6594 u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2452 u107 107),(R Z7251 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4484,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z958 91),Z5701,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1792,Z6810,Z1792,Z1792⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7529 u28 28) u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4940 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5861,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R Z6922 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),(R Z7745 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z550 12),Z5293,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u91 Z1388 91),Z6306,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u12 Z2258 12),(R Z7128 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3427⟩,⟨⟨(R u71 Z736 71),(R (R Z5553 u43 43) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1633,(R Z6710 u116 116),Z1633,Z1633⟩,⟨(R u121 Z2535 121),Z7280,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5752,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1832,(R Z6840 u28 28),Z1832,Z1832⟩,⟨(R u117 Z2854 117),(R Z7594 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4996,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,Z5994,Z1197,Z1197⟩,⟨(R u104 Z2061 104),(R Z6980 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7774 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z629,(R Z5356 u90 90),Z629,Z629⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6394 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2295,Z7159,Z2295,Z2295⟩,Z3503⟩,⟨⟨(R u12 Z777 12),Z5615,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u1 Z1666 1),Z6737,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R Z7355 u28 28),Z2605,Z2605⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4304 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z5665,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z6758,Z1735,Z1735⟩,⟨Z2667,(R Z7447 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z247,(R (R Z4618 u43 43) u107 107),Z247,Z247⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5793 u43 43) u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1897 u53 53),Z6880,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u104 Z2907 104),Z7656,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u65 Z424 65),Z5045,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z6118,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z7040,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z7827,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z5387 u43 43) u90 90) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1562,Z6522,Z1562,Z1562⟩,⟨(R Z2426 u43 43),Z7223,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4432,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),Z5684,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1759,Z6782,Z1759,Z1759⟩,⟨(R u117 Z2749 117),Z7485,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z296,Z4706,Z296,Z296⟩,⟨Z1126,(R (R Z5815 u43 43) u107 107),Z1126,Z1126⟩,⟨(R u104 Z1953 104),Z6898,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2956 121),Z7701,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z484,Z5251,Z484,Z484⟩,⟨(R u91 Z1372 91),Z6190,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2177,Z7074,Z2177,Z2177⟩,Z3376⟩,⟨⟨Z705,Z5522,Z705,Z705⟩,⟨(R u91 Z1591 91),(R Z6622 u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7261,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4494,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),(R (R Z5708 u43 43) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1813 u107 107),(R Z6819 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2812 126),Z7551,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4949 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z5868,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6936 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3055 121),(R Z7751 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z557 12),Z5305,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u91 Z1392 91),Z6322,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u12 Z2262 12),(R Z7134 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3443⟩,⟨⟨(R u71 Z745 71),Z5584,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,Z6716,Z1640,Z1640⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7289,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R (R Z4086 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4582,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R (R Z5756 u43 43) u107 107),Z1044,Z1044⟩,⟨(R u104 Z1845 104),(R Z6845 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2859,Z7612,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z363 71),Z5002,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1208 u20 20),Z6014,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u104 Z2068 104),(R Z6993 u28 28),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7783,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z637,(R Z5361 u90 90),Z637,Z637⟩,⟨Z1487,Z6422,Z1487,Z1487⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7169,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3519⟩,⟨⟨Z788,Z5636,Z788,Z788⟩,⟨(R u65 Z1694 65),Z6741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z7377,Z2611,Z2611⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4374,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z5670,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z6763,Z1743,Z1743⟩,⟨Z2672,Z7454,Z2672,Z2672⟩⟩,⟨⟨Z269,Z4640,Z269,Z269⟩,⟨Z1105,(R (R Z5797 u43 43) u107 107),Z1105,Z1105⟩,⟨(R u117 Z1905 117),Z6885,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2939 57),Z7669,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),Z5056,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6134,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2126 121),Z7047,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,Z7831,Z3324,Z3324⟩⟩,⟨⟨Z683,(R Z5403 u90 90),Z683,Z683⟩,⟨(R Z1578 u27 27),(R Z6546 u28 28),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2435,Z7232,Z2435,Z2435⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4452,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z5691,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1763,Z6787,Z1763,Z1763⟩,⟨(R u117 Z2761 117),Z7508,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4921 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5845,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1963 104),Z6903,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2963 121),Z7717,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5259 u43 43) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1376 91),Z6206,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2187 u110 110),(R Z7080 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3385⟩,⟨⟨(R u7 Z714 7),Z5529,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1597 91),Z6650,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z7269,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4506,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R (R Z5723 u43 43) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1817 u107 107),Z6825,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2818 126),(R Z7578 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4977,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5962,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z6943,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7757 u28 28) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z599,(R Z5338 u90 90),Z599,Z599⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z6342 u116 116),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2282,(R Z7143 u116 116),Z2282,Z2282⟩,Z3469⟩,⟨⟨(R u71 Z751 71),Z5591,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,Z6724,Z1649,Z1649⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7303,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4104⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4594 u43 43) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u117 Z1053 117),Z5772,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1853,Z6859,Z1853,Z1853⟩,⟨(R u117 Z2864 117),(R Z7628 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5016,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1215 84),Z6034,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2072 104),(R (R Z6999 u28 28) u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7799,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z646,(R Z5372 u90 90),Z646,Z646⟩,⟨(R Z1498 u125 125),Z6450,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2339,Z7194,Z2339,Z2339⟩,Z3546⟩,⟨⟨Z800,Z5652,Z800,Z800⟩,⟨(R u65 Z1701 65),(R Z6746 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,Z7407,Z2620,Z2620⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4392,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z869,(R (R Z5674 u43 43) u107 107),Z869,Z869⟩,⟨Z1750,(R Z6769 u28 28),Z1750,Z1750⟩,⟨Z2680,(R Z7466 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z288,Z4664,Z288,Z288⟩,⟨Z1114,(R (R Z5802 u43 43) u107 107),Z1114,Z1114⟩,⟨Z1919,Z6889,Z1919,Z1919⟩,⟨(R u57 Z2946 57),Z7684,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z446,Z5223,Z446,Z446⟩,⟨(R u121 Z1280 121),Z6158,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z7054,Z2151,Z2151⟩,⟨Z3351,Z7839,Z3351,Z3351⟩⟩,⟨⟨Z690,(R Z5410 u90 90),Z690,Z690⟩,⟨Z1582,Z6570,Z1582,Z1582⟩,⟨(R Z2448 u107 107),Z7244,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4470,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z5696,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1788,(R Z6796 u28 28),Z1788,Z1788⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7523 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4931,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5854,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z6911,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7735 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z5279 u43 43) u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1381 91),Z6230,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2254,(R Z7097 u28 28),Z2254,Z2254⟩,Z3415⟩,⟨⟨(R u7 Z722 7),Z5540,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z6690,Z1614,Z1614⟩,⟨(R u104 Z2498 104),Z7275,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4530,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5741,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1822,Z6831,Z1822,Z1822⟩,⟨Z2850,(R Z7589 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z335 7),Z4992,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,Z5978,Z1177,Z1177⟩,⟨(R u71 Z2023 71),Z6967,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7765 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z621,(R Z5352 u90 90),Z621,Z621⟩,⟨Z1461,Z6370,Z1461,Z1461⟩,⟨(R (R Z2291 u76 76) u107 107),Z7154,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3489⟩,⟨⟨(R u12 Z771 12),Z5597,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1657 u128 128),Z6732,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7341 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4200⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4602 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),Z5777,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z1862 104),Z6863,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2869,Z7639,Z2869,Z2869⟩⟩,⟨⟨Z387,(R (R Z5021 u43 43) u107 107),Z387,Z387⟩,⟨(R u84 Z1221 84),(R Z6062 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2076 104),Z7016,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3256,Z7812,Z3256,Z3256⟩⟩,⟨⟨Z651,(R Z5377 u90 90),Z651,Z651⟩,⟨(R u126 Z1536 126),Z6478,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7199,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3606⟩,⟨⟨(R Z807 u76 76),Z5656,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1712,Z6750,Z1712,Z1712⟩,⟨Z2656,Z7419,Z2656,Z2656⟩,(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4292 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z5662,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z6755,Z1729,Z1729⟩,⟨(R Z2663 u116 116),Z7440,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4614 u43 43) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z5789 u43 43) u107 107),Z1082,Z1082⟩,⟨Z1893,Z6871,Z1893,Z1893⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7649 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z418 65),Z5040,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1227 84),Z6102,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2081 104),(R Z7032 u116 116),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7820,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z663,(R (R (R Z5383 u43 43) u90 90) u107 107),Z663,Z663⟩,⟨Z1553,Z6506,Z1553,Z1553⟩,⟨Z2415,Z7209,Z2415,Z2415⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4414,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z5680,Z897,Z897⟩,⟨Z1756,Z6776,Z1756,Z1756⟩,⟨(R Z2692 u20 20),Z7473,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z293,Z4688,Z293,Z293⟩,⟨Z1123,(R (R Z5809 u43 43) u107 107),Z1123,Z1123⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6894,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2952 121),(R Z7694 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z459,Z5248,Z459,Z459⟩,⟨(R u91 Z1368 91),Z6178,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2164,(R Z7066 u116 116),Z2164,Z2164⟩,Z3372⟩,⟨⟨(R Z702 u110 110),Z5509,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1588,Z6602,Z1588,Z1588⟩,⟨(R Z2453 u107 107),(R Z7253 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4490,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),Z5705,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1794,Z6811,Z1794,Z1794⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7532,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4941 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z5862,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z6926,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),(R (R Z7746 u28 28) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z551 12),Z5296,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1389 91),(R Z6310 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2259,(R Z7130 u28 28),Z2259,Z2259⟩,Z3428⟩,⟨⟨(R u71 Z739 71),(R (R Z5556 u43 43) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1634,Z6713,Z1634,Z1634⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7281 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4568,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z5753 u43 43) u107 107),Z1023,Z1023⟩,⟨Z1833,(R Z6841 u28 28),Z1833,Z1833⟩,⟨(R u117 Z2855 117),(R (R Z7595 u28 28) u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4997,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),Z5998,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2062 104),(R Z6982 u28 28),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u126 Z3204 126),Z7776,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z631,(R Z5357 u90 90),Z631,Z631⟩,⟨Z1475,Z6406,Z1475,Z1475⟩,⟨Z2310,(R Z7161 u116 116),Z2310,Z2310⟩,Z3505⟩,⟨⟨Z778,(R (R Z5619 u43 43) u107 107),Z778,Z778⟩,⟨(R u1 Z1672 1),(R Z6738 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u116 116),(R Z7358 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4306 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z5666,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,Z6760,Z1736,Z1736⟩,⟨Z2668,(R Z7449 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z262,(R (R Z4619 u43 43) u107 107),Z262,Z262⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5794 u43 43) u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u117 Z1900 117),(R Z6881 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u104 Z2914 104),Z7663,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z427 65),Z5049,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z6122,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),Z7042,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3320,(R Z7828 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z679,(R (R (R Z5388 u43 43) u90 90) u107 107),Z679,Z679⟩,⟨Z1563,(R Z6526 u116 116),Z1563,Z1563⟩,⟨Z2429,Z7226,Z2429,Z2429⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4434 u43 43) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z5685,Z909,Z909⟩,⟨Z1760,(R Z6783 u28 28),Z1760,Z1760⟩,⟨(R u117 Z2755 117),(R Z7486 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z297,Z4722,Z297,Z297⟩,⟨Z1127,(R (R Z5816 u43 43) u107 107),Z1127,Z1127⟩,⟨(R u104 Z1954 104),(R Z6899 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2957 121),Z7708,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5253,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1373 91),(R Z6194 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2183 u110 110),Z7075,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3378⟩,⟨⟨(R u7 Z707 7),(R (R Z5523 u43 43) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1592 91),Z6630,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7263 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),Z5712,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1814,Z6821,Z1814,Z1814⟩,⟨(R u126 Z2813 126),Z7553,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4950 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5872,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6938,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R (R Z7752 u28 28) u116 116),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u12 Z559 12),Z5310,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u91 Z1393 91),Z6326,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2263 u43 43),(R (R Z7135 u28 28) u116 116),(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3445⟩,⟨⟨(R u71 Z746 71),Z5586,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,Z6719,Z1643,Z1643⟩,⟨(R u121 Z2547 121),Z7293,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4586,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5758 u43 43) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1846,(R (R Z6846 u28 28) u116 116),Z1846,Z1846⟩,⟨Z2860,Z7614,Z2860,Z2860⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5010,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1209 84),(R Z6022 u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2069 104),(R Z6994 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3211,Z7791,Z3211,Z3211⟩⟩,⟨⟨Z638,(R Z5362 u90 90),Z638,Z638⟩,⟨(R Z1495 u125 125),Z6434,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2332,(R Z7170 u116 116),Z2332,Z2332⟩,Z3522⟩,⟨⟨Z794,Z5641,Z794,Z794⟩,⟨(R u65 Z1695 65),Z6742,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),Z7379,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4376,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z5671,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z6764,Z1744,Z1744⟩,⟨Z2674,Z7457,Z2674,Z2674⟩⟩,⟨⟨Z270,Z4652,Z270,Z270⟩,⟨Z1107,(R (R Z5799 u43 43) u107 107),Z1107,Z1107⟩,⟨(R u117 Z1909 117),Z6886,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2940 57),Z7672,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,(R Z5196 u90 90),Z436,Z436⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6138,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2128 121),Z7049,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z7832 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z684,(R Z5405 u90 90),Z684,Z684⟩,⟨(R Z1579 u27 27),(R Z6554 u28 28),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2437,Z7234,Z2437,Z2437⟩,Z3651⟩⟩,⟨⟨⟨Z35,Z4460,Z35,Z35⟩,⟨(R (R Z941 u20 20) u27 27),Z5692,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1764,Z6789,Z1764,Z1764⟩,⟨(R u117 Z2764 117),(R Z7510 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4926,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z5846,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1966 104),Z6905,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7719,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5268 u43 43) u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1377 91),Z6210,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2188 u110 110),Z7083,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3386⟩,⟨⟨(R u7 Z716 7),Z5530,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1598 91),Z6658,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u104 Z2485 104),(R Z7270 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4508,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),Z5736,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1818,Z6826,Z1818,Z1818⟩,⟨Z2825,Z7581,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),Z4979,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5966,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z6955,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7758 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z609,(R Z5340 u90 90),Z609,Z609⟩,⟨(R u84 Z1438 84),Z6354,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2285,Z7145,Z2285,Z2285⟩,Z3470⟩,⟨⟨Z754,Z5592,Z754,Z754⟩,⟨(R Z1654 u128 128),Z6727,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2560,Z7304,Z2560,Z2560⟩,Z4112⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4596 u43 43) u107 107),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u117 Z1056 117),Z5773,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z1855 104),Z6860,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u117 Z2865 117),Z7629,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z368 71),Z5018,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1217,Z6046,Z1217,Z1217⟩,⟨(R u104 Z2073 104),Z7002,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7801 u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z647,(R (R (R Z5373 u43 43) u90 90) u107 107),Z647,Z647⟩,⟨(R Z1499 u125 125),(R Z6454 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7195,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3547⟩,⟨⟨Z804,Z5653,Z804,Z804⟩,⟨(R u65 Z1703 65),Z6747,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z7408,Z2623,Z2623⟩,(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4396,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R (R Z5675 u43 43) u107 107),Z882,Z882⟩,⟨Z1752,Z6770,Z1752,Z1752⟩,⟨Z2683,Z7468,Z2683,Z2683⟩⟩,⟨⟨Z289,Z4666,Z289,Z289⟩,⟨Z1116,(R (R Z5804 u43 43) u107 107),Z1116,Z1116⟩,⟨Z1924,Z6890,Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z7689 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z452 12),Z5233,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6162 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7058 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z7849 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z692,(R Z5411 u90 90),Z692,Z692⟩,⟨Z1583,Z6578,Z1583,Z1583⟩,⟨(R Z2449 u107 107),(R Z7246 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4476,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5697,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1789 u43 43),Z6802,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7524 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4932,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z5855,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6913,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z7737 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5282 u43 43) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1384 91),Z6262,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u12 Z2255 12),(R Z7108 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3422⟩,⟨⟨(R u7 Z723 7),Z5549,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6694 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7276 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3955⟩⟩,⟨⟨⟨Z87,Z4544,Z87,Z87⟩,⟨(R (R u84 Z1019 84) u116 116),Z5744,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1826,Z6832,Z1826,Z1826⟩,⟨(R Z2851 u53 53),(R Z7590 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4993 u43 43) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5982,Z1182,Z1182⟩,⟨(R u104 Z2057 104),(R Z6972 u28 28),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7766 u28 28) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z623,(R Z5353 u90 90),Z623,Z623⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6374,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7155,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3498⟩,⟨⟨Z773,Z5598,Z773,Z773⟩,⟨(R Z1658 u128 128),Z6733,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7343 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4208⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4603 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,Z5780,Z1070,Z1070⟩,⟨(R Z1868 u116 116),Z6865,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2876,(R Z7641 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5023 u43 43) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,Z6074,Z1222,Z1222⟩,⟨(R u104 Z2077 104),Z7018,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3257,(R Z7813 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z652,(R Z5379 u90 90),Z652,Z652⟩,⟨(R u126 Z1541 126),(R Z6486 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R Z7200 u116 116),Z2401,Z2401⟩,Z3609⟩,⟨⟨(R Z809 u76 76),Z5657,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1713,Z6751,Z1713,Z1713⟩,⟨Z2658,Z7420,Z2658,Z2658⟩,(R Z4276 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4294 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z5663 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1731,Z6756,Z1731,Z1731⟩,⟨(R Z2664 u116 116),(R Z7445 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4615 u43 43) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R Z5790 u43 43) u107 107),Z1088,Z1088⟩,⟨(R Z1894 u53 53),Z6878,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z7650 u28 28) u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z421 65),Z5042,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1228,Z6110,Z1228,Z1228⟩,⟨(R u104 Z2082 104),Z7033,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z3263 u125 125),(R Z7821 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z5384 u43 43) u90 90) u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1556,Z6510,Z1556,Z1556⟩,⟨(R Z2423 u43 43),Z7211,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4416,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),Z5681,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1757,(R Z6777 u116 116),Z1757,Z1757⟩,⟨(R u117 Z2746 117),Z7475,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z294,Z4692,Z294,Z294⟩,⟨Z1124,(R (R Z5810 u43 43) u107 107),Z1124,Z1124⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6895,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2953 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z465,(R (R Z5249 u43 43) u107 107),Z465,Z465⟩,⟨(R u91 Z1369 91),Z6182,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2166,Z7068,Z2166,Z2166⟩,Z3373⟩,⟨⟨(R Z703 u110 110),Z5519,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1589,Z6614,Z1589,Z1589⟩,⟨Z2454,(R Z7254 u28 28),Z2454,Z2454⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4491,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),Z5706,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1797,Z6814,Z1797,Z1797⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7535,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4946 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z5866,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z6928,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R Z7748 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z553 12),Z5298,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u91 Z1390 91),Z6314,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u12 Z2260 12),(R Z7131 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3430⟩,⟨⟨(R u71 Z740 71),(R (R Z5557 u43 43) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1635,Z6714,Z1635,Z1635⟩,⟨(R u121 Z2541 121),Z7282,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4570,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1024,(R (R Z5754 u43 43) u107 107),Z1024,Z1024⟩,⟨Z1834,(R Z6842 u28 28),Z1834,Z1834⟩,⟨Z2856,(R Z7596 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z361 71),Z4999,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),Z6002,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2064 104),Z6988,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z3206 126),Z7778,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z632,(R Z5358 u90 90),Z632,Z632⟩,⟨Z1478,(R Z6410 u28 28),Z1478,Z1478⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7167,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3506⟩,⟨⟨Z782,(R (R Z5622 u43 43) u107 107),Z782,Z782⟩,⟨(R u65 Z1689 65),Z6739,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u116 116),(R (R Z7360 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4308 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z5667,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1740,Z6761,Z1740,Z1740⟩,⟨Z2669,(R Z7450 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z267,(R (R Z4620 u43 43) u107 107),Z267,Z267⟩,⟨Z1103,(R (R Z5795 u43 43) u107 107),Z1103,Z1103⟩,⟨Z1902,(R Z6883 u116 116),Z1902,Z1902⟩,⟨(R u104 Z2920 104),(R Z7665 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z428 65),Z5050,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),Z6126,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R Z7043 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,Z7829,Z3321,Z3321⟩⟩,⟨⟨Z680,(R (R (R Z5389 u43 43) u90 90) u107 107),Z680,Z680⟩,⟨Z1568,(R Z6538 u28 28),Z1568,Z1568⟩,⟨Z2430,Z7227,Z2430,Z2430⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4448,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),Z5687,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1761,Z6785,Z1761,Z1761⟩,⟨(R u117 Z2757 117),(R Z7491 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z298,Z4728,Z298,Z298⟩,⟨Z1128,Z5820,Z1128,Z1128⟩,⟨Z1957,Z6900,Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z7712,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5256,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1374 91),Z6198,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2185 u110 110),Z7076,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3382⟩,⟨⟨(R u7 Z710 7),Z5526,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1594,Z6638,Z1594,Z1594⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7265,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4502,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),Z5715,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1815 u107 107),Z6822,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2815 126),Z7563,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4951 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5954,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6939,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7753 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u12 Z561 12),Z5312,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6334,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2279,(R Z7136 u28 28),Z2279,Z2279⟩,Z3446⟩,⟨⟨(R u71 Z748 71),Z5588,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1644,(R Z6721 u28 28),Z1644,Z1644⟩,⟨(R u121 Z2548 121),(R Z7297 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4590 u43 43) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5759 u43 43) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 Z1849 104),Z6852,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u117 Z2862 117),Z7617,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5012 u43 43) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,Z6026,Z1210,Z1210⟩,⟨(R u104 Z2070 104),(R Z6997 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3231,(R Z7792 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z641,(R (R (R Z5364 u43 43) u90 90) u107 107),Z641,Z641⟩,⟨(R Z1496 u125 125),(R Z6442 u116 116),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2334,Z7184,Z2334,Z2334⟩,Z3524⟩,⟨⟨Z798,Z5646,Z798,Z798⟩,⟨(R u65 Z1698 65),Z6744,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z7382,Z2613,Z2613⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4384,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R (R Z5672 u43 43) u107 107),Z859,Z859⟩,⟨Z1746,Z6765,Z1746,Z1746⟩,⟨Z2677,Z7461,Z2677,Z2677⟩⟩,⟨⟨Z284,Z4654,Z284,Z284⟩,⟨Z1108,(R (R Z5800 u43 43) u107 107),Z1108,Z1108⟩,⟨(R u117 Z1911 117),Z6887,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2941 57),Z7674,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,(R Z5198 u90 90),Z440,Z440⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6142,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2131 u107 107),Z7050,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3327,Z7837,Z3327,Z3327⟩⟩,⟨⟨Z686,(R Z5406 u90 90),Z686,Z686⟩,⟨(R u91 Z1580 91),(R (R Z6562 u28 28) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2441,Z7241,Z2441,Z2441⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4462,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z5693,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1765,Z6790,Z1765,Z1765⟩,⟨(R (R u117 Z2766 117) u125 125),Z7518,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4927,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5850,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1969,Z6906,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7728 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,Z5275,Z493,Z493⟩,⟨(R u91 Z1378 91),Z6218,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2242,Z7084,Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u7 Z719 7),Z5536,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1603,(R Z6666 u116 116),Z1603,Z1603⟩,⟨Z2487,Z7272,Z2487,Z2487⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4510,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1013 84),Z5738,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1820,(R Z6827 u116 116),Z1820,Z1820⟩,⟨Z2830,Z7584,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z333 71),Z4989,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),Z5970,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),(R Z6957 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7763 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z615,(R Z5346 u90 90),Z615,Z615⟩,⟨Z1447,Z6358,Z1447,Z1447⟩,⟨(R Z2289 u107 107),(R Z7150 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3471⟩,⟨⟨Z758,Z5595,Z758,Z758⟩,⟨(R Z1655 u128 128),(R Z6729 u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2576,(R Z7322 u28 28),Z2576,Z2576⟩,Z4116⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4598 u43 43) u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u117 Z1058 117),Z5774,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z1857 104),(R Z6861 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u117 Z2866 117),(R Z7633 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5019,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1219 84),Z6054,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 Z2074 104),Z7005,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3254,Z7802,Z3254,Z3254⟩⟩,⟨⟨Z649,(R Z5375 u90 90),Z649,Z649⟩,⟨(R u126 Z1530 126),Z6462,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7196,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3548⟩,⟨⟨(R Z805 u76 76),(R (R Z5654 u43 43) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1704 65),Z6748,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z7413 u28 28),Z2632,Z2632⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R (R Z5677 u43 43) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1753,Z6772,Z1753,Z1753⟩,⟨(R Z2688 u20 20),Z7470,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z290,Z4674,Z290,Z290⟩,⟨Z1118,(R (R Z5805 u43 43) u107 107),Z1118,Z1118⟩,⟨Z1931,(R Z6891 u28 28),Z1931,Z1931⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7690 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u12 Z453 12),Z5235,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6166,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7061,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3353,(R Z7851 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z695,(R Z5415 u90 90),Z695,Z695⟩,⟨(R u91 Z1584 91),Z6586,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2450 u107 107),(R Z7249 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4478 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z5699,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1790 u43 43),(R Z6804 u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7527 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4935,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5856,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z6918,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R (R Z7739 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5283 u43 43) u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1385 91),(R Z6286 u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2256,Z7114,Z2256,Z2256⟩,Z3424⟩,⟨⟨(R u7 Z725 7),(R (R Z5551 u43 43) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6698,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2507,Z7277,Z2507,Z2507⟩,Z3962⟩⟩,⟨⟨⟨Z88,(R (R Z4554 u43 43) u107 107),Z88,Z88⟩,⟨(R (R u84 Z1020 84) u116 116),Z5745,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1827,Z6835,Z1827,Z1827⟩,⟨(R u117 Z2852 117),(R Z7591 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4994,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,Z5986,Z1184,Z1184⟩,⟨(R u104 Z2058 104),Z6976,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z3120 u128 128),(R Z7767 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z625,(R (R (R Z5354 u43 43) u90 90) u107 107),Z625,Z625⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6378,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7156 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3500⟩,⟨⟨Z774,Z5602,Z774,Z774⟩,⟨Z1659,Z6735,Z1659,Z1659⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7346,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4216⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4610 u43 43) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5781,Z1076,Z1076⟩,⟨Z1871,Z6866,Z1871,Z1871⟩,⟨Z2878,(R Z7644 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5026 u43 43) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,Z6078,Z1223,Z1223⟩,⟨(R u104 Z2078 104),Z7021,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7814,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z653,(R Z5380 u90 90),Z653,Z653⟩,⟨(R u126 Z1542 126),(R Z6494 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2403,Z7203,Z2403,Z2403⟩,Z3610⟩,⟨⟨(R Z810 u76 76),Z5658,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1723,Z6752,Z1723,Z1723⟩,⟨(R Z2660 u116 116),Z7427,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R (R Z4278 u43 43) u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33269 ok33269)
