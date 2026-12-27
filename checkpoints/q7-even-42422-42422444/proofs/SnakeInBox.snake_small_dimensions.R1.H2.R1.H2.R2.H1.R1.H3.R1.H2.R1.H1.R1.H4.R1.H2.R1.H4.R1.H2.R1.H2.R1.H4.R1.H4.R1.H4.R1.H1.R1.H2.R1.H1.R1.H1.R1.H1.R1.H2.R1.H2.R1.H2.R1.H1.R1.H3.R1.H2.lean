import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s29828 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1080987064931844192) (lf 286731) (lf 286731)) (node (lf 15637749897) (lf 954862083894837300) (lf 15637749897) (lf 15637749897)) (node (lf 119311307530389) (lf 5460866824533992112136) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872496543863466164312) (lf 8560262117887677497380) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 112710479126669) (lf 7527109337371195686940) (lf 112710479126669) (lf 112710479126669)) (node (lf 134152566636692) (lf 9150639002936354357302) (lf 134152566636692) (lf 134152566636692)) (node (lf 136904298930389) (lf 8560036922513145774088) (lf 136904298930389) (lf 136904298930389)) (lf 3359035)) (node (node (lf 84023517546408279781031942) (lf 837761896513224744) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1630279) (lf 1008923970986836054) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 909804095509102604) (lf 61029942616135) (lf 61029942616135)) (lf 3441009)) (node (node (lf 1302683) (lf 7896125292435443646508) (lf 1302683) (lf 1302683)) (node (lf 8117504253868195217548) (lf 1130534357749841932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957436268750) (lf 6125057705276382412822) (lf 131957436268750) (lf 131957436268750)) (lf 92368305700904))) (node (node (node (lf 7158066364012550996100) (lf 136348502524006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1053941275965554740) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 7453151213295266594824) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652382) (lf 7674737355146901635140) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1695883) (lf 963856089010061340) (lf 1695883) (lf 1695883)) (node (lf 8120606761) (lf 1080966172667314234) (lf 8120606761) (lf 8120606761)) (node (lf 15101305037) (lf 7674737322161552801800) (lf 15101305037) (lf 15101305037)) (lf 3375437)) (node (node (lf 2214764553) (lf 8265105207707556298792) (lf 2214764553) (lf 2214764553)) (node (lf 7047159879) (lf 1080987063388242016) (lf 7047159879) (lf 7047159879)) (node (lf 7047274537) (lf 6125012668180596998164) (lf 7047274537) (lf 7047274537)) (lf 3187075)) (node (node (lf 12013854883) (lf 8634040091381441675308) (lf 12013854883) (lf 12013854883)) (node (lf 14027448523) (lf 1130534358420930582) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919587536) (lf 7674755344256643710998) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 819754097556504628))) (node (node (node (lf 188423) (lf 8855193845887406506012) (lf 188423) (lf 188423)) (node (lf 1417385) (lf 8265060179407863906358) (lf 1417385) (lf 1417385)) (node (lf 135804653068439) (lf 8191029983444245594120) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244303) (lf 8191291226307494019142) (lf 3244303) (lf 3244303))) (node (node (lf 14026940553) (lf 6862963506918730334248) (lf 14026940553) (lf 14026940553)) (node (lf 4094124061) (lf 9150548943038434689100) (lf 4094124061) (lf 4094124061)) (node (lf 123160269275294) (lf 8560289124092278980616) (lf 123160269275294) (lf 123160269275294)) (lf 3490135)) (node (node (lf 6862900449933387776138) (lf 9150638995239772962856) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1663051) (lf 9150666053121420951658) (lf 1663051) (lf 1663051)) (node (lf 136355549880488) (lf 8191093040436098662420) (lf 136355549880488) (lf 136355549880488)) (lf 756690508633669660)) (node (node (lf 810742502202319010) (lf 9150638997438796218412) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 101553901350691461298487312) (lf 138003608223776) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056419) (lf 747687700647411744) (lf 2056419) (lf 2056419)) (lf 1008906381149601846))) (node (node (node (lf 1138699) (lf 7896017197248293535772) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 8634040096878999814198) (lf 12148170899) (lf 12148170899)) (node (lf 8120901719) (lf 1044909887320227848) (lf 8120901719) (lf 8120901719)) (lf 3326247)) (node (node (lf 5704687637) (lf 810740298748952616) (lf 5704687637) (lf 5704687637)) (node (lf 15235342531) (lf 9150548947436481200212) (lf 15235342531) (lf 15235342531)) (node (lf 123709823844560) (lf 7231799293808627335180) (lf 123709823844560) (lf 123709823844560)) (lf 3424613)) (node (node (lf 10478020867438799912972) (lf 7896026213243641315372) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 44535388872717) (lf 909801899371872264) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444022773874507946) (lf 8781623037976501747732) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1116978478823964700)) (node (node (lf 1384489) (lf 837768493448773684) (lf 1384489) (lf 1384489)) (node (lf 712787) (lf 1130525563669954602) (lf 712787) (lf 712787)) (node (lf 8121147495) (lf 999917870841004064) (lf 8121147495) (lf 8121147495)) (lf 116557293076564)))) (node (node (node (node (lf 1204357) (lf 6845923339) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 8265105214304626065460) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307415701) (lf 7231754255613330292744) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521933528) (lf 8560054953404329705510) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 112711552966797) (lf 8855274910680699322396) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388631) (lf 918836585410691130) (lf 12282388631) (lf 12282388631)) (node (lf 136354006221012) (lf 7453250292487068925960) (lf 136354006221012) (lf 136354006221012)) (lf 3350935)) (node (node (lf 963870385950048390) (lf 7896125290236420390952) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 963883583311200390) (lf 9150593984532266614870) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214782563847118798918) (lf 7453367388276404027404) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359091)) (node (node (lf 1826975) (lf 8633995055385167888428) (lf 1826975) (lf 1826975)) (node (lf 8707854109071898083468) (lf 1103489670777962516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 7305658333195195957270) (lf 1974385) (lf 1974385)) (lf 1116985075625295912))) (node (node (node (lf 2483134469) (lf 1117021359509012586) (lf 2483134469) (lf 2483134469)) (node (lf 1351112876580225060) (lf 1080962874132447284) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 103367511432038939215052822) (lf 8559955857719852957704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3252619) (lf 8560199085085080240196) (lf 3252619) (lf 3252619))) (node (node (lf 927828394321723526) (lf 8855446047466539712540) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1531963) (lf 8855491099955487916090) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 8781541966586139164680) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 270345) (lf 1008898682219397160) (lf 270345) (lf 270345)) (node (lf 7047094341) (lf 1117015860944093280) (lf 7047094341) (lf 7047094341)) (node (lf 8121032805) (lf 7453178241490100633620) (lf 8121032805) (lf 8121032805)) (lf 3416479)) (node (node (lf 1351717) (lf 1008900881376870444) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 1130496975293464602) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 8560226081394077073430) (lf 811059) (lf 811059)) (lf 963869285364187188))) (node (node (node (lf 1237127) (lf 6862963500321660567580) (lf 1237127) (lf 1237127)) (node (lf 1384593) (lf 8855355989767643299894) (lf 1384593) (lf 1384593)) (node (lf 9076798002144061571222) (lf 6051225685288554807304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195163) (lf 8560289158177139441734) (lf 3195163) (lf 3195163))) (node (node (lf 10134659219) (lf 8264916056523206393896) (lf 10134659219) (lf 10134659219)) (node (lf 1532087) (lf 9150593979034708475980) (lf 1532087) (lf 1532087)) (node (lf 53332689952801) (lf 666609712812425228) (lf 53332689952801) (lf 53332689952801)) (lf 3473755)) (node (node (lf 837756402512576650) (lf 7527082324569524437036) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 129206509478091) (lf 675614718748180488) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098570) (lf 7305793440084505690132) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 819740903148535836)) (node (node (lf 810742502202318980) (lf 7822239241346715402292) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 132506252353741) (lf 1130514568150859812) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 909818389160312864) (lf 1859763) (lf 1859763)) (lf 1116992772206690358))) (node (node (node (lf 614411) (lf 8633886960198017777692) (lf 614411) (lf 614411)) (node (lf 12550824099) (lf 1008906378935009334) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 7453223270889304653832) (lf 66526963769429) (lf 66526963769429)) (lf 3375405)) (node (node (lf 117110136283283) (lf 6863008542915004121128) (lf 117110136283283) (lf 117110136283283)) (node (lf 1613893) (lf 8855446078252865290324) (lf 1613893) (lf 1613893)) (node (lf 6778806339) (lf 8559964867118130970636) (lf 6778806339) (lf 6778806339)) (lf 3359079)) (node (node (lf 86321998758028) (lf 8633895976193365557292) (lf 86321998758028) (lf 86321998758028)) (node (lf 1495239061920055308) (lf 1130522262853320712) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177933) (lf 6272586621870053474326) (lf 16175177933) (lf 16175177933)) (lf 819747500218302504)) (node (node (lf 7046766631) (lf 9150422829054728552500) (lf 7046766631) (lf 7046766631)) (node (lf 14430134467) (lf 1130517868967493702) (lf 14430134467) (lf 14430134467)) (node (lf 974935) (lf 8191102056431446442020) (lf 974935) (lf 974935)) (lf 1008923973335646294)))) (node (node (node (node (lf 1335431) (lf 131950455947364) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 8855401024664405458996) (lf 102815948431523) (lf 102815948431523)) (node (lf 9002984002601856041108) (lf 7969624018563054534664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958525) (lf 8191246172719034187814) (lf 958525) (lf 958525))) (node (node (lf 7527046286980976582794) (lf 8633995046589074866204) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1107986125593821334) (lf 8265096210403906191418) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376022043) (lf 7305793433487435923464) (lf 6376022043) (lf 6376022043)) (lf 3293511)) (node (node (lf 1543675913) (lf 8855355982071061905448) (lf 1543675913) (lf 1543675913)) (node (lf 963883583311200390) (lf 1117010363385938006) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454243941) (lf 8560226075896518934540) (lf 62129454243941) (lf 62129454243941)) (lf 3506547)) (node (node (lf 2617548835) (lf 954857685714108460) (lf 2617548835) (lf 2617548835)) (node (lf 6376005711) (lf 134700240994326) (lf 6376005711) (lf 6376005711)) (node (lf 202317723664464) (lf 7674728322658879438870) (lf 202317723664464) (lf 202317723664464)) (lf 837764098019508268))) (node (node (node (lf 13221568645) (lf 6641584557038233780252) (lf 13221568645) (lf 13221568645)) (node (lf 11611234445) (lf 9150666023434607001652) (lf 11611234445) (lf 11611234445)) (node (lf 122610110881991) (lf 6051207670890045292552) (lf 122610110881991) (lf 122610110881991)) (node (lf 3482023) (lf 8781587035567761784900) (lf 3482023) (lf 3482023))) (node (node (lf 5435957261) (lf 1116978477548732444) (lf 5435957261) (lf 5435957261)) (node (lf 1414163272303001626) (lf 954875277900152908) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 794719) (lf 8560199052099731406856) (lf 794719) (lf 794719)) (lf 3391829)) (node (node (lf 1269787) (lf 9150593959243499175976) (lf 1269787) (lf 1269787)) (node (lf 7046995977) (lf 128649974825060) (lf 7046995977) (lf 7046995977)) (node (lf 66528037642281) (lf 765693303332274196) (lf 66528037642281) (lf 66528037642281)) (lf 3539325)) (node (node (lf 55528894341157) (lf 94564845912108) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714439) (lf 1130534358689366042) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 8781695096670051434518) (lf 2056437) (lf 2056437)) (lf 98962892029963))) (node (node (node (lf 139273) (lf 774704904660156444) (lf 139273) (lf 139273)) (node (lf 1466419) (lf 954863183272247350) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 738665108095631368) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 8191327260602071187536) (lf 3522845) (lf 3522845))) (node (node (lf 10403111059) (lf 9150359772062875484200) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 1117004865827799116) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 7231790286609372577804) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375457)) (node (node (lf 33537319477275) (lf 810742497637990444) (lf 33537319477275) (lf 33537319477275)) (node (lf 8634004080183119200394) (lf 134699301470216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407546245323) (lf 8191237155624174780436) (lf 131407546245323) (lf 131407546245323)) (lf 85770967482396)) (node (node (lf 88859811120685952419553286) (lf 819754095073476660) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1080987069898670284) (lf 1130514568285077542) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958565) (lf 1044942872669356064) (lf 958565) (lf 958565)) (lf 1053944576715079738))) (node (node (node (lf 1663115) (lf 7527091322972686172188) (lf 1663115) (lf 1663115)) (node (lf 4094074917) (lf 100062404050998) (lf 4094074917) (lf 4094074917)) (node (lf 8120901717) (lf 8560027915313891016712) (lf 8120901717) (lf 8120901717)) (lf 3375413)) (node (node (lf 117110136283269) (lf 8264961092519480180776) (lf 117110136283269) (lf 117110136283269)) (node (lf 55531042086981) (lf 1080980466318475348) (lf 55531042086981) (lf 55531042086981)) (node (lf 128658095751330) (lf 7231817308207136849932) (lf 128658095751330) (lf 128658095751330)) (lf 3359083)) (node (node (lf 120956816359564) (lf 7822257251347178405932) (lf 120956816359564) (lf 120956816359564)) (node (lf 114912724082829) (lf 1130534357481406472) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 882787994900365334) (lf 1957999) (lf 1957999)) (lf 954855489308098600)) (node (node (lf 11342766245) (lf 918833286741590068) (lf 11342766245) (lf 11342766245)) (node (lf 46734814781461) (lf 1130517869235929162) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 8781532974780047196196) (lf 7986667575) (lf 7986667575)) (lf 117654589980683)))) (node (node (node (node (lf 1597579) (lf 128649974824971) (lf 1597579) (lf 1597579)) (node (lf 1053936882281627786) (lf 8634085131775761973300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 52232775720983) (lf 6124985639985762959368) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007277) (lf 8191327237512327004198) (lf 2007277) (lf 2007277))) (node (node (lf 1187975) (lf 8634031075386093895708) (lf 1187975) (lf 1187975)) (node (lf 450601) (lf 8634085135074296856634) (lf 450601) (lf 450601)) (node (lf 190221820444698) (lf 8191237149027105013768) (lf 190221820444698) (lf 190221820444698)) (lf 3457353)) (node (node (lf 5972959255) (lf 954855486690852904) (lf 5972959255) (lf 5972959255)) (node (lf 4765294601) (lf 9150639020528540401750) (lf 4765294601) (lf 4765294601)) (node (lf 66528037642343) (lf 7305586274501646270484) (lf 66528037642343) (lf 66528037642343)) (lf 3424633)) (node (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 1130512368188047382) (lf 7449731147) (lf 7449731147)) (node (lf 132507057856721) (lf 7969885235038023893014) (lf 132507057856721) (lf 132507057856721)) (lf 1080958477897957420))) (node (node (node (lf 11074183301) (lf 7822176177757792567324) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 837769593094619190) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 7305586267904576503816) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 7674755370644922777670) (lf 3244301) (lf 3244301))) (node (node (lf 9731940489) (lf 9150638988642703196188) (lf 9731940489) (lf 9731940489)) (node (lf 12550758555) (lf 9150539935839179931724) (lf 12550758555) (lf 12550758555)) (node (lf 123710025162911) (lf 8560226073697495678984) (lf 123710025162911) (lf 123710025162911)) (lf 3539285)) (node (node (lf 85231410240267290920763402) (lf 1116985074618499112) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7047159817) (lf 1117021358502264932) (lf 7047159817) (lf 7047159817)) (node (lf 16644964585) (lf 972858889278324756) (lf 16644964585) (lf 16644964585)) (lf 3441023)) (node (node (lf 99517413531813) (lf 1053936877919060012) (lf 99517413531813) (lf 99517413531813)) (node (lf 6510223437) (lf 138001997414432) (lf 6510223437) (lf 6510223437)) (node (lf 2056439) (lf 882790193923620890) (lf 2056439) (lf 2056439)) (lf 1116991672963498036))) (node (node (node (lf 756683911430455428) (lf 6715425576528734748700) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3959873587) (lf 9150539923744552026166) (lf 3959873587) (lf 3959873587)) (node (lf 5973401685) (lf 909801896485847048) (lf 5973401685) (lf 5973401685)) (node (lf 3211559) (lf 8781695128555888640080) (lf 3211559) (lf 3211559))) (node (node (lf 7748434236364146507923) (lf 7822230227550390878248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161584323) (lf 963886875201421396) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764496) (lf 7969660049559096819724) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3514795)) (node (node (lf 33537050976269) (lf 9150395803058917769260) (lf 33537050976269) (lf 33537050976269)) (node (lf 1679437) (lf 1130494775062216712) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498250) (lf 8560181044298291658772) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1053928084040663068)) (node (node (lf 92370185240710) (lf 7527109350565335220276) (lf 92370185240710) (lf 92370185240710)) (node (lf 1080987069898653840) (lf 1130534359494672422) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007253) (lf 936859778536783904) (lf 2007253) (lf 2007253)) (lf 112157031759883))) (node (node (node (lf 80999653353768227677749252) (lf 819740900799725596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517816152213) (lf 1053942375477198902) (lf 99517816152213) (lf 99517816152213)) (node (lf 991321) (lf 7453232278088559411208) (lf 991321) (lf 991321)) (lf 3522869)) (node (node (lf 954862087049461892) (lf 8855256902879259574312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 954875284410613892) (lf 1117009263874326612) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604255219359170596) (lf 747674506507845644) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3506539)) (node (node (lf 6375612447) (lf 8633913990591875072044) (lf 6375612447) (lf 6375612447)) (node (lf 130306155323589) (lf 137998104789004) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960551) (lf 972859988789952534) (lf 7449960551) (lf 7449960551)) (lf 1008898684836642856)) (node (node (lf 128104447402121) (lf 9150503893848021368884) (lf 128104447402121) (lf 128104447402121)) (node (lf 12544308434414017740820) (lf 1130534362313244752) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136356019486902) (lf 8560181053094384680996) (lf 136356019486902) (lf 136356019486902)) (lf 123154362826848))))) (node (node (node (node (node (lf 548899) (lf 1117015861950873696) (lf 548899) (lf 548899)) (node (lf 1044928033423917192) (lf 8634031088580233429044) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510330785989) (lf 5534653800828964536328) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775456473) (lf 8560289139485441769508) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 112711552868493) (lf 7822257242551085383708) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 9150666024534118629430) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 8781397851398063046664) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391803)) (node (node (lf 118209782145171) (lf 8633913988392851816488) (lf 118209782145171) (lf 118209782145171)) (node (lf 6912925767) (lf 1008923971121053782) (lf 6912925767) (lf 6912925767)) (node (lf 61029942616103) (lf 8191093036038052151308) (lf 61029942616103) (lf 61029942616103)) (lf 3457393)) (node (node (lf 14966579355) (lf 8265060173910305767468) (lf 14966579355) (lf 14966579355)) (node (lf 8707800064226900869260) (lf 1130485979774369812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957436268750) (lf 7231862349700968775702) (lf 131957436268750) (lf 131957436268750)) (lf 1053934680841994280))) (node (node (node (lf 1089541) (lf 136347495743499) (lf 1089541) (lf 1089541)) (node (lf 33538124898341) (lf 1080962874132430900) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038939215151174) (lf 7674512142180183867400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 25636552814) (lf 7969885260326791331908) (lf 25636552814) (lf 25636552814))) (node (node (lf 1302663) (lf 1008892085149630492) (lf 1302663) (lf 1302663)) (node (lf 991285) (lf 1116994970223149114) (lf 991285) (lf 991285)) (node (lf 15101304989) (lf 7969885227341442498568) (lf 15101304989) (lf 15101304989)) (lf 3391821)) (node (node (lf 270357) (lf 963862686079828008) (lf 270357) (lf 270357)) (node (lf 5973270537) (lf 1117015860944076896) (lf 5973270537) (lf 5973270537)) (node (lf 66528037642341) (lf 6272586620770541846548) (lf 66528037642341) (lf 66528037642341)) (lf 3219847)) (node (node (lf 15235080355) (lf 8855401020266358947884) (lf 15235080355) (lf 15235080355)) (node (lf 14027448519) (lf 137999044313114) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 8191264178321450680342) (lf 974947) (lf 974947)) (lf 837768496066019380))) (node (node (node (lf 319495) (lf 9150341751067296202780) (lf 319495) (lf 319495)) (node (lf 1417361) (lf 918834386253217846) (lf 1417361) (lf 1417361)) (node (lf 135804116066455) (lf 8559964864919107715080) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293455) (lf 8560226107782356140102) (lf 3293455) (lf 3293455))) (node (node (lf 1712273) (lf 7527046293573482151976) (lf 1712273) (lf 1712273)) (node (lf 4094074925) (lf 1008918473428697164) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926440472734) (lf 8781695088973470040072) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3359067)) (node (node (lf 711654513434574986) (lf 9150666016837537234984) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 7181279307) (lf 137999045009434) (lf 7181279307) (lf 7181279307)) (node (lf 1925227) (lf 8560027921910960783380) (lf 1925227) (lf 1925227)) (lf 774704907143184412)) (node (node (lf 774711505958748292) (lf 9150666019036560490540) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 123709085573325) (lf 138004279394336) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056403) (lf 882795691481792544) (lf 2056403) (lf 2056403)) (lf 100064618643510))) (node (node (node (lf 106507) (lf 8264952078723155656732) (lf 106507) (lf 106507)) (node (lf 12550856883) (lf 8855401025763917086774) (lf 12550856883) (lf 12550856883)) (node (lf 729175) (lf 6125057697579801018376) (lf 729175) (lf 729175)) (lf 3195179)) (node (node (lf 46732801187861) (lf 8633886966795087544360) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161633475) (lf 1008922871475208276) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 7453160222693544607756) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 86322065875085) (lf 8264961094718503436332) (lf 86322065875085) (lf 86322065875085)) (node (lf 1495239061920104516) (lf 1103492968507588616) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177963) (lf 8781650059574266019860) (lf 16175177963) (lf 16175177963)) (lf 774711504212951080)) (node (node (lf 2751782949) (lf 837768493582991412) (lf 2751782949) (lf 2751782949)) (node (lf 14430150867) (lf 1130534359763107882) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 1044953867785797664) (lf 8121147479) (lf 8121147479)) (lf 116555078336523)))) (node (node (node (node (lf 1335429) (lf 9328967780) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 963869283015376948) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510330671253) (lf 7305541231908302716936) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905574121688) (lf 7305793449980110340134) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 6346382602072256233604) (lf 9150422815860589019164) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100617327796375) (lf 8633995063081749282874) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354476007638) (lf 7969759126551875895304) (lf 136354476007638) (lf 136354476007638)) (lf 3547567)) (node (node (lf 963870386419851398) (lf 8265060171711282511912) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 113263053914246) (lf 117654590095446) (lf 113263053914246) (lf 113263053914246)) (node (lf 108203214782563847118798886) (lf 8781532961585907662860) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391859)) (node (node (lf 6509830173) (lf 9150503889449974857772) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 1103509461987557396) (lf 1695823) (lf 1695823)) (node (lf 1657386792662138960) (lf 8560036930209727168534) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 810742499986800684))) (node (node (node (lf 9463472261) (lf 1117024658043895920) (lf 9463472261) (lf 9463472261)) (node (lf 11068316684945203691532) (lf 1116991671688282164) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 122610110882003) (lf 8781316786604770230280) (lf 122610110882003) (lf 122610110882003)) (node (lf 3318163) (lf 7969930296323065118788) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 85768752889884) (lf 1187857) (lf 1187857)) (node (lf 33539064422427) (lf 9150666026733141884986) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008927826794610844) (lf 7674755336560062316552) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3539277)) (node (node (lf 5972959241) (lf 1008898682353614888) (lf 5972959241) (lf 5972959241)) (node (lf 5436383241) (lf 8855491120846208843872) (lf 5436383241) (lf 5436383241)) (node (lf 66527500738601) (lf 7674539170375017906196) (lf 66527500738601) (lf 66527500738601)) (lf 3441021)) (node (node (lf 29140078370853) (lf 8634085127377715462188) (lf 29140078370853) (lf 29140078370853)) (node (lf 14966972619) (lf 1130514567479771162) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 8191327228716233981974) (lf 679987) (lf 679987)) (lf 1008905281637974068))) (node (node (node (lf 1368199) (lf 7822194192156302082076) (lf 1368199) (lf 1368199)) (node (lf 1974441) (lf 9150503894947532996662) (lf 1974441) (lf 1974441)) (node (lf 9076770979996205891734) (lf 7453178234893030866952) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391773) (lf 8781650087062056714310) (lf 3391773) (lf 3391773))) (node (node (lf 10403094675) (lf 774711501595705384) (lf 10403094675) (lf 10403094675)) (node (lf 1532063) (lf 112157031956556) (lf 1532063) (lf 1532063)) (node (lf 1585320401457315920) (lf 6051198665889813790732) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490139)) (node (node (lf 1286173) (lf 7822230229749414133804) (lf 1286173) (lf 1286173)) (node (lf 129206375243971) (lf 1103464381204840456) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545429098538) (lf 7453367392674450538516) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 837755301926486044)) (node (node (lf 56628540153895) (lf 7896026217641687826484) (lf 56628540153895) (lf 56628540153895)) (node (lf 123709085556881) (lf 1130525563267301412) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 909820588183601184) (lf 1728691) (lf 1728691)) (lf 1116992772475125814))) (node (node (node (lf 1155211) (lf 8855247889082935050268) (lf 1155211) (lf 1155211)) (node (lf 12550824083) (lf 8634085132875273601078) (lf 12550824083) (lf 12550824083)) (node (lf 6510288981) (lf 7674584199774221926408) (lf 6510288981) (lf 6510288981)) (lf 3440941)) (node (node (lf 99516339626117) (lf 7527091329569755938856) (lf 99516339626117) (lf 99516339626117)) (node (lf 5704884293) (lf 9150593983432754987092) (lf 5704884293) (lf 5704884293)) (node (lf 7181492323) (lf 6051225687487578062860) (lf 7181492323) (lf 7181492323)) (lf 3408231)) (node (node (lf 120956816408724) (lf 8855256905078282829868) (lf 120956816408724) (lf 120956816408724)) (node (lf 114912724082885) (lf 1130525561388253192) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177901) (lf 738672804677025814) (lf 16175177901) (lf 16175177901)) (lf 837761898996252712)) (node (node (lf 2751766537) (lf 7822338320538517733428) (lf 2751766537) (lf 2751766537)) (node (lf 14430134419) (lf 1130522267014070342) (lf 14430134419) (lf 14430134419)) (node (lf 974903) (lf 8560036937906308562980) (lf 974903) (lf 974903)) (lf 117656804687958)))) (node (node (node (node (lf 1597575) (lf 131950724382820) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 9150548929844295155764) (lf 129205167038635) (lf 129205167038635)) (node (lf 9003002017000365523092) (lf 5534689829625983565832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25502318652) (lf 8560199068592405823526) (lf 25502318652) (lf 25502318652))) (node (node (lf 7527046286980775231620) (lf 9150503880653881835548) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421737) (lf 9150539925943575281722) (lf 3691421737) (lf 3691421737)) (node (lf 6375956507) (lf 7453367386077380771848) (lf 6375956507) (lf 6375956507)) (lf 3342663)) (node (node (lf 188437) (lf 9150503887250951602216) (lf 188437) (lf 188437)) (node (lf 5436399685) (lf 1053959967663243350) (lf 5436399685) (lf 5436399685)) (node (lf 66527500755045) (lf 5682272796012252938260) (lf 66527500755045) (lf 66527500755045)) (lf 3252619)) (node (node (lf 2885984291) (lf 954857685848326188) (lf 2885984291) (lf 2885984291)) (node (lf 7449747535) (lf 137998775877654) (lf 7449747535) (lf 7449747535)) (node (lf 16175194349) (lf 7969876227838769135638) (lf 16175194349) (lf 16175194349)) (lf 94567060504620))) (node (node (node (lf 10000375941) (lf 6715371533333206204444) (lf 10000375941) (lf 10000375941)) (node (lf 11611185293) (lf 7822257256844736544822) (lf 11611185293) (lf 11611185293)) (node (lf 135804653084887) (lf 6124994647185017716744) (lf 135804653084887) (lf 135804653084887)) (node (lf 3383707) (lf 8560262135479863541828) (lf 3383707) (lf 3383707))) (node (node (lf 2214731785) (lf 1053928081826037788) (lf 2214731785) (lf 2214731785)) (node (lf 1414163272302936090) (lf 954875278034370636) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6510338135) (lf 8781559980984648679432) (lf 6510338135) (lf 6510338135)) (lf 3424597)) (node (node (lf 2080612379) (lf 92365822656552) (lf 2080612379) (lf 2080612379)) (node (lf 7047159889) (lf 131948912361572) (lf 7047159889) (lf 7047159889)) (node (lf 7584161833) (lf 882786895388737556) (lf 7584161833) (lf 7584161833)) (lf 3359103)) (node (node (lf 88253503491431971867082756) (lf 1053936877919043628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040845519) (lf 134701180551200) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 738675003700281370) (lf 2007267) (lf 2007267)) (lf 1053941277911760948))) (node (node (node (lf 335881) (lf 8633850931400998748188) (lf 335881) (lf 335881)) (node (lf 3691421747) (lf 954863183406465078) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 747672307484590088) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 8560262142076933308496) (lf 3178785) (lf 3178785))) (node (node (lf 12013723795) (lf 6715425583125804515368) (lf 12013723795) (lf 12013723795)) (node (lf 5033746499) (lf 1117004865827815500) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212121) (lf 7305577262904345001996) (lf 123710025212121) (lf 123710025212121)) (lf 3408225)) (node (node (lf 15944730714125) (lf 810742497772208172) (lf 15944730714125) (lf 15944730714125)) (node (lf 1053955576194228362) (lf 137997836353544) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407411962059) (lf 8560172037099036901396) (lf 131407411962059) (lf 131407411962059)) (lf 85770967498780)) (node (node (lf 88859811120685952352403462) (lf 8633895980591412068404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1008921229322190992) (lf 1130517866820010022) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958549) (lf 1071964470836232224) (lf 958549) (lf 958549)) (lf 1080966174479351866))) (node (node (node (lf 1155085) (lf 7822239228152575868956) (lf 1155085) (lf 1155085)) (node (lf 4094074901) (lf 1053942375477182518) (lf 4094074901) (lf 4094074901)) (node (lf 8120967257) (lf 6272640657369000624136) (lf 8120967257) (lf 8120967257)) (lf 3391797)) (node (node (lf 810733704834072708) (lf 819747497869492264) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 117111747289283) (lf 1117009263874310228) (lf 117111747289283) (lf 117111747289283)) (node (lf 55531981545509) (lf 7305604284502109274124) (lf 55531981545509) (lf 55531981545509)) (lf 3391851)) (node (node (lf 1302559) (lf 8264979109117012951084) (lf 1302559) (lf 1302559)) (node (lf 130305886871749) (lf 1103463281961631756) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929895) (lf 891795194289324054) (lf 62129856929895) (lf 62129856929895)) (lf 963862688294420520)) (node (node (lf 128104447402149) (lf 918833286875807796) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933972254741) (lf 1130522267282505802) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 7674737337554715590692) (lf 16712130775) (lf 16712130775)) (lf 1080981567373705302)))) (node (node (node (node (lf 1335443) (lf 128652189450342) (lf 1335443) (lf 1335443)) (node (lf 1053944578930204810) (lf 8855446060660679245876) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 48934106488855) (lf 6272559592575707807752) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 8781695105466144456742) (lf 1941725) (lf 1941725))) (node (node (lf 1302673) (lf 8855392004271011168284) (lf 1302673) (lf 1302673)) (node (lf 8120623145) (lf 8855446063959214129210) (lf 8120623145) (lf 8120623145)) (node (lf 190221015138330) (lf 8560172030501967134728) (lf 190221015138330) (lf 190221015138330)) (lf 3490121)) (node (node (lf 188425) (lf 954855486825070632) (lf 188425) (lf 188425)) (node (lf 5973352519) (lf 9150666042126304673878) (lf 5973352519) (lf 5973352519)) (node (lf 7584161895) (lf 7674521155976508391444) (lf 7584161895) (lf 7584161895)) (lf 3449251)) (node (node (lf 12013838499) (lf 8265105209906579554348) (lf 12013838499) (lf 12013838499)) (node (lf 6375989319) (lf 1130514567211335702) (lf 6375989319) (lf 6375989319)) (node (lf 16175177961) (lf 8191246163922941165590) (lf 16175177961) (lf 16175177961)) (lf 1116987274648551468))) (node (node (node (lf 13221666949) (lf 8264898035527627112476) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 8855274924974350483510) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415255) (lf 7453160220494521352200) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293453) (lf 8191264204709729747014) (lf 3293453) (lf 3293453))) (node (node (lf 1187981) (lf 9150666010240467468316) (lf 1187981) (lf 1187981)) (node (lf 1126002723126591642) (lf 8265105227498765598796) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123160269340878) (lf 8191327221019652587528) (lf 123160269340878) (lf 123160269340878)) (lf 3359063)) (node (node (lf 87421711769747) (lf 1053934678895804456) (lf 87421711769747) (lf 87421711769747)) (node (lf 12101532535098593296452) (lf 1117024657037197412) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16108036264) (lf 999880487445200916) (lf 16108036264) (lf 16108036264)) (lf 3473791)) (node (node (lf 99517145063557) (lf 1080958476085936172) (lf 99517145063557) (lf 99517145063557)) (node (lf 7583965261) (lf 138002265882656) (lf 7583965261) (lf 7583965261)) (node (lf 2023651) (lf 891797393312579610) (lf 2023651) (lf 2023651)) (lf 918834388602028086))) (node (node (node (lf 92368171745412) (lf 6862999529118679597084) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282405043) (lf 8265105215404137693238) (lf 12282405043) (lf 12282405043)) (node (lf 6510288983) (lf 936823494652723208) (lf 6510288983) (lf 6510288983)) (lf 3227943)) (node (node (lf 1220629) (lf 7896017203845363302440) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 963886875335639124) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095064) (lf 8191020978444014092300) (lf 123709958095064) (lf 123709958095064)) (lf 3539297)) (node (node (lf 10477894764999764770828) (lf 6863008545114027376684) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 44535388921925) (lf 1130496974085505032) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234498218) (lf 7674755343157132083220) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1080949681536499740)) (node (node (lf 819747502366670982) (lf 7822257255745224917044) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1728595) (lf 1130512369530224682) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 972888576092618784) (lf 2007221) (lf 2007221)) (lf 1117004866834595916))) (node (node (node (lf 81000833945388945089052676) (lf 819740900933943324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134152566751396) (lf 1080963973644075062) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709622509781) (lf 7674593206973476683784) (lf 123709622509781) (lf 123709622509781)) (lf 3178809)) (node (node (lf 954862087519248516) (lf 9150404808059149271080) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 112163408068740) (lf 8855491114249139077204) (lf 112163408068740) (lf 112163408068740)) (node (lf 107598678058756990325784612) (lf 765688905285763084) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3285391)) (node (node (lf 2080595991) (lf 8855274919476792344620) (lf 2080595991) (lf 2080595991)) (node (lf 130306155323533) (lf 1130496974353940492) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 999881586956828694) (lf 7449927727) (lf 7449927727)) (lf 92368037249064)) (node (node (lf 11342749833) (lf 7896161325630509187124) (lf 11342749833) (lf 11342749833)) (node (lf 12544308436063486509076) (lf 1130534362850115672) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2039929) (lf 8191264186018032074788) (lf 2039929) (lf 2039929)) (lf 123154362843232))))) (node (node (node (node (node (lf 1106053) (lf 1117015862219309152) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 8855392017465150701620) (lf 1400875) (lf 1400875)) (node (lf 121510599237829) (lf 5682227753418909384712) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708437736) (lf 8781650068370359042084) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 95118293049477) (lf 837755299443458076) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691405351) (lf 7822338323837052616762) (lf 3691405351) (lf 3691405351)) (node (lf 123159866687700) (lf 7231889363602151653384) (lf 123159866687700) (lf 123159866687700)) (lf 3440955)) (node (node (lf 819742003734659206) (lf 9150422822457658785832) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 98531217821735768159698950) (lf 8634085150467459645526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 7231889365801174908940) (lf 57731273252903) (lf 57731273252903)) (lf 3482023)) (node (node (lf 1302679) (lf 918828888695078956) (lf 1302679) (lf 1302679)) (node (lf 8707854109071898132620) (lf 1130488178797658132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16108085454) (lf 8191093041535610290198) (lf 16108085454) (lf 16108085454)) (lf 1053934681110429736))) (node (node (node (lf 872488965) (lf 136348770959462) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1116991671688265780) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 7969660047360073564168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 25636552798) (lf 8191246189211708604484) (lf 25636552798) (lf 25636552798))) (node (node (lf 1695879) (lf 1008892085283848220) (lf 1695879) (lf 1695879)) (node (lf 991273) (lf 1053944574500454458) (lf 991273) (lf 991273)) (node (lf 14832804045) (lf 8191246156226359771144) (lf 14832804045) (lf 14832804045)) (lf 3440973)) (node (node (lf 172041) (lf 8634040089182418419752) (lf 172041) (lf 172041)) (node (lf 7047012361) (lf 1053965465221382240) (lf 7047012361) (lf 7047012361)) (node (lf 7584161893) (lf 7231817312605183361044) (lf 7584161893) (lf 7584161893)) (lf 3375485)) (node (node (lf 12013887651) (lf 9150548925446248644652) (lf 12013887651) (lf 12013887651)) (node (lf 14966989007) (lf 1130493676758532122) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 7969930271034297679894) (lf 974931) (lf 974931)) (lf 954862086109429812))) (node (node (node (lf 581639) (lf 6641602571436743295004) (lf 581639) (lf 581639)) (node (lf 1974445) (lf 918834386387435574) (lf 1974445) (lf 1974445)) (node (lf 9076798002144061571270) (lf 8781325793804024987656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326223) (lf 8191327255104513048646) (lf 3326223) (lf 3326223))) (node (node (lf 1204243) (lf 7822194198753371848744) (lf 1204243) (lf 1204243)) (node (lf 4094074909) (lf 1008918473562914892) (lf 4094074909) (lf 4094074909)) (node (lf 122609909481630) (lf 5534689831825006821388) (lf 122609909481630) (lf 122609909481630)) (lf 3391835)) (node (node (lf 837756402579759242) (lf 6715425585324827770924) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 99740291179273090748661770) (lf 1130480481410842632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 7453232284685629177876) (lf 61030076801099) (lf 61030076801099)) (lf 810733703893778460)) (node (node (lf 810740302977712260) (lf 6863008549512073887796) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 132505178595533) (lf 138004682096672) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056371) (lf 909817289648668704) (lf 2056371) (lf 2056371)) (lf 100064618659894))) (node (node (node (lf 221195) (lf 810733701544968220) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 9150548930943806783542) (lf 12282388643) (lf 12282388643)) (node (lf 8120901719) (lf 7231862342004387381256) (lf 8120901719) (lf 8120901719)) (lf 3244331)) (node (node (lf 99516339626131) (lf 8855247895680004816936) (lf 99516339626131) (lf 99516339626131)) (node (lf 15235375299) (lf 1008922871609426004) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 7674521151578461880332) (lf 6913040483) (lf 6913040483)) (lf 3506533)) (node (node (lf 121506572230805) (lf 819749696892747820) (lf 121506572230805) (lf 121506572230805)) (node (lf 1495239061920104460) (lf 1130514566271811592) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726093) (lf 8781695095570539806740) (lf 15906726093) (lf 15906726093)) (lf 810740300963545128)) (node (node (lf 22542605918217) (lf 8633913994989921583156) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 1130517868833275972) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 7231871364596804927524) (lf 8121147447) (lf 8121147447)) (lf 1080980467862077524)))) (node (node (node (node (lf 1597573) (lf 128651921014884) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 963869283149594676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406084) (lf 7453115184498247565320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056427) (lf 7674728331454972461094) (lf 2056427) (lf 2056427))) (node (node (lf 7526974222789667537028) (lf 8265060165114212745244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282290327) (lf 8855355991966666555450) (lf 12282290327) (lf 12282290327)) (node (lf 136354476007636) (lf 8560054936911655288840) (lf 136354476007636) (lf 136354476007636)) (lf 3162439)) (node (node (lf 7896026205551422750854) (lf 918826689671823400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117661100425350) (lf 1053959967663226966) (lf 117661100425350) (lf 117661100425350)) (node (lf 108203214755541699262988326) (lf 7674755338759085572108) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424627)) (node (node (lf 10625756950164884652048) (lf 7896161321232462676012) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436465227) (lf 1130534358286712852) (lf 5436465227) (lf 5436465227)) (node (lf 202317723713640) (lf 7305793441184017317910) (lf 202317723713640) (lf 202317723713640)) (lf 810742500255236140))) (node (node (node (lf 10000343173) (lf 1117024658312331376) (lf 10000343173) (lf 10000343173)) (node (lf 1351112876580175884) (lf 8855491096656953032756) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 119311441748167) (lf 5682272789415183171592) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 8191291225207982391364) (lf 3350935) (lf 3350935))) (node (node (lf 1140957193) (lf 1053928081826021404) (lf 1140957193) (lf 1140957193)) (node (lf 32439015923739) (lf 7896161338824648720460) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 7969903241739952013320) (lf 1826911) (lf 1826911)) (lf 3342673)) (node (node (lf 729121) (lf 8634085125178692206632) (lf 729121) (lf 729121)) (node (lf 7047159877) (lf 9150639026026098540640) (lf 7047159877) (lf 7047159877)) (node (lf 7047258153) (lf 738671705165398036) (lf 7047258153) (lf 7047258153)) (lf 3473789)) (node (node (lf 55528357437477) (lf 8855446056262632734764) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040714443) (lf 1130517866014703642) (lf 16040714443) (lf 16040714443)) (node (lf 13651122103079349665842) (lf 8560262110191096102934) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 98965107015732))) (node (node (node (lf 1630343) (lf 8264916049926136627228) (lf 1630343) (lf 1630343)) (node (lf 1974417) (lf 7896161326730020814902) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061472918) (lf 7674539163777948139528) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3440925) (lf 8781695123058330501190) (lf 3440925) (lf 3440925))) (node (node (lf 12013707411) (lf 774711501729923112) (lf 12013707411) (lf 12013707411)) (node (lf 1499295) (lf 1053954470105088076) (lf 1499295) (lf 1499295)) (node (lf 1585320401457315872) (lf 6124985642184786214924) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539291)) (node (node (lf 18143888236565) (lf 7896017206044386557996) (lf 18143888236565) (lf 18143888236565)) (node (lf 129206509461699) (lf 1130485978969063432) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545428901930) (lf 7674728321559367811092) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 954848891969896476)) (node (node (lf 88858040197222780681601030) (lf 8264961099116549947444) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 132505178579089) (lf 1130534359360454692) (lf 132505178579089) (lf 132505178579089)) (node (lf 9224480056518695862450) (lf 909834881834975264) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1008908580172857402))) (node (node (node (lf 1269899) (lf 9150395794262824747036) (lf 1269899) (lf 1269899)) (node (lf 1482805) (lf 8855446061760190873654) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 7969732104954111623176) (lf 8120901717) (lf 8120901717)) (lf 3457325)) (node (node (lf 117108525670533) (lf 7822239234749645635624) (lf 117108525670533) (lf 117108525670533)) (node (lf 6778626117) (lf 116555078467668) (lf 6778626117) (lf 6778626117)) (node (lf 15772442819) (lf 6125012663782550487052) (lf 15772442819) (lf 15772442819)) (lf 3424615)) (node (node (lf 120956816408716) (lf 9150404810258172526636) (lf 120956816408716) (lf 120956816408716)) (node (lf 121510062301387) (lf 1103509461182251016) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 747680004065984534) (lf 15906480301) (lf 15906480301)) (lf 918826692020633640)) (node (node (lf 7046766629) (lf 7896125296833490157620) (lf 7046766629) (lf 7046766629)) (node (lf 963886882651390098) (lf 1130525565549002822) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986798679) (lf 7305793448880598712356) (lf 7986798679) (lf 7986798679)) (lf 117657073123414)))) (node (node (node (node (lf 1204363) (lf 136348502524004) (lf 1204363) (lf 1204363)) (node (lf 129205167022243) (lf 1008905279289163828) (lf 129205167022243) (lf 129205167022243)) (node (lf 1761367) (lf 5682263782215928414216) (lf 1761367) (lf 1761367)) (node (lf 2056429) (lf 8191291208715307974694) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723245044590002182) (lf 954848889621086236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 450613) (lf 963872581550260282) (lf 450613) (lf 450613)) (node (lf 190221820510282) (lf 7674728314962298044424) (lf 190221820510282) (lf 190221820510282)) (lf 3408201)) (node (node (lf 2214780937) (lf 7896161319033439420456) (lf 2214780937) (lf 2214780937)) (node (lf 5973270597) (lf 1080981565830119510) (lf 5973270597) (lf 5973270597)) (node (lf 7047274597) (lf 675621310113693716) (lf 7047274597) (lf 7047274597)) (lf 3375481)) (node (node (lf 2886000675) (lf 8634031084182186917932) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 1130493676490096662) (lf 5302214727) (lf 5302214727)) (node (lf 16175194345) (lf 8560172038198548529174) (lf 16175194345) (lf 16175194345)) (lf 94564845453323))) (node (node (node (lf 11074117765) (lf 6862945485923151052828) (lf 11074117765) (lf 11074117765)) (node (lf 15906218149) (lf 8264979114614571089974) (lf 15906218149) (lf 15906218149)) (node (lf 122610110881943) (lf 6272568599774962565128) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 8781650085962545086532) (lf 3178765) (lf 3178765))) (node (node (lf 5435957257) (lf 1116978477548748828) (lf 5435957257) (lf 5435957257)) (node (lf 11584825526706189451290) (lf 8634031101774372962380) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 778327) (lf 7969930263337716285448) (lf 778327) (lf 778327)) (lf 3473749)) (node (node (lf 3959660571) (lf 1053934678895788072) (lf 3959660571) (lf 3959660571)) (node (lf 5973352457) (lf 136347495743588) (lf 5973352457) (lf 5973352457)) (node (lf 8121032745) (lf 891794094777696276) (lf 8121032745) (lf 8121032745)) (lf 3383707)) (node (node (lf 99517145063587) (lf 1080958476085919788) (lf 99517145063587) (lf 99517145063587)) (node (lf 8781650092566125297862) (lf 137999849668640) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007251) (lf 747682203089240090) (lf 2007251) (lf 2007251)) (lf 1053941278180196404))) (node (node (node (lf 756683911430455428) (lf 8855211860285916020764) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3959857203) (lf 8634031089679745056822) (lf 3959857203) (lf 3959857203)) (node (lf 5973401685) (lf 882780298318970888) (lf 5973401685) (lf 5973401685)) (node (lf 3211553) (lf 8560289163674697580624) (lf 3211553) (lf 3211553))) (node (node (lf 14161207443) (lf 6862999535715749363752) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 9150639015030982262860) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 7453151215494289850380) (lf 123710025179345) (lf 123710025179345)) (lf 3440993)) (node (node (lf 33537051025429) (lf 8633886968994110799916) (lf 33537051025429) (lf 33537051025429)) (node (lf 1053954476615417994) (lf 1103472077786349576) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407411962027) (lf 7674737328758622568468) (lf 131407411962027) (lf 131407411962027)) (lf 85768752300043)) (node (node (lf 100616656707747) (lf 8855256909476329340980) (lf 100616656707747) (lf 100616656707747)) (node (lf 1080978823360118928) (lf 1130522264866586662) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958517) (lf 909835981346619424) (lf 958517) (lf 958517)) (lf 1116994971498381370))) (node (node (node (lf 42333143932933) (lf 7896026204447548293148) (lf 42333143932933) (lf 42333143932933)) (node (lf 3557072917) (lf 1080963973644058678) (lf 3557072917) (lf 3557072917)) (node (lf 794713) (lf 7231871349203642138632) (lf 794713) (lf 794713)) (lf 3424565)) (node (node (lf 954848892909928580) (lf 819747498003709992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117111747289221) (lf 1053958868151615572) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 7453178237092054122508) (lf 57731139018789) (lf 57731139018789)) (lf 3441003)) (node (node (lf 2214846491) (lf 837764095402262572) (lf 2214846491) (lf 2214846491)) (node (lf 112713566560397) (lf 1130484879725854732) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211051) (lf 909809593067241494) (lf 7584211051) (lf 7584211051)) (lf 963862688562855976)) (node (node (lf 11342766217) (lf 8633995059783214399540) (lf 11342766217) (lf 11342766217)) (node (lf 12544308436063486623812) (lf 1130534361910591562) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130743) (lf 7969885242734605287460) (lf 16712130743) (lf 16712130743)) (lf 1117010364392734806)))) (node (node (node (node (lf 1597587) (lf 131950455947366) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 9150593965840568942644) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 52232641470535) (lf 7231790284410349322248) (lf 52232641470535) (lf 52232641470535)) (node (lf 137455329968348) (lf 8560172049193664806954) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1695889) (lf 9150539909450900865052) (lf 1695889) (lf 1695889)) (node (lf 991287) (lf 9150593969139103825978) (lf 991287) (lf 991287)) (node (lf 1558297153620230170) (lf 8781532959386884407304) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3195211)) (node (node (lf 5972877321) (lf 8634031081983163662376) (lf 5972877321) (lf 5972877321)) (node (lf 7047094343) (lf 123152148234336) (lf 7047094343) (lf 7047094343)) (node (lf 8121032807) (lf 8781325800401094754324) (lf 8121032807) (lf 8121032807)) (lf 3473785)) (node (node (lf 15235063971) (lf 963864884968865836) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 1130522263792844822) (lf 7449731143) (lf 7449731143)) (node (lf 16175177937) (lf 8560181045397803286550) (lf 16175177937) (lf 16175177937)) (lf 1116987274916986924))) (node (node (node (lf 13221798021) (lf 756690506016423964) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 7822338321638029361206) (lf 7449468971) (lf 7449468971)) (node (lf 118211661586583) (lf 7674521149379438624776) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 8560199086184591867974) (lf 3162383) (lf 3162383))) (node (node (lf 14026940557) (lf 6641602578033813061672) (lf 14026940557) (lf 14026940557)) (node (lf 4094124085) (lf 963882477154910284) (lf 4094124085) (lf 4094124085)) (node (lf 1008928926440472734) (lf 8560262102494514708488) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408215)) (node (node (lf 102815008792731) (lf 1080956277062680616) (lf 102815008792731) (lf 102815008792731)) (node (lf 12101532535097922191368) (lf 1117021358502264934) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16644907176) (lf 7453223277486374420500) (lf 16644907176) (lf 16644907176)) (lf 3506559)) (node (node (lf 99517413499013) (lf 1116987273641771052) (lf 99517413499013) (lf 99517413499013)) (node (lf 62128917192781) (lf 138002668584992) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 909811792090497050) (lf 2023635) (lf 2023635)) (lf 954863185621057590))) (node (node (node (lf 92368641532038) (lf 7527082315773431414812) (lf 92368641532038) (lf 92368641532038)) (node (lf 12550840499) (lf 963870382527004726) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 972852292208558088) (lf 66526963769431) (lf 66526963769431)) (lf 3260711)) (node (node (lf 3557007381) (lf 8264952085320225423400) (lf 3557007381) (lf 3557007381)) (node (lf 13624729795) (lf 8634040113371674230868) (lf 13624729795) (lf 13624729795)) (node (lf 123709958095056) (lf 8559955859918876213260) (lf 123709958095056) (lf 123709958095056)) (lf 3375461)) (node (node (lf 10478020867438799962132) (lf 7527091331768779194412) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 44535388921869) (lf 1130511267736879112) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 8191327227616722354196) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1080949681804935196)) (node (node (lf 100066833784966) (lf 7896044232040197341236) (lf 100066833784966) (lf 100066833784966)) (node (lf 5839167571) (lf 1130514568553513002) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 999910174259494944) (lf 2023543) (lf 2023543)) (lf 1008922873824018516))) (node (node (node (lf 81000834017446539126980612) (lf 8855256896282189807644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134152566751380) (lf 1116992771199909942) (lf 134152566751380) (lf 134152566751380)) (node (lf 136903762043093) (lf 7969741112153366380552) (lf 136903762043093) (lf 136903762043093)) (lf 3227961)) (node (node (lf 1237015) (lf 7527109343968265453608) (lf 1237015) (lf 1237015)) (node (lf 116561454579844) (lf 9150639019429028773972) (lf 116561454579844) (lf 116561454579844)) (node (lf 13134604253569890156580) (lf 882782497342226444) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375473)) (node (node (lf 6375596059) (lf 9150422824656682041388) (lf 6375596059) (lf 6375596059)) (node (lf 130305886822541) (lf 1130514566540247052) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090831) (lf 1044917583901622294) (lf 132507192090831) (lf 132507192090831)) (lf 92368305684520)) (node (node (lf 15637749925) (lf 8265096207105371308084) (lf 15637749925) (lf 15637749925)) (node (lf 121510599237843) (lf 1130531064717836382) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147497) (lf 7969930278730879074340) (lf 8121147497) (lf 8121147497)) (lf 123152148201483))))) (node (node (node (node (node (lf 1138821) (lf 9060532324) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 9150539922645040398388) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510599237781) (lf 630578716770140168) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905708437720) (lf 8781695104366632828964) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 112710479093893) (lf 8633913981795782049820) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691307031) (lf 8265060181606887161914) (lf 3691307031) (lf 3691307031)) (node (lf 1117015867454570708) (lf 7305676339897124077576) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3522875)) (node (node (lf 963857191810515078) (lf 7822338313941447966760) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 118211393151171) (lf 8855446079352376918102) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029808136231) (lf 7453250294686092181516) (lf 61029808136231) (lf 61029808136231)) (lf 3506545)) (node (node (lf 14966579351) (lf 918828888829296684) (lf 14966579351) (lf 14966579351)) (node (lf 8707854107422429315212) (lf 137998641659924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040935630) (lf 7231871356900223533078) (lf 16040935630) (lf 16040935630)) (lf 1080956278874701864))) (node (node (node (lf 1409392645) (lf 1080992562758418538) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 1053941275965571124) (lf 33538124898317) (lf 33538124898317)) (node (lf 103367511405016791359471638) (lf 8191020976244990836744) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 25636487262) (lf 8560181070686570725444) (lf 25636487262) (lf 25636487262))) (node (node (lf 1695903) (lf 8634085118581622439964) (lf 1695903) (lf 1695903)) (node (lf 1405189058061565992) (lf 1080966172667330618) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 14832803997) (lf 8560181037701221892104) (lf 14832803997) (lf 14832803997)) (lf 3457357)) (node (node (lf 729109) (lf 9150548923247225389096) (lf 729109) (lf 729109)) (node (lf 5973352517) (lf 1080987063388258400) (lf 5973352517) (lf 5973352517)) (node (lf 62129454227497) (lf 7305604288900155785236) (lf 62129454227497) (lf 62129454227497)) (lf 3391869)) (node (node (lf 15235113123) (lf 1008900881242652716) (lf 15235113123) (lf 15235113123)) (node (lf 16040730831) (lf 1130494776270176282) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 8191291199919214952470) (lf 811091) (lf 811091)) (lf 954862086377865268))) (node (node (node (lf 1122439) (lf 6715389547731715719196) (lf 1122439) (lf 1122439)) (node (lf 16174653585) (lf 8633995060882726027318) (lf 16174653585) (lf 16174653585)) (node (lf 8191327264458147414166) (lf 693629111553441800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 8560262136579375169606) (lf 3227927) (lf 3227927))) (node (node (lf 1812127763) (lf 7895981175048344272936) (lf 1812127763) (lf 1812127763)) (node (lf 4094009373) (lf 8634085144969901506636) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 5682263784414951669772) (lf 1843297) (lf 1843297)) (lf 3440987)) (node (node (lf 837755303000948874) (lf 6862999537914772619308) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 113813212455107) (lf 1130484879457419272) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 7453250299084138692628) (lf 61030076604459) (lf 61030076604459)) (lf 810733704162213916)) (node (node (lf 810742502000967812) (lf 7527091336166825705524) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 132506252353743) (lf 1103489671851704356) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 1044925280483049504) (lf 1859795) (lf 1859795)) (lf 1080963975187660854))) (node (node (node (lf 352267) (lf 810733701679185948) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 1008906378800791606) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 7305649318299359805448) (lf 6510288981) (lf 6510288981)) (lf 3309867)) (node (node (lf 117108525670547) (lf 9150395800859894513704) (lf 117108525670547) (lf 117108525670547)) (node (lf 8338874188302428700867) (lf 8634085149367948017748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 7969669056758351577100) (lf 7181475939) (lf 7181475939)) (lf 3539301)) (node (node (lf 121506572181645) (lf 819749697026965548) (lf 121506572181645) (lf 121506572181645)) (node (lf 1495237412451287052) (lf 1130517864806744072) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 693636808134836246) (lf 15906726061) (lf 15906726061)) (lf 810740301231980584)) (node (node (lf 2751782921) (lf 8855274923874838855732) (lf 2751782921) (lf 2751782921)) (node (lf 14295916691) (lf 1130514570432561222) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 7674593222366639472676) (lf 974951) (lf 974951)) (lf 1117009264881107028)))) (node (node (node (node (lf 1204359) (lf 128652189450340) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 8634040095779488186420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834406036) (lf 7674476113383164837896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056379) (lf 7674737338654227218470) (lf 2056379) (lf 2056379))) (node (node (lf 7527046280383705464964) (lf 918820092736274460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16577388695) (lf 9150503897146556252218) (lf 16577388695) (lf 16577388695)) (node (lf 6376022091) (lf 8781415865796572561416) (lf 6376022091) (lf 6376022091)) (lf 3227975)) (node (node (lf 2214780949) (lf 8633995053186144632872) (lf 2214780949) (lf 2214780949)) (node (lf 117661570228358) (lf 1080981565830103126) (lf 117661570228358) (lf 117661570228358)) (node (lf 1908841) (lf 7969903243938975268876) (lf 1908841) (lf 1908841)) (lf 3473779)) (node (node (lf 1335331) (lf 8265096202707324796972) (lf 1335331) (lf 1335331)) (node (lf 5436465223) (lf 1130488178931875862) (lf 5436465223) (lf 5436465223)) (node (lf 202317723713616) (lf 7453367393773962166294) (lf 202317723713616) (lf 202317723713616)) (lf 819749699241558060))) (node (node (node (lf 11074084997) (lf 6346436651858344083484) (lf 11074084997) (lf 11074084997)) (node (lf 11611234469) (lf 9150639001836842729524) (lf 11611234469) (lf 11611234469)) (node (lf 119311441748119) (lf 675614713043927048) (lf 119311441748119) (lf 119311441748119)) (node (lf 3416479) (lf 8560226106682844512324) (lf 3416479) (lf 3416479))) (node (node (lf 2214731789) (lf 1080949679992897564) (lf 2214731789) (lf 2214731789)) (node (lf 1414163272303001642) (lf 8265096220299510841420) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6510338135) (lf 8191264170624869285896) (lf 6510338135) (lf 6510338135)) (lf 3375445)) (node (node (lf 729097) (lf 8855446054063609479208) (lf 729097) (lf 729097)) (node (lf 5973254153) (lf 9150666047623862812768) (lf 5973254153) (lf 5973254153)) (node (lf 8121098345) (lf 747678904554356756) (lf 8121098345) (lf 8121098345)) (lf 3506557)) (node (node (lf 55528894308389) (lf 9150593961442522431532) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972615) (lf 1130525562596212762) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 8781650060673777647638) (lf 2023669) (lf 2023669)) (lf 98965375451188))) (node (node (node (lf 1122313) (lf 774704904525938716) (lf 1122313) (lf 1122313)) (node (lf 131952939434128) (lf 8265096208204882935862) (lf 131952939434128) (lf 131952939434128)) (node (lf 9076798001593970114710) (lf 8559982879317617229832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490077) (lf 8191291228506517274698) (lf 3490077) (lf 3490077))) (node (node (lf 14161191059) (lf 8633850937998068514856) (lf 14161191059) (lf 14161191059)) (node (lf 12483739806) (lf 1080976068271964236) (lf 12483739806) (lf 12483739806)) (node (lf 1585320401457250336) (lf 6272559594774731063308) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3318163)) (node (node (lf 18143888236557) (lf 8264952087519248678956) (lf 18143888236557) (lf 18143888236557)) (node (lf 927853687049044106) (lf 1130488177992351752) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630361895557480490) (lf 7969876226739257507860) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 954848892238331932)) (node (node (lf 88859811084653856798556166) (lf 819754094939258932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353681) (lf 1130496976098770982) (lf 132506252353681) (lf 132506252353681)) (node (lf 991349) (lf 936856480001851424) (lf 991349) (lf 991349)) (lf 102261426962443))) (node (node (node (lf 1400971) (lf 6863008536317934354460) (lf 1400971) (lf 1400971)) (node (lf 33538661834789) (lf 9150593966940080570422) (lf 33538661834789) (lf 33538661834789)) (node (lf 729173) (lf 8191093033839028895752) (lf 729173) (lf 729173)) (lf 3522861)) (node (node (lf 117110136348821) (lf 7896026211044618059816) (lf 117110136348821) (lf 117110136348821)) (node (lf 6778691653) (lf 1053958868151599188) (lf 6778691653) (lf 6778691653)) (node (lf 15772442787) (lf 6272586616372495335436) (lf 15772442787) (lf 15772442787)) (lf 3457383)) (node (node (lf 990878240020267148) (lf 7527109346167288709164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130306155323595) (lf 1130531058946473992) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218401956012) (lf 765694402843901974) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 954855489039663144)) (node (node (lf 7046766601) (lf 8265060178308352278580) (lf 7046766601) (lf 7046766601)) (node (lf 1744981) (lf 1130534361642156102) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 7674728330355460833316) (lf 7986798647) (lf 7986798647)) (lf 117656804704342)))) (node (node (node (node (lf 1335435) (lf 136348770959460) (lf 1335435) (lf 1335435)) (node (lf 837764100167843978) (lf 1008905279423381556) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232775721031) (lf 666607513789169672) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056413) (lf 8560226090190170095654) (lf 2056413) (lf 2056413))) (node (node (lf 1187979) (lf 954848889755303964) (lf 1187979) (lf 1187979)) (node (lf 8120623157) (lf 963872581684478010) (lf 8120623157) (lf 8120623157)) (node (lf 190221820510234) (lf 7969876220142187741192) (lf 190221820510234) (lf 190221820510234)) (lf 3424585)) (node (node (lf 270359) (lf 8265096200508301541416) (lf 270359) (lf 270359)) (node (lf 7047012421) (lf 8855491115348650704982) (lf 7047012421) (lf 7047012421)) (node (lf 57731273498665) (lf 7231799298206673846292) (lf 57731273498665) (lf 57731273498665)) (lf 3408249)) (node (node (lf 11208532131) (lf 8855392013067104190508) (lf 11208532131) (lf 11208532131)) (node (lf 6375989323) (lf 1130511268676403222) (lf 6375989323) (lf 6375989323)) (node (lf 16175194321) (lf 7674737329858134196246) (lf 16175194321) (lf 16175194321)) (lf 1053936880133685292))) (node (node (node (lf 13221601413) (lf 7527028272577902870556) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 837769592960401462) (lf 15906218125) (lf 15906218125)) (node (lf 135804250415303) (lf 7231799291609604079624) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 8781695121958818873412) (lf 3195149) (lf 3195149))) (node (node (lf 5436088337) (lf 8855491083462813499420) (lf 5436088337) (lf 5436088337)) (node (lf 12550824091) (lf 8855392030659290234956) (lf 12550824091) (lf 12550824091)) (node (lf 123710025162959) (lf 8191291192222633558024) (lf 123710025162959) (lf 123710025162959)) (lf 3490133)) (node (node (lf 3959676955) (lf 1080956277062664232) (lf 3959676955) (lf 3959676955)) (node (lf 7047094281) (lf 1080992560946430052) (lf 7047094281) (lf 7047094281)) (node (lf 136905372803241) (lf 909808493555613716) (lf 136905372803241) (lf 136905372803241)) (lf 3408255)) (node (node (lf 99517413499043) (lf 1116987273641754668) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712209) (lf 138000118136864) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 765696601867157530) (lf 2007219) (lf 2007219)) (lf 1116991672695062580))) (node (node (node (lf 79174032212100) (lf 9150359765465805717532) (lf 79174032212100) (lf 79174032212100)) (node (lf 3557187619) (lf 8855392018564662329398) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882133) (lf 891787497707929608) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227941) (lf 8781650092559614853200) (lf 3227941) (lf 3227941))) (node (node (lf 12013756563) (lf 7527082322370501181480) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 8265105231896812109908) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 7674512144379207122956) (lf 123709890961617) (lf 123709890961617)) (lf 3490145)) (node (node (lf 18143888187405) (lf 8855247897879028072492) (lf 18143888187405) (lf 18143888187405)) (node (lf 1053955576127045770) (lf 1130493675550572552) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411765419) (lf 7969885233938512265236) (lf 131407411765419) (lf 131407411765419)) (lf 85771235934236)) (node (node (lf 819747502366670982) (lf 9150404814656219037748) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1080987069898670224) (lf 1130525563401519142) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2040053) (lf 999907975236206624) (lf 2040053) (lf 2040053)) (lf 112159514984524))) (node (node (node (lf 42334217805837) (lf 8264961085922410414108) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025196665124454420) (lf 1116992771199893558) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120967257) (lf 7305658325498614562824) (lf 8120967257) (lf 8120967257)) (lf 3473717)) (node (node (lf 954862087519248530) (lf 8633895973994342301736) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 116561924366530) (lf 1080980466318491732) (lf 116561924366530) (lf 116561924366530)) (node (lf 13134604255219359170628) (lf 738667307118886924) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3457387)) (node (node (lf 2214846487) (lf 837764095536480300) (lf 2214846487) (lf 2214846487)) (node (lf 130305886871693) (lf 1130488178260787212) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211047) (lf 936831191234117654) (lf 7584211047) (lf 7584211047)) (lf 1008898684568207400)) (node (node (lf 15637749927) (lf 8855355988668131672116) (lf 15637749927) (lf 15637749927)) (node (lf 12544308436063486623764) (lf 1130525566220091472) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577650871) (lf 8191246171619522560036) (lf 16577650871) (lf 16577650871)) (lf 1117010364661170262)))) (node (node (node (node (lf 1597603) (lf 131948912361483) (lf 1597603) (lf 1597603)) (node (lf 1053944578863022218) (lf 98962892423220) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 52232641470487) (lf 7305577260705321746440) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986864223) (lf 8560181056392919564330) (lf 7986864223) (lf 7986864223))) (node (node (lf 1302667) (lf 8265105201110486532124) (lf 1302667) (lf 1302667)) (node (lf 434217) (lf 1053944574500438074) (lf 434217) (lf 434217)) (node (lf 15101305045) (lf 7453376393276635529224) (lf 15101305045) (lf 15101305045)) (lf 3244363)) (node (node (lf 729111) (lf 9150539916047970631720) (lf 729111) (lf 729111)) (node (lf 5436399625) (lf 1053965465221365856) (lf 5436399625) (lf 5436399625)) (node (lf 66527500754985) (lf 6051225691885624573972) (lf 66527500754985) (lf 66527500754985)) (lf 3506553)) (node (node (lf 11476983971) (lf 963864885103083564) (lf 11476983971) (lf 11476983971)) (node (lf 7449862223) (lf 1130525562327777302) (lf 7449862223) (lf 7449862223)) (node (lf 16175145169) (lf 8781541974282720559126) (lf 16175145169) (lf 16175145169)) (lf 819754097288069172))) (node (node (node (lf 73735) (lf 8633832917002489233436) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 7896125297933001785398) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 7969669054559328321544) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 7969930297422576746566) (lf 3211535) (lf 3211535))) (node (node (lf 1187977) (lf 6715389554328785485864) (lf 1187977) (lf 1187977)) (node (lf 4094124077) (lf 8634040108973627719756) (lf 4094124077) (lf 4094124077)) (node (lf 123160269340830) (lf 8781623031379431981064) (lf 123160269340830) (lf 123160269340830)) (lf 3424599)) (node (node (lf 102814874558611) (lf 1116985074618515496) (lf 102814874558611) (lf 102814874558611)) (node (lf 12101532535098593280008) (lf 1117024657037197414) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 136355549880488) (lf 7969732111551181389844) (lf 136355549880488) (lf 136355549880488)) (lf 9060532235)) (node (node (lf 6641602578041397330052) (lf 8855491092258906521644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7584096337) (lf 138003205521440) (lf 7584096337) (lf 7584096337)) (node (lf 2023603) (lf 7674728324857902694426) (lf 2023603) (lf 2023603)) (lf 963870384875814966))) (node (node (node (lf 92368641532036) (lf 7822230220953321111580) (lf 92368641532036) (lf 92368641532036)) (node (lf 12148170915) (lf 963870382661222454) (lf 12148170915) (lf 12148170915)) (node (lf 6510288983) (lf 999873890375434248) (lf 6510288983) (lf 6510288983)) (lf 3309863)) (node (node (lf 5704491029) (lf 810740298614734888) (lf 5704491029) (lf 5704491029)) (node (lf 14161600707) (lf 8855401042256591503444) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062288) (lf 8781316788803793485836) (lf 123709958062288) (lf 123709958062288)) (lf 3391845)) (node (node (lf 10478020865789331144716) (lf 7822239236948668891180) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 42336231399437) (lf 1130512367248523272) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224435015574619766954) (lf 8560262109091584475156) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1116978478555529244)) (node (node (lf 100066766635142) (lf 8264979113515059462196) (lf 100066766635142) (lf 100066766635142)) (node (lf 696403) (lf 1130517867088445482) (lf 696403) (lf 696403)) (node (lf 991351) (lf 999913472794427424) (lf 991351) (lf 991351)) (lf 116557561495636))) (node (node (node (lf 81000834017453136398098442) (lf 9150404801462079504412) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1098977826827436180) (lf 8855491097756464660534) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930391) (lf 8191102041038283653128) (lf 136904298930391) (lf 136904298930391)) (lf 3277113)) (node (node (lf 5838921751) (lf 7822257249148155150376) (lf 5838921751) (lf 5838921751)) (node (lf 116561924366468) (lf 9150666041026793046100) (lf 116561924366468) (lf 116561924366468)) (node (lf 13134604255219358924836) (lf 891789696731185164) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3408241)) (node (node (lf 10671579287) (lf 7822338316140471222316) (lf 10671579287) (lf 10671579287)) (node (lf 8707854109071898132676) (lf 1130525561656688652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16108085482) (lf 1071939182068498454) (lf 16108085482) (lf 16108085482)) (lf 92368037265448)) (node (node (lf 128104447385737) (lf 954862083760619572) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311307530437) (lf 1130534363252768862) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121032793) (lf 8191291207615796346916) (lf 8121032793) (lf 8121032793)) (lf 1053965467436007520))))))
set_option maxRecDepth 524288 in
private def p29828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd439282bf16853d862f484b30c492d0e5a186129ebb183c5d2c181059d0ace15f82b1056609547ae8f59169e3d7c5bb822503f62e927afc02b01723a2a0a4c17f02913d767ac8f5b82522e8a7accf4d0b621714306824b04fa28b42bf8a271eaf15dc0e4425984b20ac2319c6330d011cce39a87331dd12eae5d4854717553d5605f80589cf700bc02d41019cf62d3a063c0c702013d4e30685869ea30e9c0544f4f805a016a7a6c0cb1e593c2604d809f1e113d2e7a58f4d16ea05345bb4f4d82ae053c5c24f4b970e2e8c0a98b7882f705ec5c7817517253d260ca850703a53d1e04a86291e15191e389865a8203010404a864702013d1639a86809e87029c167417b82ee05ec5d14f418c1a29fc2bb8a789e7f0a544b44f3d97a2141c5f346378e4618da737c5ad0c2639bc3844f3b9e6e189279cc5cf1dd23cde3098e6f0e653cd673186dc9e4b16b479286dc9e533a6c27c472b8e56184a78ec0350115015e02b8f1c97c7019c021819517c6083432c86638e46198a314c6290cb52e361d78b8c9e3f05d40a7809500f618f439086349e3b01ac015808a9e37183c30685751549015e02480570c2e00ac016816e97b30e845ec464587320e745f3462d812a18b43224f0f8c8202525fcc7130d1d2f8e0ca81ce97b301ac3068f1a979b011c78e4ba185a610841824b8d887e13120a4c06d029101560168054970301c41d080a88cbf012c0ec46478c8e18a6389864084f715e44a941d789262f020e4c1c9009609ec035865f0c1e183431482cf0482029c0c4818103ae2ffc5d8801f06ae2e02314cf2903932e345e68bd903c607245c68bcd17b20644021827b00d63c3c32f860f04622f8c033823b17f218a41678283039a196c3898f2f0c8202a41c580948c53197c13d823117c608ec0338043031206145ff8ba11e0e025432086290cb60a1c7854bf98cbe09ec5e280b3016e2dc45fc802b1e3d3c9e12080589e3f090473f4f13808e015213dc65f0c2a09ec0378f1284f7197c30a827b1e2708e45c6cbc5024604a45c68b7100723a02324c7230c9109ee32f860f0c1a08bc10f800b0036067c13d8bd89703124c5fa427b9e5a2f3432f85c50b62090413d81e317022f1430b8bb102da053c418827501e62e32787c2430cbd2fee390868c8cbf2f1432f81851e4d197e7918be31e623c4c1468bd9047606540218283178a3c3c7978067024604b40948b8d17f62dc401680c9020e10d45ff8f07017e3c7c02a809503c2197c321474b8c2e183c306806b00da05b43ac82090e953c7e5e28f2f015e02cc78f4f3380da0512798c60f059d3cbe2e285b90092012c1488f049e5b06047784f2b81920412794cbc5051a3c9e08b8ba09e4b1cd43844f238c1e1834790c06f04353c7e5c08b711e3b00ac02b4f1b86e20d4a74ac0711d29197e0e6862b8c56197a78cc3a109b93c5e2a48f158e6e1bce39486f29e272e8408b8bc49e23197c04a862b0c850526307814883933c3c5e241c18382002c0e44f0f82e6183c0ba817717622e84786c06d02913c2e0ca81cc829303440a44f098066022a783c60d07360e5c5f78eab17e93c1630780a3059d3c0e307809b059d3c060cb81d680b7011c02d4eff8b7216c43024efd8096065c0ec4efb8e761c0e2c686318c621c0a77cc5df0c46399673286009def12c42654ef5806239fa779c0b900b13bc63078eef80da0522303c3a70b0d0f6623983bf0a5e0f620d1c5d908fa181a0d0c1a103461732776c5d90c393bae0c584cc82bb04d40ae4ee98bbe1892773c6010b9e18bc38b46738e5219ca393c5db0e4d18ce3198ee58e4a184a771cedd09953a662f6830308451c9e12d827c899f184c2678e990e4d3b862fa8ed09dbf133476ec6d30c5f18bc39386129db73a5c0104ed78bae0f8c23e8ed69db317ac3124ed781de103a76ac4cb1da71ac474cc7290da519d63098e990ce93b462eb86068e1b1c342d6464d8c9a1ace38d86b29d9f1abc361c7350d853b3636187350e293b2e2d686c70e361c32764c4231d8f1abc35dc7350d753b1638d86749d8709340544ec1803600742784ebf895202040b64ebd8be2117c75dc0ff08493ae62e085b31ce93ade310858b1d6b1ccc39a86fc87b3180426587190e361b521e8c3d1013a0f62759c5d308aa0f741fa4eb18012007417c4eaf80760bfa0cdc19b03320aea756c2bb00de066410c444d85ba1132755c07107520b741ab4ea98bb609ea753cea7196a0c746514ea79d4a32e41908ca08577183c15d4ea586660c6c6534ea3809a0c2a750c25d04f53a7e05080a500413a762e884ff1d37184c3708e998e361caa74bc19b033a1732184c04d07520c2274ac3ab06ad3a4e2d08e91876602a2747c4a107093a362dd85c708913a2e02380569d13032407a4e8789420e22742c56d0c39182e2eb860a9d070e941eb4e81808e02fc0fd8058889b01c41d4834e888f11342de84469cf72d942498b6a897f01c416b8e7a897712fc05384ba9cff011c06080589cfb011c06080569cf70dac1d0834e9cf30e8c1844e778b8616d473ac4a90c3939ce1a184951ce3184c3618e6f8e6a1c92736c7170dbf1ca436f4e6b8c2619b4382872c9cd3128430e4e678686126a732c7151cc71cd43994e6187ca0f9c0104e5f895e0f8424a4e5d88b60ee472d46018b9e180272dc3030675) (ReplayFast.packedGroup 6 0x5b45a2814f02021d641a98b67070a0d74448474b804a2d6c5a78b5302ea185c30688990a8e01ac0508b7102da2d143a1c583029e09143a58742913300945ac8b5b0476151c0c78b708d1f185c30a8e7f0709196e3478be08c831834307821e871b18342bf41d3805e3a020c7c06900860094306860f17562d9c095838d012a1904389865b1132074c0c78195043e2d6a44cc0250c1a15fc2c3859507622dbc2828b5e8e47065c0e1417b8c1a183c0bd46b1806239f234ec5eb1cdd1a3e2a38bfe80af02e402b468d80160162322c02502010e4e1c985791e8118d606183a301510e7e1f08e728727183453c834314890d4e06183a50151091e0f0805883b3080402c41d1973604420bdca8b155104ae0128b53016e2d9a02fc0310402017a012c12b02362e4c30782cf051a009409286b0826705241488f5c825700945c985c50b72183c167829102923d6a08ec1d10129031e0be8bd0816b08ec78540b3818602b603780a880f701c41a9404f848e02a2012cb93073e009405580b3015a02d45bc806b177a0e945ee402580f6031c012839f17262efc26084c5009e183c167828d0256135408e412b8c2e2fd45f4407b804a0e7c5c98bbf098213142e285b90c1e01ec26a82cf052210fc5dc812b17d5031e5df839f17261314260802502663d4c0e4839311320edc20a80650c2e183c1678283051a05ec270843117b62e6411e80c682670edc1cf8b93177e01ee26084c50c2e17142dc860f059e138421a8290804b0c041cf8b93177e13042628065007e16e430785c3004a2df418f807b0392191431a823d02f602540ec813317e107662a381d882f704c4307817b0c7f0a3416741d985a6012c5c986170c7e1c8c34e834506b20c9418c8b9d03b2002c00b801f178a030c2708be508f60be231ac899098213142dc860f0b862f7c099c4d5059e0a34225407b8c1a160c2cb8aa6804b2efc1cf8065172600fc7a981c9073a0c7c5e98bd50d1e1c4c320809502ea00945e48bba804b2efc7a981c9073a01945c9831f17a600fc1cf8bd50d1e1c4c3208095026604dc0ba868d0e4218d409886170c1a183c1a08bb517ee01cc012807b068605b44434bd5972613045ea82d105a62fcc778c60d06af01c41ab4bd3847a08fc5e78bd300de030c5eecf2f01512f561ce8b93098a1054260803f060a0c8c2838bd4951716242bb8a8a977f0e7c1d78bbf073e0e9418f8aa782522ef2545c60f1e362a9a544c60d0c1e2a2c2bc8a88978b012c0544bb58c1a183c7a98bbb178a2ed42a38bdc97ef2edc5c18b7896fb01c4306835705ae004c1a9861516fa02a405d8e8697e70c8c18f8bf309aa2fc25fac43109c12f565ea84d517a52fbe30b83af098a13040548431018613825f6c3b31ea52f762838aa4873f0e7c0948bc097a305d45e04bc38a8a39ba1cfc39f17262f0c0948bc996fa2ef25e1c60d1d560c7c5dfc12917712df6038860d16f92ec61d08bb096fb0e840618bbf06ad1a0e30685750aee3c6c09a88b2873f2f0c2498bf50d062f7411e839f02fa019401f8b7d012a02cc5dd4b7d9786124c5fa868317ba08f45c9860f0c821c4c32d82cf05062fdc5e48bd08d072f0c2498bf5073e05f40328b7d17da1a0a5bec0ad17062df25e4c28d17de2e52341c03f0c1a183c0378683043e2f44008801f031e066411f8bc903ca2e5c1858f3c97ef00fc0f38f0a97db02845e1849317ea0e7c0be8065172600fc306860f0d06087c5e8818f033208fc5e4809503ca1904389865b039a0a0c1674bc397563d4c5e18bf707620c7c5f64bb18c1a2ec25f7c11517752f0e5d58bc2976301c41ab80130c1a01c45d88352978718345e18be7875a161a5e1c60d0b0e124c5f883b1063e2f9a5dfc0130151086e5fb8065071a086c5f0823b1e8d086e5fb83410262185c30a860d0c1e01bc10d8b8304822dfc1c2816d06ba20da5d8c3cd01512eae1d38f52973f187c7374b95972a2e7a5cec1f702522f0a5cdcbab176119163228bef072a2fd231ec63d01292e4e0c28b92972f3c440e74b93823606245cf8181171e2e4c5cac49317351c2e394870b0b592e4e053809f0c1a3aac1ab8b9905ae0c645cb439f873e3c1a0e8c62903a12e1e1198b858b3e093a38cc1990e311a4e0248187086a041a344c6890d252e0e035860d0c1e08c410d4b438c7e025244cc06f0d051c66306860f00de08bc10e411d823a1c623c2c3e1095e125a392c04b1e01082e033820a8d9f3bc406581708d07183430787848ccf1ca434141118e4a2e1408881e11e9e2d3c02981108c77199c367863a8d5b01ac05d82331e3918b631686ac8f0b067c10f47838f06280c06f88688f07037407088988e4b048c5d1411d823a2e4c0958b4c823b047408c8b528e332e745df811516d11b1639b86438e521b12159c71b0e31051632180948223183430782b30f0a185c3928ba302923d340c08f2d028a2e4c5c3800902e218343c18ef302222d4a392c1170c1a0acc3c1812302521ac40a48b85169e00b47aa46b1971e3d345c146818d821b6439e46718e521ac2159c2b30c1a090412589bf0afe3d5c4dc42b38c1a183c159824b15522a942bf8f56856717142dc82b30d021cd4338872502923d7414881490c1a07c4125857f03923d645a181b1166215dc59b4b4384aa175415f8b95022609da392c2b30d02)) (q (ReplayFast.packedGroup 6 0x129c0b64735805a1cd25c9c3e308191d5e11b8756804f34040138dc4971f2e3c05780b71a192e3e68080b11bb12e1e0f081e303d231a45c38cb0971b1b1c24a4b839a6e02bc66a4b7f87623a8a5bec25b1d512dee38d8d468ceb19d413b4b79809206140544b77830e04125b8c5650abd2dbe2ce861c96d708d430e4b698b3e0f5a5b3c4a50c392d9616580a886a706241a9465781ea03ec0668ea8804f009c32b4b5f8afa02a25aec18500923d4232bc2250cad2d6e16c82fc96b3002474542af8c660aba5abc3b30b092d4e16a8056969f0a3c14485cc969b158c2af467f875e015a32ec67f0cb900a61128028968f12942074b4587460f4a553c2d50862015a545c2d505f12a2674b81c2950f175c30e463b81ca06d4010417d80ce049469b8043025e046c6ed8d75030a032408281070d260a0c21c8ddd016a37540be862b0c75226600d81c68eaf0dec047473581563a2a332c18503ad18ee1cd814485b71b042d6407985aa0bf2014c029032601e431d820c85b30b6c16c85cc8caf064c13a820d036706cc32b86648e631b5c265472f805e3a2a394cc7902523722390c043172d0476021811c8e3700b47454713808a3d22386c39717411c262878ea683b301340ec4635809a18d2382c3351d4913ee2e884fa89fb174427e413980ca04e20e6c043039901f6031807c841b019c106407980c601e21a2c06906890c160228304839f010c0e7407f80c601fa376c3bd06c509de2ea827687f7174c1fd43f98ba60fe21fbc5d307ed083e033820e87eb174c1fa44ff8ba213fa27bc5d109ed13e62e884f88dc31c6c38646d98e361bb235fc71b0d7d1a5e38d86968d471c6c370468b8e521a8a325c7290c9519f6389867c8caf1c4c32b463d8e4218f2343c68b0d0d19e634586788cdf1a2c33746518d16194236bc6d90dad1b2e36c86ca8d831b6436046b78db21ada354c6d90d511a6e36c869a8c9f1b6432746f78e0a1bda377c7050ddd1a9e38286a68d331c1434c46e38e0a1b8a37dc7350e111bc639a86f08dd31cd4374467f8df619fa309c7310c251cb639786128e231cb430945ad8e2216b2387c70f0b591c2638485ac816b010c05a40b9817200ac789474b894e3b5a0d1c5f303451d0e0268e78869f01c41a7409380d6024a047c06b011d09fe2ed827e86a301c41a8435580e20d522adc60d0ab5077e02581de83b7012c0ed41dd8096077210fc06f043d085e0378216843301bc10c421d80de0872207c5d9081d157e306855e820b0124082410b8092042a086c04902190176023805c811b01ac046408b80d6022a048c06b012104260248108820f012408344118bb21042206c5d90819104e2ec84128abb18342ae45618c1a15822acc60d0ab109f62ed827c8503176c14046058bae1812304c5d70c11050e0368142828301b40a0414780da051a186c04d06190c3e026830e80ab0d0402a47198bb63a82184c2dd06111a3e0128b6a8d1b00945b44683804a2d9a336c02516c9196e0128b5e8c8b00945ae4641804a2d6a314c02516b116c60128b56872700945a9438d804a2d32188c025168d0c2e0128b44848f00945a7421b804a2dba0ebc0491e55074664481291b95063e276802082f7159430e41338e0a19b2080c1291b79031e063814f029a3352063cd0102a634da02cc00f003a0c2a02bc04d062101562e285b90266185c306860f00aa0b3c053805917063c8c0b682450b06072402b817b0221015e3078055059e029c30680591e4609142c181c9013e190400582410c2e2e0c0b6871903120614012810106861a3c544839300ae2e9c1438b8e80af04d402b4095804a2d341438b5880b30164088860f00aa0b3c0c28189172a124c08b8bc080b3183c02a82cf031206140b980a7013e3c14781860d012a031c015818f03a2160c1258058831f029c30684930b0e196a063c60f00aa0b3c053860d018e161c0e840c78c2e05b402a860f059e06240c286170c2a0d0c5ca849317822f5c32d8b7f050e2eac0a7838510e102560128b4d16b20a1c44c40559e5e025405f805500de3c8c32082410d19015e249834317ae2f2c0f1883680ab0254797861700ae05b4063811100aa2fb40e4817b0496063a0bdc17b0c1a04d434188b6831f02fc02e4055822201540f0824b03f608041c681c909262f5c5f08b7f17962ff411d82250a062f8a02ac61702da02fc79785b10b8a183402a827d1e9621a414f883e80af16e42e282911e5e015c05f802b1e4d031e2dc85c50522061479786170c2a05b40638b8d17da07240e88547179e2edc5bd8bdb029e141c3ab835306860e1444740c78c2e05b404a80bf0c1e3cbc30a80c717462ebc5d481d116ee2eac1c28bad09ba13241ae8a87111a08247a5898304820152063c0c703ae185c0b68493014218345f0865b0e862dfa063c1d7012a16e42e28291030a3cbc14180bf01520e2c063806909260d0c5eb8be10cb62dfc021823b1756053c0578f1f0436008c12340958b72171414881851e5e009430b8b4f16a62d6404a806f0e322e0c7918b5702da2d145458241048a090c0f1814f01522104080857507662dc204ac02516b2010c5a78b5302ea16e42e28291030a3cbc141806916b608ec3a58a8b00d602ec0c780a903920e2c322835317de04ac5af80950c523d22545c02516a62d3c30b86150c1a) (ReplayFast.packedGroup 6 0x1bb43f184a506ca1f620afc15f02b6208c1b9822a80c31cfc030836b09c20d4c26d436b893e1bb43f1422b8fc610342de8ed082bf057c1b987e310120dac205822b0f2a15b4174815b1046175c30e860d0b72206430484e71686143c27b83758d461bd21b9c06500d20dd4156422b86d6057c11587e30dda056c41185d700d2018c1c882bf0f9e183c30e846f06e50e46174815b10460e4422a8b6287230dac06d82ff8ba62e1c1fd422b80760ba406d873f00c2102c1798bdb10120bfc3d880e90042097c115866907221bc4306854c8457018c033822b0ca306a4754439182b6208c2eb86690de21c4a17fc06300ce06c4115866b1d8a1a8c13b85a909f9057e1b587d905fe102c174815b1046175c034806306ce1a8435586f10ca219bc4048b43103218341c880db00ca018c0338bdb02be08ac3aa81b117ad2f6e16382c30eaa2f5e07787b085ff3abc1b542f785ee003417f4bd58e222f46318859086e70dcc1be8d0e96f702f4047436b86d61f8c032806916f60ab25c3c6b70e592dee1b587e306eb0dd436386b302b62e1c41146ed82b6208c37687fd16f6128436387d90d660bac5c346ed80ca01a437682ac970f3acc5b1c7f116bb17cc76846ed8d8e1acc233845d87be0fd41bac2ef10110dae032806900c60dac252849f0fb21ff41b2c3b9176e1b24353836486d7103c2de815b1da2208a0adc15b0dda1f8c1b5845106ea103c1f184610fe10dd60ad86ed0fc60dac228806500d2129424f87d90ffa11745db87f10d920f8c3538374903f12c426646ed88da0dae404836b0e2e1a462ef8bac86eb01a4031841105d20d9a1b5c8090de61534379836b0d221834321806500d20dd43fe8b7b0c3a17645b1449d84ba0aea1bac64300ca01a45db436b8c860194034836b16f62edc3fe436b9012207c29186f30c861a2c36f815b0bbe17ec0348063093a1ff45e887e3170e104c20782e908a21bb427b86010fb2138c38e8b5d0c6214e41df858b0ae215641ba836b1a212f4e33886df09ee169c1fa449d9012207c29186430dbe056c032806917a21f8c5c38413081e0ba423d84f70fe2169c25a849c97a3190c032806905592f3e306861c979b097413e4bcb8ae218825e4c5f7089d2f061f18410977f39ac1154bbd8e222ed637b854e975f0f8c2074bad8a521802389cb5d0c3915365a1881882b7056c3fe80db0a9a2ebc5d68755058a0b043d887cf0bb6183c30e84a1093e2dec3ec87e30d8e0f7c359871307f12eb65d7854d02b61ff406d84a3177e1ec415e87cf0c1e18742ec8bac975f036c2e7806500d2018c5de454d82b61ff406d85cf00ca01a40318baf103e15343ca8bb5177b3b9439686c30c9e0ab40af8bbd0fc52ed616382c30eaa2efc3d8454d8c36177c032806900ce159c40c88090aea153429186f50df21bcc15986cb0dfe12642568bb4977f036c0778bad8fc611c45d64baf8b9e019403486910ad61be437b87950d961c4416382c3055a2eba5ddc5db0c392ee610982ba976b162c30083b708a213625d7c7550f6203bc3f1454d8aea1532342c6b30d09056e06d815b175e1f8a36dc6710966192e36984ca82b7056c5dc818b0ea9056e32580db00ca018c0ad86510db611cc268464b88e62ed43f185df1776180438b871f0dae192c7758bbc8c972ed43f1864b01b6019403184c902b7056c5decbb90ea92eee2948808977303bc15187b0976f12c424c4b8780ca01a45c34bb581b62ebe2348bad80ca01a41568bab87be2ea63638ba78d660fda5d2c6510c252e860dc8b7c973f03b42094b9988d20fdc06d8170971f16bc30e4b8787b6126a5c2c0ef04fd2e0e232860096f70194034849f16c70ab43f14b618426156a15ac25505692d762b2881910122d0e03480670c551cd607782808e530acc37a471385e22022348c06900ce158c40488190c57139c2a7449181de103a1c8c7950ace1872156c3df09350aae15c8ba48003010c3488bf90c563c3c00081ce83a3142c377870e82fb01ec1ab82d71d0d04062518170818f05fc068814080bf15b41c3405183fa2e12015c0bf00bd00a60e081c304be09f2013c02703a202fc6e5812316f5009e0148051005202ac0138c4b1b7a02bc5e68cf4804f00a40558729047606540808027005619b45b18b6118b202bc0968117181a2e1c6568c3b00d60124064818516ba0d4c0828107196632bc1418289051e10bc05a85cd0cb2138c331820f055a0aac2488b9e80571cd401440278476031c0e980ab00ba3a2c0f0802b17062e640578026820300a40808b9b18b202dc6554101971e02ac5e680c6805300a4080802902fa1ca20c7c4ef031d05f611d81e7025205f2106c20d07220e6c71c420d9c9e0e3c71d4145894a3bb2014c7290476065402180670052312c62c8175018e2e84061812d022e32b461d80c9030a1a4c0828107195e0a0c21c8c9f07362d0c0a286630c56083405a8713044207846598597049d2e8e253861c974305d411d81950086019c655812d022e32b461d80c90d2632bc1c884c9168618f43318653041e04d40c640c798b2048c6104029817e1ca438d80291b7a048c694402983a602fc11d8bcd018e2e640148d3d024637125ccccd502463402394cb990e512e7617082df0b992e6605f871b17312e6e05f871a973335140918dc8972f0e8c7514b9581f2))) (q (q (ReplayFast.packedGroup 6 0x361e39f804b00923eac195811b1f4e361a7d5c04b008e013463b8fa71f530c4c63a4fa78026001417e477f8e7e011c302877f1b36330618f831d1981366e0268049008e329408d8d9a9c2317cc3024cbb9c221cfc02680471f4e32ec18f8e449f0f0f741fa4e118e7e3e9c7688049009a111c2fa8e11066a106a708c7bf0636384270ac5f51f252da62f98b689b4f1f0c0e5880696d3013402483e308951f863f081cb0f791dce3b987bf03961fba3bfc0a5014617cc261441b809a01240238cbb1882106c652473f9b4e01340258049008e3e9c223873f1976310463f8ca5050e106c77087be8e7f369c7688da71f4e01240268447014a02642fa860b16d21dfc29b83d71f0e1cfc3e2477f8ee61da43bf83031c212da605280990096079c5b48e149f4f02940518b5d09853e7e08f8c2e9b4f3e7c6d34fa39a2a3e8c0918fa5822e304a7d1c0491a2a011c7d0cc2f0226305a68ac129024a046c68a4f9f814a028c2604f9b880e18726d3cf9b008e1a3c2eb80a50132369c1e98b671f3b029404c83d70ad20f4a6d3c049008e369a7cdc4850be61814052809916d23e326d3cda7023632da7c3c0a50132013402583d70b0a385472085071cad1cfe02580491f0d1b4639f86d09c23013402580491b360a1c70847318c4a1cc439e4f898bea18123d6c005002215b40e347939f123af23c5c7ad0f1606ac0d787929f333b1c1fa4f97848a070a7cac0f505011e7e3cf829505321d923cfc769053e1e7a7c9c04b0092096c1484f918f7a0bbc3e14f8d8092011c7c68f8f987a045c62d4f8d8252046c6bb4f8b9eae192a16dc5ed05b63a627c4c6bb0da13e1e70a82871b4d3e0e1ee8f831f0b3b1c75e4f8381c219aa7c0c20100b9073e0c8823f039d3dfe253840c9efb00c402d4f7b9d3e3a8a7bcc1a103b53dde1f482e50b993dd6066800b04be03ca7b9c5db1d093dc60b6810101963bba44ac3ad0aa60b941a847a58e221bdc2a4474d8e9a037407088948e9b219406f89fe8e8b1e943a280e10e991e9606f80dd0f491eb67b8877b03561eb27b8c1b1035a1d927b7c049020e00540544f1180ee0b1c7884f6d8c1e18727b5c5e10c013da61f185f70b993d9e1778f6589ce13da7b1c4a309b93d6e176852909ed1f3e25887cf0b4e16942a48f150c411f3e25887cf1e3d3d662ef86009eaf119c2928f5585de2f4a7a9c5a707e213f279ec2c71e793d2e30d8f4982da05ac019808e9e8f145427284f706c63d0635486e49e7b01dc1b4c7110d4e0da2795c5f708893c9e13080e904fd3c7e25884949e3b139c36e86f10a913c6e094812f09a13c460b0864d07f13c2e122853a9e0f15e42854f058a761812781c6a30e013c0635786bb08493bce050807100de16ec6ee4eed81be36da76bc2950f713abe2f784eb1cdd3a9e28a84f69b07360c1438de49d4b06b427f4d6781b60fda0e8c1cb03a133961dd858a99c3359c672835b19c1359e1ae835f1b2130b66b3812918593a861dc82eb1c592e1e5c38dbc9d0311fc5ae4e7f9cc6188a6ecc07100d6006400385651bb139e617884f69cd716b4727c6b707e938ee35b85ac9c7312a41c24ddd8abe15842b185849bb715c43114dd985fa0e1a33bc6e30ced3716035806d1b89375624f847b175d372e696814f19951e066e5877d0a261e026e5c51f0a56202a698cd31035606c43be4d318ece06b43d74cfb89ce13e2677c06f19de33ec0a781531a6133ee677806b00de333c0a68cfa9b93027c1674dc5894605b26dec46b0e9f0f7c1fb47478e8e037c06e87a68e8f1d1c070874e9b6f0f7422c83f69b2717c407f845901be109476383f68d7319e435c4b9580d60054003806d172a05a26a3c4ad092d351638886310b1534f638187109a6f1c4437184f69a4706b43504cef80d601bc0368cef1b6e055c6914d298dee152a688cf370c450abe15f82ae9a1f14a47734d0d87ae0e12680c4b1092d33d6035806d1967186c0b64caf8dc21ce2644c0a1012e0f5a625c3df174f2e9c3954c3b970e0fd25ffc19f0cbd2ff60cb81f10cbd2fe601b808e920f2464176890697ef15e45fac62f0e6e2fc2157c209055d06960d281a70b992fce2e681a705750e6636984cc85a70e641698507060908c605d8231011d2fc62f3862297df0ec41874bed8ac615625f5c22f0332085a399c7330e292f6e0248bda8923128c23d83e309212fa627384fc97cb02b4054806d05752f8e1ae835b19a12f86318871c97bf1b1424b4bdd8ac215941a74bdb809a111a5ebcd9d1b3e140c6c44b63866a0cac6c94b43807203e2411ceab089a15942ad481981ae3bba404cc450a8e30ea3fec03d0041082e0c9822504151fc60bf80d102191f8e21887d9875e0c3a0afc3a902bd1f3e365873d0d921bdc2ba85490f63168c3104795846e1d5605d808e8e7f398c3104713877e3ada376c3bd1d6d1aae1a984e08d43139427c466b87ba114c1fb46698dd21b722a6c4cd08bb1b5c39e43918d661ce21b9c49f0c390dae24f840c81f7032c0a040f781f6002407b43658aea188a0adc0cb02850186030815b1046019403483650ffa2edc365873d06d61f8c23e8f610fe10dae228806900ca2edc36386b308b90d960ad882300ca01a423f84810fe21f8c2f484b5055a1b2c39e86248457158c30e415f85ba3a8a030c06500d2018c03087fd02be) (ReplayFast.packedGroup 6 0x3ca23d2c4e70f49424e25084dc8a6b14d428e8932a12301c4730840d081e0b5c07380209c9715e4725508f8bd212d479d508d853a29fa805c071004203cc8054b9f894a0bd45cf508b8dea1a8c7b250898b9e17445125087814e0412842d063165941060099040a1070fa40105081803a003407c5041814a0d5a5ccc3df0952412c36386b3173140a61779040a02340a4808507f8be6111283ec6b305de0fe2285c1e30a1541ee25083c909b941e635b86e4a0b7416c501506f87be11a4825906f0d8d41de28c8f6aa0eb14bc3004ef98aee146477c43d9943212c41ec50738b560fda0aac3df0dea1be435986cb02a941c6291858c976b2ed47ac506f8d6609cc1fb506d88e2409a835d04b07be11a45d44155855a05541fb4f779eee0d5a834cba502c1419e27285111a6d2eae2338bab209541961df8edca0c739c482550618dfe162a82fc3bf0b15392e25a8e4aa0bb179c2bb8620a0b728143e789fca0b3090429d505789623b7a829d05315f541562bb8a269c970c0c72550538aee2bd2828c6050c1617cc242504f8aea15e45934af78aea15e457b504d85c600742eb860f0be6113c7bb8263020940562ba9014a0970f7c78f504987be3c7c2348ecd1eb1411e010826b0e130fac2e647058e121c12767c3df1d9e0ab2822c8dd20870a6c4e65041943228bc1ef8469207f3c7c767cecf07e90dd6273837509ed40f625a8b02a07703241484bb585de2f4c38b41d18ba6237c50f89cf07be13ac2f3857903a11b265da86c8856b0af415a437586ea153a81cc3030a1140de1778eb2a06b15d477c50339ec2283a818c5cf0ba6281a817c57717e140b614b8a66a0572cb414b8a6aa0530af41628886a04f18bc812c7171eb1408e43582c113cd1ca63948f6aa0431a8c1778be8a03f1c5c300501d8ba2404a80dc5251ecd3fc61df8bd49fdf3fbc7f85019852e295280bc5251175220e15e82c5110540562bc8a28a027139c5de501193ca0b044344f7189463dc231dc1bb0c753f062f38fc09e8f0bb47a34feb81821c6a7dec3b71fd50576160815c8c5b0c943164e479f7a391a3e7c5750f9d3da62ec8f689b270f746c9405181860142386c0450e19369e2548da69bb312846ec463f830a18fa3abc5110d4102f605e875683b302fc0ec500f8c1e06047994b6988fa2da2806c60f1b91402e16b8412a01313ac2a740618a060182803c3ab00f52a9e1d78aa6a00b03846db50038aea1632800c50f0c093ffe17684f69a471bfc2c645178a2e348a5eecbdd0ab53ff62e582909ff707c43924ff9817a02420c8c19103c607327fbc3b3031213027fac2f117d13fce16282c712b13fc668a8c3f022630927f7cd15023e049c6094fed8a4a146c2978b349fd70c7c71347099f461c227ddc2bb045e3ab2382cfa319721c1465e4fa39f763e8a7f4c9a705e2263a7f3c1990385060e0c180fa9ccb177c73286209fcb11a47734fe385760b3a7f0cfe11fc621140d7884e9fc706ac0d688649fc320bc41e81b110613f7e2518fb49fbb16ec2d985c10b8e07dc7edc1a10cbd3f6601b808a9faf116422f8fd588ca2baa7e9c0311d153e0605f8f809fa312a40b84fc380923f0c18c831f1b213f3e25284129f9b0c4c65b4fcb87be0fd276ecedd09a1135e26b861c9c4f389c19583311c85389e71083371c4d3f262538bae9f73004c002849f1f713f1e246848b1f8b12941f1841298b7315462d831318ad3f0e0248047186e3e661898c3c8c5b0c747cc43c18c5a0f027e0c5770a113efe2df844e86430c841968c909c8f391c71183391c4d391e19783311c8d3ef618c8325064638ca7ddc323063e0c947294fb989420be27dbcca7062a326a7dac56b0c393ece2048fa69f5b003c00285db0bb203e27d4c0550cd9377e655835f181d375e6ef831f1bad3e8e7d18335066e391a7d1ce3f0672390a7ccc317192936ee2ed8e7499ff166c2a04cf399e636ec0a98cfe99e7055c0a68cf29b4f15b40448388980b301460b8c01029e3052602cc05180e054c6234c0582ae05346024d9b836213fa3f2c013000a0bf4026804b00921f94408881d0fe60bbc1818d8d050e382a6c3cda70f81352613a84fa99770bbc1ee8f991d311dce27284f68edf0c7c1958fa71c151cfe39f804d0092011c00780050ede38543b980f91f4e1eec0928cbb0626044c61c4cbb8092011c0898c368f7701343dd87e1863e0cac6a447bb809a011c3cfcc1f062630723bfc049008e3e8a3b9ccbb0e7e0294051847d0986366c0248047063e0c4c6208c9902261024613476f99761cfc02680490ede1dcc18f832b024a046c68c84091b191dce65d876f0e7e01340258049008e1dcc63b8c33022630642048fa88ee732ec3b7847d0efe1cfc02680470fc20ee41df87731b0e1f1c3dd85370ad212943e283030cb62eec3cf4d8781fe361a3b9c7f30a6e1dca6c3ccbb08fa02940518049008e130c62047e1809a012402387c10fd203fc61c83030ff51dbe3bf8049008e004c0028d871f5a0bf43b787c10fba3ecc3fc476f8026001439f82fd0fc2012402383bf1f6a14dc3b4876f1f661dea7dac049008e1f943e388111f670bbc1438c369b4f0efc3e347e183c2004c00282fd0fc2369c024804705de3ec661b8faf822e31523f0c7e10edd3eb639f832b0026001417e811b009a01247d5c31f1b19)) (q (ReplayFast.packedGroup 6 0x1b747b34b998d861bc48704371942a27c450f84b1077215e472b422785de2f1a0d9c37109be01d412281b3044d137e1d090e28367424c1a0807b075a16840d98f631126215c33a88b08367143c2e98f63059242e426f82c30365089e1b8907b048a0dc403a834100f60d5404e83a1075a007400685a1011e143c1138f6310d9089e11384a309b203e4228816f1eb204c47664227844e211230fc4e7035e13e2156c3df1e550aa627583df0ba6190c379870b055a0aa480445ad8af2179c310445787be30ea1b8c0750ba60d04122837108ae2e6427383df0b5a412c24a90b105860b243d28ee514de187c12986fa8b5b139c365872d05860b244b682530bd616b25ccc9b7058641b222bc5d30682177c22b84e707be2e6481682c303a239bc295825304960b24478502d859239de14b896297a70b0c84e4bcb85e22f4a22bc159059240b21b8c34106e2287482584b10d960b2439e8ed913ad0dc67558341208a0dc48648b9910c6253c73b84a91eda16bc294862b08a2115c2228a089733412c25886cb0e7a3ba2315c4e71eb21c5c36f86f309f2088c31543718bbe0d044328a15209612c48248b990d96143c1b8873d17961682822c34100f60e841d685a10496143c164904920894086810872a83a30b0c0e84f2b85e242bc35a83f49bb70b0c8314bab8246133233ac2c306a105662e9906f20c501d612280750ba60d0485b80e3058a19d42fd82c902b241ec5d58ddb03621cac7728ec50d8609dc129904b14d5376e1a090de97572c7c1a08baa8ceb42dc16280e30ba63aac1a08ddb20f63cac0ac867505920a5c8598a729bb7174c86790850ba641ac0d8872b1d8a1a8c35982770b5216ac6ed84f8a19f433c59c50b78ba60d044aa90b7058e41ec7728a1921cb1b0c82550e3879201ea86fcbab135541ae83589aaa19f41ac58f42a9840a0aa20b0c07702c143061258932a04b1684125850f212a05560d788cc80eb05541228075058a038c81284a1079213642288c4b8ba6312a812c2c501c6174c1a090c10f4a15e48128341175626a2860c5d306823b94378820b17562c72858d04b135d41b62e99063164540960d882ef216107460d890948367114481341938ba641b20aac075058a038c0a585d300f60d5405383a1003e00740a1824504321cac35982bb0b6e3db425584df08a21d3a03ac34100ea06cc122819303a20b1c0aa820b12a507462e983410e561e943518571218216841b690ce832709140e8819303670d0412282c9036501d603a82ef0a5211b48124155858e1be40aa86cb08a2438c866c4a121990aa60988251057501d6122807503a30b1c4a8407580ea064e2e9834121bd01d60a582a9068201ec1aa80a707420eb400f801d0b42091412582190286143c16482bb04a201d426f81d108a2139c0c982f12155438e825894ea1bf1cac77286b30d86437a870c20b2096285a86fc14b07be412c50a84a107921364228874d07ed04ce099822c911f139c2e8894b13d60b1c44750c7840a18aa859c2c521653cae16280e31e56431a858c0e321622fa2854d0a90dc93a9e2b5895109ce09ec4a985490dea1a8c75350dd8966188286dca250a2a28aa86cc4eb0af240e261dc5d3187543562e990d50e59435e273850f09f2229436e86f1041541ce8398276a1ab1adc80250d38bea429a84ec5d308da4272868c0df07f5433e85f90caa19b0f2426c50cb8af228aa864c5d30e561a8c85ec5291ecd42ce03b90b2a15f139c37186a70dee3d941b190af0a91404e1db85710b413d06351900109f1223e85e872a86eb082c44743678b7e1812113c85d10ca0d44113852b049620c2113c85d10ca0bc4273837509ee089c7a0435185e2174c396872b20261aa43518367044a3fd20acc0e3058a174c1a88341218e19d403b872d0d520562859c5d305e242ca863c5d3131226cc4e082f10e5a1adc1fd83f908a20f6c1ee907f134119d656682c90ce93cae07182c50ba626244d982f10e5a0a5c35b896907f60fe4228845707b63cac4d050c5841626f2861cad3215b1c4437b820aa14f14dc3024f178ba606c484a82770b56376e2ff83f6841713ac2bc85488367174c78b84e703260bc40d982c7128a17ac13d820a8367139c396872b0f4a1aa4351857106c642b427b415985d60d9a03ad0a709ce064c1788075058e253c2ef81b308d20d8c0ac90ab076e1cdc2878ddb0b4101d62e980752025429e2e98f1792a20b1c5fb8a1e84173c5c31141b38d4a1a8c27b852b049622f20c9c5d312920b1c853407585e2139c2e9872d0e561e9435486a3047a0d9c7fa84f700ee01d40c9820b0a5606ca860c50f1ecd42fe2eb8f6ca17b1a8c7ad50bb88a2182a85cc297108d19d64c48a470362094c33a50b792aa0b1c85b4bbf80ee2efa85bc5d312aa28844fa82f1216b01dc859c72d0d520d9a858c6e50dce19e435b90b104ed3dae2898f6aa16316ac1fc50af8ae242b61db850f0b4142ae27b8e6d1eb142a635b83fa9e833d041b3502597a64092853c9f113e642962bc87a4a1470b942784f4787723d1a345c29710e10566345867102b142861ee8ba6a13f0bc47c3509d8a52409a1bac85d10ca0bc41ba415987f605641b3509b89663b7a1a8c2dd07520d42766cecd05593efe0c081851f7e0aea765cecb209542662588f3aa12f06040a1509589ce) (ReplayFast.packedGroup 6 0x1aa42588d031bfd0aa614a8a6a841715a454341338586214a086c0750552043424f848109be1362086c2a900ea3aac765807b06aa02741d083ad003e003417182d7205a043430d84a70b42023429b81c507420eb41a0820b06ea0d04099824507420eb42d0850f0ba207441a08ded0cea4092099d03102660b1411c82052039082e1b88e4b0962376c2ea8acb11562c2c162839e821b01d41548ecb00f602741aa800d05c60b5c745801f07420eb42ec8f6d0ad6071c1728eab1be20074053902d021a0d04125902904160dd656284b11bb60dd44f9420b881a11441058ded096241044c3837585da0dd2820c5d1058606c476f8d85022a31ba105c5d1041626a4495852d03a1082e2e885790f4a0b0c1055029a052175472584b11bb62b2c4d88b0b05860e7a725cb011c962c72447c2c30362223a105c20b13352b1650b820b141104ce2e88ac520620b1409987a50af226a2818c89f04162292562cabb04162b12814ca15143e40a450548c9836206bc464502d88fa41fa814c4b31bb50aa603a82a9116b127c26f84dc85530aa41a088b5143a12c4804cddb1455393e2538f6c916b091445a4be79d8a16a62d48276916b3b341548075116a0d5417184a7068240245f382c31c9e26f25f3c4e70baa1cac3888ee517ce1bdc3619029218a06c427e48b59d9a0aa48168341116a4022816c2c50586215a45ac5d50c5e1c448618be70e6e1bdc8628133116a12c42d650298b563c7a804cb231bda2cd2394c0330c5702ec045436d896a12c458442a99d9a0d54171800d003a007c03d83a10546410403a85d9068240241649029094e42447b6845105521ca42e7836d0c5614ac12588e0a05309141a08e4f12a6219c50b82c71e7312c479c501382c6104a805c2190575402624f8f632015213e16282c3109d3efe1dc84ca9e5739b43004f198b5613f2766c0751d9717642b484a51ed93a9e25a8b00911f1cac27ecec50d4609dc44784fc9d430a5453b46f5852a292a105c5e909ce15e410583030a2a1bd436c850886db15ac753895305d20db43944133858a1c4403b81b102652f9e8568b28977b0ba45f4488f85d2036c209436d88a2103203ac07506da280c164824b14aa0a4c48e436d848a2ef444780751d42183c2b48a8706da092c1a08be70b42143c30f4ea180ea223c5de85690bae395c42f824512960b1c4ff8a010ba20d048524bbd80ea0d045de82450682092c30f8ea115da14b448d4ea18baa082c37b8711058614544c8461f8baa3a8410586f50dee1a8c38882c30c3d3a862ea8aed03a2264a727c57904163c545f84bbd93fe280428a8bbc9be3175c30782630bea17325dec9ff13d6280410582ed2115223e03a90411d5601c41a0888f0ad237c42ea824520f6393c579899915d6139c1618bbd0e5a07443d282050d96143c2b88f1f1cbe16841ed8ae107423efc7614e4f97ce41040388e4f07420f345b24e4f8ad2091403a85a10a1e0b2414b8e4e8c3f264430f88c49be3223c03a83412062281c4ff824520f6252c4fe84730a5218ae3159026911f01d41a0807b0742223c7508af3048a266416185d51be13a861d0824506820b2444782970baa29444af8a530a260742681c3611a05393e2ea8a5103a2257a6f6c4b11bb5223e1228a0713fe223c42f8f6313fa12c46f64df18f4a37be2bc8af88e53082c28987289bdb28046edc20b1e2a16b25e3c2ef17333d9c563ce4f0dc9229e0d8898a8ceb0b1442841b385462ce203ac0750c3615a40d98f1900f50aa614e89ce836701d42b5856900f60d5400f800d038e0b5c1d08eab068206cc15682a90cea0bc435489ab11233d1c4dc46a9858606c46f68def063a3a7233ac5d31312376c56342a98ba626cc6ed8b1e836701d42b4807b075a15ac1d083410366174c35484e70592224433a83df0552259c4d482530bd63b2a448c2a90ba63b346ed8ac48d532f1c1ef82a913622c7416182eb08ce30ea0d9c3711732092c154852d11c105667378253148101d60ac84df036601d4755824520f60b247b1807b06aa21a442988ad11220eb400f800d05ae06c4178824b03b6071c6f68df11bca141c4594159836605642eb8075068209144538e5700f60e8435448a78ba6229c4348ddb10a51aa6755807b06aa0274053800d05ae092c78986a905de3a8425a84b1209a2c12750ce2d1c4a0c7c64c46a9963e2b342588ea086eb0ee471642ad944228644fa8f47144d056603a81b302b2137c1568f6311710ab626f82a31ec621a20acc1b3048a0d04156837502b22cb21bac375163e2f4c4d543758bbe412c258846920921b2c321850f0e7a1b4c310901309950ab68148a2082b3174c0ac8ddb138106ce0d980750682091435484df20f63d8c03d8355014e0eb400f801d0b42092c10c81430a1e3f8415d85bf1da2114479584e709f21b7437882ad06e93cae15488aa8d53175c30786a91cae3cac1b68a869e570d04795900917ce1682804c4e70a1e14dc7f090d709f2439436e4f2b8ba621944518ddb109d395e3078e748d53174c1a0807b06aa0e841d6801f001a16840e3850f1732395c27381d11d9a0bc427b86dd0dca1bc4354820b06c60ee44d44ecd8552261a72bcbc7055243044d88b1d03560ee42588dfe855315e42f382a90e6e188a5e3cac3159612c42f382a90e6e16b25ccc3711732)))) (q (q (q (ReplayFast.packedGroup 6 0x18c4800858c80a317cc2eb860f04ba1d2c8728ea904fa18140b180eb02ca3db40fe80510b36070c2b7824f003e027417e8f7707011336266889909620b2430788c705860a544b248c7941628844e783e11d7a1af436086430e7a3c7c86083431446454c4f8489985920974872827d026203bc258913b0c4a1cdc32190b30f0a2b62266c4bb177a33d46b184e705921fc426682c3113201d46c281af04de36bc12588c69b5f12c430885e907c2092c38588bf0d7a3af26c2c4b11b0a26041a18dfb049607026c2c4b1049607046c28dfb068603fc4ae489985921fc42eb856f1c9e2262266c2c90fe212c42668daf00ea092c72081ad129a252472589449c83235c75f8e40899b0b243f884b1099a01d412581c11bf63cfc1a189ec8a9b15343124f3f9b0a37ec1a180ff138d1fc63f88109003609ac8054cf5977a33d46b1c2c91ac60b0c79f4d63a0921b0439e903299eb2ef425d84b10e7e183c254820b0bae395c1648cf51f06358a702ccaf2181358e30784a90416226416484cd058615fc6b1829512d5358e25884a90aea38141398d6301da071c0cd81630f9d226616488991f0709c46d7d015226a12c431087370e721bcc35f9131044625348368944913312c416484cd058636bc2ba857f1c0a09cc6b18b43007222626d7c9a312d63e0c4cb44cd89620b2489a857f202a36bc31087370e7a1b7c36b8cfb0a1e182c228811709993afe46980ff11b533d63f8810b19ea3afc0538b64977b0b242eb825d21ca3aa413e81310352059407781631eda43245de856f0b364142864c4b11fae1cdc39c86430d7e42cc8644fd79ec23b645304bbd8c1e082c25887cf177a1cdc32190b31fad2ef67b08ed914c51f3e25887cf0aea0d0431390c30b1e1cdc1db86df177a0e028a9c4a9041545461a08380a29f44c478a86268f631ec42a55149836245228a6c62f0e6e3d828a5c5f30ba2129c23e8cb70c120ba4287912ea2930bb45f4514789620aec0988f3b0b4a125a8a1c4a7196d438e2e99142a19f11ac12e82ef21c6433a8a2c5d10c5e1cdc25885750c4d450e258862f0e6e189a8a0c46b1f15417e292905ea27f0b0c738513d8a4a0742368c6d1099939c67388784a27717a42f58a5ca273174489751378aea44c289ac5e90bd6272a899c4e71cdd44c6273854a97e7183c5f9900aa25f3a6c7b2512d852a29d2895c2ef1f9544a678185909f170efc7c5512785de433a892c3bf0a4a3d5c830512385de14941ef8b989a531c442738d28a24303fc2f883e1095e1e1488fc2e50849447617782c31875446e4fa90d71405446686b82951485445e4ff90d713e144562e8897f22270b0c0d88f419e821caa867d0cf21654446233910f85de0b0c22b510d8dca1a6c19f5101835a4402863c52d11893b3e1a182f11f963b3c35a81310dee431c15d510b87be44262338bc6a207183c80582bb0036440a883c6c30db944165ce8056a207007c1f681a4a12b174484a510185e23f2c87fd07909fd368e4e68a0901fe12d46d150fd82d605b401980f89e030f7478050fb82c609f287cc0a707a51a9e35389f6a1ef0a7452b50f581aa0422879c70709951e4e3c984caa1e31c042c64be197c21642087c10f099943be1f485cca1db0e8403d50eb89620f7c12e846921be1ce477450df8d66437a874c2e906fd438e09890e2a1bf437c1fb50e78dfa162a82dc9eb14060d0c82d50e584ba438e7568718a1c31b0c24b46db88ce1b6c75950df81b609f2325c4670c95435e17583b908ce3b547e550cf8d8e1acc7e55041a082257a383c6d70e0d340e1dc89bf12d226e425885eb1a05432652a8add07c212bc75e46e98dd21bf2862c5770b19430e37e8e630c4d43062ba85eb0c4142e614b8a7ea0ef0bac7594ac5958a2f8483b50b781c236f2325c2eb07723f2c33884b10c951a9e1ef834308ce0bac1dc83f506c61a9c35a50b387be125a733cac9213a399c5964d0187be3402858c52f1dcd42be7558444a15b119c53750a5852e23c284ec3df15d542468488a1d08ce281a848c473210f11b44fe508588da293a837cf611db22992686c06b00e2025c0508d0c9faf1e1456f4fd59faa119c23b8fd715c13f567ea846d20dd3f567ea8ad6a0ff01b400b900aa0df11545845049941e274c824906d87c23af2835c29d1399418e27585730a9541362f285e31395412e2f28ee6a09312bc50750458a5e146c51550418aea17ac75b503f84ba40c6077827ca05b0d0c4c3502988ee119450450258176093a80ec52f14593d1e09f900a9dbf1e144d24ecd84d209ac010416f80da01ac0b74e5f9d5601ec843844e9c9703fc720c3431b4538b617380209bff0a543e44df7852a29ba6f8c3430f9d37b62bc8bf09a0715dc75b4cb787c611f42064ac58aee14642c54abf8762015a4c3cee50d8612c478f85a51e7522d60d882c31d392246239852f204d1aa61ef903e8ceb12cc77544df86063f021cfc18b1dbd0dd61f1902c85cb1afc36342ad8a5e14a459b407580ea22d408682e51d9a0d0415642e5848a0b921b8ce2d1c820c6465b42e58baa3b341aa82d705c6003400f807b07420274755810d00ea0d0404781c705460dc4172902d06ea397c365872d058626cc448898886eb2afc5868f4716250dc659689ab163e40b40d88b05164a12d41818df685cb270459c8ad50362) (ReplayFast.packedGroup 6 0x23b2111c6510fe105960ac8165164626dc5798b390ba6088c128825d04c6289453b82c30bd60f7c4c38bc321c5088e0ac816515e6174c59c89b716460f7c1118a2505861cac4c390e30a8a2cbc1648a7684470b2453b8cb70d5e36f406d827f1d5a04c4362416582b21a9c4d78165143a06c41618b2d06a2088a353c16502b2088c2e886a712b22704273815907be12c45644b2f84a617ac3704ac9859225b412985eb195e3b623e7c6130cf2038413b46a7844605940ac85d10d4e28bc16184b10c5e1cdc1648ed915011a9e16486a702b2275c2588ed90e6e19c4235912a82cb09742ed822302b21f3c596909d0e3206a4756813102ca2cbc30f8ac91cce441c7fa416582b205945964cf58ad20e2265bc4b11cc63b623e7c2230962433a362c4b11a021b1476c422382b22bac4cc8223140e1f3c1618afd228a2bfc149824b123d088e0ac8aeb04461f3e1648a5884472bf44cc822321c9152e2ba90c11e2a152a111c1310bd612c412e85db0ba23b6479d87370c862edc1a18ab90952187c57f8575229e088c87d87ce977b29b414b8a1a971b0b246fb4b058a462aea580c3df21bd2aee2e889bf1a7929864af8297129526fe2c686ff0dbe1bcc67d8223226126d68459130933714ac3f849838ba2260c273913f1381260e73882c31dbe25b426686c68fe318047368cfa8c3f15a472b44fd8be203fc88f849684df41e45f4415984de05641648a6709fa2b8c81f861e89fb174c0ac826f0592299c58f89a707be13f450a82c304a63abc58e44fd82b209bc02890e509fa2c0230fc29514290aa673f86fc82b30b2413781590c3e0aa450c461f82b209bc02890e5160a13f6098889882b3174413784e702b213f430f82c903461fc44a789831fd2263c4b183df01c217ac12988c79c760fe23f8c5f309ce174488984e70ba227bc4fe89cd05e20f7c2f5846f1cd6094476744fd82b209bc30784a90416187c0d184fd1336231c3f881b10be6139c2e88f409337286c57486a785861a9a463c2c30fe30dd44fe46a783620d4230fc05102b113f64d6898f06eb0f7c0b243518ba240820b2c52505de11bc5cc415989ce174413782c90976187c0b2837500ea1a9c0ac899b14b6282455d81b10bd6094c1a1872b1cde0d441ed8ad7094e13f20acc4e70ba217a41f084b51ce605644f746a78d4e266c1618a088d4f0b2427385d1096a1a9c4f783430fe2368a353c3e10586260c4b18343099a2e321bac2c906e9059630f826f0bae0974872827d026203bc0b28f6d0ade166c305845111322aec7678ad68c3f09bc16484a90c1e082c463837586ea139c2e88ee51cc6423c52d8a09160e17ac1298575218239bc24787a486eb139c2e886a7129e282450d89b5096a15d411183750c3d1a9e161899b12c61a9c4d649b59412286c25a861f0e6e1b7c3ab8a16918f183c254820b059209bc12e90e51d5209f409881a901b603bc44c8a5b160e2b5c2f5857507be188c39b86df0ce233ec1fb850f217522662f483e1096a2f7c312474b80363d1a353c5e907c212d4353461f939a430450d46118d461d5a1bacf15226109be164837500a2187c1378a21052a29ca137c61f06ea014413782c90c1e068c30885d50e561acc31787370c1e12c481690b714a22ac486084a904162bc2308c4b10c21187e1ba826f0592187c3a585d105921cac35990b703460a5452a474b8ba217cc307914b0e561acc8a2902d216e139c88a84a90416192e14a8a568c3f17441ba805104de0b2430f84b113a617ac79d461f8ba20dd4028826f0c1e452c8a2902d1c22143c89782ef140a454c4f5437584de0b2430783751132192c2ea861f0c1e0b2413783751132192c2ea913b0962183c317902d0e6e18842ba914d157a454c587464b8962231a1bac26f0c960dd2389c3db09f9192e164864b0e260a5453047138ba24532325c5d10592183c8a2902d229a192c8a98295147d192e14a8a628c3f0b24317873709623f5a266c2530be21b821bac5d104de0b243078bbd09620dd48a9862f0d7a41242e8902d229a27b21bac2c9226a174431786bd0e6e188482485d10aea4534508426f8592183c266805104de12c430882c31366187c4da915306ea44644c8461f92ca12c486087370ce242dc0d189908c2328844e786111446454c1ba91168c2317ac2f985750c0a143c389426f899a17cc164864b0e9618441ba90a7058612c4137899521ae2622137c2c30c3e139c16180e104de36f435a86e31fea33ec29688c28c3f139c88a90c70686187a308c2c30be60b242eb856f1eda129c302850f0c22340c4c4474b8c960b0c26685f30592183c254820b0c0a068c28784b10c2226548a089be8c2312c4161910b0c211a9e1298e048c23265c1df904084df03841618611035e09bc45f83df1b7a17ac71d464b899a01442f982c919ea12c43538375214e446c325874b12950dd62f984a707c611f465b840f00760bec07382d506ea2ddc225464b87be192c884852d11ad1d2e46c89eb07720bb423a8d848d4f13340288cf509620b242eb856f1eda129c82d911b0d4e40543a54d858a5a014c8868ea49ac71a6c3724cf5899a014430784a9041612c467a8a2d16ba068c2288f8b140533d6028860f0952082c25885f3059218140d190150a1e1d2c8858a048e971d2c89289c88e9717cc2ba90c10e76)) (q (ReplayFast.packedGroup 6 0x13f452c44cd82b2128c80582bb02da002c118449982b2128c3078a870ade0b241258b1b0262126426683df0d4e0bbc7e586af0d86125c25684b51ec6268456889248d4f0f7c76786a7130244744f646a787be2ef2266c4cd123a280c1498a54899b133448a89fb05262932266c4b507c21a9c24b86c70d4613345f4894b035a2362353c3e1096a125c36384cd05da27aa24cc2c902b2128c3078a870ade2c6c09885d704fa3aa45b7859b01b606a47b18605095a177424c83df1752125a24ccbdf0d4e2ab417684988d4f0f8435387390c491a9e35186a696370564251860f150e41fc8058f4b0596004404e8ec295a30edc6c24899a0fe05642518ad111320f242b484dd0312131405283ab070a05641e485690496128c26e8189010214f4749489982b2128c44c8afd163212d41648d6715012266111889916362edc5704bc3a1c23b9244cc4b50bd2056425182c9178622642ba8d6715052f0e57f8a590aea03fc310c5e9178618826b3c3dd0be203fc27e842502621af40b586711acd393e2f485eb14c9392e0d481b11d52281a720c56907923a3c08683ab02f938ee2568f629bdb14942ba84b5162f430c2c64ad18c1e0564251820b0e960b245c6813115a22f7c1ef82ef07ea1abc3618497095a12d47b18b17076e14945e8c3df07ea2f4435a4bdf95ba2f7c52a4ad182b2128c307820b15a12e6626283c309c12e360ac84a321ca43f258ac1b322a12b461648ad107be448c1778b9907ea14543578b1514f6398c25a8ed895a32b442ee8af7113226345c68ade95a30b242eb910302622b4456f8a5717bf12d41f084fc977b12d437c4bb785de14945cc4b8d83a22b6a44cc4b515761884098873711320aea568c57515762e344c64abb8bd212d41f08bdf0c41266e04e84c4911f3cdc81747b18aea2e32266c4e70ba21a8c266895f229228f237cc4970d8e1acc895422387be0f8457041d18a2215cc55d41b387960f0c0544165894e103a0acc1d102ca056459182c9053a299a0b2c1d102ca088c51081590365088e81f81d102ca088c1648a72844705640e8816516722bbc8758297144105960e8822302ca098c12e85fe84470b24111816503a217fa111d031059205940e882230bff0a742fec2a3139d088e0e88165053a43ac528416583a205641118a2502ca098c0e881591d4105960e88159136e088c51282c30baa0594258902d0c5e1c447728ad10e6e1bdc3618ecb228e2cec10285750f61088e12e8bb683a30564111825d04c61be40e8902b143107462fe81d10df2088c12e8dec8bfb0a8c0e8c1590df2088c12e8a1d0b96074425389af04a2223a0e8c5fd03a205942ff82230bfa059437c82631ced17f60e881650df2088c12e908683a3059437c822304c609444cd8e7709ce17440d882c3052e074439687111dca1cac52785fd0d6e1b8c37d8ec51ea63c5a4cdc16509ce1be4111826304ba16dc12885d1129e27344fe85e507be2b247358bbd05e2187c4f746f993360a8c4cd86f90446098c0ac8e05852a2a024cdc6f9044609740ac899b145d26fe80c8a028df326fc23b86f9137d37ee46c8ddb84962812680d0071cbd260e1508982937f26fc0b2822304c609442e581591a0225b425885eb1bf6262c1a18ddb137937ee76589c31b5f15d41df85251d6d3406253888e937f088c12e815912b2059425889bf13f20d0c80449bf9d9628c48a285750a4a26fa5c6c5251575223e27385d1111d088e6d7822302b22e346804df78e6e1ce436f86a78d7e33ec3538be89b5f0a8c680c2231bee40c468082231b5e0b2414e8a6a9b5f36bc1118df79a0237b614e82c9139936be6d78d0104463aa40d48dfb19f61b747318ded1bed37ee2898df788e22b926d7cd010bbe3aa40d485290fe1368e25a87329a070bcc2094d01844605645db8a1c996f00f417d8caf803e070a5e1c68108492ede8188164965f16ac24b45ff8ba217fa596c8c50496265a582c29d12bd260e4b5824b117d088e111847713052b262ba8b0493370a744c3c2c913a5260e37c82229133081437991308e2706b44cd46f989621ccc34846cb8e720acc34845ff8bfe0742364c5291eb2153e38b86df2179152e27285131ed639b427c4223844605640b28713059217641f184a70ba212c42a786f90262152c0d882c30e561cb43658987092d152e25885d9138225b427385eb0a96189439b873b0c8618c45db83430a8e262c30f905f1385152e258854b13863b2c4c583430d922eda37cc5d105762fcc10285dd0c4a3cec39b82c30de627044de85792261153e2ec84b1145e275c2f588990262153c31287370e76190c3188bb70686151c4fc861f20be28c22a7ca2f09ce275c258854b0a9e28c437c8ecb0d9627e41a18bb6913328bc15d82052196453a389c2c902ca129c0ac82230ba22b24098889913062c6453289a509ce094c2f581b105861cac3898e6e913322645094ac98962174415d820520de1cdc39c86f30c5e153c16189c112da269427383e1165d153e51789d709ce153c2a58343159228c24c1c3e113052b2676589f8930f169c78c46c58ba21cdc39c87130e151a9e18b8422844740c40b290eb044512665f483430dba1b0c24c4545836a06ec010422382ca0b241118351853a2952111c16506a211dc2ef822286a30b24291852b06a2092c87b4351853a) (ReplayFast.packedGroup 6 0x5aa55cc5d517ed2ab618b8ca294c30b544c04a558522292e06a85cc93a739246608e548e1317dc38449bf842e157a4c1c0e50041260612f826100412576132895c92d310ec21785cc913311e444c495d84ce0082461c3a507a52266237847515d51fc62fb83eb04ce173238ac46708b627ea389c3e1096a3a62313c62717e212c459446a7811238e234ed0ad14b1187e1dd8e5a89fb17e42e6448f89462a1a066c0cd019e17321a1c0cb02d902b62b38bce80a30b24086847902b2128c086845109c20f2434e8713015a014427e8b4115fa2704517852505de22d2028c051068502b60ac84a3021a114426d871309c20f240c484ad07860f2c34e86a709fa02b412885b7091e395c1bd83df02da040409880db0c3d02b6056889902620f7c24b82ef0d8e1a8c80d898117d11a9e0ac84a3021a114438984e107921a74028846f0d4d1c4e0ac84a308a2136c0c48b988d8b11bc362449588de12520bec17d1d1d1b2e1e484e082fb05f41a38e94815b402c05682ba8d8b118c56e461f892e41f4363449588c62b821a1c46f15f909be25184e0821b0564251860f021a1764137861d068612542b782c9054605642ec84a30c1e230c23d904d16de3d8c25686cb0c4912561648159021a176434e847b068609bc151861f0a52413430087151cc61aec24a90350e263ba224ad04d13a604f450743438592183c0ac84a3021a176430e83430d8a15bc24a815909021fc248ecd911f5630da3f8c24b052a0a7c47d46c58592056434e84811c0a12046ff847b0bb2187c6e284a3059606cc7b184ad1c9e189439d86310d8a270c29290028d8b139c16181b10d8a16ac1298df714c90d0e3078159094604342ec861d04de1fc42b788c305920d0a461c1590946183c24acb6f09c10d0e0ac810d04de1fc423d8481145e284c4eb89f905cb17c41f08343096a04f417284948fe31fc434ec60f02b2128c2ec861d09c2136c1bc8189081a0f8c34e47f18bb2187c0ac847b0902284c5188ded145d11162258b7708891d2e2738f5a8e2712d450846f9878e1312364c4a30c391a762518b99093502b600880ac8d230de4270454f937a06c451544cd86fa040224dc4a309b50d8e2df8ed086a30b54186426fa07e0432135c515167d0436164826f021a09ac4df82ef0d2109be137810d04d6176c164824b0c3e0d4414e8969148e23dc295910086a30b241258a5505362472137c2c9021a09ac13783510d3a26fa1a8d0b9145909be086815904d6128c30785db04ba2eec2b785df06a20f7c86f86c704de036c1fb86b70e3e1804291908c84df128c0b581710262351c3a5413d896a0d8a086c4e704d6174408682510b6e0974131813d0c3e09bc24d85df07be39ac178895d052e252224dc61f09ce17441ef849b0586177c737449b87be139c2e885df0e2639ac17886c884df09742c48263099a252c1508b2c827b0434131825d04a209ac13783df09ce17442ef86f8821b09ac09e849b0b120b242a78a61021a260c4a2410d852e0a6c767810d0d93092c46b410d8bbe05646e284a30ad20f247208f63021a02040c486010a1e092c3b28e928a9f1b24266c5df0e26133412588ec899b162414b8dfa893704f413582c904de126c1ef84cd052e2edc4b5449b859209bc24d8ac917a6275224dc5e50a9e2eb2137ca610936295c13789c889370a5c5648a0484df06c429185df0fe104f613585db059204f430f824b093609bc767895d0536230a137c24b0bb6187c767829d04de23aa24dc24b0592126c4af829b1189126e12582c9053a23b4137c5df0e2504f60ac84a30c1e2eec135856f14960b240ac8dc509460a741ef8bb70f8e2c043638ea903523ab413e826f026204f40b182e9162a126a525c2c9160a0b2414e8ac914ad268617886919f961adc38f8690821b15a438b87330ce212b47e5810d21d124962ef8d0e8f4b1514754469d8a462ed21b1c3e11d7509ae1358362891f17444cc8afd140e296457f82c309ce1a742ba85d10c5e1e9439b848f21811d2e251861d06f63d8a37cc2ef1cd519460298c6c84d709ac15b8b8c899b2edc4ab44998ae640e21b1c5d102b2128c307907f0932194427e83630e9620a456a82f11f961acc49284cd0df226842ed8a2e924b27042b78bbb0e560b0c517474b86c6126432884fd1d9e262c177826f035206c475489f8899b0f1c266813d1d851a962b7861c86c7126432884fd02b21d2c4cc8afd15720d0c49283b705da0d8c35286a31c962fa2492cab915fa0d0c2518f6309c212dc349807b05ee0bb46e681171b1d194624c84fd0ca2249457e89c1221e28ba4d0c2c91c0924963288159113224941e483df05de2edc1378981938606c4518492582b21d2c2518f63095a43f40989126913317440ac8999140e22641e4913d15fd22663f3815920fe3d8c25b81891d861a9a328c5db0c3e194457e8b410df20edc29282ef17a11ec637184fe8ca3176c30f86a702b2176c1ef84a30c1e2eec37c837b1fa2036c1fb86b50dc60bbc3288be88df30f7c0ac84a31ec61384256842b08662fcc09886f88e731b7c83046a78d4e2662137c26f1f951a9e3d88afe89fb3a040ac44999132126427e86a716322b541ee82f1096a0fd435786c3092e04c426646a782b2128c1648ecf1582292c25a8d6689fb226424c8ae1099a04c411184b50592))) (q (q (ReplayFast.packedGroup 6 0x6ac4944c21854223b260fc59f0a81306e2728d36982b2274070886c982703845154215842608540e14bbd894a2f6a5d1c5d917450b8e1718356954f1764148818514aa3da4083479d857e2ef2384cc6b064637ca24cc7090041011689484fe8083146c24c403f807e01040228c388287128c0a146939baa127c23d865580761032329cf8707ba3b222c1c3b30b05192625384128c7f14442bb85e71d6d18f60ab814d19d918de1d1830e8a6314dc305452b8a56054c0a68cfc8a5733c40ab8db8840f081c669418d831a333228fcd25029e34ca103cd35029e349a0c6cd21029e34ba0c1c183031a081c49b85191265088611089cf03562592110c1af035a2512103c5130a4624f20c6c51f0a5614c45994183830624e42928942830714cc2968b3a818b205c3ce81b10f7101fe720807f0812031409cc117025204b461f41198bb20dca08ac01b01e503f600c82fa818b01fc720849f08121384062849f0812138426d83a50bb23922062c60f097e18fc7d4407f824604a424f8e410306375408a84e109ba131c03f80fd182501fe6118aa7183e0e3c02280af00c62e647278693182a0b2400d8009003a03140ba818d0caa194c32486370c7a04e408c8e5500fd04661108207183503f672080fd1c9504567208dd5022a04c472d41159c82375408a81291842135472f81189843309c25f8c208233309408c8c129843124c6104e5f9baa127c26a8187081e0f9c0834115822a01240c28107002a002400e81b305f506960d282169c9318741bc8e6a8307397c724818306f2185424f840909b60e942ec8e6b96de030c1ea4183893e39040a78e5f0812136c0a585d91eda060c123861c9cbf39046ea8e5e9ccf026c05383d49a330c7c68c4e49893e1384204847b1c82397a695c0091c9130566938d2b063e305272fc157029e396e0948e4b1732305260dc217183539561ac82fa9c9f061c0854d138246392a08acd13022a3052725cd151f49392600e82fa9c8302fc7e940c1818201720cfc19f03b52e660688b989c7300b407c4b598216042404d8b589c0b07043918dff84b600e413e4dfb818607d47894d8b819204226c4c18502150d9e1b38ea89a5303bc3934c198b9616fc2244bdb8c1a159454347398aea1ce467d4bd78b163c0c27b465d8cba0a9a5b3c58d0dfe1b7c7ff48a988f21802451c8a3107515f62be855a914b1bbc39d48a39146229412588a8914b229437ec5110aee163437e88039cc640ba400d02f1e6a1d5a3fdc5750bbe0d9677d83648ff33a5485747e9807a2c523eec5d11a511f360c582c11db9069e7908217034e15623e0c6710d291eae2b48b668e1f1c3c39f441b8e1e106a3d4c3bf1f19106e20d873f0915106e387873f0f521c3c05280a309860f6c024841b08be046c6d547a98f520a8c3fa42b58ab6081415a4785826a1e123bbc255057a0ac2399c3191c5d1c3e25883da8a9737fc3db441f89621cca20cc5f71f250f6e20c87e9083e1f042fb8f930f560f6c1518802884312b4660441f87b60a7440144198ff6012c6fd8777008e107c10181a908420f6c40187f909ca144c27c86dd0dc6398c38e8ee908323daa230c5c90b760a4220fc54b0f8211843d5841f05921f32230c54b0f82143c1ed880316fa06a43fc84e509f21b8c38e84611ed5107e287842107b6200c2f185cf04aa1fe423084e51ed6330438b841f0e151bee12a86fa8a9703fc210c42108a20f6c401829d05461f043d58b7d03521fe42a587fa884310541ed8803014a028c0248465098612d46d543db8e1e1cfc256804d00960124023800f000a200421087e90be62da45ed844f0fba11441ed85cb0226046c60c83f701f21ad475486050dc606a43fc850f0d421fea400c70f009a012c0248047186636241928e051b151086387873f009a012c0238421023631da387c73f095a37ec3bb804d009601245eb8e390f8238542fa90d31f121eac14888010a1e17542e582510ff61fe45e484e50fd217b4181841f0e1e1bbc7e04e39850e2f5e6fd8777014a02640268049008e2f5c29b83d71c0a365c61c832b024a0cd46c68d191f663662702cdfb0eee14dc052809907ae1fec00980051f860c0c17e8b690fd12f5e39f8dfb0eee0294026804b0092011c7c487c1040606a43fc85eb0ba20a14302824b0be61fec40085850fd213943ab8bd7083a3c926fdcdfb05321f026fdc2a51006385414f87aa96c3159c5b046098be61822106c4ad04190e0e2ea908887030e0c30d83809bef17443174ded848602a26e6c0df174d361601d8eb101e9182623f86089707178c5c14d6783723aa224bc135092d351e130827c9a1f0b04317464d87be037c1fb864d02b933063998f5897e70a8c15288d897e312c476c4aad9c8e325c5568cbc9593040c2258ac108911c264ae87088d3b2b2434e4b4382e205b40658b4297d300ec07c43d3813202941e94bdf87d20b9a5e9c5f721dd2f467e589fc979f12cc7714bbd841208a20dfc039037d2ed6029833c975b01b403782ba962b01c458a46cf8c3a1b3c0b64ba9813643e25ccc17f020d2e360cc821c96ef0a64596c29f13ad2c6e0bf80d102092c660c08eee962b0b5c010497385860af44b9420d872e0832582c01b1e592c062098ad58b9609f2568c291030a041a564c4732109266e04d899a95830ebc751413b8276) (ReplayFast.packedGroup 6 0x8ae306822a843f0bd47e741fb9bfe2df20fac49f09c107b600e800d01e507660ec80df01c221aa0ecc89b01ba28120e7c8bb01ba28c20d0c1a11a36049461e41a18226046c6114195832a35ec08d8c5e832b04a408b8c4082f335e41958ca2827314442728bd6817f10c41d780be826f04e462e411d858e42d206cc2c7177d035615f89de81a314a427f40bf8312130a05bc5670426157a05ac56d0d4d02ce0c0816880cb10bc21d81a080c315fc2c283ad0abd010e1ea80591d09000600081ec805f38147fd4003809a02a400c8ea28003019466b8f8119ba000405f8cd2800300047c08cdd000602741d18cd719023342001cf8119ba1e042cb40019f0233743c084f5008602dc66b863509ea3e0466e87811c4e334c0f081fb199607d466684f51f0233743c08047008602dc66b800319be140c0e786610d1200041d083a519aa336c169870d082a00ba021c1f5199a3e0466e8047008602cc11f8cd719be076405a40439f0233743c084f5008e010c66f800303b202d466b40439f0233743c084f51c4e0e2c0fa8ccd008607ec66581e11992140c0e7864700c23c3c0bc8cdb074a37cc1d78cd7178a3362030ccdd00c2333205fc6b11bd5019666487fd1f02337403280b5863a334a055c0bf00b90196664800109ea041c21c812d19b101661ea84a107ad013e2408538805f041c662400381863d42000ccc90ffa087c000805919a5000605a8cdf071e005400784f5043e02a4055804f199a03446638065005e141c1ce8cc902ea0474000872119b6000c25a8304816b0e3c00a800f09ea087c05480ab009e333402180d1198e019406a80d3005e00745ba8b73072a150c14780d90b9a15546898ccf0506065405a86590c8e198c7878137041d0a3e10f8b7316ea13d406880d301aa0e541478cd5198e124c66d84411c810a3e2a98557051e17321cac21f0b0d0476032811d050637721c7c01509ea087c0278ccd1c4e0e3a147c28f1fc50e3e0f38c00843f00241c783a90742334c66b809d043d0e3e0688cc7013a002466a849319b60ebc1d28cd319ae087e18f8e4a81b32dd45b980d919b60e6c1cb8cd319aa2afc1d8844281b313d45ba8b7301b2334c1c78cd7043e0e5466a421f8b0a0f341e788950b9a110426140d9887e2afa027c28d01b100be027801b0cbe13d401740d98036077a017c1f703ea3374600802f066e335a027c00f002a006c27a8ccd047e08ec66f8ccf043e036410c804f0b010366666823b199e395415c801d002a003c0048ecd043e08fc66f801b16ea2dcc2aa8dfb19b639041f59047088203626fdcccd0476333c11f8cdf0aae33546fd8e55999a13d400a821f001e02a411d8ccf0036090c10b421f999a08ec667823f19be006c27a8b7516e63954167821f04ce33242aa8a55051e1ff272ac23f19be0eb466a83b319b608ec6678dfb8572124c66340b3847e337c27a83a701650ec61d6855306ad07661d884f51c4e001c3c081d919b92f1618d8cd28b2f13d471340b7816e33220ccc199045e086227accc9030a1ff2192c59707ad0a2e053809b07ad07b672f8c00833f127c209402f8f020a2c667850f0c6a334c0178325180100be0fa819f005e07b2145c23d19be030c1d38bc483db3954662402f83ea3bd466e828b1bf600bc66584f504fe07b446f8f89054624e272fc1291991396e1d885809cab045c6644e4f801a3a2a668c32919a1392e7458c009497034c5254e4183121312713c047017e02a23fec117198902ce11d80b3199d0b6616c87fc9be705cc0bb8175198a331c21a80d1020d37ae18b8cd085c70eac1714ddd830a042c08284350012336418d832319ae39f46004dcb8ad23d2a6bccd79192e0c7c7154d7986260c6465a4b919d521c9c5a8c03901e9189e31185df0c4d2d2e5a58b5102362e425a5c129022e2d2a216c437085a173262ecdcb18ba046c6bc4dcb825e3e7a221c4430b9936ce6d9884b01c221126d9c0dd01be252a6b8c4a906fd356e094811b1ae12f8e5f18d4c86bf36cc6ad835f19ad36ce1b0835b19a916de2d785b7052132060188f1298c732046f581ef18c532060f581ed190134b60c082ba912f225c07088669a2b27344b181b114cd344e2e485551fc5035e06b81408f47182c2b1860d0f46384425d439187223f2a677cd151a263e823d1c4d3150d1e4618f8313193505be077816e8f1b1e443d182bf0f1905be253816e974b01c40378b4c904b0ef42684781904a14a441287810a5e204a3ccc3df01be0fda3aec06b00da05a43ae879919dd1e0612587808f230af416187908f031e04412415d974a057267cc56d1ce9127624e8dc8904b33e44128cf91c81347e28783251c4d33de6e58d1e82a733dc6d981531a5912f6050809f090211f425e4cf9813e143c7c48df299e714146544bad82a633e2103ccf3040d13d666584f519a1098e1318bac9013202461a4c73814201c40378ddc904f31cc2a38c828fa70f8c23d844a893b01bc036849c8f331e6441382090fa51f2e76b87ca9c83145440b4df380de01b430285bf1fc5315e08b8c569b7315ac5434d2f9e563d92693c213047202ec0464b678a4a2d9a5ffcbff1fba156a690c2c70c5d33c66788a0699fb0d242ac4b6d824a01745b64cf185e227e2676c9c905362362612c2a12085269e46e8a15035a253a464c8c9134e)) (q (ReplayFast.packedGroup 6 0x28640888a2d077a12c41e890d71ca211f450143cf80ea28640888a2d077a0f3c38f86d71ded0f3e08883ce912b04445169055112a179c513489580ea28640c5843e8c4b044444b8a2c879f28b42ef90748223288449b8895022228bc6fb83ce822318944348075143204440c588e3214e17cc4aa8a0e8223044414c898692ab174444a807521362862088ca27112a04442cc89f48223279408889551405044631281110415255603a8a190c4a21a40c5864c920f0ee44d04625912a1894507824512aa241c51785f3214e238c510852d035a3a74530c2e905de450c5014625912a01d450c86251ec1225603a8245112926867ff82ed221924de03a8475143118fe03a8e85112907d603a81f5082a12ea1e7c717079d189649b873683eb18940fa8a0f1c22241c517462583ea289c31f8a2f1442139429b88e30a1e189439b873d0dbe1b5c28b8fff12aa27d42b585d700ea28640c484751dd621a404484a90d9d18fe2fd852f849614f20faca21145a289c03a8a19077e18fa03ac0750a5e28bc0fa84ad1d023b4450784510902280c5108cbb144d24de6fb8a2080eb14bc51785f3141e07d42568075145a289c28d83030e42288245dc5d3174d1ece240840e8c47194c81b452f88f201d4516852f03ea12b403a862314591aae25186aa8c474154732446d826a2f0a0fac1f500ea28b43d9846d08a2188c51788a997c23d623d9c0750f66188e23681f50902280c03a8a2d14420bbc09c8a268b1f188c75a858e9137174c6e648978a36289a236c075093621a426d849f140603dc06f846f08d91ed60f682fa8f67407451746cb8ada3db2236ca2d144e15fc2bb8d6083eb0edc0fa909313e907d603a83bb145901d63da81f500ea28bc365846d0c36226c4348a0301ee037c3d9446d8d9621a403a8a2f0bae183c23689f506e6280c07b80df05d611bc7e586af0d76225c23f8a0f0bd204f44c3489793ea280c17588968f6b1b2c03a8a2f13ca07d43da849f1137120426d47b590d201d4517846d13ea280c07b80df05d611bc1fd86af0d861ed4507847f112f0bdc6a747b590d20f7424b47b388da27d4088886900ea28bc2eb81f51f6a255403b80011ff21372365c075145e11b44fa81f509463d8c12584db076e238c228847f0902014c5078a0305d641dc35a8699067e14b4510469b9d8e109a2ccc5d10a2a139474d8ffe88db11b403a8a2e88db07d41e484a10ad23d8c0888a8680eb01d424f84a1140627d4236859880eb11e4365869b0b9e3d64159872b10d20b1c808807512a91a6e0fa8a2109b614a4228869a8df3173c813469b9eb21c7434c889b03ea3d8c510907b076e27d417689a1067e280c01281188ca741e427b43cf9442177c29488a880eb183c2b580750232280a03ac1f500ea15ac3658f590e2e19c41e789f509420f241bf82e91f950f3e1758fca822321a4307900f022204d44f241f583ea0f244fa83cf14061a6c3298a2f0b33268451043cf83120f3c37c81f4879f176434d81f509aa0f3c2cc83e30d263a2c34683728d37194c23c8a2e83eb1a6c2288653145e11b40fa8a028d3716643d985a10a1e194c5178f590e2e1b7c5108a2709ca13dc177869b14051ece1d98e410f661ed425c8ec28d37127c3298a2f0b3212b434d85a10ae213842288e650d9714a4510469b83ea143c2288653084228ba329ce81141e194c2408a0307ba11442568a271d321af433890371441194e5108a0f0ca627d425086ca8ca7289c181851509ca0bb47ff86e50d36182c29b88e308c62ed22ccc4ad0c3615a451089f50b32283c2f4889b145e225c17684510902280c3298303144d226e2b489f5144222ec44d4907854a092c47148bb88a20bb429490ab09ca289a44dc61b112f16742704599944217442b589550ad227d430d84b905da1664517889709c20edc1e78f3d10d20e3c44d8a0308da268244dca21175e032c23c810d1ddd225e228847b1342280a2ccc61b0c1211fc2cc84e082f305e471f489592aa0afc16389e502b221a233bc4f90cee1a9a3fec7fd167e15e45a047fd8aea15dc59e4325874e0c923e7c4eb1e0d1c86272905d114a3f02154c2a90b1504e62bb81388e1b11d4237846315ad1b46252840c8aaf10242ab46b18076102475880f88d4f095415e82768d133f6c148436386c63aa2339c4810c15125e25a84968c8f159472b45a983621b7c33985a909f116ae2ea846b01c216ac2ea87ce8b5716ac5d3443b831e2d321cdc43b0735190e1d981890c8605b403686471d862d5a333c2ef05da2ada330c0ed081238b2323c64302e2190c7d683b316ae08ac2c3464389463fda2c9c5930c3918d622d8bce85631cdc3338643165e0ac22d7c04d14c1165e2cb835d992a0d74649459783d6079c6f2455399c2363a2a1c5430aa624322abc03b21020bf22aac00b003603d22a9c2eb120d150e17789068a0f225c06f80dd140113d60b6803302d5130e1049062819f033c84144438ace2a1a0aec2c102b911065ce830c887f12c436843b18a360ec221dc1e918c50ec62928932875314542908936873b3fb413585290a3a2cca135cfed04d62cea1cdcc6303ce078c63843978b5e16e4742426b9fda09aa068c0d10a523caa1cac01f042d0e3e2b58dca85eb006c00481c28473159c109823885a70ef42c5420b894a082a147c5691cd1) (ReplayFast.packedGroup 6 0x119416390b0844f003c00280f5002609043cd875f0fea1f2416382270be203fc009824b014a0264026804b0092011c09b8409156e15ac58c83d509aa04a43ad8195186630e45a48829102a107414291328027004c3c487530a32012402384c108322a7228cc0130f12012402384c1053a1da45be8419026e2f1424f84888a27092c289876f0a32144e289852310391dbe12588108ecb1f943e344c1802613043c443d39e5e3e740a283d28eb73cbc3abc56509422eea3a9c29d0ed11d463ad87510eae1d4a2b5c04d0092011c7e1891d100e365a260c2a30ec9120e1ed8f2f0092011c0d083bf077220ac3d587da844f01240238a9c838b348438b4151895a2d020a1c04d008e1eec6aa8d4d0632308a009c1e102a2004c2cf877a8027050c00983db054a013402581c507721f6c252822703ce1dba113c01307b60a940a181c507721f6c25287e708ce012c0238227091a31f2113c01307b60a940a181c507721f6c25287e708ce012402381e3044e31b46188483050e13043e4422782a209140f080050022070a0e2c151048a07840258047000a00440e28c7b03c6070c63541c583c2012c002801103d6079c0e18de682a3004c1ed82a503c2029404c804b07ae20ac1df853302a2079c2a08e1682a30a94415853300260f6c1df81e1013202941eb80470a8232e20a1c1e11e5e012c02380050022050c5dd8cff177e0e6a0a1c2a503c23cbc02580470f6e2dd4149839b0f9233fc5d34013802607141528013105614cc5eb875f014a028c04c800f0286127c7dc84a100b21f9c3ed85d307760bac5ea8dcf02a236fa009c2a517ae1d7c04c80050026127c7dc84a10fce1f6c0468227048a1e6a113c2eb0ba6011c16380771e7a115c19a8c0880270a940f08f2f0026001440a856b0ef633fc1228119177618743f382fd0f16089a5ebc2a503c23cbc00980050022128c0e282450f3620540e1877b035a33fc08c861d0fce0bf411341c583c2012c0238005002215041cd8bc50389130605280a309822d025e7c0ef170a172c3244bc981de2e142e5840e8ad73cbc002801116ea15ac0e14bc59e5e00140088bbf17752f0e0f581e71bd12efe11a81c288db0b042364bb5845605625d7c56917752e9e2db861c8f1707843c54b75800a00440e245b7809601242db49b58aee20823b6cf2f0bae092c147876c8ef7012c023800500223e5c1cd476d85321db4009800505f61dec1768ab6901b092c00280111f2d1f1610489b48f7b1ef43e24807865630e22b9c04d0092201c40683030ae6367a311c2ef09ca188a5b9c4ab0c392da607786488a3314644034b41809a012c024831517912b560778ad50c912cfe2e990a0967b139418184f70cd23f023dec3030f791f0e6c38f8c8f7b1f0c0268049008e004c00282fd0f7a0bbc648811b1b192ce62408b6908352cbe797800f000a123c07a4b19809a01240238c2f15af0c646b94ab78092011c559cd5b1f6115ae2b58bba9557127c26c4a9d891604da546c5730b152986272851109ed21562e89066909f213c4a882c710c9179642a82c512ad178e2f185e50f7d24fe2c2855a8e671ccc290852d16691cce49c8515127d0c7618e8cb90e66390a510ce0903ce32324d3c1a50abd0c767de831d194d23261dc83bf15190cf6272852d067915262a4858a913f23244d3414d829a33da156c4b5113d055e2928aaa82a70ab459c8525168105360a98157029a33aa4b8c4b114411e76337879c80d30af44b8406380ce018c0348d068d333984209449997a612622a9cce10aa6338c1b08da0867b1b8c34c86ef09f60cf40f2850c875b02dc1d68b6094ab28743538a9c945f0a8c5114a2da09e2caa15bc06f1d21035e0c082b701ad289e55982ef1595288625a8a088a930d6c2a44a199c6e38742a38e2890930af44244a0f941e11642388a64941f29342328a58940725b414a895893eb2c640b449e581860f5a4dfc5d520d1261e17890a91cf1255600e8ef0870b0e147ec837e8f83115475987c1067524de28a84e51ffd03f600380fc91c70f8c1b540af982a037c06e8a0680fb02bc03e48979c6a374c2648e3086d3055c1b440c19ebe3df406083888d730fec35c86a6912b0a8c50a4889a0460af4162888890d30b1416089dc8f9f034c084442387c212d421147ab8bb21eaa323c5e70f9d044632381108e43144439043a98a360ea23c8c5e921b90c7618e87908f67127c3d9443f8b6610fa192c0c306490e5e2508396888718342214693894a340a31fc3e30d2505fe0bf8f0c84cf099c52a46258ac626fa09ec5e90279125623c84948a6b14a429a42df85aa0b7c209444180723b6a191c1fd0a750c562de8ffc82f305e46bc832306360c5464a417982f211041978327194111067108335192105e60bc8e22887f16ec2e485c108810f661db8590879f358c72e41f589661cc2090c56b174504460ac80758ada395a012c07514320094507845b004a283c1f08075143217a42598111145a289c2bb8621022e10fa012c937004a28bc0888a2d0bbe01d41ec40258c4a225443481f50346280c0128a611441009603a8a19022228b41df85d709520f3c34a86d3067e134401281210c7e0bfa1e7c07514323d5c51041f593ea189403a8a19022228b41de83cf095a07d426585a30da61b7c7ff8a20879f27d41e78a2f00ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb14161882e81f720c416388bc81af035c0c080fb04f9256e4ad82bf057a25124adc95b058627125a0c9e1037606d458c4b39830a06242274b2f8b96098422249e19d520a04075870692bb06240c2844692a325744f082bf12a12c66383804d04f92c5e754827d162b0bd45a8475b84be1d6a565c00d0115251e16382c1128d2b2616182c710b1207640a881c958f29c414b8a1e8f7f37540f687be956f15b40a24a9d93361372525c29d054627524dac4b90e0518b668f862d19220ca4650492d853a24b24c1c7070f5a09f2496c2a311a520a607b80008bcb179441482c710d5240e16382c310b50ac64968903056220fa4c0c2c1057e20ba4bac2eb159d257615e82c312e9238e1738684819b033407a489b806a00e40b8482b8b921a22414c26d05861792410c957057e0b244f3481d92a60afc16389e302b2219a40ac2c3057a0b144bb815910a1204616182bd0bca05644bd435389b60d4c270480d8136093a403c2a311c91fd62fb8ac88fe7101430e43cd879a0f14054410d8c1e04323f8c25b17223b043f847ef803e00340e147eb86b62b2a3f4c009011d1f9e15f90988fcb0a8c47047b78f6e092c29a47db87c6113a0d3c1a70ab91f0e3e182c3057a23023e4c683065219123e3ce0501911f0e46a82bf1179012e2fd82a500950326148825b020e032413e47ad81e21eb23dfc63f0f7d195632a840e8f7f0bec47147bd831202a23ddcb9902d511b61f084b508d91ede2fd839c8f5b03a401047a987ba226a3d2c2a31415099e1338ad08d3b424414b869c87b3330438e84ad0c620f647b1479d84ba3aa40dd8ead179a032c07a42b185822fc4258813505611c0e24f87028f3711ec471470388f6136a27ac4a3048a0b3c0c481811ec641ec0b684f516f5022604484a902d91aae10491368c6715d43814259826a18cc12c449b9b8a1aac24d479989423dca3c7c40704f91e2e2e88d36824304842ec84a717691e2609a91208eff06c4353477b849202a23b7c11b022630a21b0c1510ac10d6e2a9811b002300446ef835b06c230323b6ccbd0ed3046c6d644cf895e133a3b2c34713c9152e0c0854b1ec60dec659475f830205aa3adc55504fd1a6605d8090800b001434c42b7800a0ada24cc0050931110600284408d570014355443b800a10ea330c0050cc1033e00280ce8ea700145af4751800a2e0216cc00505b11d2600287e88e8b00146f6473f800a2c52387c00516c91c1e0028980836700140d94685800a25722a2c0050a8918ee0028be48bc7001431d4353800a0d4a2dbc0051d8502a600280a88043001401045a5800a3982086c4a31fbe08ac08645a3890a3b822c7c1b10ced152e7338f628a27148c178854b0a2515ae2b68a868a97168c2d28ac709ed144e5e5901e8837003474a441989522f6a1e9c1350f321a1412c435d99f61e74373418f857e21520a8c005031d050e00287a4814b39e483c909e81471c1c16940998ad23a1a026c00501d6260a025c9390546237a024cc550246045c60e8c37008f032408340139496041a008c35d1811001605180130022001470a800f8e320b3a002c5130026003c002804b0092011c09b404b890215aa008c1a90026004402585131d021efc3b687f30fde20043f5404b80263b8470a8b390096152c0a1404b8026385439f8151083500460248047026e0044009848107a61062008c513101a012c0098fa70b1e175c79780a50132001400881c3008601322c7c0130ae707f4302404b8026163c70a8415014a028c04c800f000a16fc13e80f5165e128c7d38235059e2f1412587650b0a013402587bd07aa0a1c3ad80510ae5163e00780050ad703e43bf454b80263cbc002848f09462d0c3d687948287004c7d38005001e03e42eb8f2f014a0264008874502862dd41258043038d146618c8e0c8a271c3c009404189d60102241c11b1b010f6e62181291af9012e025804907b604a408d8d6c87b7012c0248047044f30cc08b8c528283315c61c40138906050479783db0bb2129c30e82270026090412580a501460264007800507aa02f4724856502da2b5477782c900a217fa260c79502e1120e1ed84198092011c09b877f081201321edc2270092011c00780050efe04dc07c848908323e9c55b829d1f21089e0a08049008e089c1ed877f01de112e244813687b7089c3fa8013049620ac0a08f2f014a02640248047001e001420d854b094616dc3bf861d026e03e420485e9009a0edc1ea858f0aca15d4414404d956e01340238f8d0ad60c4c1958c56844f004c125882b014a01340258049001e0014113854b062a17dc5a0877f089612b407c89b5081211ec58b8ab713ca0ca47c64227844e1f9c7d38ab705de2052113c1410026092c052849101de279424141418026092c0528049008e003c0028141044e20ac3bf80f5026e11ec1ed89e50f51089e00982270282106412580a50092011c00780050efe03d409b847b13ca0a743e14227800a003c113441d854600920a0c005001e0504113c0f30efd05063bf822716fa06a40a08013049620ac40a880110410506051800f044e004c16481411f2617745be81fd0352144c23c80050132004c120808b0496012402386010e2e1b7c3a8841d185a35f40a78ce8883b011c142c11b022e3182113c2270bc6004c120824b053a1d243c787bf0f8e) (ReplayFast.packedGroup 6 0x18b4244815303fe01f2316c6050b7e09243978ea882870f4c0a182f987a60be40e983d380461ea436283d30912324a1e9c7a914420904011879d0d8a18147c485bf1d5206a41e943db850a0f6a28cc5190c591ea65108c8d0e322df412082810046214c06d850f059e062460481950f5212d456e47a98d8a30b445d83e116190f4e42983d318aa22cc55287a918ad0f4e45b8a7f15f60f4c5544c8d83fa288601186c5144232343058c9382a6311a646c541144214ec3054a2189122884645cea90b7e3c12510c489144214ec643c6050b7e2c5a510c1bd091212142ed853b0c0a3e242dc85bf072e09f417b80f5019600745108c85861a00ca63cc35b121d291e1ad8a4695af32bc17e40238bb6008c2fd87b70912125456b8c79181207fc75482810b8a00b62df85c9005a03320ffc1ff1bc6045c6d64c79998a2b5a63ace33197a2ab419586371ca5316600e800d01e91da665e8e330656394c145810b0ed12b5e56b80230bf6125424487b7188f30243b64ad795ae008a61ace67059d30566828d090a8e342a607c4d7036615ba50ccc8d14320c646684ad78bf614e2011c02315ae303c140865709121254604802d073a1db2607c1d30046302e2258c09910e096c62e4c078746279256bc0230a710be67a7828083df2e7474f91048047176c0118cc515ae3e2430586050b7216fc754827d0072414407a801d01960c345108c1505f200ca0f4c1ef03d1288626b8fbb046a20320f4cc8d03d20a220f7c1ef03ce288470d85471c252b5e011853a904f319c635831318c918b63168c7a8c0f181c2a18d5a90130e4c08b838c8c733c7467d462d98ea0c4c63b460783ce146628c832b063e382a28cc5191c1d0d5e6048c0f0626302a18ecc8b197e151c6564289904e31e20a1c1ff00fb0a0401686568047176c66e824900463e243058605048215fc44385b90b7e1e74754827d03761cbc5c680f5003a0bf4186803309ae15bc1b7807d0252046c6ad83311af901f664684d3062e321a019c62d0639008e6588cdd04821e740f0826d19d2050c31b84d51e42035c0fe820103ee181c7548b7d0502195c1678289001a008c0198f431cce0d5c1ac807d0252046c56b8d5a80fb01f433e82a7044b202408b828718a501f631c8195180e311c08b807d1862089461a4c47988e124c62c44d3990a32742a38c9282870924671871b19ba09043ce8ce30aaa08746748ceb000e002400681fb0066050c2e284d2993f046c67b891c89a7221c18682410f3a035c67f856f1776134c1aa8c9f0252046c6ad832b1aed327e0ca8c4d1e8616146558313190f327c6548547190d32ae7d7891c989b32ac2498c4c99ff12841c08e9509b933de19583191b2d301e6018117180d33ae0fe865699d3338417e801d01ea338e0fe828099c300ec01e828099bf049408d8d19034133762429051196307f41b14c8d996232342a38cc298c30efc6304cdb9c8e3eda66cc463124d2d4e26c8705075e2d4a3fbc4630fed335e061824e85cb249c17288fa99ab15bc315838099a70c7c72c4cd19c9a38f42a38e1e989f32c42498c4e999f1a0c32283130cb533363978e8b01e20a02665c249011533262048bd785e62f5a584c47508c62c22644c3d11912331e25283e70da2103c17980e9043e050a662cf4f1cf60a0265dc09d049d328e7fd81db1d523dd41404b0789622c1a3e3cb7d04b60b343e340c996fa096c2fa82cd1dfa0322650c043049d26861dd89a09923037c640c2ef21523d9a63ec5e921b1318e1048998960f12d45834c61a1e61642548c98f15c61f145484c5d9d5209f401c8e8898af20045864c5595ea20045774aa596262a9416087a898830bbc87f9036987b3e242fa825b03f62df40e182cd03e6032261bc7e305cd2e665cc8280985f174c38886e305de13dc2d38c3a8f9b0efc3e64c2d85de174c3ce88530e2230ec37185a709ed22ce456880111651f061dd87c0901b20341674c158a7618142df8397162d30360f9865e980314445ffc4e5130d1f0617583030f812f961e4817d21992f8604583cb09c10fe627b85a707f12b2e1f186d084d32b2c1c0421184d2084415d8d2d02b52f5e10f827c979305645484b5f96be09f25e2c48d08891cfe2df848d165d02d66d380b5036e1cfa546caf5126e2ad2399c3bf151904ee084813b0215137e27284de843f172c10f41218c1e048237dc5d50df514d629a8732884717a421145a9858616a2017c245005d240e15f89028eaf18343ab4099879202623e7c4a717910a2614487ce8d270f943494661880219825dfc5d10e552e4612d8b909123173c448402f83fa00ba5dac5671a4d2eb60fb8bfe974f3c8c0d240418bda01025ccc03b0cad221e6c58d470211214e42982c7057e221a429c9790582214a5c0c0ef1f912dee1d3870496eb0bbc51e4a8585de0bb45424b6588f21be25afc5cb0d26087e12f87ad043e1c1a5a8c3b717a926062ba8d2287cf172c1f383e50285255e15f82c313cd23064c08835058e23021a1c4a306860402034c06912960afc4ed4069858601a2408c1591022279c15f8956928f0624167485b91361d561198754908b251c42282bf10b52d2643382c712a52b26564894484b30b0412c45238a4617fa268c18b09a1094e1298a3a8c7b12c4753418d831a18f45d68db4968712c481e40fb81f6)) (q (ReplayFast.packedGroup 6 0x1024058824b196d02c62b48be4811b00a44868727004603a412d81fb0bb602341b58ee10b7a170c2e382670f8e065c0f983e703de0dba046c07f0496008c014848100fe24342ed8e050fde14f418682b1006501fe4868153093a008c01480b1007a050424f83790492331c046856f17760c2c03f839286f3050424f8cb70a7619cc0c1821b17760de45a94153804602c4486802902823b8424f8539073a086c5dd86910add050624f84090e4e09f424e85c51992054a058c0230052243435680b106d6135c24e83e706d616f4768849f0b862eec26b8505160203c40e181410ade005c1e583c30e1e2032282c5410ade127466344d786d616f476885c70b86127c580827901d203c42ed8267032e16940f7853906df2ab423c87f683d307a414c8a468283060c10d8bbb0ade2c241c040b18046050444380b10052120410ec39d07b505060588023005224343568141093e00cc18483810ade2eec3e4821a828302c40118029093e2c0407482cd020e18dc0a040b18046013c014c0230bb600a45be8ea90e320a042e2825f1b9203c44c180b1043a102416a840b1776166c5b78704843b00a475485c5004602c43d58b7d0e3237242e5821d06c6103410a861b06de2ab426b8bef0b41135e5d483a30b6d0dbe01480b1043a0d8c297431d86b623aa10ec02305023aa42e2848b080e0d9c2cd8a868163008c0148ea904be0a04078890d16fa1c646e489830b8a02c420582f302a715bc5dd40b1921a00a4754825f0e3208742e58b7d004602c41b186d1042a0f440bc830906de1e7472d876902a60cc418e436f805202c41b185388163008c0148ea904be0a04078890d16fa1c646e489830b9217142e588870bb6101c30e80b106de332c2b7838106120d5e64f8c5b06ae32aa241c1eb03ce120a1b7c02911f90d5e08b823f9f3230e2058c3d113ca0dbc1d182e680532a241258a89004600a424582150d1a1eac4868cb7016200a4106c48b15b905ce0b984d70b4105ce3a18aac816314f4014ca8904962a2448680230052182c76885b90b7e1fbc105827d061a03c417d859f02f100a6544890d0046176c01486050b7216fc13e8409080e18743f7859d1909018e282823e805324343f7830d151224342cf80231552180c2ed8ccf00c6002c74b84010051018e3f78aa9199e082c1aa82f5038630f400380f1006a221c3928bcd0a322e340a38c9f0b2a162425d83b500c605cc2db40638976018c01f88b306ae00440ff820d189a02c425883c09513008c55f8b75042a3024644839d0a722a2465e83511f45302655f8b75121a14fc56e83510a7e085429a82f50e0a0a2c083876c96eb2afc191860a957f243401185db09162afc0dd81b503fa18147c485bd0b7216fc2dd849d04fa260c203861d0ade10245ba8b0919a92dd631b836f05cd2afe011848b121a32ec4f2853b155218142df827d01e2070c00f8c84955300f42048028921b008c1208abf16fa3aa438c8281048a221c2e2825f03b6243424f87990a760d9c1cd853515f61db42048c3509ba1f8c019490d9d52097c14080f116fa1c646e4898311fa0d8c29f8add06a20bcc55448fd9916122a12cc35b121a20dc47e88eb0ba2096258ac4bb0329089e0f18053044d2afe1228023157e09042ed853b0ce614d410d823506e52c26184803295f711e466c4abf837a06dc0118241048a14ec55f80710612260c16b8add144215b445b4add8c1614d45444a2189163bfc5104abf8046090429d81bd036e08d45fe8fa91442182c29a8a8906a22a94554c3d10e092a9625282f31a1a260a544c21518e928862458605150e1e3e2df878e927f102c1798d0d0f59112e3b4821588f22c22016c4a5070d008e2ed80230c1a08542258ea9005a0a02225c1d3042b0854011824b0482112c5be875b1d521c6414085c90cae003449f450186122afc2b0444b842a092c0fe844b091212541ce8c46847f08fc63b8501190514161ed8129023635cc2828d6c889708540fe90510c0a16fc13e81bb01ea008c225824b048206d42dd8757003a24fc165830d05ee30240a0ca2107b6012418b81409443356c19883da927f085c7a1858517b9112e10a81fd18123e24225436187aa0e9c3a880a106c123de5f785608f530a1c70c4215998a085412287a91812321c22547a991ee1d6c10a80230ac6091475487190b2a085c3d448f7842a008c2b182450b2a2c545e6827d17d61ea62e4855a842b23dc10a87a891ef150410ac2151915124e0f18c7e85f331a42498c48842b0be4011825d179a00e407a80cb042a0aea030c0610ab522de1e88032916732647e68ca4905f2dd452142f98a760be43d4c4950912060c62346078c0e161403084ed1d3d181e2ad855d00e2054217cc0230c0a3e242dd880d1e862fac2b3893e8047008c1258cc50046092c17c860706ce302a3cece331c560cdc64b472f98da37f418f8df48d8b00ec17e462d9196233c4178c911189181e17c8b7d0046302475487191732166c2cf8ca30b8a2eec30383630a79181e242814309421464303882703c6150c65542f980460be41258e7a89af2afc38243d3861a05e217cc2f9181233ba17cc023049609e41228b1685630f242ce84d721da3ea211fc50319e508ee01c8a8883ff08ec11f8c8e82873d0c187407d856223da011c02307a61b140a182f91812) (ReplayFast.packedGroup 6 0xf40ff848105ee128c6e280370bb6082413c875502da060436782350ade054410686050b7a0aac1678141044a09242f1863b069a0b9a112ccd7153a093a106c4810c0607f4251816d03023d3436785cd046a1fbc1f642098e323aa42e2848f0f2a32cc101c181103107fe011803d090a129c077827d0b8a2eec56a8ce10981079601e80230bb6122c6e284a3091203bc56a8d2902e205ac6708f5d0d9233243ca403d807a0d8c3058037064505ce6d28b63187d00f6011849b042a00f401b839d019104660b780ef17ad032665e81291bc502663ce809906520cac65e4099996a0cc4729403d8a7200de0b98023007a00dc670809905ee0bf41259153003e0b5c7d480c903bd02660f2816f01de026439a8cc904fa14dc65b85c51b7100de0118489091600dc0b78cc8806f03bc253816b0496176c6958037196e3cb47ef403781de040401b8b850b8a1e5408c403d82e6008c01e8ed10b7216fc8a9827d01de0bda01ec173004607fc10180ef0f9e00f4207420382e6125417b868d175d07fe0b9802303cb129c25482f682e7008c0f2817315aa1f6431b8f63090905ce0f285db02e608ac01181ff15aa121412580c903ba0ac426e81891e622eec2cd803283ff008c244848b01de2f3c32481010b86226c3d587951775079612281e503fe092c3f7830c83ff07fc011860b15aa125455641e582e6008c0ff860b15aa12543468bbb0ad22df4754825f155a18dc3ce824b0a86076c1cd41738046129c2518485049607fc12281e50046129c251870d0c361fbc0b941ff84960794122859f0fde0f4a0f2cb7d110e04da0a3c8c511963204467403d8b860f9401e87ab05f5044e1728940816315842b74093829a07940c6404f9b520cac6ca402991e60bb44754023804600a46668249198900a6027824b009e00a401180b10482044c67080931e4e2df475487190502127412f85af0e0e085c204824905e607bc3824093809e008c08981b5028e024a0cbc76d025e047c621414799c201c416b89828127013c0da811319c2024c014860d0046176c0cb849d130600740a3825d0bf20b620a3c04f0126008c01480b1022609240cb8887093a06d4670898305aa0bcc1ce84ed003a2fac2b0814703de1c142048b5713a6337c62741ef9cce0d820cbc04f036a044c67080b10052008c39382c901d210241a88beb0c0e159407e81510ac22dec2c24113809e02c40898b7d03233aa4101825f03bd044e02781b5037602c401480230492044c038830913060d341a583d50065044e02781f1036a06ec12080930052183401185db022612741f3898309da0b9c0a0821704ba13f2089c72701d20b245f58113059a041a089c25b05220c542dd8c7302820b9c4c140938162013c014802306ce19cc3028f89177a026412081bb036a0f442de85bb1de6221c4c18b0901260b9c3ec83d107b60654583851b0a4a1faa058c5390226008c058828108120d8a089c539009e0784014860d004609b42fd8bbd01622df4754871905020d8c443849d0b96172412f80f1080e12041e8898308862a1c0fb82170226050618488f682270b9c0a085190aa2327c143882703fe19740c840b183fa013a03fc14119be044c3cf81a0809f00a430680230bb6013c140807f0ac608ac08c840708160d8c29e8adc80ff008c027828116fa221c29d8367030601fc2048ca307362bec3b6407f809e01fc38c80290a763aa412f85c919ae00cc1848bef042e158203fc04f16fa00a429d83670306183401185db0ace0dcc510844a809f00a430680230bb6013c2b1822b00fe100c2058bcd04fa16fc2e4826104be1d2412289a680ff013c01180290c1a158c08c85db045601fc10686050f1e182a03fc53d004600a4027859f048a1fbc18681790ac618343d585db0456180c1fe8407179a09f42e489a7034a15f41a7404f8052008c027853b00fe02c424e8099007a2aa465b818305ea1fbc7f387570aca05442af8501042a12fc0cb40b1804614ec03f8099007a00a430685db0ace06dc05883731442060c552827d042a03f41e885af032f3e8c65e40998c0a182c2df840904f901fe29d807e809f00a4011872703f6013c2a08099081202c40fd8cb703863f9c2b284ef06a2157c25f87048163008c204860d0bb6159c0db8373030624fc10a83d105f632f416a8fa28133008c014804f0a8201fe03f87ef061a335c019407f8052183401185db0ace0dcc5108adc809f1c9c30685db1dc217d420384011d2e110c61e402980462434014849f00fe2df47548281093a171412f80f11776260c02782f30ade092c03f8b7d0502008c027840906c6221c651853d07362bec29a876c809f00a403f80231d5202c404c849f0b8a2eec101859b0b96013c1b54143844a046c0948d751ade151c6bf40b18132008c014807f1d52172c1b5849f0b8a2eec486871916fa176c05881970b36050c0194197921a01fc5be81538e322032058c2b11019026603f8ea904be2df40ef408d8236154c4498a8f1316082409a8d6880ff01fc125890d00fe008c014808d155200f424f8cb717c202c2046c02900fe008c24f85db011a0dac2de85c307ca3b4429e830d16de00ca046c07f00522434011808d0bb61ab404c4141923a33dc11f40998fde02641aa8ffb05623ea408c859b1909023603f80230052243439386ad011a))) (q (q (ReplayFast.packedGroup 6 0x1e4140827d0d5a0984123838105ba15140f440798052017c03d8c0702be07cc356803900f1087e003806b00e201e603c838083e7008c028cea90b9616fc02841e98a820c2a03dc05f004601ec0f440cd967216da03dc05f00f6092c12280cd04f22c5a0f4c73f04f903c665d89e4819b008c39f8ea8810739346698cc280f7017c03d839d0a72123444c8c5d0ed901ee39f802280bf00a401184a5175e01ec066849d02be07a402f827d048e3f1202fc02302be12945d785db01e203a402f8ea31ef606dc65d405f894a0bcc3f7830703b6017c041804283d3129424e802305023aa40788247043e0c1c4f281db86fe15b42b28cd4819b01ec01484a5175e008c1f185db093a331c66484371f8e03a40c8844104f22e7203dc029093a2d7c24e8029094a2ebc03d818301d214fc066828b020a14fc1ed40cd8e0a3324019407b805212945d78023093a331c6648fc701d201ec2a28539049200cc1458e83020a1d443ed85bb17bd01ee24e8cc71992008c1f18ea90b92087c29c82e70eca00ca014c02300522df412d85f700f6068c7c48c5d052207cc77e407b804600a42fb825b03f61c9c5be85db00f62e740ed8ac1091a033462e8e8c83b7096c2fb85db173a0f8c0748e971ef501ee03d853900f60f4401481db0e4d066e12e880d059e06f404f8706809f013c0f581e71bcd00a601480230be6181403d819b0a7506ee2f98f048337066c01480230be615ca0cdc029004617cc302807b0a76068c1408657001a3aa42e4875b0e32090410b8f430b0a2f742b784ab150d00a603d83d10052066c0c881bb03fa12341124051891a195c0068ac11d460144224419b805212740cd802303d206d40dd898305c20b5403d839d03fa0f442ed80b5085a10e413c831883d300a403d81918a7206420cdc07b07a2066c0bc807b0a71066e03d83d10a72066c13e81db80660aac382419b805201ec29c8191036a12740dd8983003a008c1f1824107a2176c2df85c904ba2cbc0d280330e9210140cd85610d49066e2c28b57014e04143ed417985ee00ca05ecc0503ce0632027cc6b03c631ea014c029064100f6754839b04be076a014c07b07a2008c651853f00520a045e6827d0d5a37245f585c9007a057c11f8247046a06f45e0855f0e0e10e4183858103d2096201ec029050201ec13e82610b7e008c1f185db017a05e422282350fe500a603d853f19460f440118183064616fc12e825f04f237243d6839b03360b5401e80b51c2e32e47178439009e0a1c014432380f603c4074853f07a2008c2ed8ea9064608fc0db8f7b173a0b5421b80b4847f32ec11f432380f6176c05e817908162daa190c07b02df123444c816e833703a41f18445081202f20bcccb7017901ee01185db00f617cc0d190a702f2096c5c88c5d07d61a220bcc07b004617cc85381a3048a2c5c24e85cb04c209747a1815b001a1fbc7ca415b8b6e3a8c59c407b8046092c122807b16fa1c9c03ec25b162e17dc2ed83e3047501ee03d817909562eec17b859b061501ee0bc8023048a127412585db07c601ec05382cf001e09745e6803903ae08ec2dd807d060e260c0ad819a80fb01f419083b5088e101c2c94321814e0ecc0ad8bed1f7501f61d5807c80f7093424e80a9030a01ec67743198ede081a123cce10b5d08fe3f78ea280fb08fc223407b81d203c41258245049a127405481851946008c0bc86990bb61c3c03d824706323c8409b82ab080e2eec2c9859b03d20c740a1807c863310ec1ca8ea2848f092c011895d047f0aac29e803280f701ec226822b080e25720bcc24d0bb608fc5d48023059e2f345d481d702f2101c2464179968a230c22341779d4605e20bac60d1d56185c2dc85c309aa2f642278b1b02d905260ba8177048e05241c643178306086a18acb8111321a32172c2e50617123405a423389462dbc1198f6285f7138426d80c316de0e941ea416f8a8205ba172c3e316d10b8e32d8ccf0c8a0c5c60f821a85b33aac222801d0ff10b5e680801d06a90aae2048d84847f2dbc1e84233897212dc2db409381263012112c705151602d605a809906720cb41998c9484132ab4723832119b5004600884d3121d081e0278c42840711bc48f416f87a2080a0a7c207180a0c64295800102de053c692420385ee02620ffc7e11a9a0c646aa41e58f3e308a0ccc35f17c6352a0b7cd33063234d205ec53d116d02d604c80b5065e0c9c65c40b599360cd47174051814e075a01ec03d07720efc488403d925e0eec485403788f211d44984023804600dc0e98280804700dc01180eb1e9e0924745400f96fa003a01bc02303fe12a401b8bcd04fa080c0b54037804600f40f281ff02de121407580bd01ca371401b85f51f120b340fe81b3016a1f1a01bc023006e00f40f281ff02de121407580bd04f212a45ed805102c608cc05d8fbb049e07f430285b9059e123c031c1890a950146011803d03ca07fc0b7848501d602f47fd888709522f6c0cc82791b8a176c0b681811e9a06cc3cc84dd0c86082416787e300a213141d583db00c62cc40a18a708413180c0fe8b5b04760b8c1c040bd9b8a12a44f087191d52172c2e285c9091e080c0b680bd06fa0ddc61b84dc82df05bc6648ad483ff008c0ff820909460a0442d81008413079401b820916fa08361918f888413008c07580e503ca) (ReplayFast.packedGroup 6 0x8245a284a916dd00f6001849d0052092c3f78027006a09f4026819d002203ac56b80230b3e199409b85db085a0d5a01ac0030052092c013849d04f21fbc3838035007a09747a1403d816616da014c0030022009c011802904fa03ac01e8ad701e206ec028c54105c900f613e802303fa384444c848d073a19943b640298006127400880290fde066a01cc97515e100a613085bf004607f430280288023009c25380ef15aa338408c875502e1000e24e80270046176c39a871905023aa44f080db01d6172c2df85c904be085c01c824b049a3de401e8247060e0b740018b79169a06242c3818118320e3c228848d1b7618145a2808f0a1e014402a88970022051c02c89b30af21faa02cc059182a32042cb897e80b326e44ca8bff1311004600887eb0af2291c5778a9f0bde174c3f34011802206b42418c648023356c00840558a86015402c835b1309016617682ef12fd015602a87eb00b2017c0e584830511017e1ad882e80b32bbc1758acc80ab2a1417682ef035a0d7455a405180f6015402f8d83044e31e46408916807b3d0c0664039804e3aa42df828101ca127439a80230052181429d80271d5216fc011849d0e6a1c644f0828101ca00a43028b5d08a2097c10b85c904a207dc01c830705ba10c421c85850ac2143c06d805100fa01540468059007901f602a807d011b050c58f407d8ba20bbc5e4898f055e2b9a02cc05913562c940c78a9880f70e041ad8ac280bf0bb41778aae80733aa42df80230e320a042e5803880b3413c6408a9080ab293c5338c8114d500f65908a2d153626b43e28b2a807319944a3844e805316fc2e58899091a2f1460382470a720262013c023004e3a0401e802900aa2e8401c4055805200f42e28ea9004e008c740805f00b100a601e85c51d52008c0138e81005206e401cc24500f100a6013803d0b8a3aa413e80230b7218340148eab00aa00f43068eab0b8a3aa413e80390046009c740805904962b5c171405980f601e202ac9b503ae1f4a01ec03d004e008c2ed80550bee096c5be8c5d17fa0a4202ac47b093e1e6c02c86910c3900f602a8245004e092c01e8023093a054c58b825d04f20644167403d8046009c02a8245093a054c2ed828f0d32092c74087191d52003c06b85cb0b7e17240c284b916723de45d38c1902be091c2288b4d056201f401e831d06b60a74489407d8d32143c2ca807d044e014c17c819480fb150c4608c79063a0044825808c80ab008c0138e8100aa01f40dc81830a8206f43cc85db045e08d41b980b5179a30d40bc822508720f6a05ac279004e0bdc0118e810306150407a8c5d01960aec61a8285040d01f624e807d016a09f4130824f0136041467740b58046009c02a81fd179a02d461a81b30323061467740b59baa02d417b84a109ba12e416740b5816a00cc21c8cee80fb015424e8027004609e403e8b1702a711ec074c49f06a501f60138023093a015403e827918ba07f4740821c80ab009c074879900aa008c74085db00b215040c182f7007a150c6e88129193503a602a8152819f26dc29289c280fb008c2ed847b198e016623d849f05f5015601380231d020642013c023004e16e42e2827d1d52015403e81a300b2181203ec055004e008c03e824500bf092c16685c51d521ab430b85b90c2a18342e187ef00be38147d48bb106aa1fe4554838880fb009c03c80270b8a3aa403dc1fd073a086a02ac0270b8a09f475480390c1e008c7fd8fa900aa068c7a1895501e9015601385c51d521ab413e802300aa403430b85b90c2a18342e1802905ae0b64755848d08120e241e280cc80ab009c2e28ea900aa06e403cc541062d0156013900d0b8a09f475480390b72183430785c3004620340da802905ae0b64755848d0812260c3b28cce805319b47fd8054804f008c01385f3034618140148b7d0e4e096c02cc55518ba30341484029804e00a402c8245004617cc85381a300f601e401185f30c0a068c8538b1704ba172c24e824d0b3e3d0c066815b1d5609a203dc0230be6068c8538b1704ba17242e5849d0ad2176c4d3815f0692033203ccce115ae2e6202cc0270046068c2f986050a7609046748023004e17cc302853b0052008c2f9860500b207f438c405980463d0c4f2849d0be618140d1824903fa16141678b7905023aa43ad8f090312172c2e482170702208c227405189620652016c4b1122d009e013824500a22df401381b7005215b45d080230bee096c0fd87270bb600b45ad8059019e3174344405980d60164686402d80a22df401381b7005215b4011825b03f61c9c2528f6901d224fc03c90a30d5a00b2013c02300a21c9c5be807d0496014401180290bb6009c3f880230bee096c2ed81fb16b62df40da85650c3a1ab402c807b093101660388097014201641c0407b89da171c0a8848d0fe9009e0288539073a2df40da81e10046096c0fd8727050600a41ac84a51ed203a403c90a309e2006416882f305c2331c0ed845104322794164838b01ae07c4013857f1431009e1368853004e0d1434f867d0df20a9a03cc5651a1a054202fc25b162d014603c807b0052092c122849d02be0144140827d0d5a091c0f9838080a301e4122824b005201ec02f872900a200e40f481f38fde2e5a0f4c15f15ae0e02028c07b0046017c028407980f6017c0148c07043e)) (q (ReplayFast.packedGroup 6 0x1edc0ce800316ca0904427419d84820674001813303760a8c00181331e7227bc09980030b32285a0cec7b7124a067416282bd03862204164868a833b3d6438b89250006173c0de81c3033a27dc1289035016e00920e1c925026609047ac871f0dae000c0f0823b036906f6122892500060b5415041618b9e180438b81f317960942099c2a302662df40b082d70386012c3db81c50bbe0a9416e81bd11ca235c7ac82130e2e1c7401286f30c62139c12c8d2e838b04cc5be816100960b5c15881bc83870a8c02587b7037a0ac42e782a505ba22f441881c51eb106f65f982a508e2239428988d682c3090415181608327417420b8fc082c3064c09987b716fa05841638da3170505860998b7d0f6e064c2e7872d0df2193c232812d024e27b443081611299064e09987b716fa0ac40de884f0546064c4ff41bd82662df415882d7026e17940de81c30a260b62170c2d5026d0b76152846511b50b66151819c85af04cc12287b716fa2d9416ac2c904490ac623d87be8267000c15881330a46292a168c003050d0b1e4a682c710c10ac60018287048211e400182ab8df20a8614e82a315910a2e14e82a308e22722099c2450266000c294851d158d0a260f18542846b3d6411a8716850f0a944964133800617fc23c80031eb21c5c36f82350bb2127c11581330df108d611a86f8850b103c32a87b508190a0622f878881ab25cc06a4279858a26fa134c0e70cc10986001882084bf20442f2425d8a4a188a0dcc5e903e906d60dc88a2826704cc3a581b484a3217468789d884730b1415e8834810b08e4121806b010a1c3c1d685c902a204fc5dc40b7976a002400680b70b92425c5dc40b7816e0eb41a742138bb20942030c5670426018212cc5750a910946306856706e5091e4f982f1140108fe2bb8ce4847711cc2588fbe846b3d540de4191a0520a840c8423392ae268a117c5c70b8220aa116c7e91ee1086e0ac8811206a177c01282c30435089e2518f48844b211448182c51091087e6ea863f07c611ec0f687f501e508762388bf2843726544d58979057a3f9210cc949057e276210ac9fd13de0bac5e840d581aa253a106cc211391082637d86ae83f721a443041f390be343c4ed41f1858a0af443741e9984a429446e41db8e9e28120e1c471037b06f416282c3109506f64a582c710bd06760ce885c837711cc0dc884d0586218a0dcc2c7037104ce01282c5026600920dcc2c5129d06d60ce868b10b9067616382c51291066e22f8674832311dc23289208147028c412418f8fba2bf20bdc525185d05e62408ee082ef0efc31a4175894201420b7c459167d057e308872a82b711d43e641538bd2179c58540c986060322013c1d5004d051e1df83bb1119050e116897c800314ac28f80008283270489c89b6826f11e43db86f88053159401440f5881203d208cc43f028101f65f786370b4100be0af802f003e01f207acc590d8903be2288b930429016602c841281af05ac0b8808f01363bba066cdef15f9032627285090cd213e205acafd18c62a4a059caf720a502667e088a5205d023638882ff18761b8c7a9402389da0e54011407d89da189203dc5d10e56425474e86a305de2a3202fc21716e101662e38c730b4901560848fee80a318340bd404d8a6e414201ac5d11e5100be5bf815f034d00a63068144804f085c030402386962dc2007c74f15e1000e00781d30005003e0018b9b0501000e01185db004e000c5be81fb0052371425182cd001e185436780bb0eaa02a40d984b71ec5003e166849b1b8a096c5be85db0d9208cc11a800f168209245e980a909da12dc6078f628053008c00185f7004e34a412d81fb16fa00d40148b5d1f1207f40268245005e167c56b82910872333a026c00316fa008c0138d29006a08340144035806a091401a80030e4e008c2fb825b03f62df42ed804d16ba429c391823b085e0a42026c003006a009c6948899091a013412585350191013629e824b006b000c01185f7004e34a412d81fb0bb601345d08b5b006a025c050804300a200f629d8f88806b000c0fd825b004617dc0138d290bb601345ad8ba1006a2e7429d8f89007901360018023004e34a412d81fb16fa176c02a8017038601342fb8b5b012e02841eb8019091a05da02ac00303f6096c01185f7004e34a42ed8b5b0e4e2df402a823b0e46171c1488969087a3b8401e4055800607ec12d80230bee009c69485db16b62df45a08b9d007a01360fe8f88807b123429c82088007009c0118003093600f42e28f311d5212e47fd8f6302ea3ea201ec0270046000c2488e811b8a176c364823300c600f40078799006a08d43a285410e320c1c61a8178801f176c6e282330936093c06180bb1ec6040421584330476003a01ec0270006008c2488dc51682092400e83e90152041425b83071ec6113c0d987510b760bdc5ef40038046009c00185c504fa03bc0148e11007a359c785403d8046009c00185c504fa03bc0148ea9201a16e430785c3007a429c3f780231e86056a01ec023004e000c2e2827d01de00a47088ea90c1e07f44064029891a0c52001c003048a008c014800320b2384201ac9e1036e06f458c40298006090401385db19f205bc39a8235174500461df8a488007009c0118003002200a4125824d006a09f40758ad7007a384424685db05ca) (ReplayFast.packedGroup 6 0x3e248698003094e106412482cd08860f4410b811906320d140108267080207e403f4021894e19240768020868b2fe43588170865b092c196433983da1a4a196c0b7065a174431787370ffa189a199c5c517450cb6014832c865f28744d781b114a90cb605b824b0482000c193c39d01f50c66253817f82fe011c0b540879d020b242fa8f890bae0924166824103ee3e043bd8f7103860f0c0438f6307560ebc7d486c904ce0df418c846111c60a4218cc5d7020e3b045a7421f8006087a041c24b059a0b241208f710ef60c640d98f5f1ec6160c1d787fd073a14e4041400587fe1004002409996862c1c27280988647068c2fa86930d0a1eec1484005800a021c0b843218aca02741a483c30709084e12482cd0592070a0a8c39d0a72357a040c565059a3ae43bd81b3069202047b140d784260b24014831880430b340d185f503761694001844308323b8416480d7042e1dec324811901ce0544010834d04d1035e2ab8d2b01ad0c76272858e8633092416681c2843f11ec24d821e819306c406442678bea175c2e385cb04cd0c5e2378315877e0832185c5ed0a2a3d9c33490d881931454064430785da0f3c49b42fb9462144451542f98ba23a7439582750d461acc1fc42f387ba11545e342e784e20af41628801110904ce4418132857f0b9c4ac82bf13d10b9e16182bd12f90b9657c8aff140e2664272851103790b8e1778515026d0b761df81b885b306f44cb42d78362200216ac8b513250236177808d0a2a0502155c2ef055502362e88b290a9e0bbc233808c85a312cc39042b78aee3512159cf3514c10aae2e88c1a854b00d413a88ba85430ee436d42618476199c2e8888e84770bb4513422d8ba23a7460d82751455050689c822d028108d689c8e9d183600940d889b882bb174438886e30d4207a451540fb826e03ec2e887110dc604dc350815d05da262a09bc5d1026e306c4de415d836213cc7ff89f8826f174445a8c1b145504b61df813881f70bb456940b781f6000c16480b70f1a04da07dc00301f6098411a845109361744151812d024e11c442f815d0592276a07dc235016e1edc11d82a1054a03ea11dc0b70f6e08ec1308235016e17ec24d824905920b3405481c303663d8c25b848884c308d413084510936174410f82c9054604b4093846510c205744ee4261846a02dc3db82a504c203ec150c7b7059a086c14dce3b198109861518235016e1edc2e8823b0f6e092c12482c9059a3d640e18717005218bc012903504c108d6001823484cb276c6de82438246207a07dc0fb0df108ee16a86f8846b11e416487b7016e1be406a84b1198108b645a8024843b06c40f4421b818602a41e3824e83e70d240d341e98ba207a20c8c6df0ce20fd41fd85a71a9105861818df881df405401240b78006091405b8241043603bc24d84511df208b2077c24101de2fcc122821b0f6e058420e847120690586120824301de03dc0f980b70f6e0b240b084a1015a2db45c5416197e611c40b040ef848202dc3db8213083a09143fd821a816f09143db8241043608b42f080b7043a180438e86310aee41c205bc241045a1394122821b016e1edc2fd84a70aee41c437f87010dbe0acc27b8f5905d203ba05bc235048a1edc05b8241043608b4272857720e21bfc38086df056613dc7ac82e908a20644565821c846b091412081a904362004116c2a50fc905862ef82a302c1086e1528806841b3c6c19f41f38bf6091429c41d5a12a00920c9c6eb0e6e064a0ddc01b04ca075456840818aca3a3c2ac8b7101020ada0dac0030a5206d41208286836b03440da82870376126c125845114960a8c0f983bb115106ee0da847903763d6438f86d7054608ec0f941e98e562f9c01a41b5836a092c14341b5836a00a452587fb083906d606881b5093611440f4842120f507a606881b50936114452583d91eb106d6068820d036a092c11681e8836b292c11a8ef9054628040da8a16841b03440ac820d049607a2106c0d1046a086c37c41e983d208342ef8fe50f860a6c4ad428b80ae1d0c1d78f6284b312a41be901284a716e45c7423999761612116c5651d722e94165822d013a16da116c2cb174a1594387875319f907c6264889e8387089c1168eee81a314a406841b5896211a466040d188f2000c14380d1052e07c401290350496292a068c00301a206d425285d903861b2c15541f181a200a40dac2d1036a000c14541b59eb21c740da80030496292c319841c836b000c0f881b5046b17ec34e41b583e2000c0f08f5904821be420f81b483e308e4068800303e20a2c11a41c38bbe070c7734239800609041458f590e2e08946fb420d841a0a5c6764205877e13420f8c60d0ada12846ec861d0b660eb4121870e838707c40e140d180060a8c06881f3853a271a0e2c25504a503462ef80b703520bb423c80d0833b0d04102855e816f067405b81c516fa012a05bc19d03e607145be80b7054a235c1628836816f0a9405b413390be0b044ed40b7854207143db8b7d03e60674099825901f60b5c162823904e2210405b83bd0e7220fa16bcb7d10620b0416488d4854307145be81f3048a0b5212cc8dd058a20ea0f9c19d026607145be8f3903e5094627286a30db2142c35041f3854a0a8c46e41c5833a0b420e1c9c5058221620dec1b1006906ee151906a833b)))) (q (q (q (ReplayFast.packedGroup 6 0x10c03f408b814216043c0808b011a3204059408d9a3a046c615408b8f02206c3cb87d1063a0092034c097000e3a2c00a806f1bb207bc03f4059848200140018b95000a001c00190d300b20b243c080150ba203cc3ae80690aea34f2034c7ff0fa2056c3ac40598482001400190d30142025c770845100da01c403785850aba15947a5806f00e202842c2855d0aca03f430d8781002a001c00b80f300b21d1c045400584960012011c525190100160028003016e023405b8005004601a40018f891dc23a0428784810592021c444901102660b9c17981fa80d3000c034808d848201ca034c003011a0b2412082248047090401140278d42091c27f4023800a000c04c8f891dc2143c22880cd00460b2413980d5044a106410c83b905da06e401381a300d23d5434a86d30419033600280991f12143c00182c9103a097c06a85e70aee0efc1544099800602dc039c2c9057d008e002800303c202dc1418f891dc20b24287845101aa089412482cd083202a41c58023054e086433d83b905da2fec0dc8027034601a47aa89870d2a13a427283050675009e11981391419008e16182bd12de23244bd897705da04e2002c24b000a000c05b85d10046009c2518249059a0b241208ee50c263d14378866f0132036c080816b00e604c406681db0102070a066c2750eee050a04cc2c9048217440018ee50de21cac762872d0d6e126c22880cd03b6035c04081bb0131033616482410ba23b947a280cd12fa055c10e40cd849209043bb8131044e020404140278482008c00180b70ba2009c1648ee50de2076c06681cf01ba222c45c86ab10ad033605b80030046009c16485d10e563b1406680fb024e033a07dc5d10e563b1404c82ef0281033601180b7000a009c2e8800305923b94378872b1d8a087c066810701f6049e0d886a702ad041e2e88ee50de2087407dc02514621aac4f44027804602dc00280fb0592000c05780db004e0ba409b82fb01ba405a013c49f0c1a000c20983270b7a171c2e58565004e2a9a07dc00301f603dc0118005016e17441ce853917161cac193815d1d8a12842b2854f1eda0b8c04c40fb804602dc001839d005203ea066c85712fa11b44d24023800a008c05ac087011b090420c8212804709040028ee10902000c2e8802303b2223c28340239dc212042288f890a1e3a04001808d185e174439586d9028e0874011408d9dc211447c4850f185e3a0477084811f12143c2eb80030ba205d4083872b0c5e1b6437f8023036228148628a008047265c4c984df131900862eb8174800b02dc00280210046434c16482450006023406680b5031d017e091812720c9008e12080230042001400180b70ba2056402f8ee50de205440e880e103b7009451889e90d5625620e8c0b515fe44dc57e415182b217443958ec50e5a1adc0018151013106ee1fd8cf105e2229c839415191320bbc1fd405f9dc211447c4850f0042001400185d100be1cac3518c2f028e09d484a86a115e9051e0128a05140207444a5405f8a1e000c02f40238496008a04cca0715261dfc4cc40238042001405b802300063e24770850f048202640ec8db30a0e07443c1409988a2017e02f8c2f0ba218bc37f8099004a27f45028733140102662e8862f0dfe07a427981b105b226544c98733131d017e2e882ff2272306c57a4021849600840028099016e000c2e8872d0dae017c0a38aeb0246049c40f4147828e038417d4147982613942e8872d0dae08b41f983f1054a090c50e405f800a008404c80b700060904164805f05c902667c48ee10832090404c41079d3a00d4272823a813311442878003011637dc39b80990ba23a7460d8275185e2802045cdf70e6e022c3c580998cce40bc11d408b8b4e139445d8a0104760b5203fc1ff03c9008600280b70042000c05780f71132123469c807f05de0bfa011c003015e03dc011405f8ba21cac7628b87065d008e44c848d02a10086002800301ee00840f08ee10592090401182f70d320b341308f330002228c04c83d11a6635342648d51022e10d468b4023859215941668ee108a23e2428780030ba209243bd8349034e15c4192802317ea141a011c565034e15c42e880230702022c005805f09c637dc39686ff0d6e16340ed8c2f05b1008e01182e905fa002c02f80e789c61e2a04cc1d910aa141a03fcaeb03162272010c0050b46121c7ea80b70ba212ec1b68de104461cb4360802115c2045c2f484248043048c6254005800a0b3419681a300420b242fa8f8921a601fc12081f70ade0c64199829080ff0014010832d1f123e0416681a321a617d477085d9000601fc04c81f919de07b41864099820e011c76081468027004c7608106800b129419685f5034606ec1668f890a1e3b848698217049200140548b9f1d1607dc19180e7008e3a7c230834704d20c0404c8b14842f008419690d303460b342fa81bb1f12143c77085d90006174419c84f1061a08040a3804708122c545838b5106ad051e67780130726048c188402185920cb45de8020823335040928c6e8043008419685f503463b847c490d3059a06ec28780030ba2090434c82170402046425d8f3300fe07e40238147068b0d140948123184d0d1669d812518bd051e583814f028e2f520fcc3d106ad01fe69586b1020e33ba010c60d065a17d40d181bb1dc2) (ReplayFast.packedGroup 6 0x244c7658904806f0b0c10e4027816e005c0138a31000a017c4734027853e010c0028017016e174402480270936210c1628037123e0bbc0c182f8806f126c01b8dd505623d3c03c8ab6806f210c49382c908da2412013c017000a02dc4988943006e009a024c017000a02dc02181c111a206c41618049123e03842d58931093603dc1018d3e8093001405b80170086012424d806f1baa18fc02d80f303061504081819680df23440e081830362150457d8e008093005c00280b711a206c40e08043002e00140c18541006e3802021c0b7002e010c024805f053e010e2288005002e02dc4738043123e03840c182ef0e9e115c35a82710f61010e00b8005016e250c47380430ba2176424f847b03061504493806f059202b448289410bd20954273898107c21c2a037c005002e02dc0e088e711a206c4036c0ab1b8e04a46384069858a0e7a021c017016e010c0248017016e0a7c02fc0eb1455012614f8a308087005c0028451016e239c4a18931004f0efc2e884b11dc60af41648904802f000c013805f002e17d4768848100da024c00b85f51da2009c6e282c900be120403684511d020f7c02480fa802f009c003806900be001404b8f13014201c400c806f002e3e2416482fd008609143c6865f1d46166c2ca859f0aba0314038800700320bf403583810f0201ea036c29f0f4d01a60028027012e028404f8015002e17d42eb8f8903463dbc02182450cbe08bc5688ba50b8a166c5d1806880bf009c04b8005000e3c4c050806b003201b4770805f1d023714240874101ee015c17e814e80bf009c002876705921dac77084510f021de402f877101c20bbc0c886b90d2a1b4c69883150ec609143c3405f8ef23b8404b80071e26028404f84bd03461dd47b784af032900b67c0859b0b621872013c5f5004e3b442408e81000a010c01680fd00be024e1228e81000a17d476884810c0a00b4287845107be0bbc1fa86b50d5e1b8c35d8ea5012613ec272829f12a5024e0d780cd0e26253202fc0050bea009c7408ed10902010c01680fd08a2091414f894b13f628040498516805b096c02f8727005a06dc5be40fd804e001402180fd0bea181476882450a1e11441778fcb0d6a1b8c3b988e11b36233207ec5f51da212042288e81000a174446c891512360b241f084e511fe095425a82da81f70f7c0ec83f70d5e1b0c14f8a1113ce125c435404981f617d4302850f1da2114461782c90bea18142878ed10902114474082ef176e3f2c80886b508861b8c25084ff05ee07ac7c082cd009103ee2fa8ed1000a1204740805f000a03ec2fa8ed10c0a143c24084511d020b2411285d1185e0a7c42f89db08da27ea07dc2c9059a40947b840f585de194a075c52701c9039e138880081cb179c2bb825121e1009e013824500850356258854d0bce17a450640cd82aa254a059d037067a1ad202fc25b0166017c13f82f51dfa2b42059c25b16fa1c9c07580e50e462b42049c6dd0d761c4a046c6950da60c5a02fc555005b197c81d8ad0804f000c77084511f12143c00281c100be0b2401680431f02166c2cf80cf0346023406685b122a6009c03f408d800a3b847c48f810b36167c06781a305920704228850f0f8602342d89153016502362e8889f011a024c09190991902179c48d40cf8382121425d8ba307261a0c2d881f10d1d009e2878451019a0b3421a84390b2a167c2db83b506820a7c01280270c721b9413d86b70dae0d741328214819b06b40f181af12a600944a586471eaa1baa03fc07f18a2046c6b5408d804a06c4467402d80be0b240028f890a1e3b841128f81008601a401680d5019d01962d8843500ca026402784c901150196032865e805b121407b8225038211440668cef086a0464617802c80d33e242cd8ee11f0200140e085d700d216c40468f9b19dd02360028f891f02070403485b1034617d42eb8185002501a60d18f890b3e3b847c082c9044a114444f8fe103160234677840703da1ca407a8cf506aa01a2046c89f1fc2062c1c985f50bae004c0538187061e02346eb8c5e81ab03dc44f8fe1035a07ac0c58db3182d033e14f81d4819b18b47f081b111b23244012408d8962227a02fc00503823b847c4850f0bae183416480430ac600bc046841917460bdc2ca859f1f022eb402f80c5011604a441340c583c6146202fc48505ee00143e185431566039c02f408d8086158c7c4860d0592175c04681a30b2a069c16685b706922dca059c2f70a86370c0948c648127174482b889e811b010c2b1860d05923e24017800503823b842fa85d7090a16542cf8f81175a099c0d2855b045605141178405080e12ec34c80c7011a013c0498fe10116026426482ac81332f0c637408d89760704046814d023212c441d408d829e3f82045cdc103ce314203fc117025230c2034c5d1113e0d6c03481ad035e2522034d09b1211000617b8fe100020a240c6405f885e2d3a02cc1ed05bd010e7c4853b000b02dc0018005000e005402180591b8a1d84079824100d6001c00b806d018a071c0a64059816e001402182c90faa201412080030f72031402c824b1059016615e87810ba2017c0f44043800a010c001826304821e32021d0d30bae0014050809f012e006400a800700060b247708ea31d16114402c8dc51d0212040798f6f05fa1d1c18880690116)) (q (ReplayFast.packedGroup 6 0x2892005c00b022900be235802e80df1cbc38483350636319a035c4630ca1019e47d829511cd01960b8816d019638e202fc2b320b9013e22984b307ba1e4431087370e7a19c436b810f1b6d012e0d8800313ad0126053809b0b3e3282023c0470a660ea42968b32808f0ea41d8893c80330c3c186809d1c9d001e02c830c800b174411a40018006001400080a1012e01c40358019002a001c3d782a3053e205c3be90d3008e3a040d183d70fbe03e417e838101c206643eb40478002025c00282a3102e0a7c3be90d310263e2440587810142027c3f68f6f0bda07dc2308c73101e013c817400180060002009c049122500060098001000a00e47858f88807f0dc4459831f0656389201ec4b11daa1d3a01cc04b007900be40f8ed30e9d00b6259805a804f12cc00dc3bf0035004e1208001800a004c0258001005a084c009802d00021edc002884f0df200bc1588471004d00be00284650f4900b600980010f6e0b8424d82cd08a206cc14d4027854627fa009c027000200140098e810079004e0138047000a00e401e8f890b3600041648013059a09340e14013800205e47c485f50bae00143a680f7005a0b347c08311002633ba016c2cd00020b240178179000a03dc17b8f890b2a3e045d686991e6600b201cc027008e07040028569007228944db8b11127214f459a8535035601f40b040398ad200041e484a106b216242638f890592017c01c82cd0832454c2db85951f023c840bf81c9072604ac34181490c820e2c01f823d00ce0f0202fc0010ad20f24250802120f6266c0be8385083618aa023c0050a763e2429d81c1144a26dc49c8183166a2cec0d585770472381a021c68120b900e6184863706a235c2013c0050002009c7408a25070601cc01c8249059a0b243bd84b7038606cc7b140399d020014458821f15e6038c39686b708de1d3a013c24b00020014013884f016a01ca013c001008600140138a25141627fc05a84630e9a2cfa013c043000a017c0328001000a3e24770850f08a2011c05a80270e9a054c01c87110c6201bc59f82ff05d62af2037caed047e2ac201ccb0f15e222bc5998039159e0f7480283031e221abc08b86bb084d017e021800100be126c04080870911017e0028043004e00043a6805f00cb2c4486a8af280bf001477082c900421144023815300be1c4437786f700ca2cfc5858a9509862c32032cad915da0104577405f961e2bc45998aa1166e40141ee84eb0411011e4ce90d51321010e000804302f2035c0414043859205e41c1800502f222c4588846d154500f6023893880030004021824b000200f40028a2e80b717a42d6804f914a4362000c0050002011c00080051272000401e800504962cea024c29f13f1011e14f8a24807b00f402380051129011e01e8001000a2c8a021c0050095003e1df800e807b0efc0008005007a28942398ac5143d00f60008383000a11d42c4839d077e00f41618891056e2cd201ec9b1158a26da00dc4cb08ba4172007c51b056d000600081c11f1207f4000c001059a003c8698ee108a23e2400282c9009225442db824d0b36167c2ca8f81019e11f402382f700be010c00d865f007a013c264805b017e10d41ab401b8016006c04780f913e9017e5d681a706820eac02f803d009e132402d405f9232150c3544047a2a6106425485b10086078c314865f00362c1487e4001801e434c7708f890bae00141648049008e03dc242806f05ee167c7c0869919de0a3406384390002019402f406f801e0014023802701ee434c16680490592213c7c485690b6e16547c081f3008601bc01e818b11562fdc456406f9f123e041468cee808f003c86982cd000a0124164884f1dc211447c485d708fa011c34c8f3300de010c14f886503160352037cf810b2a166c115802f175a101c202802d805a017a036c5d511bd011e770847d059a3e2410583cd09763e04341868f09920e4a01ec08b03c607ac629400f807a3b842288f890a1e00141648951008e11f4013872b1dca1acc731806d1fe2288c00780e115e101b6590902f1639011e7c48201059a001425d863d032a011c1a2405f829e20f202dc0991786124a024ca15053e24a2021c8df126a2ae4499402d817a0a7c43240278ba617544ff40058006001200bc2550bd204d41f08abb0f0a15c436386cd0dc21a1c27182b4800b005c00280b7005a239c2968027048a010c016802700920b2405b8017000a239c4ac81ad13d2016c05b8017000a239c4ac81ad038218342b1805f059a1b247b88bb3017204a45aa405f802e02dc00288e712b206b40e080f7015e14f46a14049816e005c002802d11ce25640d682c913d2012402dc35d00490126021849f0bb208ac0134043816e005c002802d11ce14b40138245002e00b405b8a1d0086281c2358073185d010e05b8017000a00b44738959035a009c2ec8043094e048415f822b03a9010e00b80b710da3fcc00288e712b206b401a84e5145500b600280170a6a009c1228043004e0a7c05b8005002e0704016891f01c22344039821c805b005c00280b711a206c42ec849f005a01b2021c027000a005c05b8043048a0a7c49888d12222247a021c005002e009c05b8245053e176449888d10086210c2538121045624144a082550ba20aba021c1b10ba203740c582c30c2609e433c80770d4e) (ReplayFast.packedGroup 6 0xc630584510c0a17742dc8001048a2adc00887308047182c22886050be6175c0008a5d0966000c4e785d5001a29440348879094e453415e82c3146e259408881210886290c53a8df114e5004e01180030025008e001801f0002008c120896c8047000400189d714ee026c272804b0586006628a8034802700040da85fe80230ee4008400d88d612cc2f49005001a19c408b8398801b3c0480240078006001c304800100321f2c00386090006006400f8249002600040288f5f0e363a2c6ea800d006202bc047803909420114743838707863bc40118b8905de02da022c6150c32008a01cc0070c12000c00c801f04921c6c6ea808f00263d7c02280af1d1600c401c800100ce0bac03b8d53140609141354051800e18240018019003e0924009805104820172028c0070c12000c00c801f0026090412584a10c1200040388295150629dc29280790ef612dc190870300a22a02038c24b0c122894518852500e21dec03cc18507b501c625084b706421c0c012805186ea023a011c4a100020144147846f00e20a540128a3100462892038ca811506008c53b405d8002280c01c809100ce01dc022805d1baa26d408f812f03ae300a033c0010dea27e202ec001008a375423d89b503ae304408d8ce6808b02bc41440198006006200fc001050e2ddc000828700cd006614e82a30026000406889ce800f004c00080450006001c06885fc800f000c0228013003e00e400089d701ba001c07b8001141e299404d8489060600646ab40078026007c01c8003000201144eb80dd14ca026c24f8007060601746ac851514ed017600f809b008a000402e8d8b00e2092c541851b07b501c602e82490e350176022801f0002000c1438b2d11f5011600f8295053a0a64022800311cd011614a829d003e000c50980ff0136004c00084630606011424f800700e20174092824b039e41146ce8b59194d01c600980010006026c5098303008a127c0038d8b21b6367202ec09b0006284c1818d59049601c2022c489015e03dc00e8d56807300e414a829d000621b201cc00110fe0a8c0018858803f004c0008673000603dc01c801f10f621d443988590606038400c8d590a2a21e200fc039002619cc00180f70c161144000806500ba092c04482c5003e298c526817b14b9007e0008003002619cc07b803900ca182c02e824b01120b14228801f14f6294c0bd8a70803f000400180130ce603dc01c80650c1601741258451060600646ac851b14ae01146db401980020d4400c8637061e0c345f780a7003e042c0ef81a100f2046c3b78329183902264e889cb13aa0c0c28d85771ab22fbc6b2405d800219cc001803900ca004c07b860b08a201744e889cb11a6148418180531ab20064614405d80020a7c02e88ee810b000445f829f1289019606f80dd139100e614a80130ce6000c07b86050bba182c228803900ca283443089fb01be174c1258a110a3615dc6b2808517de09041fd8d59058e0c4c6a240859cfe1aba032c0130ce6000c30584510c0a177401c829500ca280425a87130d821cf482e8dda80cb0a54009800300ca0c0c433807b896a364a032c3dd01fe004c33980030c16114430285dd084e1af4338874f206e1d3201cc299052a20c447080830072236202ec8f5008f23b4776804586061abc35d842280730f7477680ff06061a6a019c4b51395004e00984a30936371401c8f63031202a471380bb02e20d0c7208003086201ec019403980723714009800101861c3c05484f5101a060404483d48073371400984a3049209043bd8b790ebe06240c08f6302da089c7f5837b10122d2c30e401389460004050809d014e01741d083a7074a06cc1e383a309363cc40098241044e2c6c0e1813f057200e430280450b6a171c0588f6c808b06cc2278489174602e40cf80ed06c215ba01cc09d0142029c02e81b30026090411383a703860ae41e383a1094616ec05882528027000405382cf0002029c02e80a10436000c143849b08a20f1c0d983b7008e004c056803903060bb42c880450dfe1c040d48bcb0d2e0214049833f00a6044a023c00100ba01941e386091b12011c1ed4065813a02f202ec06500023d8c02e8946816f29dc14a8a2480bb183c04e826f1ec6000c22883af096e12242ec8ba3016e017412080b9006602f67af871b020102e6251840907fe04040b5825917f10176137824f00ba08dc0198409020102de125810d0071019625180010bae182430586731e863db47b180030fb202dc7af8064816f000c0458032816b21f42bb887a809b01344c78245016a2b8a026c04d0586000c4fe404d800627f42ea804d15d22b9405b8ae2809b0004527800313fa013414b8aea809b013405c8001149d02e614c8916816b2b9457480b9016a263a05cc5d1000627f416180b78362057a05acae50a2209040728916815b2a0c14c8942814720e406e88d8805f062c017409f87222fc204dc0031456000414a8a7c81330efc16980a30e0204a434b833e812f241c0928986810302040018082812711fc23d8003011f281c000829514b1022e2ab84cd05ed021e2318e9881070a6414a88da810300044778001053e000c4e5407d874a1ef203dc40917d101e610380791866140c6224079866e0cc46c8401d80320d441868637003a04240b940738a4a146c50f407185f6))) (q (q (ReplayFast.packedGroup 6 0x1365ae804d009f000c506404d80063b844e8804d10ce01ec4e8404d87ba005c24d803909663e1433540179da216fc06d827d002e0134028805500b2280404e8a290146126c01c84b3009e0294077841913e5028e0268ed10b7e036c13e80550a0d02760268ed10b7e036c13e80550a0e016476885bf01b609f40268055140201442dc849b22a600e404e89f280ab3b4406d85bd0c162d747708b47082200ac695805480a3013476885bf01b609f42de8b5d141a014456d816501ba2282028ced10b7e036c13e8b5d009a0384506404d8c16013429b8050809b2d74051804d002e3b442df80db04fa16f405987b308220ba414a80ac81672b7c37e8ad8815b2844505897100bd028e02680db00a214c402c8ed10b7e09f42de8b5d0606028c3d98411007212ec4b8835108b63912051c303140a27fc2bb802709ca1c840338b67007212b41db89eb00f3128426c4059852a005a028c04d1da216fc06d827d00a2052c03c8059014501e606d80be80a3014400b8ed10b7e036c13e8059052a20c202cc299002d014602680171da216fc06d827d0b7a059414a829911b1013600b804d01c2014414c849b1da216fc06d827d01be20c2028c0e100a2013424d8ed10b7e036c13e853101be21ac12e886480a30384026849b1da216fc06d827d16ba037c430404d87de005c76885bf01b609f45ae8ee1009a038401c805111b6072c38a84b103ba12ec70c405196ba14c45088a0b05de04b2026c0e107ba005c76885bf01b609f401c845309663af435f86d51755005e5ae8ee1016602e403c804d002e038c43a887d00a202f443b405181663b8402680b9002e038c43e8b5d10ea02d403c8ed10b7e036c13e80590bba014443883970192211a00bc04d002e02e477080dd10e5013603c801701662d74770849b015a293452b8027009902b607080b880f3005c05c8ee101c2294a00bc0b90baa02cc06d8ed10b7a2d7477081650f662d1c20882e9002e297c43d8a4514f629a416283bd06d2133a00bced10b7a036c207861b1dc22d1c3d9841102ca02e405985dd0b76182c5ae80ad05d217540628a6310fa292458382c507c239cc53f8017147601844b5827500f1031628780c5004e28fa062c577077a12c475b40b981663b442df80db04fa182c28785dd0b7a2d7477089d113aa15dc05c87b3168e00e44e389710dd902e67708ed10b7e036c13e80b313aa27247708ed10b7e09f44e88b5d139609744e740b39da216fc06d827d0bba182c5ae8ee10a6e02e44e589d111a6273c18180c501662722062c60b0a6e02fe76885bd16ba3b8405f40b98c1614dc06d8ed10b7a2d7477080b9017f2d1c2088d2b1efa015205cced10b723b8407080bf22a602e205fcee101c229445298b5d149a28f4049804d093602e605c88728167115417780b2817b15dc02740b99da216fc06d827d1dc2019202cc9cf01c621e202bc05900ad01b62e8806c816f29ec1818a62816320bc17682eb14a102b65208a6701620bb40568a6d077604e453440b1815e0a7c478408f824a023a057ca690496200453640ad84da091468a40a794d609b468a824514d229b42f385110081009e22d8026814b00e41de83e108be1e4a050c16702c6187411b838f049d021e27281bc80870f8425a8043010d00be06f802e813b0bac15040938a2a0c1a048c51b0c3d023e29289a080ef11bc648407180e2000447c4071852a000c4724039800201c450d8a170a3601dc50e8a1509ca00e4228808f0346013417784f70dca1adc5e8408f942e28241818a1500e2286c4b887208073285c27289cd00e2286c03b8a1d16ba28242bb805d0606023c23180ff16ce0ba400e8d99007227ba047c25d009902260bd804c80e301dc50e80710a6e001a038c00100e101de03b8a1480f303640ce811c80ef00040da407191ba0a644e640698006277c00082951469019e292857709be1ba42c5405d8a4a2cf202dd03720f224da028c2f109ca144453080a50dbe064a025c22111a622fc0d888f2808b17a41ee88c68033006400fc003003d00661258539003101062ba83648033003414e8019013500e66c590f51f9d00c66c5813a8033003414a829d000628c4817873b0c6243140068295053a000c28d8a30800f00340038019052a0a740018a1c8033003414a8018804740bc45280408033000c003800d0532237412580070006003450b8a1b0aee18142f98a0901fe0004181851b1b1236745f78db0801b001c000800d00460064537402380020a8c0114019800e000400686050be6296c00c803112c60b0c4e68367110e074c25d8035896a0652018c00114d209145368a67100209c4011c0031399006630285dd000e00040068a69003209145368a670aee17446884019800e00040068a690006299c68a84e50031004e00189d4801b000c00380130046174430285f3000200d44e88a5f001a12cc529803112ce0b0c8a64035800e004c01186050be6000401c89cb008a13942e880010a2a003c01a8a63036209144b0404580020b0c0738961048a298a01cc4b3000e004c01185d10c16114430285b90002011428a8303060e016c1688039048a070402588d311d601a48a988328097000414f8221004a1e8c70140458966001c00980230ba2182c22880010a2a0c0c183805b05a2092c01cca7f13aa2924034841910f9) (ReplayFast.packedGroup 6 0x290c2bb82eb013101162ea85e70aee20041388d1080770bb449b8d63012100d60068019006a14dc7408033001600040158481007621e443e887504ba21ca01dc019001600ac240800d1d02183c2eb80011b8a1b2410082cb1b12022c6778ab321020a2c1ab81b3016100d600c80330c1e175c0068009000220cc01d86c8806700642eb800b001a002400080331d0200d441984a300623e04404861d0077166c29d4035801a14dc74085d70baa000401a84e50dfa00ec0e28a630902295c07082ef008900d6006800110f2128c0188201059e2024031861c8067006400ec00d0002007429b803314da1bf4533403380320074005800d0a6e143c000824112b61754000800f003f25ac02c8a74802b0004013801500990076005800d0a1e0024000801d11e601641228084803b002c00485e7000223a415e85d500e2004e2bb8d108017002400088d3001a006429b801313a21bf44e7400983c202ac0f0800b0532000414f87a10012007c2eb800b00021994404801d006a030c005801f053200342cf85d71012005c0248001053e1e8403e82cf032a093c03a803308fe0f4201ac053000219944048299053e005c7c78035007211fc2408f630686420433f8be906ad00d61df83b913aa454c4e3401d81760282004c00119de2c6c0c2816b02d2041425480bb0012034c054823105763d0a005c299053e007c00b800110b2002c67780531b1211f423f801d0072062c60b400b803e005c07b800b1e9e11f40008d8b101212040408407081207b42b58db907a20d5c33f8034801711f40008d8b1e9e002c0df807f00ae000414c804a80af11f40008d8b1e9e002c0df807f09020204203840903da015c85f804b052a00e4418828111a9015e02b859d061a0d5a02bc0f11976015c1ab40598586021a028c5ed0be223d201fc47504090076032887301c2216200bcee116ba182c015803f0a6e000c00b89cb0532236a00bc60b007e000c29b802b000a005c5ae8ee100a2007446940518c1600fc00185371dc2091402881c105320884035403f800600ac770803f139e00ec0158ee1007e00142bb8b5d1396139402c80390606019c5b38721076e271c256807880b300ac770800516ba009c4e5403f807600fc37e8004807f00ac002801716ba3b8400e8a0a8077000c01d802b000a005c5ae8ee113aa007607f830308c600746cc8d8b1aad00ee0158b5d00062842015c059005600ec1368ed10b7a182c5ae805f06d610443688f7f1f020f4458384bb03da0c3401f405f807601645ae8ee100c20a5402f406180760164015826d002e3b84030849b01ee01a489640618076016400b8b5d1dc20182034cd4f05de192a030c26d160e12ec6ae9081052a0c3405b8e4480bf298c22c8a5680b30a7c02c860b002e3b8414a803680b3182c29b8ee1053e0a5447940378a6e143c1228037117d010e52e8a67005a29ca015c60b008600ac5ae83511dc214dc002824504da01640418a5c80b309b418182950382012c2318df4808700ac01d8ee1225900ae174803b000a005c305850f1da217745ae8ee109ca0a54015805912d60b0c2d481b11b3619dc37586e70cf209dc12b80430a1e366c373866f03620b0c53184e503c202dc0648c7d0a1a15ec0e686590cc6083c1144059848200ec0158043853e01c2015c2451dc22d7430582950a6e00ac1a8826d0382012c2cf806e80770a5401d82e9000a0164021805f027212b41db84d91556128417b404396ba0014770804314b9016601d82e9000a2d74770804e80ab21d40138876809f013453088030db9013652e802714cd00ee01d8ee11da2005c14a8005004e01342de8a6709360dac43c8a51058a05ba026c005060612d4390403b852a00145ae8ee10dfa297200ac2d712c100165ae860b0a1e005c0028015007614c402a804d048226ea026cb5d1da216ec2ee860b0a1e001400a803b0a623b8400b805500b2175402783bf0c6a0132027c60b0a623b44002850f0bba16ec5ae82bd009e01041df82a90ae201845898b61152d018622d82dc80b3175458189a9164e423c15e80690082018459240558586015410e8b1c80ab0b0c2ea803700a900ee00280170c163b8401d850f006e29c414989328077005400285d516ba01ec495892300760af48a6403b80f6182c76885dd119a091428785bb1202016401d407b802a001400b860b0a1e3b442dd8b5d1dc201ec52f8a7114d2259c0d7809d1472016453c8cfb0dba398c7b0409d857a07a203dc29300090166122806080ab2c2c0bb8b32809f00540028b5d058a0b0c40a88511376267c20c845b09660efc1e884bb1ca100ee03880411275005676885bd009e1ecc002826d09360dac01d80f3002a03a2028c60b0a6e02aa027c0051dc2013c14a8a52809f00145ae8ee10936013c14a887a809f1754162872d0d6e4014026c29514bd00160018a1f009e01345008ed10b7a0dac174849f0936182c2878285072e2d240148004809f000c50f80030072013c22d80031da216e40278ee113a20134500805513e6016443385d1007212cc00b8b5d00a2453416089e3097635746c582111b56077c3d440598ba200e425985d7094e0294514914d045636e440e4055800600e402784b3009a280476885dd0b72129450f856b0ba2014420c9153004a36bc514405196924532027cb5d009d)) (q (ReplayFast.packedGroup 5 0x1c28786df0ce22f2c7b38eed11ae009420c8830800b0034002800b052a00640108038800b002c14a80190072005c2408007000a14dc2878e81001e288c50589ff0f8227c2007c00b052a006401c848108a2001400385371d021394007801113f627b40478c008023097401d89ea801f2814508805b13ed00360058295003200e400b8481000e001429b8e81004a003451180231415003637e8a0506162842002c00700160a5400c85370a1e00e47408a0d1452287c23185f1000a01040124005800a1204500802113e60eec5e586ff0b21002e0078009000223d4009800b001e005400685d50a1e000429b8a7b14e229a41df801f14a6068c52f801114720af431a4011801a004c00780010a1e14dc53d8a71002a29a400f8a5300160014228801d05da291425283bf0bae1b2c5de881d00210076006850f003a1a5434b86df09fe09c45df401d877e00342878001062a0cfc36981250b52007200fcf5705de023200ac00f0026002c002800d0a1e0004740848114a6005452f8a71188206c400ec24112cd0056004800f0026002c000800d000a120452980e11d02175428788ef1b6e23cc3598c4104e21caa009c00f00160a8c04d40118baa2f52007c019001e0054008801c801f0044019801900160024000800f1d02004c47488ed11de014477683dd0d5e1bec27288f2802700ac2288e810002004c51b8a5d14a217b41818eed07ba1abc35d8427022e1932009c02b08a20374006850f000213940098a330cee06c4120895e80270bbc32990d08023002c00c8011002a3a040198009000200ac2288013008e23ba009c02b08a2005474082c501ba003400085370026297459f8a5080270034287800109ca004c5318a5701ea3bb2009c2c50002004c1558a4c80270b142ea85ed0025005624080168023002c01980dd003200340048001001e068c00888f111de009c038803711e500460d1800d0c1e143c0008537002200a455b8043002a029c05740158002005400f400f80320034005802b08a200cc16285d5000200d429b800f14da0224533400f801e00bc52b40358066002400088f1005e23b2019c00b003200cc01a8045000200242eb8833022223ac01588f1007a12144778121004e01c201ec3b900120004005802b08a2068c47680e1007901162eb800d000214dc008811110f221dc43e80b500aa44940d18872802300ac228800d0a6e000402281a30022013453a4011800201240088a4114b60bb402e401180020124008804b00ce28fa025c00105da013a024ca6d14c6024c5244045801a143c000804514da29d452b8a4909ca025a022c00d0a1e00040228a6714a2) (ReplayFast.packedGroup 4 0x3000a092c0004005800a002c14a8019000e28a40048a11096603fc2f78a23002e114428a8093060600b44fb8429004a1afc20c86d5033621aa004c00b052a006400380051446005c22881a3140a0bbc04f8a04800f002c14a8019002e11440028007143e12c400d4007800e0014005829500320efc00f800d0346005c22885eb001207d4506400d940200262bb880321cd001e005829500e50006002800b052a0064004801708a20004038800711b6237c29284b318c1001e0048005000201c40058295003217cc0d1860511b2143c00f88de80030024003800b052a006400b8451000a000447088df0a2a139400680810346236404b88d70832442c012400d83ba238400b84c7082a024c24288d7094e454c2b480c100620252003c00b052a0024418800711c2237c28a800b052a002400c88e1002e114400284e5001a235c04980970102068c46c400d8012002c14a8005094a00bc46c400780160a5400488df00160a54004801911c2001c0128831000a145403b88d9034600b446d40078012002c14a88310032175c22188bd045600240388005007e1b4c004806d1a41001600582950032002401c8e81000a236c00b8451000e1af409e400780160a5400480050032237c01c8017090223642288e8111b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29828 : (runProg 6 (evenMask 217) (s29828,get4 s29828 0) p29828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h45 h46 h54 h63 h64 h76 h80 h94 h96 h100 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u95 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96) u128 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u87 := (R u95 (R u88 (R u71 Z1163 71) 88) 95)
  have u24 := (R u88 Z1182 88)
  have u31 := (R u95 Z1553 95)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29828 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4662,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u88 Z1015 88),(R Z5377 u115 115),(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨Z2166,Z6713,Z2166,Z2166⟩,⟨(R Z3092 u64 64),Z7562,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z288,Z4968,Z288,Z288⟩,⟨(R (R Z1340 u92 92) u94 94),Z5504,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2280,Z6816,Z2280,Z2280⟩,Z3589⟩,⟨⟨Z519,(R Z5110 u115 115),Z519,Z519⟩,⟨Z1765,(R Z5796 u114 114),Z1765,Z1765⟩,⟨Z2619,(R Z6940 u80 80),Z2619,Z2619⟩,Z3828⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5259,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1972,Z6100,Z1972,Z1972⟩,⟨(R (R Z2874 u87 87) u115 115),Z7202,(R (R Z2874 u87 87) u115 115),(R (R Z2874 u87 87) u115 115)⟩,(R Z4172 u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4702 u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z5404 u114 114),Z1076,Z1076⟩,⟨Z2207,Z6742,Z2207,Z2207⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7798,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5024 u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1409 28),(R Z5574 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2388 126),Z6864,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3671⟩,⟨⟨(R u12 Z557 12),Z5158,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u36 Z1826 36),(R Z5840 u114 114),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2676 36),Z7055,(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z3866⟩,⟨⟨(R u65 Z851 65),Z5281,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2007 71),Z6232,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2925 u128 128),Z7278,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4256⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4918,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 (R u88 Z1219 88) 96),Z5457,(R u96 (R u88 Z1219 88) 96),(R u96 (R u88 Z1219 88) 96)⟩,⟨Z2234,Z6761,Z2234,Z2234⟩,⟨Z3385,Z7824,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z367 71),Z5059,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1510 62),Z5723,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6881,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3722⟩,⟨⟨Z646,Z5188,Z646,Z646⟩,⟨Z1871,Z5869,Z1871,Z1871⟩,⟨(R (R Z2718 u100 100) u114 114),Z7092,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z4052⟩,⟨⟨(R Z912 u114 114),Z5308,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z2054,(R Z6340 u80 80),Z2054,Z2054⟩,⟨(R u121 Z2958 121),(R Z7398 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4342⟩⟩,⟨⟨⟨Z194,Z4943,Z194,Z194⟩,⟨(R u121 Z1271 121),Z5477,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2250 36),(R Z6791 u80 80),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3506⟩,⟨⟨(R u12 Z456 12),(R Z5083 u115 115),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u65 Z1701 65),Z5759,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6909,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3778⟩,⟨⟨(R Z678 u46 46),Z5213,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1937,Z6005,Z1937,Z1937⟩,⟨Z2771,Z7169,Z2771,Z2771⟩,Z4116⟩,⟨⟨Z970,(R Z5334 u114 114),Z970,Z970⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6484,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z3020 57),(R Z7483 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4570 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4675 u114 114) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z5383,Z1032,Z1032⟩,⟨Z2177,Z6723,Z2177,Z2177⟩,⟨(R Z3121 u92 92),Z7576,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z293,Z4976,Z293,Z293⟩,⟨(R u95 Z1379 95),(R Z5537 u115 115),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6823,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3613⟩,⟨⟨(R Z543 u76 76),Z5139,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1813 u100 100),Z5800,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2634,Z7010,Z2634,Z2634⟩,Z3833⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5264,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1976,Z6138,Z1976,Z1976⟩,⟨Z2878,Z7220,Z2878,Z2878⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4714,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5409 u115 115),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2214,Z6746,Z2214,Z2214⟩,⟨Z3322,Z7806,Z3322,Z3322⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5039,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1447,Z5581,Z1447,Z1447⟩,⟨(R u126 Z2394 126),Z6868,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3677⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5172 u114 114),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u36 Z1830 36),(R Z5845 u115 115),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2680 36),Z7062,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3875⟩,⟨⟨Z864,(R Z5293 u115 115),Z864,Z864⟩,⟨(R u71 Z2016 71),Z6248,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z7285,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4278⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 (R u88 Z1225 88) 96),Z5461,(R u96 (R u88 Z1225 88) 96),(R u96 (R u88 Z1225 88) 96)⟩,⟨Z2238,Z6765,Z2238,Z2238⟩,⟨Z3443,Z7830,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z415 65),Z5066,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5736,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2463,(R Z6886 u80 80),Z2463,Z2463⟩,Z3738⟩,⟨⟨(R Z651 u109 109),Z5197,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1900,Z5961,Z1900,Z1900⟩,⟨(R (R Z2740 u54 54) u61 61),Z7145,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4062⟩,⟨⟨(R Z916 u114 114),Z5317,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2070,Z6380,Z2070,Z2070⟩,⟨(R u121 Z2962 121),(R Z7417 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4948,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5489 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z6800,Z2254,Z2254⟩,Z3527⟩,⟨⟨Z476,Z5088,Z476,Z476⟩,⟨Z1712,Z5771,Z1712,Z1712⟩,⟨(R u57 Z2515 57),Z6915,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3784⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5218,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6016,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z7176,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4130⟩,⟨⟨(R u28 Z979 28),Z5338,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2123 121),Z6636,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7498,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4682 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,Z5387,Z1054,Z1054⟩,⟨Z2186,Z6727,Z2186,Z2186⟩,⟨(R u62 Z3190 62),Z7615,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z297,Z5008,Z297,Z297⟩,⟨(R Z1391 u92 92),Z5544,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u45 Z2308 45),Z6856,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3649⟩,⟨⟨(R u12 Z548 12),Z5145,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1817 u115 115),(R Z5805 u114 114),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2667,Z7029,Z2667,Z2667⟩,Z3840⟩,⟨⟨(R u1 Z814 1),(R Z5271 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1986 7),(R Z6174 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),Z7267,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4905,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1105 88),Z5415,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2220,Z6750,Z2220,Z2220⟩,⟨Z3335,Z7811,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z338 7),(R Z5045 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5711 u114 114),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u63 (R u45 Z2404 45) 63),Z6872,(R u63 (R u45 Z2404 45) 63),(R u63 (R u45 Z2404 45) 63)⟩,Z3708⟩,⟨⟨Z599,Z5176,Z599,Z599⟩,⟨(R u36 Z1834 36),(R (R Z5853 u114 114) u115 115),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2684,(R Z7070 u80 80),Z2684,Z2684⟩,Z3879⟩,⟨⟨Z882,(R (R Z5298 u114 114) u115 115),Z882,Z882⟩,⟨(R u71 Z2022 71),Z6292,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2950 121),Z7292,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4295 u115 115)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4932 u115 115),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1235,(R Z5467 u114 114),Z1235,Z1235⟩,⟨Z2242,(R Z6779 u80 80),Z2242,Z2242⟩,⟨Z3458,Z7843,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z424 65),Z5071,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,(R Z5741 u114 114),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),Z6893,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3758⟩,⟨⟨Z655,(R Z5202 u114 114),Z655,Z655⟩,⟨Z1920,(R Z5970 u80 80),Z1920,Z1920⟩,⟨Z2748,Z7149,Z2748,Z2748⟩,(R Z4098 u114 114)⟩,⟨⟨Z942,(R Z5322 u115 115),Z942,Z942⟩,⟨(R Z2077 u100 100),Z6428,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7466 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4408⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4955,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z1299 28),(R (R Z5494 u114 114) u115 115),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u12 Z2258 12),Z6804,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3563⟩,⟨⟨Z486,Z5095,Z486,Z486⟩,⟨Z1729,(R Z5776 u114 114),Z1729,Z1729⟩,⟨(R (R Z2556 u114 114) u115 115),Z6924,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3801⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5225,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1954,Z6028,Z1954,Z1954⟩,⟨Z2825,(R Z7194 u80 80),Z2825,Z2825⟩,Z4152⟩,⟨⟨(R u88 Z997 88),(R Z5367 u114 114),(R u88 Z997 88),(R u88 Z997 88)⟩,⟨Z2145,Z6656,Z2145,Z2145⟩,⟨(R u57 Z3034 57),Z7545,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4603 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4695 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u87 87),Z5399,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2196,Z6735,Z2196,Z2196⟩,⟨(R u126 Z3204 126),Z7627,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z319 71),Z5017,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5568,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),Z6860,(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,Z3656⟩,⟨⟨(R u12 Z553 12),(R Z5151 u114 114),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u36 Z1822 36),Z5812,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2671,Z7046,Z2671,Z2671⟩,Z3860⟩,⟨⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),Z6208,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2916,Z7274,Z2916,Z2916⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4911,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),(R Z5426 u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,Z6757,Z2224,Z2224⟩,⟨Z3375,Z7818,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z361 71),Z5052,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 Z1487 95),Z5715,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2434,Z6876,Z2434,Z2434⟩,Z3715⟩,⟨⟨Z620,(R Z5181 u114 114),Z620,Z620⟩,⟨(R u36 Z1838 36),(R Z5858 u114 114),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),(R Z7078 u80 80),(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,Z3883⟩,⟨⟨Z901,(R Z5303 u115 115),Z901,Z901⟩,⟨(R u36 Z2041 36),(R Z6324 u80 80),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2954 121),(R Z7299 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4308⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4937,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u57 Z1248 57),Z5471,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2246 12),(R Z6787 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3500,Z7848,Z3500,Z3500⟩⟩,⟨⟨Z436,Z5078,Z436,Z436⟩,⟨(R u65 Z1694 65),(R Z5755 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u128 128),Z6897,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3763⟩,⟨⟨Z669,Z5206,Z669,Z669⟩,⟨Z1924,Z5980,Z1924,Z1924⟩,⟨Z2766,Z7156,Z2766,Z2766⟩,Z4108⟩,⟨⟨(R (R Z966 u87 87) u115 115),Z5329,(R (R Z966 u87 87) u115 115),(R (R Z966 u87 87) u115 115)⟩,⟨(R Z2082 u100 100),Z6448,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7474 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4535 u115 115)⟩⟩,⟨⟨⟨Z268,(R Z4960 u114 114),Z268,Z268⟩,⟨Z1322,(R Z5499 u115 115),Z1322,Z1322⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6812,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3570⟩,⟨⟨(R Z490 u76 76),Z5099,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1760 u100 100),(R Z5781 u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2582 u54 54),(R Z6933 u80 80),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3808⟩,⟨⟨(R u7 Z714 7),Z5231,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1962,(R Z6044 u80 80),Z1962,Z1962⟩,⟨(R u63 Z2836 63),(R Z7198 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4164⟩,⟨⟨Z1006,Z5371,Z1006,Z1006⟩,⟨(R Z2161 u46 46),Z6688,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3069 u115 115) u127 127),Z7550,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩,(R Z4650 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4666,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1020 u92 92),Z5378,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2167,Z6714,Z2167,Z2167⟩,⟨Z3105,Z7564,Z3105,Z3105⟩⟩,⟨⟨Z289,Z4969,Z289,Z289⟩,⟨Z1341,Z5506,Z1341,Z1341⟩,⟨(R Z2289 u100 100),Z6817,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3591⟩,⟨⟨Z535,Z5111,Z535,Z535⟩,⟨(R u36 Z1773 36),(R Z5797 u115 115),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2620,Z6956,Z2620,Z2620⟩,Z3829⟩,⟨⟨(R u71 Z746 71),Z5261,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1973,Z6104,Z1973,Z1973⟩,⟨(R (R Z2875 u87 87) u127 127),Z7207,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,Z4174⟩⟩,⟨⟨⟨Z35,(R Z4703 u115 115),Z35,Z35⟩,⟨Z1081,(R Z5405 u114 114),Z1081,Z1081⟩,⟨Z2210,Z6743,Z2210,Z2210⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7799,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5036 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5575 u114 114),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u126 Z2390 126),Z6865,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3672⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5160 u115 115),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u36 Z1827 36),(R Z5841 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2677,Z7056,Z2677,Z2677⟩,Z3868⟩,⟨⟨(R u65 Z853 65),Z5282,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2010 71),(R Z6236 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),Z7280,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4260⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4919,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z5458 u114 114),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2235,Z6762,Z2235,Z2235⟩,⟨Z3388,Z7825,Z3388,Z3388⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z5062,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u62 Z1518 62),(R Z5732 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2452 u127 127),Z6883,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3733⟩,⟨⟨(R Z647 u109 109),Z5190,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u45 Z1879 45),Z5890,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2719,Z7093,Z2719,Z2719⟩,Z4056⟩,⟨⟨(R Z913 u114 114),Z5310,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2058,(R Z6344 u80 80),Z2058,Z2058⟩,⟨(R u121 Z2959 121),(R Z7403 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4945,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1274 121),Z5478,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6793,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3519⟩,⟨⟨Z459,Z5084,Z459,Z459⟩,⟨(R u65 Z1703 65),(R Z5768 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6911,Z2507,Z2507⟩,Z3780⟩,⟨⟨Z683,Z5215,Z683,Z683⟩,⟨(R (R Z1945 u46 46) u54 54),Z6006,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),Z7171,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4124⟩,⟨⟨(R u28 Z972 28),(R Z5335 u115 115),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2112 121),Z6492,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),(R Z7484 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4571 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4676 u114 114) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R Z5384 u114 114),Z1044,Z1044⟩,⟨Z2180,Z6724,Z2180,Z2180⟩,⟨(R (R Z3123 u92 92) u128 128),Z7605,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z294,Z4977,Z294,Z294⟩,⟨Z1381,Z5538,Z1381,Z1381⟩,⟨(R (R Z2293 u76 76) u100 100),Z6825,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3620⟩,⟨⟨(R Z544 u76 76),Z5141,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5802 u114 114) u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2635,Z7015,Z2635,Z2635⟩,Z3835⟩,⟨⟨(R u12 Z771 12),Z5266,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,⟨(R (R Z2899 u54 54) u64 64),Z7225,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1101 u54 54),(R Z5410 u115 115),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2216,Z6747,Z2216,Z2216⟩,⟨Z3326,Z7808,Z3326,Z3326⟩⟩,⟨⟨Z334,(R (R Z5042 u114 114) u115 115),Z334,Z334⟩,⟨Z1455,Z5584,Z1455,Z1455⟩,⟨(R Z2396 u109 109),Z6869,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3679⟩,⟨⟨(R u12 Z564 12),(R Z5173 u115 115),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u36 Z1831 36),Z5847,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2681,Z7063,Z2681,Z2681⟩,Z3876⟩,⟨⟨Z875,Z5294,Z875,Z875⟩,⟨(R u71 Z2018 71),Z6272,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z7287,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4286⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 (R u88 Z1226 88) 96),Z5462,(R u96 (R u88 Z1226 88) 96),(R u96 (R u88 Z1226 88) 96)⟩,⟨Z2239,Z6773,Z2239,Z2239⟩,⟨Z3452,Z7831,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z418 65),(R Z5067 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u95 Z1582 95) 96),(R (R Z5738 u114 114) u115 115),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6887,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3739⟩,⟨⟨Z652,Z5198,Z652,Z652⟩,⟨Z1903,Z5962,Z1903,Z1903⟩,⟨(R (R Z2741 u54 54) u61 61),Z7146,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4068⟩,⟨⟨Z926,Z5318,Z926,Z926⟩,⟨Z2071,Z6392,Z2071,Z2071⟩,⟨(R u121 Z2963 121),(R Z7428 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4949,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1280 121),Z5490,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2255 12),Z6801,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3530⟩,⟨⟨Z483,Z5091,Z483,Z483⟩,⟨(R u36 Z1723 36),Z5772,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2518 57),Z6918,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3786⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5219,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1951,Z6020,Z1951,Z1951⟩,⟨(R u126 Z2813 126),(R Z7188 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4136⟩,⟨⟨(R u28 Z984 28),Z5363,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2125 121),Z6640,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7499,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4598 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4684 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1058,Z5388,Z1058,Z1058⟩,⟨Z2187,Z6731,Z2187,Z2187⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7621,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z298,Z5010,Z298,Z298⟩,⟨(R u28 Z1396 28),Z5549,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u45 Z2310 45),Z6857,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3651⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5146,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u36 Z1819 36),(R Z5807 u115 115),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2668,Z7037,Z2668,Z2668⟩,Z3854⟩,⟨⟨(R u1 Z817 1),(R Z5272 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1987 7),(R Z6176 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u88 Z2908 88),Z7268,(R u88 Z2908 88),(R u88 Z2908 88)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4906,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1114 88),Z5421,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2221,Z6751,Z2221,Z2221⟩,⟨Z3341,Z7813,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z339 7),(R Z5047 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5712 u115 115),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u63 Z2407 63),Z6873,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3710⟩,⟨⟨(R u45 Z603 45),(R (R Z5178 u114 114) u115 115),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u36 Z1835 36),(R (R Z5854 u114 114) u115 115),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2685 36),(R Z7074 u80 80),(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z3880⟩,⟨⟨Z885,(R Z5299 u114 114),Z885,Z885⟩,⟨(R u71 Z2023 71),(R Z6294 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),(R Z7293 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4298⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4933,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u57 Z1239 57),(R Z5468 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z6780 u80 80),Z2243,Z2243⟩,⟨Z3469,Z7844,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z427 65),Z5073,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),(R Z5745 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2481,Z6894,Z2481,Z2481⟩,Z3759⟩,⟨⟨Z657,(R Z5203 u115 115),Z657,Z657⟩,⟨(R Z1921 u109 109),(R Z5972 u80 80),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2757,Z7150,Z2757,Z2757⟩,(R Z4102 u115 115)⟩,⟨⟨Z943,Z5323,Z943,Z943⟩,⟨(R Z2078 u100 100),Z6432,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7467 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4412⟩⟩,⟨⟨⟨Z247,Z4956,Z247,Z247⟩,⟨(R u28 Z1300 28),(R Z5495 u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2259 36),Z6806,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3564⟩,⟨⟨(R Z487 u76 76),(R Z5096 u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1743,(R Z5777 u114 114),Z1743,Z1743⟩,⟨Z2570,Z6925,Z2570,Z2570⟩,Z3803⟩,⟨⟨Z705,Z5228,Z705,Z705⟩,⟨Z1956,Z6030,Z1956,Z1956⟩,⟨Z2826,(R Z7195 u80 80),Z2826,Z2826⟩,Z4154⟩,⟨⟨Z1000,(R Z5368 u115 115),Z1000,Z1000⟩,⟨Z2151,Z6660,Z2151,Z2151⟩,⟨(R u121 Z3047 121),Z7547,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4696 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1073 u87 87),Z5400,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2198,Z6736,Z2198,Z2198⟩,⟨(R u126 Z3207 126),Z7632,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z320 71),Z5018,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1403 28),Z5569,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6861,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3658⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5152 u115 115),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u36 Z1823 36),Z5814,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2672 36),Z7048,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3861⟩,⟨⟨(R u65 Z845 65),Z5278,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1995 7),Z6212,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u88 Z2917 88),Z7275,(R u88 Z2917 88),(R u88 Z2917 88)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4914,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),Z5428,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2225,Z6758,Z2225,Z2225⟩,⟨Z3378,Z7820,Z3378,Z3378⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z5054,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R Z1498 u94 94),Z5718,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6878,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3716⟩,⟨⟨Z626,(R Z5183 u115 115),Z626,Z626⟩,⟨(R u36 Z1839 36),(R Z5860 u114 114),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),(R Z7079 u80 80),(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,Z3884⟩,⟨⟨Z904,(R Z5304 u115 115),Z904,Z904⟩,⟨(R u36 Z2042 36),(R Z6328 u80 80),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2955 121),(R Z7300 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4326⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4938,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u121 Z1265 121),Z5474,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2247 36),(R Z6788 u80 80),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3501⟩,⟨⟨Z440,Z5079,Z440,Z440⟩,⟨(R u65 Z1695 65),(R Z5756 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6898,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3764⟩,⟨⟨(R Z674 u46 46),Z5208,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1925,Z5984,Z1925,Z1925⟩,⟨Z2767,Z7158,Z2767,Z2767⟩,Z4110⟩,⟨⟨(R Z967 u115 115),Z5330,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z2083,Z6468,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7475 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4546⟩⟩,⟨⟨⟨Z269,(R Z4961 u115 115),Z269,Z269⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5500 u115 115),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2269,Z6813,Z2269,Z2269⟩,Z3581⟩,⟨⟨(R Z492 u76 76),Z5100,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5783,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2584,(R Z6934 u80 80),Z2584,Z2584⟩,Z3823⟩,⟨⟨(R u7 Z716 7),Z5232,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1966,Z6056,Z1966,Z1966⟩,⟨(R u63 Z2843 63),(R Z7199 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4166 u114 114)⟩,⟨⟨(R u88 Z1008 88),Z5373,(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R Z2162 u46 46),Z6700,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3071,Z7554,Z3071,Z3071⟩,(R Z4654 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5379,Z1023,Z1023⟩,⟨Z2173,Z6715,Z2173,Z2173⟩,⟨(R (R Z3119 u92 92) u128 128),Z7565,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z290,(R Z4974 u115 115),Z290,Z290⟩,⟨(R u28 Z1343 28),Z5532,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6821,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3593⟩,⟨⟨(R Z540 u76 76),Z5113,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1791,Z5798,Z1791,Z1791⟩,⟨Z2623,Z6974,Z2623,Z2623⟩,Z3830⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5262 u114 114),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1974,Z6108,Z1974,Z1974⟩,⟨(R (R (R Z2876 u87 87) u115 115) u127 127),Z7212,(R (R (R Z2876 u87 87) u115 115) u127 127),(R (R (R Z2876 u87 87) u115 115) u127 127)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4704 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z5406 u114 114),Z1082,Z1082⟩,⟨Z2212,Z6744,Z2212,Z2212⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7800,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5037 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5577 u115 115),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u126 Z2391 126),Z6866,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3674⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5161,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u36 Z1828 36),(R Z5843 u115 115),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2678 36),Z7060,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3873⟩,⟨⟨(R u65 Z854 65),Z5283,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2012 71),Z6240,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),Z7283,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4921,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z5459 u115 115),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2236,Z6763,Z2236,Z2236⟩,⟨Z3390,Z7827,Z3390,Z3390⟩⟩,⟨⟨Z387,Z5063,Z387,Z387⟩,⟨(R u62 Z1519 62),(R Z5733 u115 115),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6884,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3735⟩,⟨⟨(R Z649 u109 109),Z5193,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1894,Z5956,Z1894,Z1894⟩,⟨Z2731,Z7101,Z2731,Z2731⟩,Z4058⟩,⟨⟨(R Z914 u114 114),Z5313,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2059,(R Z6348 u80 80),Z2059,Z2059⟩,⟨(R u121 Z2960 121),(R Z7405 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4946 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z5479,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2252 12),Z6798,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3521⟩,⟨⟨Z472,Z5085,Z472,Z472⟩,⟨(R u65 Z1704 65),(R Z5769 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z6912,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩,⟨⟨Z685,(R Z5216 u114 114),Z685,Z685⟩,⟨(R (R Z1948 u46 46) u54 54),Z6008,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z7172,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4126⟩,⟨⟨Z973,Z5336,Z973,Z973⟩,⟨(R u121 Z2117 121),Z6612,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z7493,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4678 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z5385 u115 115),Z1046,Z1046⟩,⟨Z2183,Z6725,Z2183,Z2183⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7607,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z295,Z5005,Z295,Z295⟩,⟨(R u95 Z1384 95),Z5539,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6827,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3642⟩,⟨⟨Z545,(R Z5142 u114 114),Z545,Z545⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5803 u114 114),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2637,Z7022,Z2637,Z2637⟩,Z3837⟩,⟨⟨(R Z782 u32 32),Z5268,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u7 Z1981 7),Z6168,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),Z7265,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5412,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2217,Z6748,Z2217,Z2217⟩,⟨Z3328,Z7809,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z335 7),(R Z5043 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1464,Z5708,Z1464,Z1464⟩,⟨Z2401,Z6870,Z2401,Z2401⟩,Z3696⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5174,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u36 Z1832 36),Z5848,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2682 36),(R Z7068 u80 80),(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z3877⟩,⟨⟨Z877,Z5295,Z877,Z877⟩,⟨(R u71 Z2019 71),Z6276,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7288,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4930,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5464,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2240,Z6774,Z2240,Z2240⟩,⟨Z3454,Z7832,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z421 65),(R Z5068 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u95 Z1585 95) 96),(R Z5739 u114 114),(R u96 (R u95 Z1585 95) 96),(R u96 (R u95 Z1585 95) 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6888,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3741⟩,⟨⟨Z653,Z5199,Z653,Z653⟩,⟨Z1909,Z5964,Z1909,Z1909⟩,⟨(R (R Z2743 u54 54) u61 61),Z7147,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4082⟩,⟨⟨Z938,Z5320,Z938,Z938⟩,⟨Z2072,Z6400,Z2072,Z2072⟩,⟨(R u121 Z2964 121),(R Z7462 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4394⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4950,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1288,Z5491,Z1288,Z1288⟩,⟨(R u36 Z2256 36),Z6802,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3531⟩,⟨⟨Z484,Z5092,Z484,Z484⟩,⟨(R u36 Z1724 36),(R (R Z5774 u114 114) u115 115),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2550 121),Z6919,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3787⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5220,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1952,Z6022,Z1952,Z1952⟩,⟨(R u126 Z2818 126),(R Z7189 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4146⟩,⟨⟨(R u28 Z985 28),Z5364,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2131 u109 109),Z6644,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3032 57),Z7539,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4600 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4686 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1067,(R Z5397 u114 114),Z1067,Z1067⟩,⟨Z2189,Z6732,Z2189,Z2189⟩,⟨(R u126 Z3197 126),Z7624,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5015 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5553 u114 114),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),Z6858,(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,Z3653⟩,⟨⟨(R u12 Z551 12),Z5148,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u36 Z1820 36),(R Z5808 u115 115),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2669 36),(R Z7038 u80 80),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3858⟩,⟨⟨(R u1 Z823 1),Z5273,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),Z6180,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u88 Z2911 88),Z7270,(R u88 Z2911 88),(R u88 Z2911 88)⟩,(R Z4235 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4907,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1115 88),Z5424,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2222,Z6752,Z2222,Z2222⟩,⟨Z3372,Z7816,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z341 7),(R Z5049 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1472 u61 61),Z5713,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 (R u45 Z2413 45) 63),Z6874,(R u63 (R u45 Z2413 45) 63),(R u63 (R u45 Z2413 45) 63)⟩,Z3712⟩,⟨⟨(R u45 Z609 45),(R Z5179 u114 114),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u36 Z1836 36),(R (R Z5855 u114 114) u115 115),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2686 36),(R Z7075 u80 80),(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z3881⟩,⟨⟨Z892,(R Z5300 u114 114),Z892,Z892⟩,⟨Z2024,(R Z6300 u80 80),Z2024,Z2024⟩,⟨(R u121 Z2952 121),(R Z7294 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4300⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4934,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u57 Z1242 57),Z5469,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2244 36),(R Z6785 u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3470,Z7846,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z428 65),Z5074,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),Z5748,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z6895,Z2485,Z2485⟩,Z3760⟩,⟨⟨Z658,Z5204,Z658,Z658⟩,⟨(R Z1922 u109 109),Z5974,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2758,Z7153,Z2758,Z2758⟩,(R Z4103 u115 115)⟩,⟨⟨Z945,Z5324,Z945,Z945⟩,⟨(R Z2079 u100 100),Z6436,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7468 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4416⟩⟩,⟨⟨⟨Z265,Z4957,Z265,Z265⟩,⟨(R u28 Z1302 28),(R Z5496 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6810,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3566⟩,⟨⟨(R Z488 u76 76),(R Z5097 u115 115),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1756,(R Z5779 u115 115),Z1756,Z1756⟩,⟨Z2576,Z6926,Z2576,Z2576⟩,Z3805⟩,⟨⟨(R u7 Z707 7),(R Z5229 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1957,Z6032,Z1957,Z1957⟩,⟨(R u63 Z2827 63),(R Z7196 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4156⟩,⟨⟨(R u88 Z1002 88),Z5369,(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨(R Z2157 u46 46),Z6672,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3048 121),Z7548,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4698 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1074,Z5401,Z1074,Z1074⟩,⟨Z2200,Z6740,Z2200,Z2200⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7665,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z5019,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5570,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R (R u45 Z2321 45) u61 61),Z6862,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,Z3663⟩,⟨⟨(R u12 Z555 12),Z5153,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u36 Z1824 36),(R (R Z5838 u114 114) u115 115),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2674 36),Z7052,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3862⟩,⟨⟨(R u65 Z847 65),(R Z5279 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),Z6220,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u88 Z2920 88),Z7276,(R u88 Z2920 88),(R u88 Z2920 88)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4915 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z5454,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2230,Z6759,Z2230,Z2230⟩,⟨Z3382,Z7821,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z364 71),Z5057,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1507 62),(R Z5719 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2449 u109 109),Z6879,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3718⟩,⟨⟨Z628,(R Z5184 u115 115),Z628,Z628⟩,⟨(R u36 Z1842 36),(R Z5864 u115 115),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z7089,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,Z3885⟩,⟨⟨Z907,(R Z5305 u115 115),Z907,Z907⟩,⟨Z2044,(R Z6332 u80 80),Z2044,Z2044⟩,⟨(R u121 Z2956 121),(R Z7301 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4330⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4941,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u121 Z1268 121),(R Z5475 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,(R Z6789 u80 80),Z2248,Z2248⟩,Z3503⟩,⟨⟨(R u12 Z452 12),Z5081,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u65 Z1698 65),Z5757,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6899,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3775⟩,⟨⟨(R Z675 u46 46),Z5211,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1928,Z6000,Z1928,Z1928⟩,⟨Z2769,Z7167,Z2769,Z2769⟩,Z4112⟩,⟨⟨(R (R Z968 u87 87) u115 115),Z5331,(R (R Z968 u87 87) u115 115),(R (R Z968 u87 87) u115 115)⟩,⟨(R u57 Z2086 57),Z6472,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R Z7476 u80 80),Z3018,Z3018⟩,Z4562⟩⟩,⟨⟨⟨Z270,Z4963,Z270,Z270⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5501 u115 115),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2271,Z6814,Z2271,Z2271⟩,Z3583⟩,⟨⟨Z493,Z5104,Z493,Z493⟩,⟨(R (R Z1762 u100 100) u114 114),Z5784,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2585 u54 54),(R Z6938 u80 80),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3826⟩,⟨⟨(R u7 Z720 7),Z5233,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1969,Z6080,Z1969,Z1969⟩,⟨Z2854,(R Z7200 u80 80),Z2854,Z2854⟩,(R Z4168 u114 114)⟩,⟨⟨(R u88 Z1009 88),Z5375,(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨Z2163,Z6704,Z2163,Z2163⟩,⟨(R u28 Z3080 28),Z7557,(R u28 Z3080 28),(R u28 Z3080 28)⟩,(R Z4655 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4674 u114 114) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5380,Z1025,Z1025⟩,⟨Z2175,(R Z6716 u80 80),Z2175,Z2175⟩,⟨(R (R Z3120 u92 92) u128 128),Z7566,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z291,Z4975,Z291,Z291⟩,⟨(R u28 Z1349 28),Z5535,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2291 u76 76),Z6822,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3596⟩,⟨⟨(R Z541 u76 76),Z5138,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1802,Z5799,Z1802,Z1802⟩,⟨Z2632,Z6976,Z2632,Z2632⟩,Z3831⟩,⟨⟨(R u71 Z749 71),(R Z5263 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1975,(R Z6112 u80 80),Z1975,Z1975⟩,⟨(R (R (R Z2877 u87 87) u115 115) u127 127),Z7219,(R (R (R Z2877 u87 87) u115 115) u127 127),(R (R (R Z2877 u87 87) u115 115) u127 127)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1084,(R Z5408 u115 115),Z1084,Z1084⟩,⟨Z2213,Z6745,Z2213,Z2213⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7801,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z5038,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z5578 u115 115),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u126 Z2393 126),Z6867,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3675⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5163,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u36 Z1829 36),(R Z5844 u115 115),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2679,Z7061,Z2679,Z2679⟩,Z3874⟩,⟨⟨(R u65 Z856 65),(R Z5292 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2013 71),Z6244,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z7284,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4276⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 Z1224 88),Z5460,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2237,(R Z6764 u80 80),Z2237,Z2237⟩,⟨Z3425,Z7828,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z398 1),Z5064,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1520 62),Z5734,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2454,Z6885,Z2454,Z2454⟩,Z3737⟩,⟨⟨(R Z650 u109 109),Z5194,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1898,Z5960,Z1898,Z1898⟩,⟨Z2735,Z7112,Z2735,Z2735⟩,Z4060⟩,⟨⟨(R Z915 u114 114),Z5316,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2064,Z6370,Z2064,Z2064⟩,⟨(R u121 Z2961 121),(R Z7409 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4358⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4947 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5488 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2253 36),Z6799,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3524⟩,⟨⟨Z473,Z5086,Z473,Z473⟩,⟨Z1706,Z5770,Z1706,Z1706⟩,⟨(R u57 Z2512 57),Z6913,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩,⟨⟨Z696,(R Z5217 u115 115),Z696,Z696⟩,⟨(R (R Z1949 u46 46) u54 54),Z6012,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),(R Z7173 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4128⟩,⟨⟨(R u28 Z978 28),Z5337,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2119 121),Z6632,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7496,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4680 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,Z5386,Z1049,Z1049⟩,⟨Z2185,Z6726,Z2185,Z2185⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7613,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z296,(R Z5007 u115 115),Z296,Z296⟩,⟨(R u95 Z1386 95),Z5540,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u45 Z2306 45),Z6828,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3645⟩,⟨⟨(R u12 Z547 12),Z5144,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5804 u114 114),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2666,Z7023,Z2666,Z2666⟩,Z3839⟩,⟨⟨Z811,Z5270,Z811,Z811⟩,⟨(R u7 Z1984 7),Z6172,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z7266,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4904,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1103 88),Z5413,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2219,(R Z6749 u80 80),Z2219,Z2219⟩,⟨Z3331,Z7810,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z336 7),(R Z5044 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5710,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u45 Z2402 45),Z6871,(R u45 Z2402 45),(R u45 Z2402 45)⟩,Z3707⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5175,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u36 Z1833 36),Z5850,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2683 36),(R Z7069 u80 80),(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3878⟩,⟨⟨Z879,Z5296,Z879,Z879⟩,⟨(R u71 Z2021 71),Z6284,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),Z7291,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨Z141,(R Z4931 u114 114),Z141,Z141⟩,⟨(R u88 (R Z1231 u87 87) 88),Z5466,(R u88 (R Z1231 u87 87) 88),(R u88 (R Z1231 u87 87) 88)⟩,⟨Z2241,Z6777,Z2241,Z2241⟩,⟨Z3456,Z7834,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z422 65),Z5069,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u95 (R Z1605 u87 87) 95) u127 127),(R Z5740 u114 114),(R (R u95 (R Z1605 u87 87) 95) u127 127),(R (R u95 (R Z1605 u87 87) 95) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6889,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3756⟩,⟨⟨Z654,Z5201,Z654,Z654⟩,⟨(R Z1919 u109 109),Z5968,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7148,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4084⟩,⟨⟨Z940,(R Z5321 u114 114),Z940,Z940⟩,⟨Z2076,Z6404,Z2076,Z2076⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7463 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4403 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4952,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1293,Z5492,Z1293,Z1293⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6803,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3534⟩,⟨⟨Z485,Z5093,Z485,Z485⟩,⟨(R u36 Z1726 36),(R Z5775 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2551 121),Z6920,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3789⟩,⟨⟨(R Z703 u94 94),Z5224,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1953,Z6024,Z1953,Z1953⟩,⟨(R Z2821 u114 114),(R Z7190 u80 80),(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4150⟩,⟨⟨(R u28 Z990 28),Z5366,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2136,Z6652,Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z7541,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4602 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4688 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u87 87),(R Z5398 u115 115),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2194,(R Z6733 u80 80),Z2194,Z2194⟩,⟨(R u126 Z3198 126),Z7625,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5016 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1398 28),(R Z5554 u115 115),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),Z6859,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,Z3654⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5150,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u36 Z1821 36),Z5811,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2670,Z7045,Z2670,Z2670⟩,Z3859⟩,⟨⟨(R u65 Z840 65),Z5274,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1992 7),Z6204,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u88 Z2914 88),Z7273,(R u88 Z2914 88),(R u88 Z2914 88)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4910,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1118 88),(R Z5425 u114 114),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2223,Z6756,Z2223,Z2223⟩,⟨Z3373,Z7817,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z343 7),Z5051,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1485 95),Z5714,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2432,Z6875,Z2432,Z2432⟩,Z3713⟩,⟨⟨(R u45 Z615 45),(R Z5180 u114 114),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u36 Z1837 36),(R Z5857 u114 114),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2710,(R Z7076 u80 80),Z2710,Z2710⟩,Z3882⟩,⟨⟨Z895,(R Z5301 u114 114),Z895,Z895⟩,⟨Z2030,(R Z6304 u80 80),Z2030,Z2030⟩,⟨(R u121 Z2953 121),(R Z7295 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4306⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4935,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u57 Z1244 57),Z5470,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2245,(R Z6786 u80 80),Z2245,Z2245⟩,⟨Z3491,Z7847,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z430 65),Z5077,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),Z5754,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,Z6896,Z2491,Z2491⟩,Z3762⟩,⟨⟨Z663,Z5205,Z663,Z663⟩,⟨(R Z1923 u109 109),Z5976,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2761,Z7154,Z2761,Z2761⟩,(R Z4104 u115 115)⟩,⟨⟨(R Z964 u87 87),Z5325,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z2081 u100 100),Z6440,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7471 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4532 u114 114)⟩⟩,⟨⟨⟨Z267,Z4959,Z267,Z267⟩,⟨Z1313,(R Z5497 u114 114),Z1313,Z1313⟩,⟨(R u12 Z2261 12),Z6811,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3568⟩,⟨⟨(R Z489 u76 76),Z5098,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5780 u115 115),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2581 u54 54),(R Z6932 u80 80),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3806⟩,⟨⟨(R u7 Z710 7),(R Z5230 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1960,Z6040,Z1960,Z1960⟩,⟨(R u63 Z2830 63),(R Z7197 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4162⟩,⟨⟨(R u88 Z1003 88),Z5370,(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨(R Z2159 u46 46),Z6680,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3060 121),Z7549,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4699 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1075 u87 87),(R (R Z5403 u114 114) u115 115),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2202,Z6741,Z2202,Z2202⟩,⟨(R u63 Z3228 63),Z7671,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z324 71),Z5022,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5573 u114 114),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u126 Z2386 126),Z6863,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3665⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5155,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u36 Z1825 36),(R Z5839 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2675,Z7054,Z2675,Z2675⟩,Z3863⟩,⟨⟨(R u65 Z849 65),(R Z5280 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1997 7),Z6224,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u88 Z2923 88),Z7277,(R u88 Z2923 88),(R u88 Z2923 88)⟩,Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4917,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z5455,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2233,Z6760,Z2233,Z2233⟩,⟨Z3384,Z7823,Z3384,Z3384⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z5058,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u62 Z1509 62),Z5721,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6880,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3719⟩,⟨⟨Z631,(R Z5185 u115 115),Z631,Z631⟩,⟨(R u36 Z1844 36),(R Z5866 u115 115),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R Z2717 u100 100) u115 115),Z7091,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,(R Z3955 u115 115)⟩,⟨⟨Z911,Z5307,Z911,Z911⟩,⟨(R u36 Z2047 36),(R Z6336 u80 80),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2957 121),Z7372,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4334⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4942,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u121 Z1270 121),(R Z5476 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2249 12),(R Z6790 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3505⟩,⟨⟨(R u12 Z453 12),(R Z5082 u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1700 65),Z5758,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6900,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3776⟩,⟨⟨(R Z677 u46 46),Z5212,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1931,Z6004,Z1931,Z1931⟩,⟨Z2770,Z7168,Z2770,Z2770⟩,Z4114⟩,⟨⟨(R (R Z969 u87 87) u115 115),Z5333,(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6476,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7480 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4568 u114 114)⟩⟩,⟨⟨⟨Z271,Z4964,Z271,Z271⟩,⟨(R Z1339 u94 94),Z5503,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2274,Z6815,Z2274,Z2274⟩,Z3585⟩,⟨⟨(R u12 Z503 12),Z5105,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5786,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2586 u54 54),(R Z6939 u80 80),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3827⟩,⟨⟨(R u71 Z742 71),Z5258,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1971,Z6092,Z1971,Z1971⟩,⟨(R (R (R Z2873 u87 87) u115 115) u127 127),(R Z7201 u80 80),(R (R (R Z2873 u87 87) u115 115) u127 127),(R (R (R Z2873 u87 87) u115 115) u127 127)⟩,(R Z4170 u115 115)⟩,⟨⟨Z1012,(R Z5376 u114 114),Z1012,Z1012⟩,⟨Z2164,Z6708,Z2164,Z2164⟩,⟨(R u28 Z3091 28),Z7558,(R u28 Z3091 28),(R u28 Z3091 28)⟩,Z4660⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29828 ok29828)
