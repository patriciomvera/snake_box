import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s31130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 855785095276511268) (lf 57349)) (node (lf 12819095703) (lf 136347495727111) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 1008900880974118956) (lf 56630687883331) (lf 56630687883331)) (node (lf 16644907208) (lf 666609718516678668) (lf 16644907208) (lf 16644907208))) (node (node (lf 9740205143286557491204) (lf 3383707) (lf 7453376415266868084784) (lf 9740205143286557491204)) (node (lf 12550774955) (lf 864776894657495068) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 1144037459110920244) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 7305649318299359805448) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 1106006) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 136350985551916) (lf 105564995960976) (lf 105564995960976)) (node (lf 8120967255) (lf 900822186766958650) (lf 8120967255) (lf 8120967255)) (node (lf 3252619) (lf 7453232280287582666764) (lf 3252619) (lf 3252619))) (node (node (lf 1677893641) (lf 139646432886795) (lf 1677893641) (lf 1677893641)) (node (lf 106115691405487) (lf 14630469716) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621479582) (lf 109957874368584) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309863) (lf 7453178242589612261398) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204357) (lf 3440987) (lf 828759099599880230) (lf 1204357)) (node (lf 2617548835) (lf 10201251864) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 123151745204276) (lf 5436416071) (lf 5436416071)) (node (lf 1941677) (lf 84670247731226) (lf 1941677) (lf 1941677))) (node (node (lf 1400971) (lf 981868290979348504) (lf 108863999836230) (lf 1400971)) (node (lf 11068532857727317475340) (lf 1035913683047727132) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 105558888153142) (lf 5302214727) (lf 5302214727)) (node (lf 141303956300009) (lf 7305793433487435923464) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3422740499) (lf 16643981323) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 12885426230) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 981886980059775034) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 1044936278015803404) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 918844280247222279) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421873) (lf 139652607492186) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040483) (lf 9372062992111659581512) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 7305766419586253045782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 8191264187117543702566) (lf 1409359877)) (node (lf 55528894275619) (lf 1143997876691976216) (lf 55528894275619) (lf 55528894275619)) (node (lf 110514274869385) (lf 981890277923356724) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726385) (lf 111063023394890) (lf 7315726385) (lf 7315726385))) (node (node (lf 6346382602072256233604) (lf 85771235786780) (lf 7453376422963449479230) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 8265042150715703230492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448841) (lf 1117004865827602486) (lf 5436448841) (lf 5436448841)) (node (lf 2105533) (lf 6493920523659648335884) (lf 2105533) (lf 2105533))) (node (node (lf 46731190542357) (lf 1008900880973791243) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 119859250413626) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 1035933474257272896) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326229) (lf 1044912086746726412) (lf 3326229) (lf 3326229))) (node (node (lf 8043618172539877081226) (lf 5772050443) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97322144410151951708749891) (lf 1008900880973856812) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029942616135) (lf 139646433149012) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211583) (lf 7453250302382673575962) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 891806190077001770) (lf 11074183301)) (node (lf 95668720124038) (lf 112160655638556) (lf 95668720124038) (lf 95668720124038)) (node (lf 13758980291) (lf 123151745450036) (lf 13758980291) (lf 13758980291)) (node (lf 111830139851395718072385586) (lf 7852638288) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302673) (lf 1138740) (lf 1044943972181082182) (lf 1302673)) (node (lf 11879702695) (lf 1035913683048103964) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 136347495727158) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140754603131102) (lf 675616917301673996) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 47832447000599) (lf 119852807651339) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 112163608428616) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938767) (lf 918844280784126024) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490077) (lf 693635711844433940) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 123154631229526) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 9150449846254446313516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1044962122311188646) (lf 1117015860944044118) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3211591) (lf 891797393983979546) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548869) (lf 3375445) (lf 1044936279626416164) (lf 548869)) (node (lf 6509813789) (lf 1144050654123114616) (lf 6509813789) (lf 6509813789)) (node (lf 98531217821735768226848774) (lf 1008900880974135340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15839543466) (lf 909804098797781004) (lf 15839543466) (lf 15839543466))) (node (node (lf 684626317392527492) (lf 3506559) (lf 909823889134665776) (lf 684626317392527492)) (node (lf 6862972516324592599178) (lf 981870486713958428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1117019159478976564) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 7453232278088559411208) (lf 8121147447) (lf 8121147447))) (node (node (lf 401425) (lf 14630871130) (lf 401425) (lf 401425)) (node (lf 3959857203) (lf 12885426228) (lf 3959857203) (lf 3959857203)) (node (lf 8120885273) (lf 9150503897146556252218) (lf 8120885273) (lf 8120885273)) (node (lf 3326211) (lf 7010528436916257636364) (lf 3326211) (lf 3326211))) (node (node (lf 84122774184073) (lf 102263910203450) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200686117023) (lf 16643981396) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 8265123239698251857992) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 738672807629848598) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204359) (lf 3162463) (lf 891813892429758502) (lf 1204359)) (node (lf 6644129827) (lf 126454038577176) (lf 6644129827) (lf 6644129827)) (node (lf 4899528713) (lf 864793387331960884) (lf 4899528713) (lf 4899528713)) (node (lf 7449927727) (lf 909817292534661156) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 10470121500) (lf 111063023091786) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 837755298369716252) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 1035933474257109046) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812360888) (lf 891787498379329544) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 17046790270) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 704566) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844703002698) (lf 9371981919621785370682) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293453) (lf 8191210129628363997196) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 112155823800331) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557171377) (lf 139653010145376) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892579) (lf 1117004865827668044) (lf 1892579) (lf 1892579)) (node (lf 3506485) (lf 891795194960723990) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3211631) (lf 7305703380186586021930) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 918817893578801176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514207752328) (lf 918844280247222324) (lf 110514207752328) (lf 110514207752328)) (node (lf 1657384043480219696) (lf 134705745166440) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7527046286980775231620) (lf 981870490002604060) (lf 8191264200311683235902) (lf 7527046286980775231620)) (node (lf 1433647) (lf 9150503880653881835548) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 6711574582) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941725) (lf 7305577262904345001996) (lf 1941725) (lf 1941725))) (node (node (lf 83417800140907063963435012) (lf 1116987274916986924) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957843482) (lf 136351925076026) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305051) (lf 105559827857472) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 7010438369321756573716) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 123151745449995) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 864785690750533676) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780423) (lf 123152013983828) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375425) (lf 7453277323980437848090) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3473785) (lf 855785096081817648) (lf 73735)) (node (lf 1035923583015338118) (lf 123155772080156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504387) (lf 139646433132596) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 5534689829625983565832) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 12482723851) (lf 1044957166320730192) (lf 1433739)) (node (lf 12819226791) (lf 11543150636) (lf 12819226791) (lf 12819226791)) (node (lf 6376054807) (lf 7527136375461634375738) (lf 6376054807) (lf 6376054807)) (node (lf 140204243140798) (lf 6493947545257412608012) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 84023517546408279781031942) (lf 139646432870411) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 123158724870216) (lf 12684992669) (lf 12684992669)) (node (lf 69825364418591) (lf 918844281857867848) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244321) (lf 7453250299084138692628) (lf 3244321) (lf 3244321))) (node (node (lf 253975) (lf 1008926169741606923) (lf 253975) (lf 253975)) (node (lf 112163609419970) (lf 900814489246040108) (lf 112163609419970) (lf 112163609419970)) (node (lf 7047274597) (lf 1144050653250650198) (lf 7047274597) (lf 7047274597)) (node (lf 3342663) (lf 1044919782925271066) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 7453367401470543560740) (lf 286731)) (node (lf 6509797393) (lf 94568200896536) (lf 6509797393) (lf 6509797393)) (node (lf 8486430125394151096454) (lf 1116987273641754668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 1103489670912180246) (lf 1941613) (lf 1941613))) (node (node (lf 900803498022609030) (lf 10201653272) (lf 104465953325118) (lf 900803498022609030)) (node (lf 59926672416811) (lf 837755296490635292) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472097464460) (lf 102260353220662) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986798679) (lf 7305703361494888349704) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 1106020) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 704564) (lf 12550824083) (lf 12550824083)) (node (lf 8120868937) (lf 1008908577555513402) (lf 8120868937) (lf 8120868937)) (node (lf 3547567) (lf 765688909849247756) (lf 3547567) (lf 3547567))) (node (node (lf 84122707067016) (lf 1144016568389681163) (lf 84122707067016) (lf 84122707067016)) (node (lf 1144019871287689390) (lf 819286) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 794705) (lf 9371927884122838220872) (lf 794705) (lf 794705)) (node (lf 3440941) (lf 828759098526138390) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3342687) (lf 1044936279760633894) (lf 1335435)) (node (lf 15235063971) (lf 774702704563159064) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 1008908577555300404) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 909818392448942118) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95117487743109) (lf 85771235524636) (lf 122058139484240) (lf 95117487743109)) (node (lf 97318390243469) (lf 9371783744745506291740) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 109956800512054) (lf 14966972615) (lf 14966972615)) (node (lf 1040507) (lf 909801898902110216) (lf 1040507) (lf 1040507))) (node (node (lf 14161207443) (lf 837764092583575563) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184537) (lf 15435874358) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584825607806998102042) (lf 8043699256020504772672) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244303) (lf 8191246158425383026700) (lf 3244303) (lf 3244303))) (node (node (lf 102814874558611) (lf 981896878281670732) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620231151792) (lf 136354877866086) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 59930430971941) (lf 1008918473428697164) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424567) (lf 6272631660065350516762) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 101166478917674) (lf 4630814725)) (node (lf 94569074278532) (lf 1008889885857857560) (lf 94569074278532) (lf 94569074278532)) (node (lf 127556839309448) (lf 1008916274136809524) (lf 127556839309448) (lf 127556839309448)) (node (lf 974947) (lf 104461457031230) (lf 974947) (lf 974947))) (node (node (lf 90119) (lf 85771235917852) (lf 891820483728162884) (lf 90119)) (node (lf 7449485359) (lf 1116978477548601372) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 119852807929910) (lf 5704933443) (lf 5704933443)) (node (lf 2089087) (lf 8559955859918876213260) (lf 2089087) (lf 2089087))) (node (node (lf 86321931657349) (lf 105557411659787) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015911276699) (lf 12885590080) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 1008911876358930496) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 6051225691885624573972) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 136347495596039) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161633475) (lf 1144008871808253996) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 136347495727188) (lf 128108608643271) (lf 128108608643271)) (node (lf 3547567) (lf 909828290133966874) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122439) (lf 3375485) (lf 101166881570864) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 139648446742556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 136347495612468) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 7305577260705321746440) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 12885426187) (lf 1433759) (lf 1433759)) (node (lf 4362477585) (lf 109962706092076) (lf 4362477585) (lf 4362477585)) (node (lf 52232641470487) (lf 8265006138411358617658) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018081) (lf 7305604284502109274124) (lf 17249018081) (lf 17249018081))) (node (node (lf 86871620378758) (lf 9328820278) (lf 86871620378758) (lf 86871620378758)) (node (lf 69823350956091) (lf 13690896460) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424395685918) (lf 981894675970031688) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195173) (lf 909828289731313684) (lf 3195173) (lf 3195173))) (node (node (lf 4228112411) (lf 1117012563684425818) (lf 4228112411) (lf 4228112411)) (node (lf 112163408068740) (lf 9150485875051465343020) (lf 112163408068740) (lf 112163408068740)) (node (lf 8121032805) (lf 1117019159478976612) (lf 8121032805) (lf 8121032805)) (node (lf 3342667) (lf 7453232293481722200100) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3277145) (lf 909817290051633188) (lf 548899)) (node (lf 10625756948515482959888) (lf 105563317338136) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 1646665) (lf 112155286749236) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 765696606900404250) (lf 7315693645) (lf 7315693645))) (node (node (lf 352267) (lf 83571944095768) (lf 107764488208452) (lf 352267)) (node (lf 26941055082509) (lf 85767678771228) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1116994970222805046) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 909828288926007304) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 15435874315) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 15435874356) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510157849) (lf 102261292974138) (lf 6510157849) (lf 6510157849)) (node (lf 3227913) (lf 855785093665898508) (lf 3227913) (lf 3227913))) (node (node (lf 101165338624136) (lf 981890277923356683) (lf 101165338624136) (lf 101165338624136)) (node (lf 1144019321196232862) (lf 123159932829786) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140752589668572) (lf 9371954905720602493000) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178801) (lf 909828289865531414) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3424613) (lf 7453376409769309945894) (lf 1597603)) (node (lf 12013887651) (lf 83568521297944) (lf 12013887651) (lf 12013887651)) (node (lf 5436416009) (lf 900825483422728244) (lf 5436416009) (lf 5436416009)) (node (lf 7449976881) (lf 101166881923120) (lf 7449976881) (lf 7449976881))) (node (node (lf 95118293049477) (lf 864776894657298443) (lf 122058139615326) (lf 95118293049477)) (node (lf 103915460010125) (lf 7527172387765978988572) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 1117002666804314166) (lf 53331750412361) (lf 53331750412361)) (node (lf 208915397509228) (lf 5682263784414951669772) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1220629) (lf 94567328809004) (lf 1220629) (lf 1220629)) (node (lf 16644513944) (lf 109963645616186) (lf 16644513944) (lf 16644513944)) (node (lf 122610245066907) (lf 105558888316992) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 8191264172823892541452) (lf 3178773) (lf 3178773))) (node (node (lf 120409073868947) (lf 112159514984524) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 837764092583641132) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076771388835266596) (lf 9372062994310682837068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 828753601236353050) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 8191210146121038413866) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 10469425180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175202411205714526218) (lf 112156897542196) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1007699) (lf 111058526797898) (lf 1007699) (lf 1007699))) (node (node (lf 647199) (lf 11543830572) (lf 1044942872669454404) (lf 647199)) (node (lf 4228243495) (lf 1116978477548617756) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1035951066443415606) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902398014) (lf 7231799293808627335180) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 83572884127876) (lf 9328820276) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844155546) (lf 12885721152) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034767) (lf 1116998268758032448) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375389) (lf 7010456383720266088468) (lf 3375389) (lf 3375389))) (node (node (lf 846763051944411276) (lf 119852807929867) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530505150531) (lf 9371783753541599313964) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 119853479051350) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 855768596964950042) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3473789) (lf 7305766433879904206896) (lf 1122313)) (node (lf 102816082665643) (lf 8486276978811053899804) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124497688531386380) (lf 1144034160575987764) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958565) (lf 7305586267904576503816) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 13690830859) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 119858310889516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167561) (lf 7527172404258653405242) (lf 5839167561) (lf 5839167561)) (node (lf 3162371) (lf 693631315811188748) (lf 3162371) (lf 3162371))) (node (node (lf 1677910037) (lf 119856096297014) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705567) (lf 126457528238156) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699612367) (lf 1117002666804412488) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162407) (lf 7453340371076686266388) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 123154631262304) (lf 6375858207) (lf 6375858207)) (node (lf 56630151028807) (lf 918828888695078956) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 891787500862357512) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457357) (lf 7231916400593078714404) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 909828290805055524) (lf 90117)) (node (lf 14966579351) (lf 136348770959460) (lf 14966579351) (lf 14966579351)) (node (lf 56630687948871) (lf 94564711563308) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906463915) (lf 1103463281961631756) (lf 15906463915) (lf 15906463915))) (node (node (lf 9740205143287027277830) (lf 3408255) (lf 891809488611885104) (lf 9740205143287027277830)) (node (lf 11745452195) (lf 900805692213329948) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 126450683117620) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523817079) (lf 7453223270889304653832) (lf 8523817079) (lf 8523817079))) (node (node (lf 139273) (lf 704523) (lf 139273) (lf 139273)) (node (lf 105564995944592) (lf 139649520484396) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510272537) (lf 8486403096093294919738) (lf 6510272537) (lf 6510272537)) (node (lf 3260675) (lf 8191102043237306908684) (lf 3260675) (lf 3260675))) (node (node (lf 204821) (lf 864793387331960843) (lf 204821) (lf 204821)) (node (lf 106115691405471) (lf 15033172052) (lf 106115691405471) (lf 106115691405471)) (node (lf 9371954918371161129118) (lf 1035937872303800392) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162411) (lf 693636811356061718) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335429) (lf 3473755) (lf 7453277330577507614758) (lf 1335429)) (node (lf 2885984291) (lf 119856968712216) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 6711328820) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906480301) (lf 1103509462390210586) (lf 15906480301) (lf 15906480301))) (node (node (lf 1663115) (lf 1008889888743620632) (lf 999907981276201030) (lf 1663115)) (node (lf 11068532859376786243596) (lf 1144000075715231772) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 981890277923356726) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456441) (lf 882780299124572168) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570224147) (lf 16644137080) (lf 5570224147) (lf 5570224147)) (node (lf 34638307581975) (lf 13422362678) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 9371927876426256826426) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195149) (lf 7231979437793722482700) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 109960223178824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 15033204832) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806339) (lf 112155958083660) (lf 6778806339) (lf 6778806339)) (node (lf 3391797) (lf 7453340372176197894166) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3424615) (lf 909818391576526886) (lf 2483101701)) (node (lf 55528894341157) (lf 900803493995544600) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147913) (lf 105559827677236) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047094321) (lf 111063023444042) (lf 7047094321) (lf 7047094321))) (node (node (lf 7526974222789667537028) (lf 85767678558219) (lf 891817185193279550) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 900805694092541980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223437) (lf 1144026463994478646) (lf 6510223437) (lf 6510223437)) (node (lf 2007277) (lf 828743704692031500) (lf 2007277) (lf 2007277))) (node (node (lf 46732801155093) (lf 1008900883859898412) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439015923739) (lf 123157785346106) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253801626) (lf 1116998268757901376) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 5682272796012252938260) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 9328836692) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 94564711301164) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 119853479051348) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244351) (lf 765696604417376282) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 909820588586516522) (lf 13221666949)) (node (lf 1035923583015338118) (lf 10469670940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 6711574580) (lf 14698520779) (lf 14698520779)) (node (lf 2023669) (lf 5460866824533992112136) (lf 2023669) (lf 2023669))) (node (node (lf 1433745) (lf 1105974) (lf 8560289158177139441734) (lf 1433745)) (node (lf 12819243183) (lf 1116978477548732444) (lf 12819243183) (lf 12819243183)) (node (lf 5839151175) (lf 139646433263670) (lf 5839151175) (lf 5839151175)) (node (lf 140754603131070) (lf 6051225687487578062860) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 84022336846697872777953286) (lf 119856096297012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107357) (lf 13422461000) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451415) (lf 918844280918343752) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 7453223277486374420500) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651824268) (lf 6711590923) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681079912863791333380) (lf 9371810775139363586092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108013067185733798) (lf 1144037459110920278) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3227975) (lf 909811792493494298) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3424597) (lf 101166076510244) (lf 155655)) (node (lf 1946361873) (lf 85772107743256) (lf 1946361873) (lf 1946361873)) (node (lf 98531217821735768159698950) (lf 94564711579692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15839346858) (lf 76974068989964) (lf 15839346858) (lf 15839346858))) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 882809992917844030) (lf 7379382255801213173892)) (node (lf 1417261) (lf 85768618278940) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 864793387331960886) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523800679) (lf 747672310303211528) (lf 8523800679) (lf 8523800679))) (node (node (lf 663569) (lf 15033491552) (lf 663569) (lf 663569)) (node (lf 3557187603) (lf 13422362676) (lf 3557187603) (lf 3557187603)) (node (lf 6510256201) (lf 9371864826031473524794) (lf 6510256201) (lf 6510256201)) (node (lf 3350935) (lf 7231889365801174908940) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462613) (lf 102260353220619) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200551866543) (lf 17046683732) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338129) (lf 981894676641169480) (lf 6510338129) (lf 6510338129)) (node (lf 3309867) (lf 828753600967917590) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3244383) (lf 909828290939273254) (lf 1335431)) (node (lf 11208532131) (lf 136349643374616) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 102260219002932) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735119) (lf 909817292937314340) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000833945388945089052676) (lf 774704900767711243) (lf 999910180299456586) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 8043618171436002656284) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1116998268757737526) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 8560181037701221892104) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 94561490010123) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 14630469686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696389844703002650) (lf 9372062984415078187066) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326221) (lf 7453367388276404027404) (lf 3326221) (lf 3326221))) (node (node (lf 87421711769747) (lf 112159514853452) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197695665) (lf 15435874404) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 1008918473160179788) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 909809593470238742) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 7453277332776530870314) (lf 4630618117)) (node (lf 94569074278532) (lf 83568655761432) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044945627757707400) (lf 109956800512052) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 958547) (lf 909831586185822270) (lf 958547) (lf 958547))) (node (node (lf 139275) (lf 1008892084880637963) (lf 8560199081786545356862) (lf 139275)) (node (lf 3288719403) (lf 85767679016988) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 126450682986550) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 7453151215494289850380) (lf 1941693) (lf 1941693))) (node (node (lf 83418980732527781374738436) (lf 1144008871808172043) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104749883086422042) (lf 139650460008506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853197) (lf 1144019866924793920) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 7305586274501646270484) (lf 3293463) (lf 3293463))) (node (node (lf 1946329101) (lf 123154631229524) (lf 1946329101) (lf 1946329101)) (node (lf 13624729795) (lf 94563637575724) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1117015860944044116) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 792718202181648410) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3539321) (lf 882806693846089776) (lf 188423)) (node (lf 1400875) (lf 10469802012) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 119852807929908) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 5682263782215928414216) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 12483387450) (lf 1044957166723465310) (lf 1695883)) (node (lf 1450033) (lf 11543167020) (lf 1450033) (lf 1450033)) (node (lf 7986667591) (lf 864793388674187322) (lf 7986667591) (lf 7986667591)) (node (lf 17249067257) (lf 828747003226963980) (lf 17249067257) (lf 17249067257))) (node (node (lf 711652314142883974) (lf 102258474139659) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564735) (lf 13422592072) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664186958) (lf 8486421118188385828936) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3277089) (lf 828759098391920660) (lf 3277089) (lf 3277089))) (node (node (lf 516127) (lf 1008926172627337306) (lf 516127) (lf 516127)) (node (lf 918844288368394372) (lf 8043681230626878980140) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755045) (lf 1035947767908565082) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162443) (lf 84669777969178) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3178841) (lf 882795692287361060) (lf 548875)) (node (lf 6510092317) (lf 10200973336) (lf 6510092317) (lf 6510092317)) (node (lf 1035937878814244998) (lf 9372062976718496792620) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893029) (lf 909809595953266710) (lf 893029) (lf 893029))) (node (node (lf 1138699) (lf 10201686040) (lf 999903583229689918) (lf 1138699)) (node (lf 24741897609229) (lf 864776894657511452) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1008908577555300406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 7453277314084833198088) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 819211) (lf 11879456905) (lf 11879456905)) (node (lf 102266595197074) (lf 14630469684) (lf 102266595197074) (lf 102266595197074)) (node (lf 5704851481) (lf 1116994970223018042) (lf 5704851481) (lf 5704851481)) (node (lf 3383707) (lf 828759097855049740) (lf 3383707) (lf 3383707))) (node (node (lf 101165338640532) (lf 918839882200645643) (lf 101165338640532) (lf 101165338640532)) (node (lf 1144019871287689374) (lf 15435874390) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 140752589668572) (lf 1008916274405441608) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457325) (lf 7453277321781414592534) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3514795) (lf 101166210727974) (lf 1597579)) (node (lf 11476983971) (lf 83568521281560) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 1035930175722176564) (lf 7047028805) (lf 7047028805)) (node (lf 13503584176538181550126) (lf 909820591069544490) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95118293082253) (lf 85765531074567) (lf 127555697705040) (lf 95118293082253)) (node (lf 130304007577765) (lf 8486367050803601473564) (lf 130304007577765) (lf 130304007577765)) (node (lf 122059683872966) (lf 109956934729782) (lf 122059683872966) (lf 122059683872966)) (node (lf 1007707) (lf 999873890375827464) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 864785690750451723) (lf 12013756563) (lf 12013756563)) (node (lf 12886417560) (lf 16643981366) (lf 12886417560) (lf 12886417560)) (node (lf 122610379350219) (lf 918839883811356736) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 8560181039900245147660) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 1008918473160097803) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620096901296) (lf 139653412798566) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731139018789) (lf 9150593979034708475980) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 6493992588950267789338) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 999900283755282474) (lf 9463472261)) (node (lf 11544076420) (lf 83569595301912) (lf 11544076420) (lf 11544076420)) (node (lf 1663051) (lf 109957874253876) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 1103509464806129726) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 1116978478823964700) (lf 8560181070686570725444) (lf 253963)) (node (lf 3154468903) (lf 981870486714236956) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 6711590966) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 666609718046916620) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 702645114753925252) (lf 109955995041803) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015911211163) (lf 12885606464) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 9150593972437638709312) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 6125012668180596998164) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 136348770959444) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 7084387488397454164012) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 139646433263700) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457347) (lf 101165405175834) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1237127) (lf 3391869) (lf 999900284157935664) (lf 1237127)) (node (lf 10994466657705893576714) (lf 774704901438930972) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 139646433148980) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7453151213295266594824) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 12886040640) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 112161729380396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 864793389747929146) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 7453178237092054122508) (lf 17249018049) (lf 17249018049))) (node (node (lf 86871553228934) (lf 5771804683) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211759) (lf 13690912844) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862875) (lf 1008916274136907848) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 101165002522644) (lf 3227941) (lf 3227941))) (node (node (lf 6375596059) (lf 1144034160575987723) (lf 6375596059) (lf 6375596059)) (node (lf 112163609419908) (lf 918828887621337132) (lf 112163609419908) (lf 112163609419908)) (node (lf 7047258185) (lf 1144040757645852772) (lf 7047258185) (lf 7047258185)) (node (lf 3375437) (lf 7453250307880231714852) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 909817292064899108) (lf 77978150488493595035746308)) (node (lf 10625756967207314882576) (lf 109961363914776) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 44535120453701) (lf 5637586996) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 765696607303057434) (lf 7315693613) (lf 7315693613))) (node (node (lf 614411) (lf 83572212531224) (lf 999906881764573252) (lf 614411)) (node (lf 59926672416781) (lf 981870486713974812) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465223) (lf 1144016568389681206) (lf 5436465223) (lf 5436465223)) (node (lf 17114783975) (lf 101164197216264) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812111379) (lf 15436177510) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 16643981364) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691792315561036808216) (lf 1116994970223034426) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3260681) (lf 882806691430170636) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1008911876090232843) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 14630551642) (lf 1581121) (lf 1581121)) (node (lf 17181712606) (lf 1035937872303915080) (lf 17181712606) (lf 17181712606)) (node (lf 3211569) (lf 101165136740374) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 891803991053746214) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 83568655515672) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874249) (lf 918839882200645684) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944145) (lf 909823889604427824) (lf 7449944145) (lf 7449944145))) (node (node (lf 112710479093893) (lf 918820090991050763) (lf 127555697754216) (lf 112710479093893)) (node (lf 130303739076749) (lf 900805693018800156) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 1008918473160097846) (lf 5436465225) (lf 5436465225)) (node (lf 2105589) (lf 6051198665889813790732) (lf 2105589) (lf 2105589))) (node (node (lf 29139004465171) (lf 94563771711499) (lf 29139004465171) (lf 29139004465171)) (node (lf 136352328261784) (lf 112162668904506) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245001371) (lf 981890277923520576) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 909804097925365772) (lf 3195157) (lf 3195157))) (node (node (lf 6862900449933387776138) (lf 1117004867103031372) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 864785690750517292) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304034852) (lf 123151745466452) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473723) (lf 7453232287984164061210) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 7453367404769078444074) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 102265050841116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500821782538) (lf 1144026463994478644) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1007667) (lf 111058929451082) (lf 1007667) (lf 1007667))) (node (node (lf 81605370723245044590002182) (lf 11543085067) (lf 8560289157077627813956) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 981870487385358364) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1117015860944044086) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544365527102) (lf 7453160222693544607756) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85771907383428) (lf 5771788299) (lf 85771907383428) (lf 85771907383428)) (node (lf 846779546229620890) (lf 126456722931776) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701915) (lf 1144019866924908608) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 7231817312605183361044) (lf 3391773) (lf 3391773))) (node (node (lf 990878240020267148) (lf 119856096297046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042021443) (lf 7379562415175108132908) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805189808295) (lf 1117012562409111638) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260741) (lf 7453367395972985421850) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9739988966106397196292) (lf 3506557) (lf 7453340386469849055280) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 9150359765465805717532) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 123152013983796) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958549) (lf 7453160220494521352200) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 1106004) (lf 1140957193) (lf 1140957193)) (node (lf 105564995961004) (lf 123156845821996) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120885333) (lf 900822185693216826) (lf 8120885333) (lf 8120885333)) (node (lf 3187075) (lf 7453223273088327909388) (lf 3187075) (lf 3187075))) (node (node (lf 1677910025) (lf 123151745204235) (lf 1677910025) (lf 1677910025)) (node (lf 69823216672815) (lf 136353133035596) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612319) (lf 1144024264971288648) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211559) (lf 909808493958610964) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 1117015862219309152) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 9150503889449974857772) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093896) (lf 909801899371872264) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490125) (lf 7453277329477995986980) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 101166076264484) (lf 155653)) (node (lf 14966841503) (lf 139646433263627) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 1116987273641623596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15235375275) (lf 666609718919331852) (lf 15235375275) (lf 15235375275))) (node (node (lf 110511187370117) (lf 3441023) (lf 891809490625151024) (lf 110511187370117)) (node (lf 12550791339) (lf 85767544537116) (lf 12550791339) (lf 12550791339)) (node (lf 130305886871693) (lf 136347495727156) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 828753600028393480) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 14630838362) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 442420) (lf 1466419) (lf 1466419)) (node (lf 8120885321) (lf 9150485882748046737466) (lf 8120885321) (lf 8120885321)) (node (lf 3293443) (lf 8560036924712169029644) (lf 3293443) (lf 3293443))) (node (node (lf 1677893641) (lf 918836583665713163) (lf 1677893641) (lf 1677893641)) (node (lf 140200686117051) (lf 819284) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144037465621381278) (lf 1117002666804428872) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195179) (lf 7231862349700968775702) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597573) (lf 3490139) (lf 855785095410728998) (lf 1597573)) (node (lf 2886000675) (lf 123155503644696) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 136347495350324) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735143) (lf 792723702625468452) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 1116976279532273688) (lf 1044943977549987910) (lf 1155085)) (node (lf 97318390292645) (lf 7084387479601361141788) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1008911876090232886) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185273) (lf 8560172030501967134728) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570256915) (lf 17046757502) (lf 5570256915) (lf 5570256915)) (node (lf 65425170161703) (lf 13690830902) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 9371954898024021098554) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7305766414088694906892) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 1008916276754251848) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744825) (lf 126458870415456) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024067) (lf 1008918473160163404) (lf 6913024067) (lf 6913024067)) (node (lf 3424565) (lf 8191210135125922136086) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 8560289140584953397286) (lf 4630585349)) (node (lf 55528894275589) (lf 900803494129762328) (lf 55528894275589) (lf 55528894275589)) (node (lf 128106595131529) (lf 1116998268757737524) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657385143260479568) (lf 12348989520) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7527046280383705464964) (lf 85771235803164) (lf 8191246185913173721150) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 8486403079600620503068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448785) (lf 5772050486) (lf 5436448785) (lf 5436448785)) (node (lf 2007261) (lf 7010429357724455305228) (lf 2007261) (lf 2007261))) (node (node (lf 46732801187861) (lf 94564711235595) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909034) (lf 12483067962) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 990912328639266970) (lf 1144019866924777536) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 6272568606372032331796) (lf 3211543) (lf 3211543))) (node (node (lf 1946378261) (lf 119852807913483) (lf 1946378261) (lf 1946378261)) (node (lf 13624713411) (lf 1144008871808237612) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1035947767908483156) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 8191120065332397817882) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 8191264189316566958122) (lf 13221798021)) (node (lf 126455045701766) (lf 10469687324) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893198019) (lf 126450682986548) (lf 13893198019) (lf 13893198019)) (node (lf 2007267) (lf 5682227753418909384712) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 442379) (lf 999907976310145094) (lf 1695889)) (node (lf 11745452199) (lf 1144000075715608604) (lf 11745452199) (lf 11745452199)) (node (lf 5839151127) (lf 1144040757645852726) (lf 5839151127) (lf 5839151127)) (node (lf 1153061708849987774) (lf 6125012663782550487052) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84023517438318590189256710) (lf 123154631229492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559213) (lf 13422477384) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 8043699260418551283784) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 828753600833699860) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 139646433148939) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904068) (lf 7527172396562072010796) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108012517094375590) (lf 126450683117654) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3260743) (lf 8560199061995336056858) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3490133) (lf 7453340379872779288612) (lf 548871)) (node (lf 4362313753) (lf 702645110390882328) (lf 4362313753) (lf 4362313753)) (node (lf 127007486189767) (lf 1116987273641639980) (lf 127007486189767) (lf 127007486189767)) (node (lf 129757540335786) (lf 675621316220600340) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 900799099506311300) (lf 105562176487435) (lf 891817192172601406) (lf 900799099506311300)) (node (lf 26941055131685) (lf 1035913683047710748) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 918836583665713206) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800663) (lf 7453250292487068925960) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 15033171979) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 13690830900) (lf 3959873587) (lf 3959873587)) (node (lf 8120967253) (lf 102260353433658) (lf 8120967253) (lf 8120967253)) (node (lf 3449251) (lf 7453250294686092181516) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462601) (lf 981886979388424203) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551866527) (lf 14630469718) (lf 140200551866527) (lf 140200551866527)) (node (lf 794719) (lf 8486484168583169130568) (lf 794719) (lf 794719)) (node (lf 3375405) (lf 7453232285785140805654) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3277151) (lf 101166210482214) (lf 1597575)) (node (lf 11476967587) (lf 139648178307096) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 102260353220660) (lf 5436416069) (lf 5436416069)) (node (lf 8523735087) (lf 134702523793446) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 774704907143184412) (lf 1044946176573243466) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 8264979100320919928860) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 1144019866924613686) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521933496) (lf 909801896888844296) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403111059) (lf 94567328546860) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 15033172022) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696389844702937114) (lf 8043681241621995257920) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162383) (lf 7453376395475658784780) (lf 3162383) (lf 3162383))) (node (node (lf 102815008792731) (lf 112155958018059) (lf 102815008792731) (lf 102815008792731)) (node (lf 9445602264933595545776) (lf 16643981412) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859779) (lf 112156897624140) (lf 1859779) (lf 1859779)) (node (lf 3359031) (lf 909809595483504662) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 855785095679164458) (lf 2483200005)) (node (lf 11544076450) (lf 1008889885857841176) (lf 11544076450) (lf 11544076450)) (node (lf 1044945627757707400) (lf 109956934729780) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 958515) (lf 1103492972131467326) (lf 958515) (lf 958515))) (node (node (lf 385041) (lf 1008892087766876188) (lf 999903577189777470) (lf 385041)) (node (lf 3288719399) (lf 981870486714220572) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 136347495596086) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 666609716033650700) (lf 1810621) (lf 1810621))) (node (node (lf 83418980840614172431630340) (lf 3624304651) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105016045559979) (lf 109964048269376) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853149) (lf 981890278594658368) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 7453160227091591118868) (lf 3326231) (lf 3326231))) (node (node (lf 1279038238836817932) (lf 6711574539) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161600707) (lf 981879282806997036) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1144037459110920276) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440961) (lf 8191147086930162090010) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3187075) (lf 891813893100847152) (lf 319495)) (node (lf 32438747504683) (lf 126454307012636) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 123151745466420) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 828743704423596040) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 12885426183) (lf 1302663) (lf 1302663)) (node (lf 4362477615) (lf 102266124582956) (lf 4362477615) (lf 4362477615)) (node (lf 5839052823) (lf 864793388808405050) (lf 5839052823) (lf 5839052823)) (node (lf 17249067233) (lf 7010456379322219577356) (lf 17249067233) (lf 17249067233))) (node (node (lf 711652314142883974) (lf 105557411676171) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738356244535) (lf 136352864600136) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 9150503904843137646664) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326241) (lf 7453277320681902964756) (lf 3326241) (lf 3326241))) (node (node (lf 778271) (lf 119853479051275) (lf 778271) (lf 778271)) (node (lf 918844288368394372) (lf 900814490185564204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032807) (lf 1117012562409193562) (lf 8121032807) (lf 8121032807)) (node (lf 3195211) (lf 999883787054333978) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3211609) (lf 7453376408669798318116) (lf 286739)) (node (lf 6510092313) (lf 10200989720) (lf 6510092313) (lf 6510092313)) (node (lf 1035941177416278150) (lf 102258474139700) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 893005) (lf 82471224475670) (lf 893005) (lf 893005))) (node (node (lf 106507) (lf 83572212269080) (lf 104465953570878) (lf 106507)) (node (lf 59926403964965) (lf 918820090991263772) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097415308) (lf 102261292744758) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986667575) (lf 792708306576998408) (lf 7986667575) (lf 7986667575))) (node (node (lf 96766755176584) (lf 1138788) (lf 96766755176584) (lf 96766755176584)) (node (lf 29140480991253) (lf 15033172020) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120868889) (lf 1144016568389894202) (lf 8120868889) (lf 8120868889)) (node (lf 3178761) (lf 7453277316283856453644) (lf 3178761) (lf 3178761))) (node (node (lf 828746454143238280) (lf 105558753935371) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9371810785588751483038) (lf 16643981398) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101313244) (lf 8486511190180933402696) (lf 15101313244) (lf 15101313244)) (node (lf 3506477) (lf 792716005171658774) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3375461) (lf 7453340380972290916390) (lf 1335443)) (node (lf 12013854883) (lf 83568655499288) (lf 12013854883) (lf 12013854883)) (node (lf 4899512329) (lf 1116994970222805044) (lf 4899512329) (lf 4899512329)) (node (lf 7449976937) (lf 909820591472197674) (lf 7449976937) (lf 7449976937))) (node (node (lf 112710479126669) (lf 85765531074571) (lf 12348932176) (lf 112710479126669)) (node (lf 103915728511117) (lf 9150449837458353291292) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 1008916274136809526) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007675) (lf 1044909887320621064) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 918828887084204043) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 17046683702) (lf 16644571321) (lf 16644571321)) (node (lf 121510733373595) (lf 9150503900445091135552) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 891789699415851020) (lf 3293455) (lf 3293455))) (node (node (lf 120409073885339) (lf 1008918476045942860) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 139654620758136) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 1035940071327170636) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 7453223280784909303834) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 1044936280029069354) (lf 10000343173)) (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 1035937872303685684) (lf 50033081294923) (lf 50033081294923)) (node (lf 974899) (lf 134703328395332) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 1144000075715018763) (lf 909834882237677636) (lf 385035)) (node (lf 4228243499) (lf 1008892084881113116) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 139646433148982) (lf 5839151171) (lf 5839151171)) (node (lf 14093884496544902529118) (lf 5682272791614206427148) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 702645114753925252) (lf 112155286732811) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 855787295844221098) (lf 119859653066816) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1826911) (lf 9371954901322555981888) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 6272586620770541846548) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 139646433132555) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 8043618180232095678508) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 1117019159478976596) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 999900282681540634) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3416479) (lf 1044936280431722544) (lf 1368199)) (node (lf 10994520702001000833034) (lf 8043555121041219354652) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388872717) (lf 1008926169741606964) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108019663920054450) (lf 828744803935240200) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695919) (lf 13422878792) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 11543412780) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038389123694614) (lf 8486367067296275890234) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248821441) (lf 693631313797922828) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 9328836662) (lf 1253401) (lf 1253401)) (node (lf 69823350956087) (lf 119860458373196) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862863) (lf 109957874352200) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260709) (lf 999900282278887444) (lf 3260709) (lf 3260709))) (node (node (lf 4228112407) (lf 1144034161448697946) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 918828887755554860) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 16443179131) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391821) (lf 828759099465662500) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 828755801064947750) (lf 1106053)) (node (lf 10625756967207314849808) (lf 112160387203096) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 4899528773) (lf 5771804724) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 909811794976522266) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155211) (lf 83571944112152) (lf 107764488454212) (lf 1155211)) (node (lf 11068532859376786292772) (lf 1008892084880850972) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376005711) (lf 918839882200645686) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 1044936277747367944) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 16643981319) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460461588500) (lf 17046683700) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12691900407449786056728) (lf 1144016568389910586) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3293449) (lf 909828289194442764) (lf 3293449) (lf 3293449))) (node (node (lf 32437673631771) (lf 105559827677195) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592305) (lf 126458467762266) (lf 4362592305) (lf 4362592305)) (node (lf 17181712604) (lf 1117002666804543560) (lf 17181712604) (lf 17181712604)) (node (lf 3244337) (lf 999900282413105174) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3506533) (lf 8191246172719034187814) (lf 1089541)) (node (lf 8338730055520019054755) (lf 1008889885857595416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028745) (lf 105558753935412) (lf 7047028745) (lf 7047028745)) (node (lf 7449944113) (lf 909823890007081008) (lf 7449944113) (lf 7449944113))) (node (node (lf 112711552835717) (lf 918820095219302428) (lf 7453367415764194721854) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 900805693153017884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223439) (lf 112156897542198) (lf 6510223439) (lf 6510223439)) (node (lf 2105581) (lf 6124985642184786214924) (lf 2105581) (lf 2105581))) (node (node (lf 46732801122323) (lf 94567328825388) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 12482936890) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1008911876090396736) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 999876089399083020) (lf 3227925) (lf 3227925))) (node (node (lf 8043492070650799079562) (lf 1144026463994478603) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570617411) (lf 94563637559340) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 6711590996) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 6494019610548032061466) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3539315) (lf 8560172049193664806954) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 105563585773596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175256455500754599946) (lf 5772050484) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 122053643190352) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 1105972) (lf 1044942873072304196) (lf 1187979)) (node (lf 7449600047) (lf 9371927859933582409756) (lf 7449600047) (lf 7449600047)) (node (lf 119860928987282) (lf 1144037459110920246) (lf 119860928987282) (lf 119860928987282)) (node (lf 141304358756543) (lf 675616915288408076) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 85772108734596) (lf 9328836660) (lf 85772108734596) (lf 85772108734596)) (node (lf 855786745484361882) (lf 136352327729216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701911) (lf 9371981922920320254016) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440925) (lf 7305604288900155785236) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651873428) (lf 123154362794070) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55531042054213) (lf 864785693166534700) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108013067185963206) (lf 123152013983830) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3342661) (lf 8560172040397571784730) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 8560145030894435418160) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 9371720694350722990108) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531337228) (lf 1035951066443415604) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 958517) (lf 675614716265152520) (lf 958517) (lf 958517))) (node (node (lf 139277) (lf 688139) (lf 139277) (lf 139277)) (node (lf 97318457409680) (lf 11543543852) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839167513) (lf 900822185827434554) (lf 5839167513) (lf 5839167513)) (node (lf 3195139) (lf 828753600296828940) (lf 3195139) (lf 3195139))) (node (node (lf 204823) (lf 123154631229494) (lf 204823) (lf 204823)) (node (lf 96111964126363120197550110) (lf 139651667968076) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621479630) (lf 981894675970048072) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227943) (lf 909808495971876884) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 1144037459110920203) (lf 12819095707) (lf 12819095707)) (node (lf 47834057990211) (lf 94563772039212) (lf 47834057990211) (lf 47834057990211)) (node (lf 16644907238) (lf 1103492968507588616) (lf 16644907238) (lf 16644907238)) (node (lf 3539277) (lf 792723699739787300) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 999900283352629284) (lf 286725)) (node (lf 999903581552459926) (lf 1117019160754192486) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217785703672605851654) (lf 1144008871808499756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15839543498) (lf 909804098395127820) (lf 15839543498) (lf 15839543498))) (node (node (lf 110511187435657) (lf 3473791) (lf 909823887121399856) (lf 110511187435657)) (node (lf 12550758563) (lf 85767678754844) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 139646433263668) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147479) (lf 7305658325498614562824) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 14630469643) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 12482723892) (lf 3691421747) (lf 3691421747)) (node (lf 5839069209) (lf 8043699252721969889338) (lf 5839069209) (lf 5839069209)) (node (lf 3318163) (lf 747674511339733004) (lf 3318163) (lf 3318163))) (node (node (lf 204809) (lf 102260219002891) (lf 204809) (lf 204809)) (node (lf 140200686117039) (lf 15435874388) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144036915530023070) (lf 1144024264971305032) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244331) (lf 7453223278585886048278) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138823) (lf 3539291) (lf 882806693175001126) (lf 1138823)) (node (lf 3422904355) (lf 10201366552) (lf 3422904355) (lf 3422904355)) (node (lf 7047028807) (lf 139646432886836) (lf 7047028807) (lf 7047028807)) (node (lf 7449927759) (lf 101166076616740) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 10469212171) (lf 108864000081990) (lf 42334217805837)) (node (lf 97318390292621) (lf 7379535384781250838556) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 105559827677238) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284712) (lf 7453376393276635529224) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 17046683659) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161687) (lf 688182) (lf 65425170161687) (lf 65425170161687)) (node (lf 50033349713947) (lf 1144016568390025274) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 7453340366678639755276) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897477251082) (lf 1008916274136809483) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744817) (lf 136354475212896) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913024035) (lf 112156897607756) (lf 6913024035) (lf 6913024035)) (node (lf 3473717) (lf 7305793441184017317910) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 999890384124100646) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 8265042148516679974936) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127556839325892) (lf 1144019866924613684) (lf 127556839325892) (lf 127556839325892)) (node (lf 1657385143260479536) (lf 12349038672) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7527046286980976582794) (lf 981870486713761803) (lf 909831583702794302) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 9150485866255372320796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 119852807913526) (lf 6510223433) (lf 6510223433)) (node (lf 2007229) (lf 7231790286609372577804) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122309) (lf 1116987273641295883) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909018) (lf 126456320278586) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999919527894007962) (lf 1008911876090413120) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 828744804740546580) (lf 3227927) (lf 3227927))) (node (node (lf 1946378253) (lf 119856096297044) (lf 1946378253) (lf 1946378253)) (node (lf 14161584323) (lf 837764092583657516) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 1117012562409111636) (lf 56631493189671) (lf 56631493189671)) (node (lf 3350935) (lf 765696606430642202) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3449251) (lf 909820590599782442) (lf 1105927)) (node (lf 126455515504774) (lf 119857237147676) (lf 126455515504774) (lf 126455515504774)) (node (lf 14698537163) (lf 136347495596084) (lf 14698537163) (lf 14698537163)) (node (lf 2007251) (lf 7453115184498247565320) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 1138742) (lf 999910174259544138) (lf 1302667)) (node (lf 12819226795) (lf 9372062967922403770396) (lf 12819226795) (lf 12819226795)) (node (lf 6376054855) (lf 1144050653250650166) (lf 6376054855) (lf 6376054855)) (node (lf 140754602934462) (lf 6272586616372495335436) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 84023517546408279848181766) (lf 6711312395) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953559197) (lf 119860189937736) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418639) (lf 8265060189303468556360) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 7453232284685629177876) (lf 3211553) (lf 3211553))) (node (node (lf 253979) (lf 139647305891926) (lf 253979) (lf 253979)) (node (lf 112713432342723) (lf 900814489111822380) (lf 112713432342723) (lf 112713432342723)) (node (lf 1908841) (lf 139646433263702) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 999883785980477466) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 7305793448880598712356) (lf 155659)) (node (lf 6509797401) (lf 702645110525100056) (lf 6509797401) (lf 6509797401)) (node (lf 927851487757353094) (lf 9150593961442522431532) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15168258218) (lf 909808496441638932) (lf 15168258218) (lf 15168258218))) (node (node (lf 900803497552822404) (lf 702645114081869848) (lf 909831590682116158) (lf 900803497552822404)) (node (lf 26941055131661) (lf 1116978477548339228) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 102260219002934) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800631) (lf 828759097586614280) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731940489) (lf 15033524320) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 688180) (lf 12550824099) (lf 12550824099)) (node (lf 6510256153) (lf 981886979388637242) (lf 6510256153) (lf 6510256153)) (node (lf 3482023) (lf 8191120057635816423436) (lf 3482023) (lf 3482023))) (node (node (lf 101715094446217) (lf 102261292744715) (lf 101715094446217) (lf 101715094446217)) (node (lf 864796144299262110) (lf 15033172054) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338129) (lf 9150566955237920948296) (lf 6510338129) (lf 6510338129)) (node (lf 3391789) (lf 7453250300183650320406) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3318163) (lf 999900283486847014) (lf 1204363)) (node (lf 12013838499) (lf 774702704428941336) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 981886979388424244) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291535) (lf 909818392046288934) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81000834017453136398098442) (lf 85765396856843) (lf 111063023337546) (lf 81000834017453136398098442)) (node (lf 130303739125901) (lf 9150422815860589019164) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 918844280247222326) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410180968632) (lf 8191264170624869285896) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013723795) (lf 94561624227851) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 819254) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388194831515674) (lf 900825485301841984) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211535) (lf 891789697402585100) (lf 3211535) (lf 3211535))) (node (node (lf 120407194837147) (lf 981896874993221643) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620231151800) (lf 17046683748) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1859747) (lf 1117004865827684428) (lf 1859747) (lf 1859747)) (node (lf 3408183) (lf 999881586957221910) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 909828291207708714) (lf 4630683653)) (node (lf 11074289796) (lf 83569595285528) (lf 11074289796) (lf 11074289796)) (node (lf 127556839325832) (lf 981894675969933364) (lf 127556839325832) (lf 127556839325832)) (node (lf 1007735) (lf 909831586588475454) (lf 1007735) (lf 1007735))) (node (node (lf 647185) (lf 85768618082315) (lf 8560289153779092930622) (lf 647185)) (node (lf 4228259887) (lf 1008892084881096732) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 139646433132598) (lf 6107603027) (lf 6107603027)) (node (lf 1153055660864929980) (lf 8191020978444014092300) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 86321931657363) (lf 102258474123275) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015911276715) (lf 112163071557696) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 8486484164185122619456) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 675621313334919188) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 9328951380) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 94564711317548) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 126450683117652) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 882806692369694746) (lf 3522881) (lf 3522881)))) (node (node (node (lf 581639) (lf 3219847) (lf 909828291610361904) (lf 581639)) (node (lf 32438613270563) (lf 136349911810076) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921925) (lf 126450683002932) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 7010429355525432049672) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 12886007872) (lf 1433735) (lf 1433735)) (node (lf 4362477613) (lf 105564659515436) (lf 4362477613) (lf 4362477613)) (node (lf 52232641470535) (lf 8043645209526441345082) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249067201) (lf 7231817308207136849932) (lf 17249067201) (lf 17249067201))) (node (node (lf 83573018345606) (lf 5637586955) (lf 83573018345606) (lf 83573018345606)) (node (lf 35738356244527) (lf 139651399532616) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658228184424664121374) (lf 109956934828104) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178789) (lf 855785094202769428) (lf 3178789) (lf 3178789))) (node (node (lf 2080595991) (lf 119856096378970) (lf 2080595991) (lf 2080595991)) (node (lf 109964384813188) (lf 8486403088396713525292) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047274569) (lf 9372063005305799114848) (lf 7047274569) (lf 7047274569)) (node (lf 3244363) (lf 828753601907441700) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548883) (lf 3227993) (lf 891802891542118436) (lf 548883)) (node (lf 10625612833327407104016) (lf 102264782405656) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 1035941177349128326) (lf 105557411676212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 892973) (lf 1103509462121775126) (lf 892973) (lf 892973))) (node (node (lf 221195) (lf 83572212285464) (lf 909834889216999492) (lf 221195)) (node (lf 59926403964941) (lf 85767544553500) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 1035930175722176566) (lf 1695823) (lf 1695823)) (node (lf 17114800375) (lf 855785093397463048) (lf 17114800375) (lf 17114800375))) (node (node (lf 1204243) (lf 15436144742) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 819252) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8120967241) (lf 1008908577555529786) (lf 8120967241) (lf 8120967241)) (node (lf 3211529) (lf 8191147079233580695564) (lf 3211529) (lf 3211529))) (node (node (lf 101165338640520) (lf 105558888153099) (lf 101165338640520) (lf 101165338640520)) (node (lf 1144019871287591070) (lf 17046683734) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140752589668572) (lf 9150593976835685220424) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522861) (lf 855785094336987158) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3391845) (lf 7453367402570055188518) (lf 1597587)) (node (lf 15235080355) (lf 918817891968008216) (lf 15235080355) (lf 15235080355)) (node (lf 7047094345) (lf 1144016568389681204) (lf 7047094345) (lf 7047094345)) (node (lf 7449976913) (lf 101166881873968) (lf 7449976913) (lf 7449976913))) (node (node (lf 112711552868493) (lf 837755296490422283) (lf 1044957171689521246) (lf 112711552868493)) (node (lf 130304007577741) (lf 9371810766343270563868) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465229) (lf 109957874253878) (lf 5436465229) (lf 5436465229)) (node (lf 1007725) (lf 5534689831825006821388) (lf 1007725) (lf 1007725))) (node (node (lf 7748434236364146507923) (lf 94563637493771) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 105565599039546) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245066955) (lf 9371864829330008408128) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 909804095912099852) (lf 3326223) (lf 3326223))) (node (node (lf 102815008776339) (lf 112156897542155) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 94561624293420) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1117004865827799116) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 6272640667264605274138) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 7453340383171314171946) (lf 11074084997)) (node (lf 56628540203047) (lf 10469408796) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 1117002666804314164) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007715) (lf 108859503542342) (lf 1007715) (lf 1007715))) (node (node (lf 385055) (lf 1144000076588236828) (lf 8560199085085080240196) (lf 385055)) (node (lf 7449468971) (lf 85768618557468) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 1144034160575987766) (lf 6107586627) (lf 6107586627)) (node (lf 14093884496544902529086) (lf 7010438364923710062604) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85772108734610) (lf 5637570571) (lf 85772108734610) (lf 85772108734610)) (node (lf 855787295844221082) (lf 123158187999296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034775) (lf 1035933474257403968) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 828747003763834900) (lf 3293467) (lf 3293467))) (node (node (lf 121506572181645) (lf 139647305891924) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412128323) (lf 9150422824656682041388) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805324288167) (lf 1144050653250650196) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 7453340374375221149722) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3441021) (lf 101166881816624) (lf 1630343)) (node (lf 10994520702000933650442) (lf 774704904525938716) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124497688531386436) (lf 119853479051316) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 991349) (lf 7231799291609604079624) (lf 991349) (lf 991349))) (node (node (lf 7600842271574581133446) (lf 13691314252) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 11543429164) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510272597) (lf 9150449853951027707962) (lf 6510272597) (lf 6510272597)) (node (lf 1157564758855778496) (lf 8191048000041778364428) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1677910037) (lf 119852807667723) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705591) (lf 13691027532) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862815) (lf 1035937872303784008) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309861) (lf 101165002768404) (lf 3309861) (lf 3309861))) (node (node (lf 6375596055) (lf 123152013983755) (lf 6375596055) (lf 6375596055)) (node (lf 43435608825923) (lf 8265060173910305767468) (lf 43435608825923) (lf 43435608825923)) (node (lf 8121032777) (lf 134705744666728) (lf 8121032777) (lf 8121032777)) (node (lf 3440973) (lf 7010555471708161441828) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 7453250308979743342630) (lf 1138821)) (node (lf 1335331) (lf 10201235480) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 119852807667764) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941709) (lf 909811795379175450) (lf 1941709) (lf 1941709))) (node (node (lf 1269899) (lf 83572212547608) (lf 909835988728627270) (lf 1269899)) (node (lf 11068532859376786292748) (lf 85768618295324) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449747535) (lf 105558753935414) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264583272) (lf 7453340364479616499720) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812127763) (lf 16644104312) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 12482723894) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691900407449651839000) (lf 8265123232001670463546) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3326217) (lf 101164465651724) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 1144019866924613643) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 136354072559706) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 9150620998433449492552) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 101165136986134) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3539301) (lf 909818389563260966) (lf 872488965)) (node (lf 1351717) (lf 1035911484024471576) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 105558888153140) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449747505) (lf 134703329247300) (lf 7449747505) (lf 7449747505))) (node (node (lf 112711552966797) (lf 85767544340491) (lf 882809985938522174) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 8043681221830785957916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395977) (lf 1035940071326974006) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105565) (lf 6272559594774731063308) (lf 2105565) (lf 2105565))) (node (node (lf 29139004497941) (lf 981879282806915083) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115739) (lf 12482953274) (lf 34638576115739) (lf 34638576115739)) (node (lf 999920078253867210) (lf 105559827841088) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277077) (lf 999876090472939532) (lf 3277077) (lf 3277077))) (node (node (lf 8043618172539944263818) (lf 9060401236) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6644359235) (lf 981879282806980652) (lf 6644359235) (lf 6644359235)) (node (lf 57731273482279) (lf 136347495612500) (lf 57731273482279) (lf 57731273482279)) (node (lf 3522875) (lf 7305676349792728727578) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 7453376411968333201450) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 109961632350236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214411) (lf 119852807913524) (lf 13893214411) (lf 13893214411)) (node (lf 679987) (lf 134705744511056) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 425995) (lf 909835981749305414) (lf 1187975)) (node (lf 11879702699) (lf 9150593952646429409308) (lf 11879702699) (lf 11879702699)) (node (lf 5704818709) (lf 126450683117622) (lf 5704818709) (lf 5704818709)) (node (lf 140204310257855) (lf 8191029985643268849676) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1237015) (lf 119852807651335) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 139650862661696) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701903) (lf 9372062987713613070400) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473693) (lf 7453178241490100633620) (lf 3473693) (lf 3473693))) (node (node (lf 990895282651873420) (lf 123151745466379) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55531042086981) (lf 8486367059599694495788) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108013067185963174) (lf 1035951066443415638) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3162439) (lf 7453376403172240179226) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 7453367408067613327408) (lf 9740205138888510980100)) (node (lf 11611234467) (lf 85765531271196) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 1117015860944044084) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040053) (lf 7453178234893030866952) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 704519) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 126455380754476) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510272585) (lf 8265042167208377647162) (lf 6510272585) (lf 6510272585)) (node (lf 3227907) (lf 7305658327697637818380) (lf 3227907) (lf 3227907))) (node (node (lf 1677910025) (lf 6711328779) (lf 1677910025) (lf 1677910025)) (node (lf 96114251527134608856825886) (lf 704596) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008928926708908190) (lf 1008916274136924232) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 828747003898052630) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 1144037459983581280) (lf 14966579355) (lf 14966579355)) (node (lf 56630151012419) (lf 981879282807242796) (lf 56630151012419) (lf 56630151012419)) (node (lf 15638249672) (lf 909801899774525448) (lf 15638249672) (lf 15638249672)) (node (lf 3178833) (lf 8560081973902582349860) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p31130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf2948c3230f014a3e13b80150345099e03a8266a51b0394180528ba3ea1e1a943c49900d20eec943528980d24a1e2128406a50b036c39891f500fd4a0e15891baa43f01a40218223243e09da39bc73701b54a0614582fca4ff01a40bd8164a4fb038407882fca4f70e6c17c433f867e440293cc36d042d49de8fa88028e0310ac0348700a4eb0a44880527381e203b413052718e5a036a937c25304b5216e43a885b0cc149b61b88b1ea4d70f0c1f5526180d24982934c34106f9499e8c18082a4cb040c931c06901054986021807aa4bf05ec08182cd0f01465e1cd83008f0301a48e5882f0f02096400a8007232d472e034871d0e96472a92ec1c304311f1642587c4a4b70e6c92cc28b05f146b68d682f8a4af0ac41815255823e07bc04c83410646068c91e91c30ea5494e417878aa4a3049c927c073040605b23ecc85f0fb1493611682c2a497049c900416f80e605ba3f4c7c70fd149261d18300a48f1cbc06d524582220be2921d1f7042d490603480fb015201f491fd1f50e4948f608f816284e30d04138523b89a6155c295521180ea484291cc2e3072948b6078922ca46f0264138520f8cee483a91ac371073d48ce44187b790ea1eda918d1c30ed148be4258788a45b0384180522b900e1f1c395440f8786103a914c06102b1489e3c5882f0e51489608882b105f1488e1708300a443027408882b123c1487e3c5801b105e1c1290ec2b105f9486e1708260a4331a7c90bc6b910c621d443951c781c203b48e3521580e6484e093816ea4230b848c0520f8d061a7a906c883103f21d440f520ba3861e1a432c86710c91cd639a80daa41319f41848318a2871e0c8a182f2a3bb08943e4d1dd230d1ed61cf87c90f691b66346855d0db1481e1848316a40b0c341bb834690ff220443f91768e771cec4378716a407043c38551ef8cfa47ba900c073040205aa8f7c30923dd47fe13991a381b6468c3c251fd90da1e0a8fdc10f011147e642f877ca3ef1da48fac85f0e3147ae03691eaa3e705ec10b51f180d6036c8e08168a3df0c5c8b28346a3db22043da51eb808201ea391c86f0e45440633086b9220221628f4c72d0f06036c0d08276a3cf1c4c36c51e58cee1c4c8bb51e3a1ee20d28c6c661231a20d28f0c05d0181477e04c806d044a473c8eec27323b71dec8ecc86f0f0946f603691ce8e17027402980c08e0f1fa406d870b0e6d1bee3bc87810df61c1c38a87e723791f8e39880da8e03036c39687310df61c0438a87e3237b46f403f51d7876e475606d84070e62474e42f87e2a3a31de48e7c22504b5473608f91bea39701ec0028162a39302a4179872310de1e6a8e3c055011147168e080daa37f46fc06d51c390be1d1a8e0c74710be1cc28dfc7332266058a3cfc7070f3d46f60048406a377017412551b990da1d0a8dbc175011146d60358043020605ec8d9c07b2307036c8c18714a36301d413051af90961d528d6c39b042d464e8c98778a35707bc0b151a990da1de28d3c0710111469643787508fbf21b43ef51a390de1cba8d0c7650431467e1cd8497042e036c8c18764837f027c0df519d87320b8c1d9519b81c20be28ccc18f01111d263a4884b0efd465e0b1807b232b1d0c8c9c86d0e2946463b3918f90de1cea8c6c88110b1462e3838780a313014c04442538f02036c3838734849b093401182528383027c0e05187844a09620e0c12d0381461617980db0f32460e436872ca30308ac130517f80e2023a42ac6470e1f1c3c42a517d80ee0f0c209517b8dae1c4e43f871310e321c435c50f9813e07021c9c68321f10e461c980f107211ece07983948e231c443d95165a2ca1ed28bcc235046e19d28aac36722a945de3419168a2eb218c3d1c8750f451c36432870d22e71f341cf517185d60e7a8b7c0f50b091f2638987c8a2db1a3c36c516b8f921eb644087aca2d31ac436c516790fe459644087a0a24b0c643d2c6b9224a1e928b1c1610659202e433880a903b20744408758a2c31a5c371515f904a20cc3de515d910220728adc81d110221828acc70d0f620cb2408c8811021455e43387a4a2ab154c05a81dea2a70d9c367515185ce0a228a7c61f0a96118c245514d8d621b54322887f1102213a354c6eb0d51452e347837506554526010803707d5451e1c28356a28b01c408980888b030f2c2c046af8de21aba89cd1391d6a109c754514390da1e628a0c36106b544fe25882030afd44f6377913b86ca1b3a89cc43708423aaa89bc077081d000600480050002126c21084ed080a059489ac7e52267212c3a45131882244be2e885d50ce944b61018172a257184c894c6790b76449e35c8839224b219c43b5123845e08c433a512180ee12b4207511f8d2e15f288ec0770d4e1a6420b511b8d321ab288cc03702b520a64368828a22f19fc35751158cfe1a5c355511380e2044c046511180e21114046510f89921f7c43687fea21b1a5c34d85fa8b03028c256846a8afb1604079857ca2171ae41cf887310ea1f2a884c55306d21b3a883c5530d9d441629491038d722074880c88110e143fe1198288a1fb19dc34f85b710c620de43a8836a1f71ae43c9885710f143e634f86d710c243de440887ea1eb185c1778648a1e71ad4186836d068909a611982e504d143c6359855709a614a2877c61508ed43b617786170539) (ReplayFast.packedGroup 6 0xb3404b81ef044a04242018f27051e071c13987850f1621bc417872f0e52036c054803d0096011c047d0bd1ef2423c038818f011e1104863849b2181100e7eb811f03de025c20b8053021e042403891b70805105e145828d049a4032201c225059a01b4038827323be1e1c3c285bd10be21bc3a3872f02ca036c20184972182105422190cb0c86431a193c3271f92408c8258f93012e07c41a0811f05b2089419182770f0e1e143c5885f10de20bc3a387c10eae103c934820d03450c9e19384170ac23f047c78f0d01fe0e740e3817d03e2103c91882168ac30b3c04c82250ac23e0476d81f1068203fc14782770f1620bc3948757038e1d4e054800503451d0e1cd83328ac30c8c112809900da0b3c2b08ef3051e1f222b0c323044a026403682cf06824b9220bc2cf203e3eec7c68f01013207c41a0811f051e09d43c5882f0eae071c0d1432780e2043c0298327082e3f047c791b70ac11c2e311848a8ac307c408782cf081e1d0c43687650f3204241ce821703864ab43854417882e3e0439881090ac11cc6029810f00e246da2b0c32303ea0894029810f059e0e74398885f0ac23f42398c099021e1da43c3821704e6070c145870a8ac301b40388747259e46647af4417844a0264167834104ee1e1c3c2885f10de1d1c3b3810900a6043c03891b703e2014c0878071081e3e641ce8217038a46647a6440f83e201b4191923c864f3eec0848053021e01c48db8f8d023e01ac0f8901f06820264718810f059e103c0e191e10f0e1e143c5885f10de20bc3a3872f0f821d5c91e816501b606a419384d30ac214a4412883311120e741bf862b0da9103e7c6811f03e20d0404c81a30ea221bc3b392b4863f477418f903520f63f5c82b8e9f1f4605ec3a981ef020a089404b82cd00da105c7bc873103de089404b82cd00da393c72581c3081e148e08f81ef020a025c38a871910da217c3a187830ed249fc13982190522440c878440f820a020c20782730f0a21bc39787670a45103e0828083218e1d5421290c9218201dc258840e882f047c0828225012e0b34036804123d61c5443686f90ef247a400d825b092e0ed41ff90c100ee105a3a9c1ef020a089404b82cd00da05ec3a981c3038a3de4398c73104e61e1c3c2885f10de1c6439792db01051cc60bd8105044a0b34036809d05160a34806805d0182037c07290c71f5a217c39880db0936430488c841780da103c20b87150b7a21b48e8440f80f6020c0228419081e42f27d6c17b00da1c643be808304b6106421285bd082a43023aad2bf0b1e1cb4436876505de08723a9c17b023e07bc04b806d034a1d4c3a8885f10de1c6439787670106148e06d82190972431a18fd1dd1f5a408c80f8e891f763e341678099068201a408281f1023e4a9c193831f0eaa06a40d1852102f60e740e28f670a46410496e878510de1d9c3e0821d06fe1624368857ca5bb016c04c82cf04ee09d410f82230516092c7f84523823e02647178e310a4646ec13b8275045249d28f0c099013a09dc13a8223051647847f851bb8f0e1e1442f886f0e8e1cbc96f81648eab0d0404c82cf0eaa212c3c4827704ea087c111828b23763fc2953c17b03e204140348341059e48f43a1886d0e2a01a404c91cb105e1e2c95382769f5b01b416c92dd06463e047c98e7b1f1e025c0f881050682089413b878510de1cbc3e080db073a0dfc3158faca5c7046c7a652e180b6054a96ed2dd1cfe3f247c081f524bd4b7616c806d012e4b9c0f892e120954b5e02d815ca3bb4b748ee92d72046407c7448fbb1e020b3c04c8341020a00fc14782750f1620bc39481c701514b5e19192d71f01477696e91dd25ba025c0f892e32046407c7448f8d1e020b3c1a08069051e09d43c3885f0e8e05ec91e52e383e2025c03682d925c63a4c8258f931e2a0d04112811f01f600fc13b87870f0a217c43786ff0efa1cbc00d825f01b64bb61da83ff0b7a125c975d08125d301dc20b52e385b201b404b92e325cf0d0411292e584ee1e1c42f877d230d4b8e0f892e19f1e497c74652df8ac2036a96ed03520f63f5c82b8e9f1f463c9c03682cd012e089408281ef007e0a3c13987870f0a217c43787190e5e01fc96dc0db0976431a8eecfbb1f923bcc7e0806d05b2025414791dca5b309dc917d22f0ea94b5e04b806d05b20c8c7c98e7b1f1e3b6c0828341044a00fc14782770f0e1e143c5885f10de20bc38c879b0e5201ec179820d01511f0e16c806d03e249a48c3877d10be1f0a3f8c7c70fe1451602b91448113015404452d590da1d3a969c09501fe0a6402480a8a5a3217c3b9877d049217a412d426180ea00d413052cf823205dc0b152cd858a4b2e0888300a59300dc1f8518180ea4602963c2e105f94b1601c83f0a58703840728586a347468c13b52c180e2015c04652bf821a127406d47338e66036a95ec18d23f549560369254a577110c04652b995220dd455240898312022239fc84b0e7d4ade1718398a56b0e7410b52b395de2bb41b88b02a5631f7c38a52af80d2026c3839286a55b0a2c17952aba4620872954c3bb08b94a9e003807aa54b0b4c8c347ed90de1fb2951c0a105be03da950c06901b61cb4436871500fe001c93751c181b647040b2529f82224a7603a82e101ed4a6e21884c8a533020c94bd1f704394a56072929381ea)) (q (ReplayFast.packedGroup 6 0x1fa03dc06900f50206034808080fb01a403e45318d6614c2296c6b30a5914a635985288b7319e42dc41a3812e068a12cc06d04b102b604a80ac84e7026413941a5812e06920d4c0970351101e037840681530254054445981361162202c06f0809102e037840a881301bc20441a7812e069a12ec06d04b9097e036825e84b701b412d416980d605a20b2c06b02c9059e035816682c701ac0b144578136115a22dc09b08b502ae04a80aa815f02540574847898643ba18dc67d06350c6633e8318863b19f418e44e18cf6138218bc67d062d09de04c827688bb026c22e469f8cee1a7a36ac6b10da90d1635a83448a5f1acc297452b8d6614aa1a5c6b506950d2635a8348868f1ad41a346d78d621b5a36dc6b10db509d604c82748b7719e42dd45b58cf216d22dbc6790b6d022603980889087219c42147b190ce1ec241cc8671071211643a885c8feb21d43fa478f90ea1e3a3adc8750eb51bfe42f86fe902f217c40b477390be1dca39ec85f0e7920ce43692708df321b437c47eb90da211a3e8c86d0fd51f3e3e887ce8f7f1f443df47ab8fa21eaa3cbc7d10f2d1d8e3e88762904b20cc412480d906620323fdc8330ff51d8641987608783215c1e0483b90ae21123fcc8570ff120c642b883a8e13220438447c78f8e20c240dc7c71035201e3e388068fbb1f1c3ee482f905e21323bbc82f0eed20b6425882c9033212c40c476b90961daa37ec86f0df91f5e43787d68ee321bc3b846b990fa1ae2439c87b0d71217643986b890b321e435c47d390ee1ae2330c85d0cc11c2642c866087831f4c1e0401b8e12006a382c70500351c0e381801a8dff1bfc00d46fd8dfa006a37cc6f900351cb608180690e590df61a081f105aa0df28a8c06d2549450e08f806b235505ae0f3816aa243043c02991a6a23701d490d51138cfa481a87fc6b324751b6635886d8a08302848a846a98cfe1aa2357c67f0d5d1f0633f911a8f170194888446b814611aa064c09d0191031604e80c484cb01d4132426380ea098a144c0a105111e1605090fe8d4f19fc353441180ee10420b9c07302e5022e038808a812301c404840c3813a030a060c09d0181031e04e80c682db01cc0b6408d80e20232356c67f0d591aae33f86aa837b027c0de41bb813e06ea209c0770825105603b84148f07062c925472f8796448218fc057222509a603a826881b71bb4367408fa086127c81f4083863e020c81a907b1fae415c03682cd012e08940f381090f063c9c14781c704e61e143c5886f105e1cbc39480db015200f401f804b008e023c74f4783a0f63f5c82b8e4f1c961f0474f874f1ef248540c5908e8ef3450c139474f8212079c1128097059a01b408d8181038a01048f5871510da1be43a787790f06006c0b581a5239e461c13985a509ae0d0c34992748f831f043e1c18d211d1f06029807323f51e6e0c592148f27061c10c477d82ea4852396d24300f51c66036807b007a054a1bfc28b0495020e18f80831f92408c825809703e20d0416c822504ee1e2c417875720de05ac7b6818b02d648547b6416b812e046c0e281a2810705ac18f80831f82407c74681f1073a0dfc7b492150316413a2afc59108724a6220bc5ad00750dfe0828181038a490c8f543278f4e0c9642b8792810705ac18f8417064e020c73f872d1ebe062c7e84083844a01b40ba8099059e07c41a091b704ee1e1c3c2885f10de1c643be872f0ece1e6c3e083250316020c74c4325868207c4036817501320b3c7398083820a0e7410e875101b61f0c04191cf06fe12f41488325087a189c2af914c864f0b3c7448fbb020a07c41a0839d064e3d9c0c5902a882f01cc20b90411cfe1cb49098f5e8e5b0e740f5810500da0264167818123d61c5438c886d10be1cb43b480db043a12f47f1504180e646dc9099040a36f0b3c112811b038a1582820c2cf013208941a082770f0a21bc397878710be1df40f8806d1ce6041406d91cf0c4e3df220bc2cf00e63a247dd810503e20d041ce832724263d9a193c181038a086e201821683b704148f5417180e605c20b5c31f00e6076c7e490232096025c0f8834105b2089413b878b105e1d5c10d8f15064e071c2b0811b1eda06240b54327812e045c09381a303923db210dc32720dd076e18f841704360e7482091b7209d07660ed86cd03b146de0c68073236e049c0b5d1c702d546de7868f691f82071c0c18a1914160d9c0ec5041864e413a7d6c06d25a21e1a10dc2cf0132089410d90411de60a3c7d68272a333045c09385612197071c0e28ecaa0830b3c04c8225068209dc3c2886f0f821e1c42f877d03e201b412d9041051e0e741bf86251e7541061678099068209dc7d6c78510de1e6c3a847c981320d0413b878b105e1ca42b0800501511d4616787508437086c1938fd08f33187c245421b844a026403682cf03e20d0413b87850f1621bc417872f0ece1d5c3cc8561034e045c08d8327059e01cc7b8818902120e7410d816b01b6080c2ac90aa8f33043c039832701121d4e0e28f708ea304241ce82f28e8f0a3c1468efa8ac302640f8834125b2068a20bc2cf203e3eec04c81f10682042420b8f01051e071c13a878b105e1ca43ab8752882f0c9c815440381321dac3b3884b10de1e243a8928e864f014c03992bc863f0c7c193903520f63f5c82b8fa300da) (ReplayFast.packedGroup 6 0x38a480c8e2b25bd4a660f38109044a01b4165809904e6219c8e7878723b216f48fa924724c6125c1fc8419082a437a93fc1e7021205d4112806d24363df48e7828b24fd3df672c8e5b0e9e3dea272d01b044a01b46fe808306d604242728e7f1fc6217c7af805b0f063e040bd81e9254e473c94c8fb490bf089416581810082076c95387150e2e3ed48d491fd231e017412c91bd04e609dc349828b10be0c34060834703861ee40a487b102320cb2272d01b01060cdc272802100b60174900921b030205ec7a644e59efa1e0c0c3822500da4b9494c81090e861392972d2a703ce042471490191c563e1c8e7828b0182070c96fc26f25a310e493151cf85960264139878723b247d492384bb24c53df68e781e702120894165809924363df4139929985160314918c61f24e93df6036878723b247d492381db1ef9486e9539299038a3d8a8e7c18102f6472c7a651a18fae11b41f150e78b1a13a410c923102c9406e0478fba9bfb37f48118fc92096421c03682d3012e42248908175031e3db40f3810b2035422624f90889bfb37f480f8fc120c601b41668097021a3a0c8908175031e3da40f3901b838a16447f2c83323413a0e24f90669bfb014c0878dfd1f763f8c0368225224202340c68f8103d23a0c145828d049a3ed2741c10d0596026413991d90c86491c7f2849b08863f7a6fec079066d1e2e0f390e68c4f023c313828d00a60a2c06080c52006154c3c5477389be052a313c10903ce089403682cb0132219c13991d9248e189c85744bd897a086219bc7730106023c80d805b0212079c112806d05964b7c19b81751d5a026496885910e6a20cc929876504e6086414591ce866f020c047901b25be079c112806d066e4b4475643379bfa016c08482cb01321cd4929827304ee0a2c146833d01823a0c0ea81d7066e486c36752df80b64b3e0c791a6a037406c96752dd84321da439e91f90dfe46f42d292a4a5b7079c3c491d9235e1dac92381a50432125c29085590b123abc96cc2050afd4b4624f8eb0a03705d411282cb25a209cc145828d049a4064146863f20354b4608481e700da0b2c04c90e78f1247648d7876b248e079c7be81c5023608640d285210ab24b44102859121cd4b462c484970b2215fc8734f7d9ef6127c7be52cfa59e1dce08787731d594b3e96791211ce605dc8e58e7aa4ff49fc06052cfa24237ec6ff8e73038a046c1ed8e832436182a95fc3c325d14aee95d92aca57b08948fe827725770cf41c752af8b7a4ba2956c1a3245e09da954c3c308214a960a492a502954a9e08282cb051a48ea94cc22500da0b2c04c9299051a3d8c7148e2b0236076c02087150e2e46a48fe86f9231e09648de82770b4a05240a5869306864a9688984d125371c243d05299820a0894165923b04e63d8c3c391f503b54a3e02b91a6a3bb47743c35289876e101a160c621057d0af616086cb057949fe062855303ba1b2c93ac24b04621832938c61310890f6e11282cb051a219c1ed8272a4d3154c1b381dc9f5b0f0c21f83ee8f33187c36747738c7e3ac21edc22505961e1c8fc82590d261dcc39e925300da02640268fad07b51e2e93490ad0f161e62937d1510e92450a1edc04d0e0a091c124814b0b4a0c5430983db0b6a13448c652698c7a42ba8e5c20102e138c6054800704e538be08f81e70e421c9c96a876b0346085c19e887587360e3a114d15d0ab214a2047c083011e3a24114902a8f3b12f410e4661a3ea498a272c2cb01320bcc3bc879d000e47d403d43c983ce0714020872c84530424165836b07923d9c3c18f8d04520a2c146824d1fe108a60bd81e71c6238bc8e582290e2a498c21c903e8453047c8dc91fd10ea09d4139869509ca0d0c114832b0e221982291c3c307dd09be08f817b03ce0b2c38a92d5034a068c1378522874b1d0c3bc4337874a0cdc3758390a477088c0218273251601ea1e4c0690212079c7188e2f059602640e281810236010403d87150e2e1c6c96a8833231e1dac0d2814b0432133c2ac852922ba21c431c9042811f0f2478081c72056023c91d525f851e0b2c04c91b7000e1de291dcf01051e020c91d87831f1a05f4921ca0b14220da4920c621058548f60248223244f02a49138272a4773c04147810905963d9c0238743236d0f26890902b011f05d408481e7059602640c6818f1f1a3d9c03581c5011e20cc3b282190b2240fa1e3c3c9078e19d290fc05d05761224062521b80ba0aec30f80c4a42707cc41951cba396450c929913304e61c6c003807aa40f01ec8ca9142a22b1bac88a52058f5a1e828fdc7730f0d47be38986d4a3d701548d351e9839247228f3d1c702d9479622192c0a3c31fec43951df824e05b28eed1f922a147460bd9142a39f070c06051c9823615823aac10d0ea946ee0fb91ba8abf01a42af477985961de23e4c2d50f9144660129118a36f02548e451b580da49ba8d5c6b123cd44c603b9130a313026490f518789424aba37dc06f0df545b60f491b48ac30b542b04271813209c289cc107253544b604d92a8a23b1ac48f250ef812a49021c9c6b10725220633f911c90fb179c89c487b83d24b3a43cc077257521de089918890eb07a493f486f83d2497a436c49b2511219e16991de90bf1ad48f7485d8d6a481242bc06104952136358916c909701cc896407f80d2))) (q (q (ReplayFast.packedGroup 6 0x6000808320dd37f6093817290df00dc89b479d843202ac391876681070004041904e896f0f1c1f742bb807e071c396429b89624ba2137c4b10829023e39e8724810700047e8826f02ea023c11282cd01060a3c139925301fe0264036800103ce071c6fe8735057200f40258e99212e42a424d909f088245fa137c0011fa2023c11282cd01060a3c13992530e521e243b580ff013201b400081e7038e086439a80af096a42a2041c0011fa2000478e808f0002020c14d8e9904de05d40c0817b1ee2492c7cc426f83ce0aec1378109059a3e64100879d01c612dc854479d844a01b4854805b021249723aac4390b22498c3a7d1f7043109be15d805b03ce042413780e301c242a432190ad0e9e01ec9318045084a425c7d6909e8e9f042404c82cd00da1e72137c2bb00b6390c72081e702120264166806d21524a6414580c1038609bc3aa807b24c642ac0228419084a425c84f87438786189e258913685773904721874f1ee10a6e08780010c4d02d60448f988003020c05a829b20463f248258f15012e079c07e80011d260aec01f87431eda1e0c7158f928e870b4c11281c705720a5c01f82bb01fa0e940f3809700da38f471d836b02364ab41a187390df220cc1da849707b601f420c83f71ef90f6e07e871b0ed6442c10b40019e2a408c1698fc9038e03f41d28ffb07b61e0c0c78f9302fa015c8d3908701c645fc8e380fd038e079c7178743009641fc220800121011d0e054828b049600d40ac43db9e2a408c1698fc9038e03f41d28f6d008e060c81182d303ce089408d92ad0686025c036836b0e7220cc8449086874b0a4c91e42b9807e03ec913429b816a020c04782cd02120a6c7e08ef3044a0a3c139878723ea0ae47af87831f020e9473f803f02f601ea1d2c2cd1f823bcc11282b91ebe0a3c04c8109031e0e9215cc1090396011c15c429b87b61d0c786829b030205ec7b487831f1d0a6e01f81c71c6638d40f3810906d61cb403d87150e2e4b54391918f01520a6c35c87bf1d063da43c18f8f023e21bc87981a29d07046c0b581491c0f0c241a24743859a08943a1803f1bf91d0e7038e090e9e3b2c3c18edb02f64a9c77d824d05164a621edc3db0e8605f47c787830ef3060c7b4474788ea02aa3a1c3db1e1a071c08482cd00da12fe0f3809720c616447418fe487b70f6c0ba817d097e3b6c0c187831d9512fe0e381090e86497a25ec0e1071d0f6e11282cd00da0f6c25f84bd1cce39ec02387831ce512f625e8783031e3b6c14781c7248512f686581d9097a011c76d818d141512fe1ed8225059a37f47338edb031a1e0c86581d914150f6e11282cd00da0f6c25f811f012e0424733828f038e4b6c13944bf844a025c0848779031e12fc15e8747142112fe0c784be8ef308940f3809702120b3403690cb03b212f4023804f1e6e3cac2c8800104323cb43b28441106612ec52f44bda196079c04b81091d963dec14782730f1247643b584bd248d0f6e112809702120b346fe8e6707b608940c790191df612fe199839b097e1de280cc23f051a0af45084dfd8212071c15c43dba4de0ca4190811f044a079c04b8109059a01b486592ad0d6a0ae47038f371d960f6c2c892dc85730a3c913408f9f76023c80f40b5810637f405a90231f92412c74982bb0572421a7bed13721011ce639c87650292085c72dc3170f461f2c1cf4e2b823e0b4c112806d00f61c548d488330df24bb48de42bb830205ec7b687831f250ae608181e705763e4c3c182b91ed938a62c88218857301040f380970571217e21f91368577047c04b82bb008a41fc42f871525a1217e169806d235220cc8de8497093616f495f908085770b4c112806d00f61c548d488330df246f424b849b076a0aea272d1330e050aee2de92ea8573041c169806d00f61c548448832816b37f404180b5203e3a3403682cd020a0ae47b490630f063e3c7e081ef00b6025c741817b10661c5403d9263008a1064212905b0a46417a15cc1051f82025c166806d06d6046c02081e7038a06040ed87150e2e1c6c96a8833231e1dac0b581a50292052c10c8309068a133c2ac87bd104a14a2148c2bb05721b3a05ac4e501f2406c112806d1bfa020c05a8e1d1c3e39fc7f182911ebe1e0c7c0817b03d24a9c8e78fb5097f0a2c1264291844a0b2c1b5818103b61c548d491fd04b209cc13b8291066f0c341a391ed10e102d6272901b0596020c19b81e7016a05d442f84be8f3b1c5438d8833257a1dac1cd879c90bf03e407080e3096d12fe94c828b254e093480c44b78abe10e41cd9263257a1c52064c3c3226d02d60c380c90f06016c07c9299051612dc96b81c3016a09349538f871c5238ac137807b24c6011420c8425202249ac80a44b78f064a6414592a700b603e472c8e5b20323eac96b81c3016a09bc03d9263008a106486a825100720fb2064c0e11efa03240c0817b02e23d32064c1e701f2089403682cb0132486c8e7828b0192282c05a8a1d096e086425a84bf24cd12de07c806d059602643b284b71065032602e81c324620322272c4e502ea406c112806d1bfa020c1b5810924fe39fc7f1885f1ebe016c3c18f8103d2497621c8591239e498c145871b01821dac92e527f89ca05d480d8083066e49fc02d805d243549fe0ba927f0f064a6414580c10386093495381091f0e) (ReplayFast.packedGroup 6 0x1e041918225013201b402192610e2a46e48d488330df205948de8497076a0ff42de92e9218104961cd82d3044a04947d183411d0609dc0e1878723ea498415d8f8707af488476d412587360b4c3c08323211e0eac1d483c91ef20aec7938125034f0a2c158923b20190496726805b018203140e181d70e5a1b3c0228489217902be0418001024a02bc73f811305c6069c18043c19fa20ace08983d6834f0e8c7e840af85a6089405780e10226044473381c703ce069c10bce7b1d321e0c1148e73067a046c95641a783ce0b8c1698225023e4ab419e838f07463a62057c0af0eae3a62057c2e3034e02bc1bf81c703ce0b4c1d282252006015c1e08765042e0e6c15982f8878347f41e0437f831a480410dc021234d02be169822500da079c05781c7043608147cc811f21ce42aa10dc06d044a0b4c0f380af038e0e94038821b1f32007c01882e305a6089408f92ad067a400c125828b04e61e243b588748437079c17182d3044a026403680f7092e491c8ec8277067a0dfa057c0a505c602641d183d705f2432c14582730f124764929876b248e1ca405480af0432011c25a8f7a834f0b4c112821b034e079c04490cb1d96046c956833d1e3a08a610082e307460e3a0d3c20100e20b8c1698225013201b404e80f7092e079c0d387350e66070c929876b042e496c139421b85a6089403681e704523b6c78e811f05c602641d182f9051609cc1eb90cb255a086c19e8e931e710f5e02a92ce8453079c3ab82291f32027403882e305a6089404c806d023e4ab419e837f040a42ac10d83c1a50209ca1bfc2d3013201b41bf42298eae079c17182d3044a01b40e184b9034e0a2c10282730f0e470c1148f9886ff03dc8cf838e8453047c0b284e92155086e3c491af023e46ec0d241a780e2026404e920301ee0a2c24b91fe824b020c1698225013201b400081250226044473f8e9f1cce079c7568341038e100c956827706fe086400291d90e42491c25a80aa824b020c1698001024a3f5c73f81a71de6086c7c08229074a3ed48a2818d1fa108a60e580891ebd086e0d38ef303d6387c70e82d3044a0264036832304363d7c02381cb10f604643a2874b22661c0c391918f23b2462c3998e310156052c12f829707ae13442d283ff0782216210dc323034e3bcc10d8fb5228a063c7e8421b85a6089414991dd04e5069e10d8323034e01b443d874b2316454210dcf81203e3f420d3cf5f1f263f42092c08305a6089404c806d0002086c0f381c70ab237ec6ff8e9f068215843e4840304ee049414b82190f1247648d7924710e208a40d3455985a60e941758559201a0c7c8a287c305a60e940f382251f46047c95683431efa3e8c08f81e71ef2011c39c91b902ca13b48608441218e42f42c884750f39156616983a5044a47a492a855901123dc47b1818d228915667a68f87228a063c7cc421b81060b4c112809900da086c0f38fc91d3e0d0492a840304ee39ec10c878923b216248d79247034e14842ac8eaf227e3a9c2548eb09f93020c11290190106000480d8fc9203e423a7e4d01b1f92406c7d182d3044a423c02981e7204640dc139828b2406031493482f8a06f1e243b582190b22431a811c11f03ce439c8648053204609cc1459203018a154c0ee83a90605408e07a80f1023e1e248d7876b034a086429085890afd406e112856124aa046c80d901f01123dc280fc071031a21da80dcf4d1f263e6280ccf270ac2495408d8edb01123b2a7fdd08f044a158408d8f709f93423c7c9c071031e21da7bec18f211d3db60f881ef1f45086e04180010436399c7b684b884370b4c112806d1efa086c79b4f7d8386480c7b6c2b70c15390e8e1840e8973070c90180c100b60fde0e28e72843702647938f3b068207c424f91a28107407c04182d72085020e7dd901f01063a2410d8f0103ce071c07d803f00d2025c1d28ff1207e0fdc03e87150e2e1c6c41987230ed602ac25a821887ef03ec01f8069083210c42129037207201941e183f707da1c8423680aa87ef025c419849f2085086e000811104360b8c924902a84370fdc80f8fbb206a390c7dd901f206a0b541fb80831d12040c1a0821b0736079c201821906fe1c540008111012e01f425c92571fe112e6034822304ee476492384b9207d0fde000811120561d5c000811103863eec0e28f6700b6030414580831d12040c0f392211fe240ac021901f044601a404b903505aa0d04138878723b247d4923807d07ee045c08f8f8d1e2b062c0aa43f78832125c80f9189076a0fdc89b90389d2708141c7429580d220cc91d8559052a4412741c37f0e2a01ec721c005000e15821bfc34105aa4b548fe837f002a09da1bfc34103e2068a041cfbb0002020c8158f0101fa071c089901f06fe40d43abc3a30f150dfe16a837f074a3d9c7f8818f22890dfe0e4811b05aa0d040f891e90346087c11187571fe2494c02b837f04e91e2e1718300810700047dd901f2056020c3c5903487070e0c07b42b385661834118824e9c7b088c13991fb049138ee2d4860c90eb21d410b4e2f8b22132210dc1e7043538ae1db84048f170e8c08982e305f20a2c0388877244a063c0c68ff104461e2c085903e8f173e34035809720860b5c3c5827281070d0416a81e700e221dc029818f1ece046c0e292ad043e088c7f882b10495)) (q (ReplayFast.packedGroup 6 0x79c112806d02ea033424e8eaf03aa494473d41d5844a0b4c1a082770f121f1408f83230ac208341be412583ce39cc1fb8177042e04920d3c08305a600f400081a707820a720d3c175022647ac0ba914505a608941148175228a044c03888772196069c3ab81d4853b05d48a28f5f1f6a05dc7c08fd1203e3bcc0e583a484531cc48658f1d074a400a0eacf27074a40320d3c56107f2046c1d28eca810700f40ba80831d1206040bd8f67242a3e320c5c3cf079a19d2041c00101060acc81540cd81320b541a091a28107000401e8175228a3fc411181131f763d9c08d8177038a40ac7c6856106fe40d201ec083007a042c8314083807a040c04140af878e0faa041c03d0106042c7f14083807a00040578082816b03f40858f36815f02bc08590a8815f0b8c07c9248810700f40418001015e062c066829d016a03f473340b5856602d2066c18b015e020c01e80cd0002075474c879b034d07567c9908f016b03e492a80b483170004041803d015e075474c80cd01f2071c0e1808903150756159810b1d5902be0418225007a033400080af024a08a40ea8ffa845308a408d8561053b03f4793422981fa3b2a0ead01f03aa042c86341d5844a49549718560824b3a7c8e48e72815f089486580af068209dc3c391c3081e04941fb901f0ea5062e112818b034f089474f8e7b0682103c905827683173c74901828b04e61e1c8478e431f3104960e28f4c815f07147bc403d8106000405781a7007a04948274149899e14a2092c36b1f8238cc71a82eb024a3da43c18f8f03de0524786803f00f61c5c39181c7015202ac30e83da82933da43c18f8f023e07bc1d182e3012e38cc71a806d0222489402d8ff30442010c93092070e2a1c5c38d8329064246e496a86f90ee21dac0b284d50292068c0d2833d071e081414e414983860304145824704920c642d1929a824b3f04020807b0e2a4b540a48f0d0392062c7c79207064204920a4c04100f61c5c8c7871525aa3f0408d83a305c648947f981c502920c540928f8f031708a419e816a824b010403d871b0ed61c5496a91b902360dac0f78165034606941a287bd104a43c410c403d815e413c0578083034e00047e0905703e20b649488f8f007a3c3401f807b0e2e1c8c0e380a901560a2c30e81251ed2062c093816d01e2038493d82ba824b01ec38b918f0e2a4b5416c81f105d6046c1e4814903460db41fe8124807b415c16c8fc103e24a447c78111064e00f41eb8f690316282c50c81d506b2285c1b683fd24ae3fca1fec22124c2464c12c43d785b207c49488f8f064e046c020807b0e2a4b548d481a307920db412c821f04424a0c7f9403d82220e6c396803d008601147f9905b056212d2193c1c3038a0f5c7b441a7815e3f0404180011d1a069c827429d8432155c83241a785663da40e2806d097e0b6c8334125a2260c9c14e40af810600040578125034e0ff4779803f00f61c547e8822505a647f4139828b05c60e8c8cd92bc87fb069c7e8811105c60e8c9128fb505c60b4c92c923a834f079c0d34295887e10420d3c295034d0a5e24e8832834f089416981a704e60ff413b836b0d6a0bac78e82bb052e390488543fd844a0b4c0d38273051609dc19e82e3074612f417c429585a60ff438a822523fa09cc14582770d6a1c6c3b5855f0e423dc472082948e430b8c088805b0182070c8d6471980e6080407b455f87fa1c54169822523fa09cc145811105c615661d182f887fb0444171926125960e8c90e9002824b04947eb81eb07f9100e01f807a87fb02bc09280010106100c7eb8ef3007e0b4c11281a7252201ec13b82731f021c5414991a91f6a45441b68fd10e5a070c0e583fd1ebd100e7eb81eb1fae0b4c11284030ab21c5438d91a923fa1dac8a8927904ed1566088926100f63ed401e804505623f6c25ad21f24e9100e08882d3013201b40e192211f6a48ec930828b0e2a03048d48833004a46f42de84031fc50ea61d486ce8807125c24d92e91fbd049605780830002049408881e708063c9c25a90c689af01f4268d23f015512d60e387548807079c16982250682069c13b43fd80c2049c78a43f99df647a47b143d7824e016c78a412583ce020c05782d3044a02640368125034e09dc1a08f27007e01ec38a87170e3620cc391876b038e02ac10c84b5218d069e169809900da1e1c8ec91f523f2491c03d9263237a125c022803f08320fe42de8f2b25523cb2092c001010602bc09283d7211e0f5c16981a71c9e392c1fe815f05d60a547bc805b0316031450c8403201a215c11884b98c3e1832201c2d3044a498438a91a923fa45448de82770d260d0c19683ffa2d60e7a14ac2d3044a0264036811b0082071403d92ad0e2a1c5c38d834325aa46a437c918f0ed606948a891bd0b4a086426b8693052a4a921fec39b07fa0ffc15d8f2687ff0b4c11283411d06466413b81c321961e1c8fa807b007e3c740c5871887fb0e6c1eb855f218d0f5e1698225013201b41a08e8304ee070c3c391d9244247d48fc924724c201ec93191bd092e011420c83f90b7a40449549014824b0b4c11281251f460d04741827703861e1c8fa926100f63e1c01f83d6824b3db4169822505d61e041918e4b1c9e0494793803f038e01ec15c829707b504961698f6d0f020c8c08f83fd201a049492b43fd85a6) (q (ReplayFast.packedGroup 6 0x39c013809d013e07641e3813911260c643d586b90c3a225244fc50d0a02270a125c1531272092c456809d005e007c04f892d02b6051444bcf57038e3b0a125c9090a1a250a0a9d04b02a6248c12588eb112e24e427d893c912f239c76a80e9006246c41d1809d013e227c0ec88971151227e09c901101d603a40738027013e24241e390231ff6243a44bc89f1eb20d0444b4ed5813a028481a82bc9cdf16dc4c4c8310f4d258e183813f06312576183831892b3027404f81d88497092c475490986ce3fc245ec82f0e69226e0e38eba8f8b1f1435c4897813a027c76a8f588497092c364888f81460284305428f8f4a444a125c1531246223c125828b01d2037482182fd051e028c050889b112e22c630f860a912f22f40cf89b0851f028c050809f0a8a19bc307424b8516007c0188909112e22c4125828e921303a414580dd013a028404f8ee720863ec414c82fd1f7922c604e809f05260a3477448a38146027c2b98542913f3d540e38f55013a02840e28ebe91372424454809d0142027c0cf80a7051e3ba41468ee6912f0a2c7ef48958c3626e2447c36701d603a40738027013a027c7f881d9078e04e444992090f563fcc35a8677111d224e4b2850d12b1054e1988fb302a5223e30e86b882a70cc44478153112e25c427e8974911f223c4498895028a226a449c141027e2562447c88f1162050c4604153912600bc198801f02a6412c050809f113626244ac830d06321e843d689c30d2a05844b1832c912722a4475802f0662007c0a980e9006246c48258893113e0c34050809f12ba0c643d088a312c6058419189db033e3d4a4b1cf4506823d0a4aec09f12c625740cf81611e85228e18687ad23da0d1c0cf89db11431a548b1489f861a027c44a88a10632067c3d08f431ea647b41918346912700bc198801f02a603a406e91a72096039c051809f1146150c44f85730732224c27e89e706ee3d240bf8e6e9147152444fc89f114613f44f0489f89ee143c44f480f8f56203a7d9c09d005e007c04f815903b10a3e04e80a1013e3b8c7d8828f1f65410e00f803104953b5682183231e86072c76a504b81ce00bc0b95043813a027c7a981cb1dc940fe42c870f0c8940e61b2809d003e0284018824f0589215642a8858a06f216441885b49eab0274050809f1dce072c7aa497993ea0ddc4bc5035803e00c412750238c2a184c4dc4fc98d6a21127acc09d013e3f247ac501fa2b2221280dc61510e53f463d58fd0a0330c2489250158aaa0ddc88e5011805e007c0ad500d8ab614aa801c689061a0c64902832c9ff70c3433b86b50a1a44944ac4ff3936a14344d54ff1813a027c2a881de9deb072c0e28ef49fbf03a406e82fc9fb71b341d94fd7906e211432b85b69fa321ac34f4f599eb2072c7764fc9838a071c7624f9985c23e627ddc05f01893ed611c823b0ce93e8e04c82cb0e693e661158262852b0f0c14a4f938b9610227c7c2d903f21f8a7c6c58d0b223aca7c3c58b0ae13e0608882a701893df60fe835303753de634586d69ee30b7c17e4f6d8c26387243fc87f10c13da6267852a9ecf3ab407b809f06b53d8e238846f1d8d3d7e177910a9e9b191c38788689e6f05fc75b4f2da41a14aa78ac60f0c3e11aa758c03f08e202aa757d23f01511dce02787729d5b028417380f69d4f187c304473b886a137c39d807c9d3f046408f8eb88e771cec0a54e99826643e2746c06b23813a2694592369d07089491b4e7f8dda1b8273dc2cb04460a341394e7383f604b40b947c9895a1f22733c1e9238a059a727c1fd06a60b9c1c74e4d86a64102725c36b04d60d52181c11101890bee18180e305f5390e2a980bf03c5390658d8e338be22c5a718c3b304024ada70ec5a10b6d37fe2a8859682bb1bcc367415782ba00840ab4dfb8c2621c243dc37110ef1ae43df834890eb19ec42c48578de6208e19886aa8f930f2c20847c58ec607321f9c67d10b10fa61f4802507e51f0e42c870f0c911ee61e283ea8f3b0c1c3d583168f372034439478987be11ea298c5630a611e0e1b883488f03025404c855e8ef31ac43abc6150fa51d4e30a83da8e971bd42c94745860e0dd419647398f72455c904473185024502396c5f10d3d1ca62a584630a7d1c862ad852c8df3197c1a5459b85ce0e522cac4c308f3185423c456186c21b3a2afc2ef053d12fe0a281cc897b47b43ac44b58502182220bc8250a5d103e438830923da0d2a1fec28106a90fe63fc882287ef0c241a543db81360254261847887af133c29743cf80da1f9c8e9918b0fc6004412d43c98136129441943c78aa645541b380f7013a077a1e0c54b0a890e9602f80c286ff0184127437d8e461f82194c407256201fa193c5a90c0d0c86022841f080e4ac403e42bb9e76172c796429d8a92153c0de8021018508a602980c2842f027c2ba857301ee00a40de41d583f604b40dd41a78b361afc2ca41258226016488840b585a6089491340838202012c23a80ac807b06ec0df81350a7d0006000803d02ea020c05a8e8d030205ec7b492151f1d02d682782b30ef1020e0418103010600f40ba8001021602d4756807110ed020e01e8187010503362d784168107020c1698225007a00040d38e7f024a39fc74c8ead019a3a7c17182d303ce08941d187831cf6047c3ab80e10222399c0e392ba819b) (ReplayFast.packedGroup 6 0xac038807700e639e40bb813903222262047c04701fa023a6fcc17b07571d3c03d40ad853202b21d4c3ab075126fe31285cc934718941ba8f78805b1eac18e402b805615540d38df9005a106403b8073134610e47d484e9137d37e62aa81a70832268c27389be93bb1a7c8ba83189213041416688331d1a1c54002807a911b109c2198ea090fb064444e44bb886a10f4869402d8aaa01dc03980711f1a39e427489dc805700ac214802c84a708948da4067931216ea016c90b0056019c20c8077086a10e401690d082ff0b4c8de4067885201dc03384392141019e37886f5066900ae485817f083201dc0398071005621f473389091d5239e42168ea106fe3a04110802d0dea1bb437889cf1d22042c12984bb00cd094e0388077139e3a446fc8925123e18fc1c94067859a07a40338323073a096444682529ccf01dc038887d083201d40398421083a3a2c73e8ea309da00b437a86ed0de2273c74a817d124a247c08480670d06483c43090f70daa45a4254839d111a399a43fc87f241d00b62ce802d003a153c1f54ef18d2e1a9a738c17d03d208724d2c6550631242603b8075134a40ea0bfc07100ee242473880731e9606440bf889d113313e444c49098852242403880731cd205f4276889c9dd31f948e991330fc6003c0b24ed98b12242a2f1c2d9252117862f186690bc10fbe016801d07dd023e0e5808e9d0f072c0e28ef09ceb118c3034e6786460b647334e6d8c4602fc24a4e6b8776115a732c7a3062d396e72d8e63038e39aa72dc1cb038a3992721c2430c3616ea047c0ab011e052a71dc029003a05d40ac89f48653006400383288d531a5c35449d386c6274a4fac07300e227d2504c37d0155281e1838e5a86430edc19049a580ee01d4038842108723a1a4d1c9a3134a13e44ee49a389ee142c4d14a039eda27fe4c483169217240448584f711f527ee276890093f305f473a49f593ea39b4039807102ee39d24fac17b03023d1a0b4c25f0e9205a24f8c029003a05624f7c9ef208a40f42e0904693df27bc87185c321c927be2e285cb21d527ae85185cb2171279e31286d493c30dd442689db873e1f3c44549d786d2390a4e9c54d036a07724e7c0ef01be0c0217cc2a505f1272e2a686ce938f0b348da49c38df6096a4ddc36106ad26e61db841d080926d611089b185b6096a3f7c49908de115c1f087d90fdd26ae2d4860e92fb16a42ee42a985ca0aa417e4979890225d61e2846a8a7314e487c4971a2f246c24b2c363220d252629281a8928701ac0fb8734927b0f4c33a493981be03741e28063007524b6169825e922b04c40b9490f821e0232484c07300e20642475c863106e16d246bc69b0dc1234e37a913a919b01548bf48c58cba0c6a460c4630925228e3fd883c913f21643fc847c908f4784423489586d2188c05f82c290a70084964472d8146028471d43ad875a0bac323428f8cfa0a3a000c0010997028c050826d8c42182a125c83910a5054e2f88914800323ac0a9824b0dea000435580a3014219a4307400184962424473800102a62524469826d078f153c44a426d813a027c4dd80a7078e09b44f843c7940626ec07480e7013a00cc00f85491146274c1f8839914120f7c1bb8f2284db067c775424b8002092c4a488e7061a1ad44e9867b04da0f1c30b80a30142187c306859f0b5244043498a06898b0dac37143c78146027c26584cf078227c2136c1530002092c4fd89bb13a600cc00f84c314060fc41ef90988497092c1b386f302a603a407386ab0d2e1312125c8c1118a092c4608153078e03ac073809f13b615fc44f424b82a61cb4125826c8e5b2304466872c91a3168433c9100919b1a5c4ed89e10ab6279a464c0a3013e15342a148c191821bcc07580e711921a5c466857f0dc123361b3809d013e15340ef48c986ce054c37980e901ce1312460c8e702a603ac07480e7013e0f1c2bf872d0d2e0e644608fd521260ddc4bc819f11ad230646089eb0aba27d2460c5570ac627fa44fc19f1fa91cb60a9826c8a4f00c48d843c78de6054c12586aa84db1bcc355424b81d6039c051809f0cd61a5c2c28546800300044b884fb12e90006125889f0cee1ad400089f90c361ae43d588d112c90006125889f02a60f1c29388a90146027404f8001112a273c4d5861b014e3bac0cf89c71146150c80a89d68003092c44f8153078e149c45486890cee1ad444a80010c221b2c422886304da1cb44dc426d8066007c44a83f10dea054c07480e7013a027c0538eeb033e09b445184c587320eba136c0a70cee1ad443987fb01460284825809d0126027c4f783df1e163b6423e8f2b1dde145427d826d023e1264262819d1d19000605180a1013e18343378545000122b687b86d6912b028c04e861f0921149e125889f02a60f1c466854f0a921b2418686890cee1ad400080a3014222b446088c9099e18342cf910080030c3435a86890cee03a4051809d014200c404f860d0b3e16a41318001112a187405387d322023bac41c8527138e27bc2f883df0b69225644a89ab2202133c4d848cd8d920c3434486770d6a028c05089cb119a152c4f584cf0c1a27e42cf861b220123360a988cd136a029c4e5809d0066007c4fc83f107be3c6a1e3c909078e25f2468c243222522b630d88d09127154c24843c7861a19dc35a80eb01d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5a85ec6ef0dc142b68b28e06a1571ad480cc67d2031427e270880d1079423e9049175241d422634d85e4a10f07ec09681bca0c30e1483050498d6241224d2c8450fa6218c8ab89a50d3d420e40684e0a10316842f48613206d1e6e3cd84e093cf1a2c4f345dd8d321772522c50f148941fe28085171add41e62b19092a0cf009412750658cc61b3a831c2f7058d418637786e682bb19fc0ae505f8bca177c2fc9136a0b717e42ef4f7780ca12527bacf6f1eee1b4c7ba4c678cee19ec6334f798c4a3de2827d15712b941264228863241d411e34b86e4a07b04a40ad4d858a16143427b8d84948b142c27b8a44a07748cc36b50238cbe0c62207c6b5081d404633d81450f893e4e3418689184d3e3e285850d18ad280e2f48a029edb07b48734755820e1d527a5c0ff236d0536027814c8e0f129c38348eb8bd623aa4dfc68b137d1fbe1dc87ee9e8701b47c7479382061e4a785c49d1f0d085e0ff82169de3041c8c34e918c423c2a056c049015939e60368e78929307cc4a448c18a962302736c4a91f251d1e0808746853b154414e453189a614c2733c18f066509c616a82709c6b12848964e1f807e43ba1c9c6770725386e24c8f4a9c1307fc7a149c383fe37e24dbc0471ccd24de2a98e6c921f044c96348798bd23db23fec37510991fde08988788f1b0d7c8a3453983fe14e22e9c5d31d211e163758ef08f03014c48746118dd645821fbc2e50f090f6e2e589c28543025c04c83f6853f237c4db86110136025404c86210fee1acc14f893f13da271412183df05421ff423d429f91be0a7c3fb8e1b0d6a1ac43108781136e11b436586bd0136025404c853b07b638d4704878d018e413c088835307611ff63cb87fc87b726dc30881b51c3e413c1ed903a8fef237c33e861123c21e3630886bd0d92237c4db83db208d1e064db867d0c22026c04a87f70c421e3435c88590f2e1fe43c0847b126e40f23c6c611136e1fdc3c6862120be40ec04d80950d621acc811847b202228141ef89d4a02315cc82d9010a0471ff43fc879720921e04811505f87b61ff43cb82130f0222aa823c59d20751e3631087f7136e19f4308809b012a1e343c0903d208e21643fc847b126f0f7c49b50478c221acc35a8e1b127e06d4823478d8aaa26dc33e8611012e026c04a878d0f2a1e5c192915d0ff61ae482f852d07b611ec358903b1c36387c4f6905b87be271270fc573036a264270dc0970136026470f86031c351fde2aa89b70cfa184404b809b0c421fdc3c68795064a45743fd852d07b6266481d8573133e41163588858853f237c822829ea09f1ff43fc879720b50a7e36486bd0b320a7a3fbc095013224cc821899c853f18844db86bd0c22025404c903b07b61fdc3fe87f910ca1e5c824829f0dc1251e35886b313e50a7e4a3829f05420bbc121899ca08b237c4db8611208a40ec1ed87fd0ff21e5c82750498cfa21643589048a0b7188482d505f8cfa1ad442c505b8cfa184442c86b5208d413e33e86bd0c22216435886b50c42411c82483850dcd412e3368354a093025404c894b20862812823c0950132263c8218930a08b1b2435e8596a087090c150503d8c42251281dc9b70c22026c04a80990c4225044fb824305421e543fd847b07be2722811c573127d251e340869b0d2e24644a385ed0d3d4056432869ea02340544fb49b7a022187c4db50158ae627b2808d01111b6188c47c50118c22026404a824305423fee3c891570f2e19f418b865b0d713fce1708266829b137c0a64ff1806a00841274fdf845609927eac6130b693c5678a86089f7b05ec2f14751851a1d424e1c329138524b6112892c9eaf1bb43724df180c2056a2fbc5f31ead17be2f985ef0bee37c27d9c42509753ec608983009f4f314c6ba814515853e365b58f578bee2eb27aac5e90be617c46cf4d9b9b3a17b46cd4eaf807e3aba29cc1350a7108a6087822882ab0154093818902a93d2e1dc846f08ad3d261cc839706be0d6a757c0fb1d5e01ea7a3c1350a7a43e27a2c051085e16cc1f14f43895e14ec2c14f2b8c3e16b423086069e472954535824314ad354e7918d3d09f6354a791c4f70a02350a785c281057d3b6631286d7110a1ec4421832b0cba173a74ac3670dde0eba748c6690cca19bc8bc82e104c53a2e02f80c08e0f025c03784e703e61c1c4dc4e7780b2111404549b18c3216d2475c6850b4223ac34f4899860e44021f7c5cb136100ae44c802b085201cc0388419083a0fbc73b4e898aa6078a4e3c221138d3a0e30985ba9d031dec12d4e7da316096a6fcc53b037927ee0f481091d1922664fd802a90fb0a9c17e47778eee0922263c1f7075713cc0b241db8c261ae2015c87d083201dc03981db005607a47d4843107de3e9a015c87d0056040c020807700e60eac7d48ed91bf10eae43e802b0302040c02084c70755076e43e802b0302040c07680df00ee01d40398029003a070c0e581c51cfa40ec7d48f2f1fc207a406081bb05160cf40ed9221054e405c830926104420b4c74441db805203b40dd833d00e601dc7d480752076420c44c81db25221c5486191fd1efa3a0c8304e7d887221f244cc07700520b3416c82d320f23df482440a98e4602a243ec02b113221f2733c1cb1ccd39e604c82250df9399e07e80aa90fb01c403b80731cf205e409c887c9133) (ReplayFast.packedGroup 6 0x114c303535b833e43fa9acc14512b94d5e1848346a4f701cc93d441f883e43629aad12713614d4e35a83090e114d46186836d06550ff61b083fca69f12d414091faa69b153c2c9531182ee4d32748c54f25e103fe1b08e90815b03fc05648c18c3e23026ffc6f11bfd46fe2a693109a471ac469148998cfa2262774c06b237d123e0358ee8891b123c364848ca69b07a48dd44318862011403e51b78cf246da7ebc6791fad0bd617b82f501ed166637685490b314d2e0a29208a693018c1f5438787120e1c07b45998ae616629a3c55b1099418e05990629b7f0d8c07380e9072e36fa9a2c10f01894d0e8d28716a68315542cb533f840a0e5299ec59b03fa077a99dc1e303be04a49144ce799ce357a99cc03b0362499a99bc08d03214cd6184932ca6670a341cf4d238d661ad469150018da64002998c26b1c0d4276845909b0da64272997c20506ad4cb61b88346a6570db4613531183664c42994c5850a854c9e16f86088e8f012c3a3532583f604b40b6531f83fa43e2936c165001e20ca8ddc11902c90f461e8846a98cf19f46334ddb85d2098a208c4b108211d16347874499cf34ac1b68ce69b8f46ec6ed8dc69933326498f4b5f966a2d2c1b68b5e91eb23d49368b20a647038c0708394a643080c0cb48f586ea0ddc59b402b805623d2484c06d12111d560c38754a63f33dc1bb8caaa0770dc48b49233069132461b8903b0691103e33e840e948b0dc41ba8c908a33291428c531d99d60ddc64f4c9986ea0dc464c531b8f62221298cc54d0a7d4c5e1ba8c18a2cf459c860531586e23de2989c6150d7111e62608478a623136c2a0530f86e22c1a3e1c6150f854c3658884fb161d4c2e5a884fb16a54c2627d8b26a60f305c1bb8c28896b188425a52df86ea4b7a1c1c38107054c16310855111a54c0e1b480b305ee0b0a8f0c24323c12ff62f88375072528c619a8192945f28bc27d8515146128be5fe8509145d2fa6981851109f62fa2981cbfd0a0a2f9a033c067062d3abe14c8eaea603038c0708396a5ff13345c652fd85c60e5a97dc375073d4be61218af4a5ef294443852f58fda2002979c6990de23cb62fc86a68dab1a342b184d31e5a1b52978c6f10b39208e37888228e270dd43898f78a5df220c36b52e787be4b9a976c6ed25d715442ce52e787ba35928e0c4cf238146ee26791baa5cb0e2c3714e4b9c960e7a4ffc9ff0b6d4b8e280850d17f93346343868919a14b7e2ad900d241a2132915c50d170939be91584c88e1b17c4386480f901e1382456ce6f0f09213e456884ea5bb20fc3e792dba5320e7a96bc68d09a6158c7969168a5ab02ec74452d1907221e2967c2431605471e12191c6a593491c3f68e1aa2cf459c8aa52c78d1a1a3c60e52bd85de278295dc24b0c914ab694c8f5ea55312bc2bf4e6f862e179c7374a4b860e280a28cc5191ade140c5214a47949635fc27e8a46a54f179c3c252a58aaa458294dc69b0dc54a661b58610a5170bbc5aa5283a31e1f8293fc2ef10a929468ae852a949713e42898a508a3313fc28c8a4aa4eb15744f3517585de191a26ec035007213728b5c50d22e9440e0728584a0ff0c1c8924dab89f636aa7b4d1031ed14036267900c9f1f196c18b470d85de1c3276cc6890d0a332a63fc68f1db1318618386890655145e28b8c5724ea31fa28bcc611f1e145c6254c6198a214446304dbf813e009c9334d85a2d6361483f8dbea4f701c40cb5279a4be0d528b5d27b22d649e293dcdbb1b9614146b952799b2e13e46f04dbf9b7e13fc6bc527589fe31c2937c50118d549ae2579160a4d31a243438c1ca4cf0d5c1ac80a124bd498604f80a106b143362c685912199497e18783110075449633e9124a4bb1af4371525b8296464410c51cd80d6473292bc305062d276e4ed86d69e9b3d349075255a1820dd44ed52498272066c0ee5243848644a291fc2430be21a0c91f51618dd64582503c2ef0486281a91fd20f1ccb43f4431865d1cc927fe32a89fea47b016c060523b8c3221ca918c65b0635489e33e875d0ec6455c35c92258cb60c6290dc61b2435487e1ba86d8a43b090c57d48c5a2ae231290dc243239d16ae2d58674a417090c58052078ac6156c6f0520584862be2900c4370866109c86851fb8ce20d528f4c72f0bc14786737831ca3bb04244e351cf8cfa1e728e4c3752215471e8ab9154a38b19f442251c189a62ff2386c70d0d3d46f61ba8a06a377134c6df51b78c3621128d6c6cd0aa206f41ad4ddb899a376a8d1c24315dd467e33d8844a33720bc3f351998cf6440a6f1c4fb1bc546261ef879aa30f0c1c3498708a2e30dac8b850c3a18637228bfc989063945d62808c5ca2d713ec2888d7ea2c70bac88551618d2e1b822dcc47b114616e28adc4fb19a545661219155860e0c5a49ec3d1127900b601686b8a2a313ec2868ddca28f06d40ef479d8f3a1ae28a2c05d018544fe2808aca9b4714046d1513b85d60afa6a9cd531a8d44b61ef814510e6444418c880d223b197c27051118f521eac40686b90cb21382811d02309c1412e82586e4a20f134c8804ad589f62b52878c35503fa06f2877d1270b6d43ae34c85e4a1cf03cc1cb50e5a2b614ba475c61311d5438e1b2815ca08f1bac82350d585ce432e0fe8394a1930c1c18d50c78cfe1bc436750c38a0236f2860c68f06ea)) (q (ReplayFast.packedGroup 6 0x501e75f8e4f1d7150160f4940383ce47ce8f98eb6803300641f75401884a0f6a948ceb71e6e4a429ffc20102e23b0c9fec18d0852398a9fdc1e723e739cc75c4d5d831a3b0a6adc63b1d9934a62e583b70952102a1a6c34d06d24102693c3690166078a44bcd5d112d33ce1b88b3c995332a4694836d19c9338e6718d5b06da349a678cce7194e0ddc6794ce786ea0dc464a4c9799520dd41b88c96993332646734ca5994a0ddc6784d43820647ca649c361192531166a18ab5028a31129fcc55309153dee9fc8f7b08e63b329fcc47508de3b2a9fbc1e909da059a9fac1191dd14fce03283f0a7e3016c0ad53ef90021fb422c53e780c6056a505ca13143e05145055329970a2eb48d1c4fb1721458e27d8d809f3309a47cc82c4a23b12ac8b651099d1a123c7afc0170809324e8a081fd06a922a61e8846b062619d2106c20d1151286611f80fe842b0dc41ba8c92841b083410a820f14b908365ab820d14d122a65128a190426282a2c1c583115203da507ca0d09f2283a6a5cccf1a2a0db46a24d1d9a3a33541b68d4a9ebb2c248d18b589eb3109420d8ea49ea30164046447f88fe14cc9c84959828a4474892415386d6458a013c153004d24a60a291249247154406d48a981d6039c051809f2651009e01380eb006622a4974472d8c421cb2473c623221123868af852e9153028c05089aa8977185c7af442b8bce10ac25d4027804e248a44dc89b1ea1009e7ae80e901ce23cc47388e11152009c953839712520dd47ac48e192b2009e09c88e711e6009c07380eb01ba03a429385e711c20c1c18c87a10f0a43dc3d689292182452c2e185e112353d7600080e701d2028404f921d070a3d2433893e68a57134c2954e879d0e3d729f6cebb0b663b1a9f5c5850a9215129f4c37723554f9e05180a10c1d4f360e38218a797474c203521d8142027c90e53c78142027c1b08358a43b0d7c1ac497d8d3625f2189c039006e0c4a2d5c69b0b552ace55b8f7915653f461b082a705c60d6c0fe80f684fb0d847e8827d24f13f4601d81b924cd397e140836101fe0b1472ac11101853926185813b063138fe33b85ed10a938460a28a58990717c42f68c8284bb088412e4c6d8d123f448aa46c796224f2c09c8c6d0322384473986c69c2f48745d14e1196fe051453248a38c3211f445185ba8cbb197418b4c6da79605d49e686c50d7631b4724818d1c2e167472f931103d216448e18769278e38a2636d3cb16fe137c0ba86c50d764f9c2228e3f1caa16740c685911c224c440f48c6d238605143b48e28a7cf19fc3004f8f8c2616ec41f87ab1f1e44aa9f2c61313fd4ac6958936ea777186c9dd518da31a16d29f1c22127c30b3412d53df8e4626da9eec7df0fa92826080936f08e228229edc61327b3168481b4431820e10c29ebc6130c2a36b2563c145158d4f5656f81451b954f4e2f88d749bab37442f48dd4a7a317b42f88dcea79f186444f53cd8cfe2e542f88b9094a7145452953cb8cfe28845bf851517294f2636286bb0b394d9e0279366a78f31b40a28dbaa78b1a3c358837722f54f0e31093c18b5218229dfc129138544ee1b690f3073e09ac89d53bd88a60c9a9ddc24313fd4ee69da85e4a76f09f48a053b585d225c29d9c6b30fa54aee95d85baa76312bc193532f83fe4cba9d7c69b0bbd2f7e5f18f7917bd4eb636486cb03bd2b862f88ae0a4b704640f4925aa75715242a881bca7531b2436682c2a68b014c9a253a786ee0c341a2514d8c420a041ac83550ce204cc4e1860c9dd70a6400c80090ef61c8c3b880ad0492184c2d183d9206d3b962f486250d164532363c6c70d8a07726aec1cb1dd533d60e581c51dc932a66ae8cf506ee32a21edc4a907b54e9607d807ea74707ac08587368f6b43cc1b687b4a7431bbc1c386e49ddf07140e58eee9ebb3d747644f539ea63af27adc1c71eb53d760e38f5c9ea7071c7a94eeb838a3baa9cfd39b175a17a45d8539d975a482c58d539b8be217b45d545278a4e03da4fcc18713f14e6608f8164a72f047c0d253959f6a0a229c9c4af0a7625d201ec1fd06a600f29c8c4af12e94e3e7da9040a71b0eec2508406a71700fc03e4bed8c2e184c5f64347861a0d1a9c4c20302e13b9e04c80971dcd39961698e64a55707a49558162a70f1f74395538580ae093a714c10b1c514e0e11982e52361479e09391e6a703044c911537f895a0f2c97452c5879e101c8ddc013003246d2717c4211c5d3a0625586329cf301ac036832e9ccb39e474044e5865e4dfc03584e489ab470c37f84d523750f0623183c093ff399432889fe9ccb399434f425180ca4b14128537f86560cbc0fa8164a6fb12bc235523f8c2e48fa0aec61f02b90eb61b5885107594dee41d88868a7f11a429f537983f20dec08651e38f56444a8c2cf7923c621e2824c67720910436086849d23094dde37886a6a6eb457c29550a58b96170c852501f8d1e407c42649658c3e25929a1c0410236071408181a5268601f29b9c1f709d246ea4dcc4a713714dc624d84ed13714dbe25083bb08094db608d81e70349135e21a847309ad08ee144823b0c0d1e4e2c681ed0f254dae09689c28e77010439d536983de05929b3c3b7083a4d9626f83e086df0dbc1cf53638b5212d29b0c68d203e1b62423c615108d0d5e3398356a6bf42542e5908ca6bb) (ReplayFast.packedGroup 6 0x20ca018c62707963b2c1e18ec7076a3b347bd84991d9a10bc08585910992200c3ec8f451d760c7ca05402380220b2416894191d8100460118e630022106476680e11ea210b47634023802210e4766401180623af47668011093a3b3c1028ec504063adc19181ff1d3e042c2c8817d04ae4aaa008cecd021600c475e81e51c0a082c00880231d8a08040fe82051d6e3a7c767858f02fa13a4746816505b61d34403881b0f8e132428e851b1e1618548cf868325dd008e766810b041600440188ebd00da079416c87330ed608d475b82031d9e163c12b80230439095e07080f107360e741808ec08047080c0118ece846b00c475e806d1d9a042c00881e505b21f8c8fc832304be00540be8ee880233b3408580311d7a025c06a8eb903f607f40ff8eb71d8a3b3c2748010841716f411a8ec91d9a082c731825708823b1c2c882351d924dfc7668ecb1ef60ee414ad3ef0991095e11a8ec901e61052105c29500623af416c82571d8a1c04383820a852b16f411a8ec901e6061c4878ec7052a3b442ac80030755243e02283aa86bb01f40048406846b0d7411a4775883638aa11acecd046a3adc1018ecf0b1e069c21084e71afd0d76766849b046a3adc0fd8eb9012e07940188ebd00da042c1008ec505b21f8c8e982031d9e10642738e6d1da508d62768ecd0842126c0188ebd00da0794702810b0b2205f411a874d23861fa4403881b080a102473684c90a3a004c30a87e3059a38fa11ac17d00623af49fb823506b902460ba80908ea313a47674707a32a498a380c2011e6d15660188ebd0ab23b3c21e92630e2a47d48dc8f431d8a08040fe8eb71d7213a474f93688757061c0188ebd00da07948d980971d7207ec0fe83aa8bbf16a42ef455980623af40f28203040a3adc7de8ec487574a44762435d86463b1211ac1e5040207f41028eb71d3e0eac767420b840207f43808eb6806300c41058e62806300c40789423046a00c408181fb1d72080476280e101e201ec38a871d23fa1e7c8d89383043e08ac75f8ebb0ea209c49408ec0846b03c402191808063082c75b8ed31cc6061c018420b81e603c48d89383046a1dd475f8ec904163adc2768559040a07fc7628eb906ba0d0459f4559a70603c48d8823501e61dd4764820b1d6e13b4767858d034e2e3a105cebf040207ec1018ec51d720d74767834109ce2cfa011c0e101e205d40c38e63234e008c10591b11d79082e0c38e6302fa3adc0fd8eb9012e07640ba80e1234e015c75d805903ca0b6411085591da24fb438391b5041629aa383c1871cc605d407091a702fa3adc0fd8eb905b21564768802501e616f42e292e91d9115c627389b90ae220b43f24559830e398c0ba8e771d8e02442218ec91d9a042c383420789e61022018c0e101e246c49c1826704563afc75d809905ae081c2ac80311cc5081e9c18ebf05ae026407891b104563aec011826703ca03cc0708207011a1dd420c8ec9095213b4a179108840f398c103916d1da212a42ec8ec88e03474475c42079da63e8c7318103040e3ae40ff890f1d9e12ac9088ebb22da176e9c180991d7d08de15282fc840f243c0f28e63012e081c76485c109521c02103c15f0336081c04b890f01e6398c7019273007208dc11582331d764ba42ed916d22f2129478a8eca921f03c416b8ebf046646c22acc205223a3b3a018c23304560ba40188023234e0234a168ec90bb210342208ed10e324fb40c9890f0ab25052a16c023011a10648d382331d7e3b4c16b80350b7a12a4a1684092862509c75b543182ea07a4247942f82163b32a16c035284e50aa78ac5371e2950ae2768eb6a8530b5c7695427840205caa12d3831d7d508e0ba91b1006a05ba8cbced31f4718f476042e58b7a0b9475f809905c23b04769806b05923e8c419882f0eca18cc07a80f10da21b4c76785850b120e740be821c82d30b848cb401183ea01ac19180110fc647c48fc801504bd0046007801102d1464e8c9807ea8433b2c9bf8ec8a83f398ca0ec18724c5506e24f8ecca7d74fac2c3524f9d9a044c7608443249d49b640187ff238649b2013c01f014603740138ecb1da2023476684431ec63b22a0cc071022603da16ac09905aa1f8a927c6431da13d8e2108f63232f503c7604f63a80a493c0ba81251ec6044c085806f0932026c2c88e2f0ffe2014419876b0592465c10e524fa8323b3c0928f631d8e044c0858499234e0084717880323a64dc49278eb6a83304947b1810b0932163c264880323a6139c9b7541785a23b4a8f9c1f703e647caa09c3a31d854e060f481731d6d243e011823304560af408991a71d7e3b34761818d1d6e164403581e9121e042c0ba839b043a1d941d1810b01323b1416a883319cf127c769490f846608ac9c082bc8eeb00c41158ebb282608cc011808d08863b4422093ed282a4a747638051234e05d410f890f051609243ba876b03ca3b3411a8233021616445d1821d034e15dc0ff8205175e45046738ec4921f08ac11980231d76504c04684431da211049f6890f282b3afc75d8ec1057a0a3457e541384663afc11f80e502263b0415e828d2826110c2208ed127da2bf2a09c039226d504689b80e5011934a669485cb0fce462c4da540f8c7e3b4aa06c63f1d99502e3218ec0a303460475d540988823d4217cc0e505ce0be2129c09904a5))) (q (q (ReplayFast.packedGroup 6 0xb6c0118e6302165002105d2930d9a1b240d0d38324220b12004c4971d92008c73181f31d9a042c21286fb065203d47018ed307de3af40d08ecb095e3b3c0048ebf05520c041d48ec28343125c76481f30046398c766842502160ca437d8ed307de3af40488ed108a6068425941f381223b4476981f31d7a172c76485bd0bfe10640488ed11da610fc76385bd26fe3b342c8855883e716f47f9416d84ba010c8c940919ab63b4a011c0231da500c616f8236804f0b443f1402386ba008c7694013893607a40be842109da009c00991088047008c0f9402782fa108412940239da6009c01181251d8e3b342218ec904be3d8c76783211d95008e0928ec7022605b475b8091004613b42748ec900623b3a011cecd085a164424f810b02da3adc0f48d7f034e00c47648f63076e082c76584af004505b600c80111aba05b2129c1e909da082a11ac49b08364a220b1c17502da3cda098c62305f900660988ec9046a3b4c0988ec902c63af42e5942f04ae006475b870103d2094a12bc1311d920064a15416384c2058c1708ec10212006475b82e91d8a07d41724253879e46ec20541f3a81a3b020b1c03504c904c600c8eb703d2095c75e803700323adc09883231d8a1c040b185bd035207cc7318ec304ee3b041d18ecd0216094c75f8e4f1d72025c8da92a10442106475d82f9226d09dea068ed284af058c01a85d92236095a0f9c13100323adc01a81f31d8a0c8c75e8169a36205a476641f383e6058c014802f00221034221924f1da203dc171919683e700dc010941083e3039489b4163806e4ba400c8eb70e02045c24b84b1095a3b3c7658ecd03ee026c08581631d1a05f475b416380323adc25887508263006475b8701022e04c424b84b1095a3b3c7658ecd03ee026c08584e923e104d6084926282633b34a078ec119ce006475b806b0e0200dc09a82e105c60b7c75e8ec51d7e07d404c8131285e1f8a09ac0191d6e1c0408b8037005200bc0088e0301ee506407c8ecd1cc605ec0f481631dd244cc04b80030e363ae403e8133026a106421d91311da106a6a0d8ed2826347e4957892c80333b4c00c940d1d820b7c1708ebf1d7a04c43bd81a90b7a05fa0d4c1310ef60064a068ec105c23af416f8ebf044a06a41f78ec88353006407a803725d104c60968eb90032503476082e31d8a0b7c75f834105c23af4112870103e10066769941b025a3ae40f381a91d9207cc76580190b7a4dfa00cc2611d7a1c0401780290022006407b80f903523b240f98ecb1da604c409780371c06094c75f86050cea356c76885d525d106a6769802f0052004400c80f701f206a476282611d7a04b475c87010b9612a413b41f39da600bc0148011003203dc07c81a91d8a098475e812d1d721c0425281f31d92172c13b41f383e63b4c00c8131025e00dc70192e90d3619d42e8835d9ab63b420f9ced3094a114c01780290022006407b80f903523b141308ebd025a3ae40988701022e07cc9f58ece84ef079c9ff92c483e701b404b81f30e6646bc1cc833d129108761dd87070e6d0066a1793fb092e098475e806d025a3ae404b87010e6a1f8c8c591d31da608742568ec91d9a172c00c84970842101a10ec12d1d72098475e8ecb1da6125c04b870100da1cdc3f887e323ea474c10e85251d9e12c47648ecd0b960eec20384c108b1087624b80370042117422d83bb077211b47648ec707da1064220941e83e3476413b41a9a85e3b4c0d4812d1d72025c38081f104c23af4036821d0e6e1fc439a882f006e0d7476786cb0b96170c7648ed126fe104c765843f1d9a149470d8ec68d971b4c3808e8086bb087401b829b1d923b0c1308ebd0b9601b40968eb9012e1c040f887e323ea474c9c48175031a4ff41ae8e62843b12a4252942083533b4c1308ebd00da04b400887e70cd21a6c0b8941b0b7a3b4c75c81f106d6025c3808037004200a401a87350e6620bc8d7876b0c661b4c76781a9095e4ec430786cb0c42499c14441a982ea07c408b80110b0e1614290858903520dc410e47e7826204bc70185a90ce91c06164803523621c0475e47078fe21172380c2db1da5175e37085d38cd2181a2acc49f1d963dec2ac83b927dd15c624f82dd0fc50eae0f58ec484bf163c0f68ec90936097c312857084bf163c0f685551d92126c31d8ed1034e139c2b8862d13be097a190cec71d920edc24d806f014610640858011095e3b4c19080710226506494e92a305c63af475f8ec50b9607ac9e582d486433b4c7648ec71cc60c842de83aa8643126c085832102ea05ec9c48eb68ab3042c7658f7b0932132213ac10300fd00268f984a905ae026413a80090757172c1d5400981320b5c254806f02161cdc3f488330e2a1094008800884eb01bc08587370fd220cc38a8425002216f4004c86d040e002475b807d02ea05c212fc10b00de049476381ed0836475a0d0c2e105fa0a2c2e9849b07ea380c257825f1d964a1c3f087e723b21fb441785590bae4e0c75f82d71c6a3bc43198275067a0de40d08ec51d7214e49dc455984d2098c75f821f085f0b5c139425f8b7a097c1d5cff31d79097e2e58ed284af3b04768863d1da508d62548ed28417123c20240318c4e00c476880250fee3b04a0b810907963b2c04d83c31d8e00dc0088ecd091a3dec24c8591085a13244d087ff2702) (ReplayFast.packedGroup 6 0x4dd41a34eb9982a2a440a28c8e9a2b30dc55881451a293ade5518145199d3a860328fac9d3f399495c4e8da3862522732ce651d1a2ada749d14927cd3a361bb8a92880703ec2014e77a65630da73acc2910ba305a32ac3710d6221c48d591ed0caa4cb2736c36d068d39ae2f889fe9ccb0dc41b68aa29cc7051480c4e4f8cf619f45874cf18c262dda63dcc7b1516084c6214ce3a09e1d723a4c6050ce90d166788ce282ff0d1c1a289490e9205fa726c12f284d1b661bb86d89c7f0ddc4264cd58d121a0c66a49a183ce268271ac61722e91f9e2d487e68f8717a43e144b383ce12ca203c045080d081e25382068027042c0094e0582fa4fda211c4231eb1380e1b0914c9c03184c7724dbf86ce418a6ddc4a11cd5082e2a7820a8eeb126c3ba4d9b813a4a7a6c8c5a9275d362607d938a9afb06248f34d5d807e4e920bcc17926e526e627389b8806707149b6401f8066007a6adc6f126991176376845c9a87025477341c183f6070269cc3632671349e33d91108b7318642dc4ce78d32417a650c61b20852cfe2a491ac803f007c6df4a4d8a9e1672523cd7d1b2215746c449cf8e5e12424d8c24d049e08b49d4425f8a76097a4d0c0fd279925260f793988e6b128c237858f1c364bd489c41f580d607d439a43ed80be0f1424083ec874f07f475643a187420e9c367494382fa3db248dc91b0852108420e8ea29237246c21a842d1d51246e86884391d41243e222893692130ba413348798f260d2a436c2ed0c52191a427c7b1065520be312903e903715749f448138dea4baa37ec54f01b50c2e0cf92f68533188c2b042478bf21f0209dc243140502b6110806d0532012404a877b1dd61c8c3b886fd25a602b4123830b0c2a04ec89247f78fee03dc2bd93a08fef15e485e47f1814e43ec15147e7864e183c31083f68f8b19e433d8d748f8716844f3937b137d1e7e42786448497189412545198a32291c6b98a4d0a0e36ea3c9c09923fd1d463128f7926f6173a11ec28704791cce8bf88788e3b3e2c0bd8e848e27089473247078b420b52380c6890df719dc90c46cb89861f0a32ecaf509ee2bda2f7c6b10e25178e02583e1270e02aa2eac67d10b21ae441887ab0ba9176e30d8243106e1e8c2eac65d0b6d17462cf86088ae308dc2acc66f078114d61b886d88a4f07a410c44b783061dca259c1812685019e184806688bb1a6c2ba86e088b7062c89b443b85d23a4a06cc05f096d033e28d8813102e1f7c3b4840501b2033c10c440b8b021122203c43507f71e4c8fb827487df060c71491910ee50f3e08d873a8757077c02d81dc87531f4c32b85b4873304a40de435d80b6030a1a0c18b08250ca65228ca0806317bc01843218c3e39d2105c66304150be61a9853885e71884140836105890b9630a904885c319f488542d587be26c2154c65721f90a5e1b481dc84ef018402b819484c31b341d7425f83fe4aa2125c6130bd21684322824b0b6909763d586170d71096e19684e91099095e102858484a71884140860c846f118c25c42338d6619ec7b440278212009a0d4c367076105a60fe81d882c7042c14b40319eaa366a011c45f0023187c193400780223af40039429284900662a68d2680233b0c0188023000e0b6476282cd1d820e8c004c1910665001e0d480311d6e008c731817b00623adc0f48163000e3af4008800901f2008c731806902d246ca008c0090032004404c809b012e3afc7658eb904660d4c7be8e4d21f214d4693400780623adc0118e6302f600c475b800901f2008c73180691c02381411b8ec104a60e6c00387150e361c743b5879f05e607a46a186171066025c3e24007801203e40118e6300f65014001800684a7058c0188eb704a607a4003c2371d8200c475b800901f203940118e6300d220cc3f191b312121c548fc800724c6096c20c83fb0b7a1054764423782c63b0c1d1825300623adc00481e91d9a03e40118e6300d220cc38a823684a7026404b940682c700c475b800901f2008c7318ec503ea05ec0b185e31d79058e0118e6302c605a60218ebb045605a20b1c0311d6e3b140fa80231cc601a400480f904a6006400881632365094e0188eb71d8a176c75e832311c908de21c941c83e714042868d3881231064397400980123b32018c019002205ca004d40f1d820244768800900623af42ec8ff280633b340858ec1001201dc0f98011046e4a8c0188497096212b475d8ecf1d963b4c110809b136a0b6c8c58257236908de766810b1d82002403b81f301223b440118e6300d2004475f809905a605fc8fc918b04a608dc07b849709621cd47678257a7f6250c75b4237814608dc48d42539d7e026408580231cc601a41718ed31d8a0eac2b842378ba2183a018c0311d81082e31188d28013002476481f300223b3411b8ecb04163afc05092a3253a3af412b80731d6e008c73181e91de20b64129420b9d9207cc0118e631d9a08dc765825d04be3af4169820b28063bc212fc009002201d4170852684bb08dc7658ec91d9a09749118ebc84bb07cc0118e63250e1f848ec822505a63bc476983ab085e0b8c92c4237846e3b3212bc011139e4a8a11bc0090022028c94e8ebd046e3b22105c49b0046398c08580691d860e8c76283ab06460b548fc892c80133b24004820b1d7a3b3411bc2371da5094ea098ec4846f)) (q (ReplayFast.packedGroup 6 0xcfe11c833f0a2e1a6c92e83268a2f18544828031069a145c5b4cd791aee2ae634286fa8a2f0f7c28b4877a33618ca28bc905084644a45f7824318a90d365418d74867f09ac19f8877067e188419389050b5609ac28b433f8c420c9c2fd80310f8a24141a68d651ada33e46b08d69157235ac267861306d21a142d08b691c460cfc7294b6981b614346b345ab9b1635c46c692e708450d3631083270c2a00c43e2834d0c420c9c48285ab0d7735e46bb8685120a1bea2d5c6210c0e167c89382d4869b35d46ce8ac306d20d3435d86630dc50d3606d850d1b2508e6135836b069a08e433f8697271e188419385ab10ef359467c8d6921be31222d5c7c50c2a16ac6c588771ae116ae30a87c50b5621dc67d8f8d189521de1ef890510e2108c8f68d031c0e31522d5c6151a023e346294239869a0b9c1b5826b0f8a241443b8cff051208e42d58b69195d16ae2d586c3064d2da617382890b5e18541f487c5120a00c42fd86070d864e5434086df154e2da46588cfb1aea35dc6b7830d0b42441a67fc7c506d621dc4828621064e145c657cd8b1ae236345b7c3df0845145e30a87c50a2e2dbc7c68cfa96df185448284cf028a46245414877920a359467c8d69033e184c43b434d85ce0d343618621272a1a6c34b910d0dbe24145b78be51ad2312490d8cae96df00c43e2890516de362c6b88d8d25ce4f6a5b7c03107d2241428b8aa716d235d45f3921b19612da61ef8a82954f436c86b85251fb92a0e6c084fb1b39145e48b8c56869b0b9c11d836b04d61f14482827f0a2e19fc37586cf069a2a9c55c8a831c0e47b476945178a2e1994303451784fe0dac1358b690dda0c9c48285171aca35b467c8d611ad635a462484cf06121a1476745178f8a241428b861510e247b47038cfb19fe14346824b698d9e0d347728abb09f62af25b3c28123f6094a563d327248927d64fa8353078127d630f84630c15241648286b116dd27c66c384fb1af524164828599124b2da45b184f716c900f62a58463046e00f42a1453f803a442429f803a921719a448540cd803a033248fc63d073d245e62684fb189524465638d78921715cc73f47998a961e62482c6b316cd238e31086ce91bb16a430486bd11ad22462ff878481df1acc882407386a606fa038c5a90c42183c1fb90ea803b01c400e8073066203ba039ce3b24f62242038c07300e227c2039c071112227d419c8071923e2374488807300e2238c0c88689060e04e42f889dc920317c49dd48fb88de14a247bc6210c1123be35986fa91b3126c20247a78a4211aa1edc0c503b1007600e80ef912223ec27e890081bf0db499990f28057184c2f886fa803b00740154077a18a3e9203ac3071d89007600e88fa80530da406f401d80520074471807511de01cc03880770bce3e5433f85f90d4a002409c82ef11ba245c46c891112ba239c2d087a711ee20c416a40df817e188c163407780ee01c4227402992020074471807501de037c039807106020cd446e830712164bcc6ff89171d2206441ed88f70272249430a8573224a1acc482401d80e601c4014801d210b056c0c84f95866a01d21edc07700e618941ed48a58c3216849aa407580ea23ea44ec1ed043101d671d807524f613ec44e407580ea38ec0398071032e2292076c6990d5501d60159115124a238c47780ef01da0e5c06f830108320dd403a43db9f2a13b4842407580ee01d40389069212a423474b902505da0bc41ed5081864219bc3944fb38b4217a42da4eab850e0d6a604c7310ce212d2211c6792101107e2118eb5083e43823cdc6850d122cc2211cfb308463aaa18ccd270632196c32f879a98034b8c60484fb18013b8e02a808c9c2f385c58a489b9dc6226a8bac1c7038a001a8b6c6c103b9437e3098f8d833e103a771c1cb038a3b8a2fbc5f70be23e322fbc5f716d94346220917c83e30f0c22081f0883711d4025841b076e08d49ee83e29e5f3cbc86f847321a13bce04a809b1de5459604b91cc87a314dc25783d08fd31fa44dc479f8c261e7a8afc4a9081145361b0835499ab1a1c66a513587be4f3a898c3b72239431627484ed2189020e2768082a23b01bc25491d4a1fb43f42bf51119f3644447c8511b8dda4a6a884c4db2211444631f8f9ea213136401d50fd8b0e1bb4371506389f614345c7505f873a41c431d9076a09f4c2c5ae504396020bbc5ae50198d664f6a801c48707493f2602e824e94330bac50c4d2b8d621ad46954fbd8c32103a7d6c22505a609ca7d1c6210b5e09fc3044fa186c20a04920437d8cfa051401640838eea0df40414f7d812e484a74fc4e91291399674f8e6515613dee2ad85571b0d3db61af83549ed31ac48e74f6384860a3a7acd2cf16393d560a781d89e8b42ec85290309e8716b4234860e9e6f0e448484f15a26a252203dc0410206060403d4f0b9a4e0c62778cb2d166614345934eeb8d921af42ce4ee789ce13a47d04e8b89223a2c2454ee586d229ba769c61510e13b4623180109d9f184c4684c2f8d661ad46174ecd8cf2184c7e44ecb98822a040cf8c289d93457c3904ec792ba45947364ec58d122772761c4c30c91269633b89a498eb49bc63a4ec1a3724c420bfc68906da0c34801831913ba1e843d691ed18c205f42f6817e9cd305f47344ebf84d64f0a75eccd113b93a3674687689d77) (q (ReplayFast.packedGroup 6 0x2ca2570c5ed15c134f637a859c9a731bd45264d37a2d62c52697cc210a1a306a696c69d1de134468ad8cc89a1b1a1c3448cd29a0b066409381969a0717c48d18b849a0317c45294ca98d121a1466f4ad5a226455464a466795aa14346f141b786c200dc01088230cce09e40db80f6992f325c6544cf599ea3d4a67fd151218529060a18a4099fb3b2c73a4cfb9a6e0db46854b5f91ea2d7a67cc307028a0f7c7854beb97d60afa1a1c69d0685223643890f70b1a1ff2215c42b111932e634186d6996f14142888dbc996712ec5744cb185361b82657c05d00c2078a62bc6b3097531562a886f522a5314e2868daa97e3418c5f84c519a1a14046884ad59b9a14046e041f383e6351c27d8d3c959f2b545674beba28a0b0a529cbeb14a636f2627cc391d1531362a486ce989708ec3054c49a40a2c4a61cc0e122052fc65bf8501170528d62c281ff0a8905ee7cd817b1d35124615f8fc90585036624580d9092128ce51a8a330a12317251ac4fb0a2a28d25f7c719032d1fc630e87f097db15242ce4beb8a1213ec5274be78c2a4eca5f2c3bb22392b06422910b11062b025edc6b122f52db6184892914d52da61b0934e969b190431a9254958b05dc92d491188d2181a3e2ca470ab6158c6bf445586d202fc2a981de8637156c8d5430d80621f141a18da11b3a32e46828c570c260c345a68911158a4f143d587bf0c4a0c6c9d38d9f1d7e11525a6c0311b4232e41bb8d9d0c2635e43e28b4d1b1e2b143df885d274e066c135854d006236843478d9d0c261f148d585550a8219bc6c2860916c31af49754b4d86ee0c343478613120a133c88091ab10e2167c2aa855b23da365c9d3855104d6165c35e8608967305144ee434380620d0c6bd8d7527a62b0a1a1d1630be20d0a578c6130e012b1648286b89587184c8244ac18c7a1b5a55fc5a91d4d2af617792fa882310441934aa78cf240da541c59f1fa9290e5218a8308e211bc78d4a83a12e11d478e4a439e3e42a4239909888ab115462b434d86d20d3250dd2cd057d25f699281dc88b70c4c22d445584862fc2018c03108aa0e14308847691630e1437786e2915315cc83040c78222031a448c23f1c39007600e9108874f00741d347f7803a1fda43bc01d1fa109f600e827c8b0700742c14823803a49e217ac01d05e90e1e00e83868d8b007469c4383803a0e0a35dc01d24bd199e00e92668bf7007495145e5803a3ab22d5c01d1ecd03de00e80f68077007401d445596c62d3422a87c50b5600c49b188908af7033425a45798ae61ca221dd1e3107d104639785e480632d8c33391150cce104459c87c5120a17ec21d86130d721eac018857909ee2af49a58c4c8af331449a58ac0887717ec21d40318cce1bac33f803111ce17ec59c8bed087615e433f88e717b624147b18c388af3199c3e280310dd619fc47385aa88230cc4208443b9b2613dc6c040318062199c21d869710ae146221dc0310cce2d8c34b8823082100c65b1866716d600c435d87c50f0a179c2ff8b61120a184c3e988390af615e416a859f0c220e3c21d82e71e86339a35dd1610ccd19ce1cf826b05d62252333cd850bf7166401843d3a2c635d20aec62321c500c601887c5120a11dc34b83d30bf635c467d8d750c26199c52188231ade35cc26985570616057455d46679896184c48286671ec62f9a333c6eb0cfe0d9431188e70dfa2aec1078d7282bb0d9c2a9815c8bf70f4c23b84110d2e215a208ca1b09fa2d921e9cb6308ee4a9c23b80310f8a2ce42fd84111b1634b46278beb0486184c48288590c3e0f4a208c4cf08222fb42d5890517b630e412185d48b572fb45788905255910465f6890518a61044438845323da18441b585ab1c0d17ee33f86eb120a239c2fd8d8b189e2afc3098e628bf719fc37588e70bf61f143338613099e2414952830a8ccf19fc4738a5e8bf734bc7d38c531586067c7638cb68b5709ac458451786d612ea23bcb6308ab17dc5b683439506184c482870106850f4e19288310c2643b42db826b0ba10d3631180bf05890d0e27d8cb2847318ec23b4071814a0762018c0710062224434b867f22c216a429c81ff1d3219d2038c2390cce19ac337867300621bac1a1834d22c20c9c3f38071031612c4673434d912200c6018860104db25f46c885810fcd00c64828031189200c430a826d0d750d0e33583d10dc109b61a683df120a108c6cf84fb1b0508e611c86c904da0d0c2d483270b020f4a1a1c89104db08e436286bf0d9209b434d85a9064e1b8c2c093b884db24140188c49006208e430a86bb0bf600c41f4890515060f7c7ee834307be31540cf8bef04d90d0e2118d8c84db2b142a88d950986436211cc23904da1a5c935834288234a9407743d38cfe1a5c87593b50c210d0e23583d30cfe22a2136c51704721604136860112f909b611c89050b5600c430a890516d2133c30a84530f8a24141a683df108e2fbc6ca86ed268203ba11cc2391356224411c89ab120a09b401883431ada2f946b5861715710d0e4d583e9120a16ac30a87c5120a00c42fd834d16d21b4448284cf07be41745538fdd21ae115462a83430c1e43742cf85ad05ae463420890d30b9221dc9c64c559a0a13ec67e4c499ada35a46b58685067f184c37d42398472184419f4bef920a108a19fc33f0a2f35b46b084fb1ac5) (ReplayFast.packedGroup 6 0x313255cc00107630d9437786e70aea15dc17a83b091530d94377878d870a1bd61408e0320950a2655c8b18850b0a241428d370ccf4eec600428585120a1421b866727762bb46c38aea8ccf10dc1428b071b0e2c122fbd3bb0df61acc57c42858d3a016c1c2911b0bfa0a12144c28919fd0b961c2835f0dde0ec2144c43705122d1435a8d0d0df50a2621b805b070a22a488d8ca911de2e6a142c8a9070a0d7c37786e70dc615dc3368f6d0f1a0a140de8217006e214c1d881130536113202dc6670be233fc33388131c8617c4172805b15a61ac45a28b6d1709016e14486670d3a03fc1798d6b00b608a42fb86f51a01199e68186671e36340c172828916964c143098b7d17160f7c27d86c71d8d2d2e7208f1b1a060b943098b4b0d6a0c245388929171539061448d0305ca390478ecb3514e22ce45c54f1b9a062eba785c2f31df7027405c84b50ce203340d887309c834c1433284b49a3f18648e24d0395a64122639c689199d2fb62808c7285cb2c7434e8e4115860b9237ac6f503322fb420583a316cd0b9671982e518b10aa61548d1f0df50a2668182889c8717c45d74a498be22bf24c4ca490a0636b2144c28917162c0c5d78b7d166a2c741ef8efb1312390a634d3bb18d1300e6018bc314ee4d645e74efb96062ebc8ac8b1c822b021c08a4313862624f24f8c3d317d227c491f89169de7027c05185429de30d9c4e54eefa586069a6bbc4cd1aed0f461e886068f6703d43d94c33986e30cc4d18c2896731a2459c4ecfa4d21bea765c14513493b1e4d28d272449203e0a2880f26b13b1635a8c509d8718545864eb58c2a3b0a5fbc6150c2e2fda543cc6b033e2a1a555c6b515553ab636682c69ad735ac02f82f29d4b4a2c57c4ea38c9e4052144c6830d62483c37d8863051246dc30c8af285132bf430e8b76850713748bc426d81ba03a41808ed4847719bc13688dd0c020fdc144840d21120a0c35e85810475237646e83d113553a2e8ed8fac9cff11d42378efa9cc729bc5bd80a7160110462d484109b63179c6c8939a8687160420f844b06850c0e02e8302881b1a6c46b86e3081a4b62678c6151b612b4e30a8cf0959b1bbc34d8621064e235c37184af071215fa565cad31596134c5664d478d0e351a206c5a908191f9e30b861315f9103620684af0fce422272fc4cf25fd0f061e0866f0641394e337860695a7133c2668ad2914b0f7c4524e3b8c3618746d64e2f97e22e9c5ca84f71711341e0b9819097ab1acc35a8bd485ab1a7c37d88630d66195c35a84b9106e343c16a8d0695bf2b7c56884f715b1388e35986b51681372e6e583df1b650e3e37693c311ae446c13d838e9bff185c93f4de3a5a21f4a6e6c65d181d33be35986b519dd37067778f5b000d1ba66ed86e2871f15dc1c742898512410407880f521fa1ba26bdc6090c1616b4235405b9ad6016c179444d889a107c0184d1f8ca22fe22e7c5a10b9d345e1ea914e994b17b466f45719cda15c48794c5198a213ec2868d1692171acc35a8d0f0a1a347a2bcd38f0dc500f62b9890b0af200f46bd4bdd8c3e1bf2522c6170c262f7210aca45042a32922b8c26b033615c26d5c8450d721f2c3df913a9b4b15548404d5587be427c16a435586aa0e5c1aa81fd06b53266679832909f63262692c0f504c533a630b86131821327636686c10b3906160c28e96991b32341bb837519d1323664683711939347606680a1148d2326464801d0a8133b61f3861f08c24fe266ec0f521cd29166928d5506da3372194c3291a39213e34786d7109e2212194c32906ee29146764da38d6247ba6a5d2011b46436421090d28fe30bbc3f84cd78d621acc66b4bf39a96186430d8bf29b4710b420e90e09b430f2c3034d4b980618746d34cf39a9633cc98e4d218c2a184c6db4bf98cf243ba25cc6b30d6a348221ec461097110de30b86150c262fe2191cf9b21220c8c816430d87d20c32219cda1087a10cc21b8ea29b43368421a842d1d693686752843921b1367e2a983e89b2b365474240ed8de603b26cecd9d0b8617148534d9da05217048194d97804a104a6cad029084a40b2523c6090c16028c066430d883e0c32149cfef1dfa0a4c80e47c5a1263e74191902e88571f145238f7b1b31107e215841e9b2709bc8b04161964e05845bf4d499a7e13ec6a44d8fa66a07149044cd599aa1a7a6c6c69f0753218c43288370751362e2aa81a69b0f1ad43804d83814202741624d818f023a1259cc307167131766e984fb1bcd245e48b85110a0a317265bcda31b490f4e65b83d29aff07147364c3da33e30f26bdc66b1ead35e69dd8bca89af042c56241b781f6135a017c02f036d35de33e93528553193c1544d6d893a35b26b3c10b1acd01ce0fe80729aeb184c7d94d718aa24bc25b3c36116cd135604b8ef284b71a3412d4123824613521d4c679075135be035926c90ef027443b44d78096135a154c6b705510f3e0c283ce82c707b40b14d6d83da3e1a6b5c6211cbd35a633e91869acf126c717473b830a1cea147c6b5051d09f69e3827c904749844114acf959e143489f49f193e214142888dc08b570bbc91a438d871a0e2c2d54d6599aa1bea1edc55107b528c635e86c1057d0f6e51881991ce60214043829707b5358e10292b686070ac4181430b89a6158c1854d61832e3414a134d478d12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x326c30986b1233e323a3c6c3d515051b8e3db87a30b560cfc7328a91154622cc1cf887f0726381c889810905da07b431582410f2516ae19f8cad19162a4c8478145193d156619f830d1f261a7c431886110ca1edc87b85ab0ab21b8c69186790c261f4a371c4630ae200446194559988e30a473a86e30a2e066c2ac45ab9f261a7c4318ecd182915e619f830d0bae1a7c431886110d61e8c3db90f70f5a1f3c2bc93bb256616ac03a878d0f3235fc5618bd88f3329f445583a393460e8a3c6cbe317a62f7c396c5a90a2d16ae5e88a731792363c5e34579867e175c34f886b0f9e218c18685ab0e5a184c2bc472d8f6e1cb42b88bb9157a30da396cc47148a1ac461e45ab982e309c60a85ab176d1b9e6d287fc8dc733f462346df8b4235a2361c6b317fd199614388228baf1a0c34485d71f2518ce34f8863277646dc3598c78867f17c419f43b195462b74344861311dd0cfe319833f06ca0ec4377878d0d8619943448d2c8ccb184c36183b1061a19e434f88630cca242c42246658cca1b1e1ea83a88d870c341d8803d0a9e188c469861305ea388c37d86870d8d199e3598aaa87632b0c78e433f8c660d9433386ef0f1a199c19f830d0c260e241ea8665185e0ec437d46658dde0d9431184630f32230481c86630cca02dc306827b0fed199e19f8ac30d850cfe18686230a9e234c33284b5061a2b0c19f803d185e184c76746338c66199c31986df177a14345e046df8c660c3430d8d2f0d120e2437d83d50d66453c63a46c397da3202327cbd1180e2ce453e46339a720c322fbc70114fd0cfe7c98c370d6a0cfa2ebd3bb17a115e633c88451fae30bc1218bd48ae7118c1298b670cde27d229fc67924e1145e90788630f6e4e9c1358ea6897300dc0de430d8be20c3412d8387847e4f92186cb0d04b608fc30c8e6b1c66186412d823f0551096e12d83871b5a13ec6d3425b870e096c18684fb0a023722186c38704b637742868dbc84b712e430a8387000214fc12d85790bae13ec1868e430ae6145c3598b9a8a2f19dc3e991570cee17b46e7838f2236145c60145738dda1a742b988d7273d0c3625c853f0af20e1c12d85d70c2a13ec2fb87010d66370c1c386150a7e166418645f7870e33222ebc387000219dc6f386ed0bae17b46f2838f11ae446c605857306d6315c6ec45d7870e185417a81451b7915e612d8001070e12e430a86771846321c376857919060e3c46b911b178615cc1b58c5718ed15e61c387010d66166463b425b870e12e430a86770d6221c42eb857926120c1c1ba825a8af319dc358884511061f2c824857919a5175e33b86b1108a220c3e59049184615e697d863d218114fe1c384b915160e1c54f830715ae000430a86770a7e2b94376857915c20e3c46b911b14ee15cc1b58c5715b515e61c387010d66166456d453f8cee1ac41ba825b10e112e600083871a91096e87b87ad04b5125e43187a30f6e363a186d0491ba60c34643446587be1382226c6770f961f34751884488970ff48b880fe887b2a341098c7c884714842c0438fa6c60e3a1c3c5f1070e2c943448a610d3e218c3d18b0d26b22dc21c3c5f1084618641c393bb00021a7419a904907120f7c5318b270e021acc35a8df504262cf45c18b8b17022bd437685490c4215821c3c00108462c840008a5d070e2d42211c61907120f7c58743a398da0c1c5fe874525f61ff48a5862b03ee47721c4c6771b1a19443279036870f186467c43438d621f4a19cc9e709ce26fa186c14505eb2694327865b13b90b6e5178a53277628ca11ec5af04790b562a688c8856716b421e42898d622232142c6b325ed08ee33c901883af19e48c641a98d1a206a091c06b024504de33d9134819b1ad421140a99de614fa02dc1ef22c9012608888768003016c11d81a9019a1bbc000838911ae188439693b105e9000602d86ef05aa0a1411d81a9070a2d2c06683a30712070c34e85fd12120004804903105ea125c85d82db05161b443108137095e12c430590b3214a0a9c08586331e42212402480a8826f125c85d82db00da1b4485b85d703da160485290b3123218cc08588bc819b016c16a8285047606a45a5869d1daa0e1409b8387019a0a2456685fc826f0d9c6df80b30d924eb40f18129263d03361b3869d1daa1bbc3108dbf058e0e1c05c82b3095e12c4303866f0ce219942d680cd227a0fc40e981d7076604dc19c818d08990ace05c86211f460d9c34e8ed50dde42f42eb866b0cda198c232913d00760fc40e981d707660d0c09b818d06710a2698285750cc642f20d4c23b0d3a016c16a82851e16188437781a906ce2ae437186e70cc619a434d8ef10c0e18242fe858104be4e4415381d9075e0acc225830c84771a7402d82d5050a2d2c36184b90dbe4bb41c28389086e1bbc2bf84af04761e6c144423b847615e225cc05b05aa0a145a586c30dde235c85e868100b60e1421b82d5051312e42fb8288897310dc25c86fa8d871bbc0d486e724fa4a54409857e8af30c9c4d586c30af12d2e02d88dd8b322fc2144c2890d6a2c1a16ac6ef0d3a4e7c6d8869b0b524e0c37188dd0c121b0c9da4285850a016c16a8ad311523b146a386fa95db184c2ea43b18d1234ba16ac28500b62b4c1d883650dde18846a3869d05aa2bb42b988d70bf90ec61c2921d07612bb637d82d51bee) (ReplayFast.packedGroup 6 0x40a2539cf65146728cc8154a458c7e4082519c1c3038e3ee40948df894233a146c48175142127d60ba89f50e3928be7398f8a94231c744ffc18113eb477c7b249f18cf237ea4edc67f0dd6259221dc43b1c391a4e34983750c4a276a4eec1b518110b6e1b68672858318841b482c7058202e416d49d7849a0bec7ff413f94c62c3c09f8a1e934b179487e479d8d661e72186c67d0d6a185476986b923da0c32339c9d7027248243d087a323da1f2c3398e06863319ec18c430d8f560c324bed39f154d258e0cd900c92bf1ac48e449598662091a49ecba3172213dc5c2493989ce10744dc87e5103214722b8c571190906963b391a5023e0694488c5210af912f625e84be92171e6469e48eb840a1792464c6f10d552316856920891831a3c195931b1099104631093c32706104245ed3010f1522ce3968b58914b1a345944259959e2b7a056c221015a0b3412c421b858a0b1c16f8fb082e305c40b780e10435224e36086bd05f648b42fd82c4911b184c6f14385870a2da243bc7310ce2094a434c88b0a69216e1ef895888b7116c89b402d8cfa00b2424c2a50499210623a910f0469131e24c846f2271129e8dc87df09e6129c7af84c689bb1374891483d8306061c734418b831632c2417c4fd0a062e0a03bcee700ed206e13d82c48fef2bdc1778b528f9b03d494642bda7063fcc15e479b927a11aa1a0c43312361a8c1a046e185c61842212ce5b0e1a1094743426f84de1b823ccc6bf1fb51e3681484a7205d1d462cd923905851cb61778afc8e1b45d477a8f608dc7376c30846c79b821074743415d8a960572361c68b0ea11a1633f86eb11cd14de29b857e8ccf16a41fb86088ccb2b9464381451ba5193e31089108c6705145c443c78c360f1a305c4f70a162d922fbc68b0beb1a345c945d7943a0f7c50f43b1876228422dad1df12f916ae33c88a48af318946d1443d8cf2184c21e45718bd232222acc6b1105d10f63488625087914162d086790b6a4f6441e8659210510f62ae8da284c31afc13043c78d620ce21d8c24314250e5e6298cb68673090c33c850481df153c30f848b08a6362c07742e98c36490a16dc27f0151053e4208883067102ee1c6803d029e00a430f80bb047b3e8c12740bb8aa602ec7bb414f829e340416d814f97e200f452686ed029e33b44f8414f807a0e345f881a7078e293436083b10dda154c126814f0be2069c2aa85d70d3e218487b843c829f053c0ce86bb265e00ec1cb82e9047910f61c6855909f610f467991768ab30ca443f8b968a2f17d49dd450d83620d6a230c46100750d361b4933a805302fc1b4861f0aa60d3401489d703be09ec13f81290602224c49c8494878306d41e040a98a9a46fc05445058fa623145fc414f8362053c0ee445fa33a0eba21ecc69180d0ec60a892d4871b2fc4409803c870700e4833433fa6060e0a186d20924924d5a0cec6650d89048e1268000817b3c142e58f32807b17c41868123017a067401e833f0d121a7c636823f016e0ec43098075028a4eec3618700867f1a2434f93bb18da218c11f8837016e184c19f88ef14e90cfe30f8463229e0c9c1ea8d7514f100f61c6819d017a048c19f830d0c2600f421e80750d121a7c43187b71afe184c0a287010d66343a21ec689067e33bc37d403d8d121a7c43187b700ea051401e843d1afe314221ececd19d50e3605e868902460c34309838d0cce1bea1c6c03d0e021ad455685011551067605e8689067e1a7c091830d033a0e341d886130d121a7c434870f10c611b433c82a9108a08fc35980b7188225844af8bbf0e1a38d487a8373093e042c10993a3100e13242828c6a8763184c363914e871b0cfc091830d1502184c1c68a890d6617da1c6c61f007a118c193843d1a2e23aa0cec0bd02460c343448613033a30bc37d419d8d121a7c431803d1d9a30c42868c2a817b0ec49dd8123061a067428b861313fe08fc2ac80b7179a1acc7658d78816f187c1b0828105e602f405b82b3013a1aec411838d08be182a2acc30d27760bd40a285731795145e1868a730c264d8c2b98aa115361a14477419d8ab20ec428b8613061a187c17a81451d72331c35a819f0df6103c0ce8ed88ab30c3430f8463064e1e6c34f88630762184c7668eb905e9145e30982f50712137c54b43b1867e048c1868c170c260ec460f86b31d9d0ec653f803d042630820cec26b2781048e19f830d024606741d893bb0a2e31b411f84970c9d145e0ce86b115e1125e1b0828101fe0bcc159809d017a1aec4118cdd00910ec6344869f10ca19e4561861307622f142b993b318f10ec634f8863106e187c319854b08c60c843c6848a833b048c186819d27762b0c5e886130ae6335c6b243a3860a08fc225419d9f26309c34f86b10c26218c8cf8c1a82470cfc18685790516156424b868900ea1a7c43187b70746048c6bf8ac31a29048e344869f10c61e8c9ac88610f5a01d46368241048a19e46758d450f6e0a8435a87a312c60c1c34483770a2e4e9c42e8c61065a167c7d6819d10b6048c3c343a3867e1a2434f886b0f9e21843d690f710c61edc145830d1cca31842d583a30ae243cc4338f7907610e8e55888b7074516ae344869f10c243dc55b8aa50e5a2aca24bc5590af20a2c24b886319a9125e66a87a30b5621ac3e786e30f32125c9a58cce8f33)) (q (ReplayFast.packedGroup 6 0x40b408582190ed247d426886611d0a36549324661a05a1344814849b000a162414a81c302160034210866089a3003426894091d09134601f8efd039e3ee40f380050b120a540e1902d021608643b491f509a2499203fc46d090201fc26444d1887240b201fc0050aa2070c2c480a509a2409c3918e85205a00fc20c92eb1b2a1af41e189cf269100fe07d82951b1200fc38d902f0ed62272391d02d000a134481380fd001a070c2c48295034e1384814842109361986293856f81123e2a293c1e90a4e13b40fb876489c311043a144d181fa00342688f8b09c215bc321cfb9000a162414a84351b121c6c3b589a08adf022474244e1945e13460e184d10e4e1d1c81644d1838600142c482950ed6149a253cd8901f61342215c21316a5101e09393f087f70b2407b4005a05a1644002416788e23bf2002c167204e40b42158419052a0034085800508821114044902920623e2c276849b002607a416481f70eca39c4321839b06f73ec481041f78fbe46e4202801702c904d60858295001a0d7403dc46d090240ac24c81a30991001614a80050e6900fe0858295007e362438b871b0e461dac0558eb1134211b409a4005824e0014425902e800b40b4006807b038600147c580891d0a07b43aa400580f6070c816842b08320a540fb84e9080e3a141bd91b902ca00141fd440780f6070c8168167204e10ac20c82950882129c814437b88320a54083871524c501ee816807b1f1613a4103c58b171d01ee0f6902d021612742c58167204e10ac20c8295001a02247428069040e132423683a51dfa025401f8d8900f61c541cd84e102c5081e0858295034719844014167a05a10ac20c8295001a068c817858b093a059c7c580891d0a10c4203871f0386201c275913882cf07b4085849d0b160a54274856f1ada15b429081671f72047c74f89430e9a070c40384eb0991059e14a8129040e13ac0de84c903fa200c6b7902523860dec0b342078386073c1038efc8adf042c14a882d0f8e20143b684c90ade149a0d1c1a31f16080c6fe41a3a05a164408581a309d610ac20c87371006127a39bd02d0e6e3a1421591d326e240a43bec4430e9f0b2c818449f8992069624f9032834707a48168591052a070c71487690ece474c8e191a50e464dc43a390291dfa12c40e78fb9023e06948a181a3272e4454290857f040a409474a836d1aa51cde0af902d0b220a5403c8735832e28922b7c1c309d5146678a8774894f042c2c784a70eca149a275c00d08da11d41ae8efc89c30b241768301204110ae6c284e1204e003488a842b0a3240b4771857d0a420a5474284310e2a1f4470d902b095e4c842c2442b885640ba271cee31d0910ae88a869d09c2409c14a858d127240a4397902b09c63a1421a842b0a421cd481644e38a32138481381891f1640b4274842d16c9138600680630e6e40a4270902f09ce15ba270cd85222a1cdc81483d502721554816842116ca178c27684eb09c63a147c58107040616142c884af1ae6269c6cc902b206613841dd880921ee1894316916903d644722b7cb65085215ba39bc0630a451c762748627205d1c2e006842d0872409c74280630119178e27685e303123e2a246c48d0e16480a2f1c4e709da40bc9288f8a8adf023474242d188524ac46c442cb8c7640ca14ac175001a0a5474282cb1f1605dc8f58f64859f11d42f142cb8596060c7b242cb852a3a140068088852b01e40c08f650efa1c72103c4751cde1d1a07cc05502b5035e2598fb880f716440c3929704e90036006807a80ff1264815400d80fe3a1401f800d14ea40b42c88275030e1c5c38d871f0e461dac40389a11f72081c81380f908da11c406b40f994ea40b407c80e1136e02ac2648f65093228ca103c07f1d0a00fc53a82750e3e201c38b8723205a164400680e108ea1d1c26389b714e501fe816811300fd07c60e3852107323ee209acfb901af4e4c81540738c864082006d02d205e163c817800d205201cc77e902d093a29d407c80d720560eec238829481af40cc06b9021022601bc09a80d7204207b40898e85205a127453a80f901ca18a43168841204e07c4401882b099215bc236852112e907c653a80e123a647d41038d891f1605d44ff4135812a40b453a80e102c61c5450840d78c7e40b2006c00d00f73bf4039c11108b24082006d02f001a01cc742811305a101ce06b8a7501f201cc7b2818103961d3c6c4407380e640ac06b902d093a29d407c807b0e2a1c7c4148807099211b42c085210ade18b4819407b80f229d4070807b1b1101ce816849d14ea038439b8803100247d43f6872300e6408408881131dfa3a1423889b713ea362203dc17523be1c72039ca75205a0b3c1659025203a01ec77e8073204e35740f88e8480e7386c3a385210a4a070c0398fb880f729d40878e85026a01ec0ba871d24963d9239bca75205a03e426484711dfa0444168d02105a240ca006d02d001a3bf4088807f80fe408222cd02d00ff18fc819400da05a40bc24e8a7501f202540068f8b00d607dc41987370ffe1f1c264846d08e240ac2c0852109d215b2006c095205a40bc24e807f0fa2058c0068a77205611c422c4a7780d23a14397808702e101fe53a902d01f21c543ff84c908ea11c4813902b0e5e1104742803f00fd29d681680e5083210b421090270192) (ReplayFast.packedGroup 6 0x3d9414a83b5078a0f2c813902909be107427380ce802f00147b281cb002d016681580a3000a3d94742804100d20a54006902d0872162c24e807d0e2a1c6c38f87df23721fac40c880702f213247c5846d013e022c81384df1372146c814858126fe14842de8059206603dc1648e810ad200fc4e48832813f20a43ef849d0b1640ac14a84ad205240cc273863b22be172431288d90a3a18a434f856b077a3df4872408ba05a162c7428439093a0a540028f65008201f438f8807099211b44ba852107d23a148168439000a3d9414a804100fa1c5441487df0b16127404f9029089e139c2f388d9081215b42b583bf03f21b0a02cc0051eca07ec06b4017800a3d9400b81191f16046c0454017800a3d940238295205a005c098809100b23a1470f828b094e11b4128828b014a00340948f710525016600b800d281240b40988017078a02ac236805907d611143a740aba05a40a408080051eca011c055872b100e359a048c421012240a2098c017205a04040028f65008e0a54006902b08e202ac392873d029604c4742813508323d4209ac017052a00147b28047205a40ac23881311d0a0404055872b100e126400684c909ee2824a049028826310e42534017a05a409c216902d204e0a540028f650e8e1c9439e810109be1dcc00b82ce82533a147f782951d5e4082093c109256903e64dc92830ee500fe01f902d07860b2c8199137096203d4006863f204203e41f4854f0262273a07cc3c300be0fac2a7874b0601027e21f874e80f710c493b84c6807f00147b29027009e40b400684df085a00fc7c58119034e07a425883ef0396071477e8fb903fe0a742ce86ed00f500fe813902d085a00147b284df009e069c2588203007e15442ce86c10dda077403dc5870a4214ec3f7902a807f069c81380051eca137c01f819914c6080c0028f65001a072c0e28efd1f72014c061829d26d6123201fc0051eca0a549928a0d038a3ee2002c03f00f6409c0028f8b024e40b427581551d0a07bc094408b9ce63ee2002d02d000a3a1403d9027034a127a002c09f011640a4816877d011640a400281a7096221ba04fc07b204e003404f8419086a138a04fc15f007e027c7dc813501f23a12039c073206104d603d9027007e00142c4829500f201140cb871b0ed626849708efc82534fc477e409f813e069c002409f813e01ac045902900f6409c01f800d096207fc4e1839901ee40ac29082c9013607a4816849902164b22022c04504e9022e01f808b1dfa04a42038f8a825304d4006803f01163bf491e8623000a153c03d9027052a13b4816848b0a323ee409489c3034d022e045902c826b01ec813841d007e0a54006835d1dfa04d4815847302ce3e2c0aa8e85036e3624168871509ce1f448178dbb040607c20b3c13520561284006803f06ba3bf403d902708e6012c1db841d000a162414a84ed1c561f843f287d710320f8c01e851c826b003401f835d1dfa0fd40028589052a059c7c584ed026a1e340d193bf1f71068e74689a082cf01ec813841d007e0a540aa8e851b121c543ef89b9205e4dac3214135807e01ec813841d000a162414a84ed1c561f948998819129214747dc825b025237c2045c07b204e107401f80050b12003424d84eb0202127c2648e85100602248e993711f1501ee002808b00f640a40b38135205611fc0d3416780f640a4210902c826b00fc006808b20063bf400285490b120a5425083bb026a3a140448f8b09da10140f480fd0a4e1f9424781c722661dac7dc8e051ce20e641b981fd204904d6250803f001a022c8018efd052a362438f8807026a40b2045d02d00f640a401f8295001a126c210816710061ffc8fa808b2056068c77e8d891d0a02247c584ed03d207da0d1c48106b9059e03d902902ce108424d8063000a16240d18e85020e132423683f0834701ec8148421093600142c48295001a02247c58d3d09da004c0f4810b059207dc3b28e7105da0dea0b3c421093600fc00683c52056022c40181351d0a3d441f383a502ce359a09ac0050b12041c2b781670991022e210803f000a162414a91d323ea4dbc2f18e851b1204d477e407b80c600341e1807b1d0a110404581891f161c74816870b16c901ee81681a31dfa01ec1e181ef08e240ac25690330c76217c81841ef852a10e46c4871f100e1c6c3b580fb007e00142c484c9093a1264817902b138626847dc41a3852a40b40f78e85020e10e40d1856e83df018c0068441011901ee1e1803f000a162414a800d022e049c0948f8b1f7207bc2688efd06ba40b403d871d02ca1d34403856f1ea23a122b7c03f205a00341ae80050b12041c21c807e80f70a5420c84411d0a041c03d44d187861344165c43f20620b2c81644d1824e3e2c0948fb903de045c0028589052a1c740b291c30ed2268224fc03f000a162414a84eb086249dc89c403f800a00fc77e849f052a1344813902d039e3ee40f385890386042c10c876923ea10c4742876d100e474c216856f0cc240a42f187748cc306942c084c908de40aa2b7c29509a2409c816803f1dfa073c7dc81e7000a16240e1810b04321da48fa84311d0a1d9c8d2800d0a424e5c2b7449f852a1344813902d007e3bf40e78fb903ce00142c481c3021608643b6880708da10b424f44d1807e3bf40e78fb903ce070c0028589052a))) (q (q (ReplayFast.packedGroup 6 0x153c86340418936210200bc2ef1611003e007807b0082005c30982a8801f005c0398e171eba003c177807b00822bd4574861305ea41240a28f5925da3c8a039cf5d001e0bbc9718016801f003c03d801700822c449dd8af6801f01ec3098017008201cc03e800f02720bd4986801680e7010417d860100e501f628483b0801f005c03d82fb049a003c19a80bb007a0f6c2808e1680f722cc17d807b0676289c0c1818702fa3dac7478d7d1f2101ee03e8601083217f44598041002e0bec03f808f066a16f41268ff51d1e010c081827502da1c5400287df0bb241dc836807b22bd023e19a8199027201d458b407f80fa180420c85fd0b7a22cc12682fb088a110c19a8ff520d641c48368051083608d41db8f130fc246849a2407d9166010417d807280f713ec5c24073866a41d2034c54f0aa2096a020c01718ce0cd452482fb0be22d644598e3920be12ea00bc2fb208609349ce800f866a3fd2006c65b1159002e02a818f02b1001600b8efd00e600140348d80800b002c816858f0216003c81584a303da026c0028f65052a01f43f192471fca470c8ec81c3038a3ee4020807b204e002c0028f65078600340bc8f8a801b003400b8efd00f6409c02f80c105160274096908703aa00ec13e833d06a6087c91b901c808340b48148421001e40ac1dd91d3205a010446c407d88b2408481982c9002e3bf403d902700be003471682dd05ae409480e8f81054e122424383a105fd01ee03980171dfa002c816858f001e40ac14a807b1b0101ce005902d0b1e042c007902b094600147b2841900e6409c02783b908de132440187d926c901ce03982cb205101ce20c80171dfa002c816858f021607b4007902b052a00341dd8073204e139c46c87e523a61dac401807d1c5101ce007902b0776002c816858f0216128c23784c9100601048e988d88083139c005c00f2056002c2529032801740cc00580171df9002e817800b012240b2005c073204a0b740f5800f2056026c0028f6500163a14034804102064a12005c00b204e01cc81282dd205e1384814806f205a07ac007902b01360a54006810b0b224e8c7f2880700fb070c03f83a4801701cc81282dd03d6003c815809b000a3d9414a84df008a3a1403e806b00163e2c0478efd013e02ac237902c8157003c81583b9000a3d94027829507c21f543ed87d10e7e115c0a58521038607148438fb8811f11cc047407d801e40ac04d8073204a07ac16e80451d0a00147b2807d013e3bf407e847327be491a04fc4190f0101f60399025019e003c815809b03d60b740228e85077200147b284df009e0a543f1924707921cf43ec91d90eca0f8423684731dfa014c114934503860a2c0938773204200547c0842f2039011603484350206460c0224073801e40ac0028f65052a003481680170216164477e903300e63a14020807b087209d481387150e3e18fc02f91fd100e408403f80c51f020c0c145901d1fde088c2174073802e3bf4816902f001e40ac0028f65013e40a4039902708de01f40554073a05a40cc31d9031088a01ca055c46f26cd01ce00b8072813f003404e9033040a12c407b82e31489024620c842d0842409c3a1902880e71e0477e4059a2664c4201fca350af9003e00b8efd00b2014c048800f204e120422087b8801f02ac04880171dfa01640298073205e003c7dc80051eca0a5400680c3090240b4813842d0b16137c04f851f0d3a00fc0e28258813f00147b2811b052a20548c781c50ee5024600b8efd00b2014c039902f000a3d94006902909ce0244061846d090240b4813877527ba4d9a048c073205e40a42738059000a3d940078fb902360a540e180f9204e40b4048858b16ca11148188d9d0bc2069c6ef405980e640bc2298059205901ce0028f65001e3ee408d80171dfa027c240902d204e01cc7428107038a1cea039c09f002e3bf42409027205a11b40028f6500e640a403e936680e7027c00b8efd01ae02fc0028f650902409c26f804f205a10b4236800f1f72046c14a80731fde04a43b98abb0e82110c3ee90310b660f92094c005038a3d92039c09f002e3bf406b80bf205a003491091e500e5035e00280171dfa027c2409027001a3d940078fb9023611b481680d70156030206bc0051eca137c027842d052a014c02e8e851fde10c438b87d7231e0f9497c814c813f00147b2809f204e12bc0078fb9002e3bf406b802500a611ac7428521086a12ca06bc09f204e005c77e800d018602ae0e180051eca003c7dc811b03ce0fbc816409f801e005c77e8005001a3eec23f82970749003e00b8efd01460034007902f095e14ec0ff80f7013e070c4e181bf006a008409980c301820ff4242827906c20b8c248409fa05a005c77e800f205e12bc29d8979204e00147b284df009e027c7c5859109ad027e007902f025a212a03ec7d91006359a007d02d002e3bf422980051eca0a542c5805901ae07b403e810b04321da48e181791f1607ec096800f204e120405180aa801f042c2c5829503da08643b488170e7a1d940518453000a3d94006842d096e002c007809f07f6058a06bc0171dfa114c81680590b1612740028f65052a070c114846d0902409c02784df085a033c26488030fb2205c1f2803d0a3d033e085902c80b33a1408380588157014c9a2808b9f4600ea03ec58d000a) (ReplayFast.packedGroup 6 0x41fc6654131824201f437991170bce1aac0768131102629b4092833916f2082c57f4131824201f4076907f19bd049633e912c824304840768c64824303b4637815d034e4bc488a86f30d5619a42a482610f323bbc171814d1ac501f60928b7f024a44545c586f302420ebc0908125027201f40e1813f02620e0437986ab0cda064c0cc83b31ce6044c44b887d06b504c688a86f31c62064a090c121024a04e403e81c3161e0c1c09f86cd06be2cf41bb819325e2057c9b08b8280fb01f40928a6280fb049409c881300fa2e0c2818a1e824b04c40d188130de604e488b8a570282033c0cc819325e239cc2a787990452049426f8dc0834704c409c81430de61aac3349115019e064c97886cd0a9209843cc8eef04020b8c22f814d896a0bf2098c1311622050c0a2813114ca04e40a641678d620ba447f8903029504c6098815d89ee2c52098c139028a050c098814d80fa033a098c4f714d104865828167164e051454c812109ee2a72090c14d02ce2c1459381451532057409081311d222a520b3c139102601f40b38cc51706140c51c4167902604e403e8b05028628ec27b8a3c82bb2c1409c80ed199605140a18aa100fa28fa0a6d115184e3adc88a8139184e01f45208cce80fb0d9c37986ab0cda44540b38d610766064c03e82e3022639cc10080211eaa0bf422a8f811e9104866118145153d01f6379807d075d045e9048b4281b317c4652406fa7a23752035c5f11761019e313916080b707ec5964045808a32ec5c183df1f1d0116309867f12ca2d0c0228cd90d321a9c2fc8cb5029a019a022cb430c2610ea011d113168500562ae80230c2a130c2c4868d01b218ac31686b100de46ac0d4850306f221c48f688730ff608443a986d10c4a13fc3b0805b03860cf402280a7038e3f9c0ea8faf03ea3ba49298015024209cc1a5404588da11f479e804504523aca02dc46d03860cf461c805b0b0a12bc258806b038e11f41ea804522623cbc1148ea880d701ac08b81d51fc62f947f041179f562f947d4406b89da3ba47f081170375016e23681ff0406016c7c1806b27ea3ba40e680150242029c43c405b838607140e3805b1e9e0d7476e406f8046185426180d90c5a18ac2c486d102ba15f4290820f0422082403782570b0a39440ff820306ee388402d8e1480df12bc2588e591cae026c037821c82bb008c261855d1cb903662ae868d1cc2368a011c2750346070c2ae8279004603640ae827d110638fc0f38cde82bb187c36885890a96118c190866f0e52313c0ae84f71a81036601182750d6214d427b88830a7e373a011c21303463b4413c80230bf2068c2d4855d0da21ac42c4857d01b2067c9ad86d5104e45743df8ea704d60d2c32688710c6e18d487440d98bf21a6435386f31a9a19e430981a91945008e13c81a30c3e0cf406c82930b52008c34c8f2b19ce1044333429384ea079c27f8b6a83cf19e430981e709ee371213ec2750d62207c29f935b1bd5036613c867f0346187c2a58463064219c433480d884f3068c13a8501176215747688279110638fc67086790c26079c5cf42798a021ac440f853f26b637b213ac1a30a0249d421e8883103e4d6c28184f71ba2370c1908a4f0cd2215c1098d3e834709e42ae86b1034609d413e82931c7e220c29f8db512b22622149c503197e256451b427d867a1574346827d191a45a213ec6b1110614fc1098d328347070c27f81a284f3140427b8da884eb10f427b8da684b31a64796425186d2238a125c67d05c20a3c35c82eb047e1efc99882be847704fc0a0814314ad089e4fc80cf943e033c51584fb1441033e1258a270bae287c50e8619142619fc113823b145216842d585050d621acc35a865b141628b45118a17115a15341b186eb11c6033a113ca270496287430c86790bce1e1451686b1108a220c50f8875107621c412c8251044d061e358884511061f4c3d8895f05e2061a12cc6b11426289c34c8a29144228542d08d690bd2279c27789be8497289c12580bb145509462f393768477089c51092f304760692125ce91044d08ee27c8a1e846b13e40d24227944a287c27b8a208433134c2b18e0113ce220c41b881f11f635d20fdcb21042629620fbcb5b042629b2047c691011d01ee1b4807a83e30cc448541ef8c42206a0f5cfdf0579079e359830a83bb17a411d41d78c2e157a0e5c5ad1b4106de2d083df03ad069649281a31ae211da0b3c33102cd068e5918b0b060e297c4828b631252184c5b54187860e43043fe8f69229612ac0f689c682f3067c470878282db184c67841678de60eba0b1c6b30d721efc32a932d0f061594113879282b319f430b887282ab055430d824305de0a8c33e87a503960c720aac2430c363fea0a6c3dd1705052e6ba883710a220d487b86130c4a3de412589e713464de432341358c4a17b47a640bd817a3d02099d07f19b504c61ef85a10bd235d441b814e825b1acc42241298a9e0a62093d3272595042e75c831c820f051418c4103a002401a07ccd9d1e8903de5828aeb04862cba06bcf59175d033e1d88a2681833c8c70b82131eb902ae33d867d1835027e6bd8cdd16d1027604e86131a2102763098cff013a352452681a70dda155462e8375169a21fa04ec613012334e467f408f880216942e6407f990615c203ed427032501ee05c82c280e7)) (q (ReplayFast.packedGroup 6 0x22c31081b31a3a193a059c1b30a9a000c1b481e32452188416381ef0601000e1b4867f01661bac0f38003017e034c04b809902c603544d7898d1f7a258206ac09701361acc06a83d682c7025c04c89a9130e3ef44ab40d58cf2209406a923b12a9035641387bf104a19e4150923b1309034e00180970136263c4f6896705421ef441283d7139903460f9875281970a844b440b993060a844a840b3817e0a2c06580d101a6035404b809b013202cc05c80030396266c4d989e9168618543c181630f7a192c20b41cb812e026c04a809904a61fcc2ca8299132502e64fe81cb1379000e00180b90e6218841408311148d02ce00180b3017e025c04c89dd04320a5414e8fc31fb20aac15382e7267e0b0214ec0970132130c4de89850f061efc445853513590a5605f8295098626f41b88984852b0da433f809701323f0c15782a713963f2c7f5863d1fa61a947f44219812e02644c989830c2a103c4a840b3800602e405f89b30c2a27744fe86b11336025c04c8b430f061efc44580b305aa155471f897a8167025c04c827f1c321ae2001c2950d7a02cc00181b301723474303400381660a5437581cf017e0a2c0e180970136025404c82190382000c12987f30b2a264c4de8299930a26bc764878284a7025c04c91ed04a626644f987831319094e8f6915d012e026c04c87210a5e1be44c840038196000c06880d301aa025c04d899b136627f44f48b430c2a058c33d8e13158a383a10cc0b3052a1af405c81b11a3a094a0e5c097013602544f989e50b2a0fe487f40b381660aac14a86eb1c121af405c81cb05320a5437580b3047e02fc04d8095128e0a7410c89bd140a09f62ca867903e5086604b8219133a263c4f689e306e24b5a10cc2ab04324f0c48c4219847e1a2c04b809904fa08642ae89932076261214ec0bf26c6246414e899d132608644cf429d9c9e251c14e888d14090a76727888d012e25fc4e692df13d9086604d80950b4216e41ef89c10432271214cc2950dd602cc1558e090d7a02e405f828b0196034406980d5012e266c4d989fd02da27dc33c81cb13d2058c5a19363123208644ef41cba37e291a059c2950dd61af405f8097013203b4059899b13fa05b44fb8b430d6219e443d40ed817206c41408a4681670a543758e09039e02cc05c80bf06d20a7414c86bd006e072c23483c521f2070415182a7088e1a940c980ed08910a7614a81cf016602e41f6829d0b5a11a41e581c105521e042ff841f03490aa62ee86a50f024cdc11342a3a45a28c214ec2950dd6382405c80bf05330a645188fa301521f3423542998dd609ec8658b5f21990a560e9867f04a10a4e14f86ce84fb278c4c589ad13820f7c06642799e063cfc2e58f3084eb025404c81d684c324bc347903a8477075c30b90fa843b0a84108c7bb041f0c940eb420ba3320f5a104c3d7103a12fa100c62105020cfa0ffcca1238e1e420fdc739054107d603e8920817b246404a80bd03ea3bfc2e08f06817b246404a80bc83eb02542e185c51e6907ce3fd901a83e324d44ed893083cf0a7c4e541bb871a06ec0f941d58d3a003a0e3d0f310ce4d420ddc5f1007a06ec0ea861907120aa422683df047e07c435981e703ea0bd409c81c713a62ffa0facbbd13ba317a0f3c61907120f7c0f341f18e0234b20f3c6b51679075605d8396839b00f41c381c78c420d8c179844b1b0602e4188857a838b0da42a682c1195e02a20ddc9011a6d045e08b8b14826704cc58a41a9904612e41ac41a3a49a0b1a06cc6b90df61eac06c91551905066601d86bb276d062e051846082cf2d745378213174d05861158fc882bf0f7c741415d9dbe13b479841438286189a0abd3831fe60afa0a6c67f0d2e062a0a1c4b1053617e4440407d80fa0cc40678143105e01f419880cf029a08ec0ab8e4f0286141c27e81a502c22c9c58792f312ba1a541838b870f42455c87b87ad065e22841b5815d17164bcc5c389e70aaa356c3bc8b7082bb2c9c06781610b32411c5c084d310221a542aa938909ea38342e38d68829b01f419880cf0286204c417414380fa0cc40678b7f029a3a440a18b90829b143c5c7414380fa2dcc5bf8b110662033c59486f302862e4c34c86a70bf205320a1c3df028617a42d081671aaa143c5cb8e5f0b322e3a0a6c513034904fe2d485810c0d04c61c193f308a103b6890928f058d01f603e9115163a01f40988a1316222c5c076813f13ce221c387862500fa1bcc88b85e70c26191c17581f102832c5427b8b0e827f01f42aa855d034e2c52098c07d162201f427e8b0e80fb44540988b3502622cbc098867d01da01f4309813f06ca03dc399413f81da189437991170bce1aac34086b117b621141d641318262162403e9115127a184c83f86b1172e13dc5c5413181da01f437991170bce1aac88a8131175204fc5d1413190260c1c09886b1027e29ac5c289290fce082c569413f8d62184c83f4131972e2e2c5d784cd0b42355409d8b7d04162c0a090c413082a00e469240ed8de6048403e80ed222e4454098828b049a05046728df301ae0c1c30d813e8283179c1e38baa826304c4090867d01da44545d28bb317262cc45d581410c2606a20a0c6f30d5603b457f8669096a2d1a09fce27224904c607681310c2a184c7488db4826303b488a8bb30d62048403e80ed0262) (q (ReplayFast.packedGroup 6 0x233a068c00300aa22dc04988c30f7e21a202ac621124219fc00181f5012e025402a88b913361bc42a48561130602fe4a882a10f7a1d84059c4bf1329015631086b1124201541b08573016626cc4fb86190cf2026c04a88590ff211ec1ef8b828167152486340558006015445b894f0d62025c04a89872022184c4c740558166015205ec4bf170502ce00188a70cfa025c04c87830f7e222c3de876123da1ac404a84bf01663b4c4d440b38dce25ba02ac09701321e0c3df888b262a24643dd87f912422434979895300aa3b444aa4093800607d404b8099116e1e0c45c40558136025423c401d8a920a7c863401987e62542001c92103ea35c400e8907003201544ed800301261acc04b809b125625544ab861d0415024e00c8055000623f433e89db0d660cf404b809b07ae209443980930c2a07c2049c61d11f10156486800311e200744838947012a026402a8063129625a433e823a80ab025c04d8981125e01544a6406386ea025c04d8721241a4d1a00ec01906c619fc00e801900060f044788063170627f44a0897b0cf62fdc177895e80c7018c4a5892b126a1ac433e80d080c7026c04a809900c6185c0eb87950ff616544de89550cfa4112031c0950132083a02ac159104a1c8200cc0550032000c04d809501320e440318093126226444b5837520ae3c9c177907b05be4912049c0030032018c04b80950132024c4a5898106da08441a3409380060064031809701321e0c3df888b012625ec29a89728127025c04c87830f7e222c3dd832504ea250490f893a80c7025c4c1899f133625b442e87bf11161b644cb4055812e01542aa80630126260c4b6885d246638fa049c00300aa15540318093017a23a2049c09701320984498408b81321e3c0eb40638006006404940558032000c04980990116018c00c805513060e444b5837520b10156001801900c602640598097017e1a3481d8054817f265c00c800300c602cc05ec371017d02ce04b8099126624c4130894a80c7006400180b3017a018c4a0855d1275018e0018019016602f40318b430aba262a031c0190006018c0018019016602f42ad809701320d243dd87f9017e26642318753132502fe04b809906921eec192809503ad02f604b80950132267c4a580bd132102ce00c80030166249c2ae8062817b08441a44093812a02644cf894b132208744b4408b8032022c00183f70c0a024c03180bd017e034c054891926fe27ba069d1e912321f244f740bf83a2180c33f81d30d9e1a942c890b0817b000c04980951e7e3cf431f82fb1e2d02a634c905a8117022c0018097012a180c30280931dee3fb47f38ac70c7e3f32049c58d0032000c031408b812e02647e28fc30032000c2c78063812e025404c899b13fa2d0c4a082110f0500668b080190c2101564a88617081d006600c800300aa018c04c80971f8e022c14f86088117025c04c85a90b5e24649bf8fbf0b96376c7db4063a4d61a5c33f8611040a14dc9c740558032097c8b040198dd6000c33f801900aa18440018097013602647e082e7053e312a02ac1d103a60a4a00cc6110d2e025404d80991e1a135433f938f05f24582001c08b22c2024c001805509aa025404d80991e1a018c00c8f2726460e9a00cc09b00aa02540018f3b0032018c04580a91e71024e00c8063000601540459161012a026c07a84d521963c9c04d80951e7202a479d40558116018c00c80030cfe025402a80f501e649ac2568395017a024c0e08e991e8e181433a8699017e246413480d304f1015602a80bd8116018c8b08391012a000c04c8f11011645847878063003202a478440558116018c00c8003012a458402a8699072224649bf8269012609e40e080d480ab022c031801922c219fc02a859b01263a647a387488127022c8b080630032000c04b80951dee3be40548eec80ab022c031916100060da404b8095017a154c99e80931dee3be40f08eed0da604e402a409386d23cac7d18003012606ac744803b00c200a206ac0d3017d02f6045916100c6006400180950b0211ac01b80bd03824c7c05f80b302ba034e059809501523cd42798ee0817f02547948f251dae13cc4ef89e50ab6276205ec08b22c2018c00c8003012e025477b8ef901520e4477640a98da602cc4fe855713e5022e00c808b040a18442be408b8032018c00192a9223e19fc26a90f91d3214e401a86750afe025404d80f5096216a4045891880c7018c05481ad08a902a6031845500c6276c5b4835325fa2252031c019000619fc05480630d2e49ac3cd828116d20d446a1406380c6000c5b4816925fa3e82054c003012a026c04c82811e19022e15d82631e01018e00182f31f460dfa00cc00306d215348a3801880ab26440fd896880330da433f8019003b1bac0f340198a9a000c1b481df0c4206cc2a68003011630e400c866f263202a430280be8033022c61c80e501c619fc2a686210366000c1b48093003a4c6423480a9017e09fc01d801900aa018c0e280d30c424dfc7cc80bd089217fa069c69912e2339a05fc369058a48a40f140a98a9a0da40f181511f4602a200ec369000606bc31087510a9a024c04d8095013214f47868f271e7209fc00e80b301a602fc2da40d3813602542748eda8167265c4f283711315022e04980030a9a022c1b480b3017f05440f1408b8366) (ReplayFast.packedGroup 6 0xa0c3744091871a33fc40980b3071a0242059c25b047e1bbc46e816302d202cc206838d0da2106401586b30d3a19dc654939f01b23b0c636815c816705e40b188dd1a72096c12686211f460e0c12793f3010a102c19380b3026105e61c68a5282d322a41c680910245058e1c683d282bb185465e415989ee2c420a8c6911aed0426745892c81a343043fe84ab06ea0c1c3e787ab0e220e7c8aa914b021207b4068414b86c6067209dc58d219d000e0018186821b000c8ee40278006009a071c00309c90356001810c81a3000c4e340cb800627ea05fc0030e05006e001801a817b000c38240b980061bfa05bcfdf02ad02ce03e85fc812b1b4404a409f8aee069a04dc02b171a13e45c040959702025404d802b073610645d0809f0f0a0e3c2ff409f8056142c5cc409b80562e842f9809b07363a9401583dd0c2617cc5d092dd189216ea04dcc5f17fe0bbc2ed87cb25b5003635b800c812f370c56d81451d7900ae5d0809f012e028458980b301363344015409b8d6a2d0401e861319a217c434f83a907aa21ac3e78863106e24dc04d81cd1a9e34c43838d3a8167370c27d8dd881430e345cd40979742025c5cf409f97422c4c04b8b9f1736184c6248e6a81370e3c0dd409986c21bd204bcb13034a02541cd86eb0d2e1e1412c85e717022e6c5958b9d0c260c1c09d8a0315f208fc04c86b5012e2d0497292cb05e502662d5892916ea1a1453340978d6a03fc5a0409580fa2d52049c1a32709022e17380a117dd01ce34b8e2e8047008c58a40558c662c6a010c1bf037a00840d4401d8006052a00cc92907460df200ac67b0d71000e00a800311ca006443186890d3e17b448c85f100aa4d8c4a2401580060054472801910c61a2434f85ed123217c43e582ef25f60e7c1b58a052236007202ac07311d2006443187af0006005402a868926a21a7c12a85e7124e36442f6891880ab006443180030116015434f408b800617c44bf40738032218c0018073241e025c04c801500061a0c64880190f9618f491a40738032218c001801512d6483c44190c10f9618f497d4063816e125a00ec9f70a02278a00cc019139a006400e80731351006600e8063103e000c04b809b07ae022c00c80bb13d900662b987b7000602ec00c408b8136025c40f83d70f6e1d6c04a89af12aa0a8425f898513ba22ea039c0bb0005018e47e8063126a24ac04d8097103e0f5c49f87b70eb6025415084bf12620f044554063812a022c00a401d8f1e005404a8099003a018c0eb894480c7026c04b881f139a0f5c23687b700e608fc03140738006096c4f689dd0031018e3d1896722aa25fa00ec7f5003a23f200ac003002a0e3448940558d0e25ca00ec09b012a18643c4401992ce0a844c7401592a225b400c8933002a267200cc99d000625b43448097013600f42f8869f10c61edc40f80b913ba266429784d3132d005604a809903fd000e00181f511e1000e00188db012a026400a820f0ebd00560688097012a23f425f88de8007006400181f5002a254445782131629005600e8019002a07d402a8b830426265202ac097012a12fc02a875d12ee455c9ac4055812e026c04a8208803b006400188cb017e22fa00cc097013600643ae875922ae457400e80150006231c4b089c5028a25744bb4019802a000c04b809500aa00644638961097e271202ac00303ea025c04a88b90166254200cc003114e025c04d8019003b0f5c29784d31381006647e88270f7e45743598019053e248433f8097012a026433d84bf129a43cc4a783610dfa3b4c4aa4019802a000c04b809b012a00644f988d513aa0f5c41387630195006600c8055003a00545c189e9012e026c04a83d7104e1d8c25f8b1480ab007400a81f5012e026c04a80551332018c1eb88270ec612fc4a8406383ea265202ac01d002a251c04980731382024c03980970136026433d83d7099e209c8ae81790ec6015476980628127248431086f1002a025c04a89c50126153c4d7861520222582049c015124219fc2b0898d12c205140fd4073812e026c29888251112158c269809902f21ff496b836b16d225aa031c6211242025c04a807300c612fc4aa40638c42248403989a880ab0d844c5401d803a209402a401d802a000c00e88c680ab000c3108019119607d400a89210f7a024c1b0828100e6027a00ec097013614c44614019802a000c0fa8019117223544638063116900660fa80190426267a00cc213002a07d404b809b012a25444cc8721104e1d8c0594015802a00644b480190b32015458a401983ea025c04a80d1003a00644ca84bf028a338a00cc0d1042600642cc801d01a2025c04a80d50f521d8405e40d58b324d645c1401981a200540fa899f042600644fe401d802a035400c89fd13aa13dc4f24019803200544c88361003a248206ac59912f625bc27b897281a3000c4534019802a000c00c88d50b32232c45f8003017f13dc46140198032025c04a80bf0b322c5406a8b82817f005404b809513aa02fc3de8761019712fc4b440bf802a032a00cc213003101564ab84f712b5006600181f5012e025405f88b8802b000c0fa805501a222e400c8573130600544cb401981a207d402a86b113261d4c30a87f90031035625e82a081a3015410980d081a719e40ed40d180aa1ac4001809b012a03442b988bb04fa))))) (q (q (q (ReplayFast.packedGroup 6 0x243788a4d268a02bc2f38599012a1acc34b858926fa038420c82591c9e04fc3868dc111363a1c7ae80b3000f33d4020800709be036457a4041820211d402085cb1bfe2bca09fc2fb1e46053409f8ffd202e050c7c4414d85f63fe48078f85028713b43fb413f9e4639fc53040e1a5e21bc45269115013e4eac2a88009268a069408886c701c104ae0959013083a405a095c421085a403a088c18f1199038653184f914c902be1268009815e00241c1916101931bc40a140af815e02c40048065049e166434b81d08163246c22481a4815f00242cc869700ae07441274009801202bc088811305ee039407086970de244549768a4d016209640648cb103cd032688a8037223207c2058ceeb0de229340588d93019204fa058c1a525e21bc4526891b22923a4c9d58173084a064441e8a0e815f0024370807d0601002600481ef25e1002697886c90d9a0afc04f800903f215d40d34009a5e21b242a78551045207d405880af0c22445403e814d001102be0d39115013e08a434b93f1223204ac14d80ae829b445404f86970de239340a680af83ce069405781d283f3179430841f5a5e60fa409fd2f3034a166409f891a83e72e4c5c88b730b562dfa0f8c173001107be3648eac80cf446403341bf840a16640df838b042d079e03e844910a605cc9f380088263166404a40b3826202ca037c13100dd0786098831283b704c43cd41d7826209420e9c1310681074609884dc839b04c422d41cb8262238a0e2c13118a907060988964837b04c41d040db8262036a0ddc131277106de09888e6815f04c405741b38262234a0d7c1311f6906ae0988290835304c436741a3826219d20cec031241e31cc34f418d8a9602520c3c1310e5e189c1e6912f069e26aa05ece7d017905fe0989304813701f41994095813601f45aa8b131656026c5cd8095174204d630980e38d6219f407140a186e2092a04dcb9b0262026c05081351d4a0da4310928b173e06ec2f88cd112461a7c5d0886310c21edc87b87ad16aa2cac4d181c7031904d65cf8b9b0be204c45cf8b9b03763344309809b0d3e21ac3e7817f06d218844918ba1026a061c91a818d96824d8c5ce418781422d520bfc00f014302845cf41778982069204dcb2b02ee026c58980030c262e6a0bcc3dd034905de0bb8b5481c7038c0814129826204a20bbc07d173e00f45cd41718f564c4a096c5af006a0a1c1878097046e43c203ac12d0062390c0b8803100ea00f4096866482e300f458b412d807a1a740b8812d02ee1ff444187b7273e22cc31093c104d60a048798b4482ef00f40bb82130aaa069c5d1412da5f6278401e85550f9e1f2c3588677169a4c4c0964177807a29aa0b8c375007a1a2433b869f072621fc431886b10ca1f3c1cf85550d6218e43ab812d825a2ddc8408b9a82d71e843d190f70f96247c36b41698bda05a44338c61109e1ec431e917282d3381c3da87bf0c7a222c65c41638d7a4e0c9e0415d831a05c2098d3c9026101ae2f4806a82a3137c85541318cfe38ba08ed1670c7246f2081c8450d72220c06840e38cf21ae43d5884511061ebc34585a1113243044ae87450ffa257c08e86310c5e05dc27880ca81ab1894345834317b614fc81f8da3108621440fc85cf0c8e0b6406a40dfa532442a06cd299097502fe081900a813b268c06840038cfa17bc0014097861e3aaa018c03117e101fe58a8e07168501a62d0815080634bb4018806880e71ddc05e406980e61664034803d04b608fc048867718ee2f0c6218a8b18b21acc3f8406980fe00f412d823f00d2166404b84fb0d66376204bc67722aa1eac27d93d70d7101fe01e825b047e01cc2cc86771992370c5f9879c80e7024434e838f00d24e7c01e8ca90b321a7433b869f10ca01cc63b8be700fe3162039c03d0b3232a41838c6d012e08fc359825b013a1bea034c03d1a2100ae331869718ce01cc2cc86ed00d200ac05f80df0122038c06c806f1d8630bc43891ed09f6307461f8c2d150e39b2071c0df00e6166401580bf0d361a0464184370df61acc58940df8d2e00ac58d407f98ce01fc04e80bb0d3e31dc43293b2817f01cc018c6ed149900ae03986ed149a00c403480730b321a5c633869b0d021b4428884fb00562e4c35984cf017e037c2f593bb0b562fd206fc4fb0a2a302c6698e3b11320c1c380907f10e216942d385bf028e04f43d680e2817f00c403484fb012201cc376866301b201bc01e8ad71a92334c68c814502fd00c60ae80bf006213e403440bf8d2e2ccc0b1806900e6166436884190056057434b8dc70d362ec437686810cc602fc64e8bdc817f0c1c3598c671a4204c40b48a011ab2226400a912510e624a42d285a70f9e1eac3df8147027a209457180bf22aa154412891af0b2e30442aa80df02d614aa0b4c6b30bd206da098cd21026236da0b1c0730b321b4420c802b0d661a5c6e3869b176201a43408d39273e34840b18307175a06dc5bd41638d2e2cca0aec697172904c618388d080d31a5c0348b8880df1544128406980e61bb43318069007a1544128806f17d200c428b891680df04c403986ed007a1544331825117e6166434086d1083201bc477802a80d304c403986ed0b32198c6648c631b861acc0378c6d0e0208fc5f9806904a2096a037c69b0d2e01ba098c0bb1709036633484b48167) (ReplayFast.packedGroup 6 0x15440b882a2812302440e28e2e8123413c0488617017600e412980b10cf6257c04981d0816f0bbc3e78797016d03561ef81dc814738bc5b080a2818b189413a40b79c9643b2051c1c50295025e36f8274812300e4080401f836a024c15180910146037407380e901d6007c06a81c50b0502461b182a3012602440e2809702fe02dc15383ab007502de1b182a302fe025c01c82c1057a077c1d580c526021b12048c2a30126024415d8e5305810246151817f06c6025c1d586c50d7600ec1ad8091187223aa049c363016e06d41518097035205fc0d680a30756024a0d6c2a3036a0d8c06a82c10dba0d5a0bfc2a9055e0b0205bc03904b61acc01c80b704ea4ca42d0939f04dd052e01c800e816f00e414a800e8127052c01d86dd012101ee359829e807300e41458363038618849b182811df64e7c05b85fd1f420e1419a800520aa3c84169822505723a747d8838b16d100e601c817f181206b40d88b690126188400f92fd00f506f61408358807300e415181b506c60a0443b81d706b2028c15d82010ded00e660481d316d206f412f81d103364ca433c836b00710706140827d0c423ad4175807b80f615ea0dec2810c42154c0e088950dee06f45b440d5836a0a8c161400b81aa002c13a932905a20324131873281ab4ca412f939f05ae09d42d082d1022a035409880b1099e355206ac1cd051619e413a839b03a21ac406a42d785a24ca413a85a104be4e7c994810123c2032216ac2550322326425d42d1902601f402ac05503f508de59885e9165d05ae4ae837502d5061e7bf85251f3905c611b81710aae061a0f0c1e10f4d020620c8080859f106493141a588520692165c43503490b2621381a4858f13fc0d242c58a42161a04ac54101290b0e2a180948583151404a42bf8a8e025215ec46301290aee2338094855f11a404a42ab8a6602520dcc1b9012906d60da80948553136404a42a789b60252151c54d01290a862a4809484fb0d8c13e429f8cf2223214ec61325750a6635a8336852b1a6c45841338266000458a42938be60692148c0a102550a1e59384f716590a161ba8b28850719bc1e8427f888e352c0d2403188a200c2137c26f17f109f6188850c800300049ea41678002059a13cc0011b990156000805482670004099427580022ec2137c001273909a60008e6284c7000490542618002372a12fc0011a41096e0008ce884ab000469542538002410a128c0011dc908ee0008c44846f000490342298002346a10ec0011bc108660008c70842f000467b4211800236a2107c0011981082e0008bfa841300046d74205800234d20ffc0011b6507ee0008a6e83f3000456441f5800229ea0f8c0011869079e0008c2483b7000465541d5800233320e9c001174d07460008bb4839b000448e41c7800230120dfc001181d06ce0008be0833b000460941918002357a0c7c0011b71061e0008de882e300046f741698002375a0aec0011a1105360008bd682870004689413f80022ad2095c001155d049e0008b4882470004573411580022dea088c0011819042e0008b948203000458040e180022a3a064c001163502ee0008b328167000456c40b180022e22057c00115a1027e00089d081270d4c86a4091a37e025203ac781063e024a033d1552226042a01ec5a9270623da018c43303490006000803124550006033803d00622e8c005930d000208fc04880310cee2cbc5d78b7722aa1ac40b84067807a00c45d18d39024500f6018869d162e2e8c597800f060e00c45ac80750d120a2c1b4806f0dda2ebc0338375273605ac0b485a9062e2d1411f82810c420afc09382c4806317c405780bb071a2d3c30980af007a027c018862106d202ec1458ac319861a2434f886310c221ac41b87b70f5a1f3c0588d0b038e224489d40b199861a244ee88ef012902be01e809f0cee186405889dd012a1acc05785f1016502c605780b10be21ad430c86770167485c0ce40b1967a02be30c83df0be20e2204fc38d03a90276176836e8137323467d4067a41e218487b809d10d501064e9809480731ac42ad831b10e2194c52840358cfa21c2005c6230a9e06ca004d09b212e14947e740078c220dac0058009000e35c4378825907aa166404a803500fa393c04a86b30976008201acae915d6295457a91c1101d002e0038e9107d1001e88a809b000e1a5c378800b04b200d404f8d71196200dc0128173210900d600380b080433d745908b591612292c5ad400b800e027c0d38d710162032401b80671a0d001e3c286970de2001c221826f0c22458422e81870399001e057807d00120bec003802102560692003d115001201f47ae92f11c9e1bc45268551034e15540058599006e4df401c8035268a025435982fb086e008408880070336036472791c10509008688a807d06661bc452692f10d9a15440d3800b0b3200dc9be8039006a15d40049345222a027c34b818f022a001c4d281bf004100e60049345222a01f4057815d027d002e03e8009034e15d42aa92f10aa21bc45269345222a027c0578599012a1a5c9d581730016010401c800715963c8c09f845303b614a4182882122ae0c5c52b40078de2293405787850bce01f40048599012a1acc2c486c70e1a370444d8e87034a09647278f5d0dc6001a020d11525e2002c0d3807d0f0a027c0b993ab0aa2)) (q (ReplayFast.packedGroup 6 0x404687c11d36069485085d9000a0b2c84c90b50b7a01e47508523200a017c4da8f1f23521c54201408d8146023404f8e9a811b000403780a3222a048400280a5200a023420a841301e6337401b817306450296051841501ca4b02046c7811e3e3914723808d022641c485a863d015902360518d970119028e85082c90bfe42ca04fc2cb22fa426204ec0cf00f3027403c8e9a813b05f40c18f9b1afa3dca03cc07902ea06040bd92151ee5026603783610d760d52049cb8b172e024c27b8ba8812700045d7809716fa2e2c1ef809925e62ecc04e86b3054235d441f87ab0cb61bc458e83170126075c7ac409d8002025c5be8baf01324bcc5d98b6f171502665c58235172d025e7488000812729c45c5861907be041a03ec6150c2632f2038c071170601bc1098b5080f7000403783610dd61a5c140862125ca286a038c001000e2e2c5878b8500de2d4409a8b2680df01f4000406b86c6188414082f301da0d6202acb5116a613dc5ab4039850e2ca201acf9f09d242e2019c7c520a627ac084402b89da2e4a011c235171d007e16387f6803329ac5ac82131745003e000807d0419002e078916e80030324058810b000213dc0e94001801e000469c800a801f0744358800105a2007c83f80ba8003413c00780190192008c00f80390c420954000812304a20a42000c0c9003e006401c8255016200040a2867d10e6203435c87ab12524d2c32f809f02b90006064867d003e006401c82550d721eac058814510e6203431089292046000432f83d501de0242000c7ab0072008c00084f70069006600c802303f5006606480b1003e0514083922721560f54019919f0f964ca40aa802b0032049a015c14d005609e2019c00b0c3e1acc09882bd031a124c05284bf0426066c5a18877001d00ae005802b001d008e05180c9003e00cc011816916a2000c0ea4023803e03240938033004602ec64c80550cfa000c16a819c80ab19f40ed819103661a3c03582050d1e01540628bda80d71ad433e801510ea2f6c3df87f90c4a381c13a826b0b52183c994845307be08e417440238066326409386b5019219f400f802303b60644347801517b61efc3128e071d7e09d2011c0331932049c064802300d601bc339820e80df0da4011830c80d70da400f82db00060c340c740338016049c064803316a207541b682db038e281c9944033a09e049c01984cf0192007c05d800b0c3e19f435a86b90f5621c48f688450f960db48e790f312ba027425d804d04d638f49e080968067032433e801f024e1ad435c87ab10e247b405d836d0532473c879895d221600cc9178e7a80ab1ad443891ed00aa4e9a008c2bd002101561358abe806b087421580b2805700e43768128803f184c99440018002045a005c00b0b1238ba005c1d3001618843768131003e1a6c88d85a911ae0c9c14184230375007e064801f04ea04c412f83090d6a042c34884d311a24ca2005c00f0056074c00f800b05a204c419e869b08ba446c2d4836b118a09ac0f0860e80571bbc00f8b150262002c88d88d706d608642aa81e709a63aec0cf92eb01c1007e00f8127022a097c01582e50146031c064826901760154359813103a6130c705402b81460bec015825f066a38e471b86b90f56032401a80ba80570bac1728252803f0a2c310801f0d6601bc0648361070a01ac2c4802b01b501ae310809326c6097c994811504ea1684064867d10b204cc03584c300f501be0ae825f03e219f400f93b31016050c267809916861bb40378071013f11949944099828607c433e801f02ba188499486b307be035442393bd04e901ee418870f0b6e2864324401f82621884093801f070a059a024c491045628c201cc09916d24c0401c82810c42223c9948361009203fc5f5823f00ba04b415986bb00761cc49b181b900f609d2024c09916d2337414080490ce223da04ccb6926021e2c7d04091831a0af4245407f9e3e3f4c0e48f7280ab319c35c87ab006b01544ae402b80fe319c994825f004600d415086b30d7200ac3e787ab03f20844105934b0032057201ac0231706000413083188057008c01a87d322ba202c04c802b01220a7c13a409983ea216c0e340918482091411f80230d721eac42c870f106200d48ae86bf005609d40358d750b5621b41ec8261015e027c1508e4901721e1c1398f8d028602640a980fe80571afc364832711ae4d8c2298555055600ac0a4814280ff319c994825f0046081403f8d53054208ec5a886b3099e462203fc205004604fc994825f098601fc0d98243014e008c11d8b5107be04dc693923080ff0814994802300fe195c35a8659042e08ec5a8936300d6355203fc205004604fc994825f024a2d42038c12b028a050a015c1490a5a067c05740238046154c12f402381620a8c01580c900fe319c01186c9012208cc0cd86b3024e42ac0a8813900e2227a03fc55105461acc633887122ba008c015807f0292114c23786c9064e1b24303859f12fa4ca203fc4c3170500ae2a98114804703742a882a30aa6008c0ff85570411008e30a86bf0aaa00ac372836b18ce154415186b30d920244366802300fe155c6a98b4304962c5203fc2a30d661b2404886cd043208a41258b5280471acc35c87ab10e247b407385571aa601fc01181bf051a442a073c21916a6044417782e081bb) (ReplayFast.packedGroup 6 0x1114007802503de021a012c023008a1114221800f0092001404180ff0036040401a8911004900d608080af014e427401a80bf00ee162c8518f9d09da34a204cc66911ed020e029805700460114222800f010619a406d88f70c460ab40d484830ba5020e31180850d7e28c424581af010618140d14083825e062a02bc023008a110c02b406f9ce6073c0c940578026114c33580850d7a394a022c0a701da24f4309803900aa038c037400f81d6003c074803f21a203b40098453011219a435e8606807f022433480e90d7a03ac13f938526fe08b4306400f80ae008c221824f046208b400786bd01c2004c229860c801f015c011824f045a1114221800f234e00fc97580450d921b342a78bea808b008c02b800f234e110c222859d007f093c116823100363fc41c184cb0516040401f80f501e604a404c8173008a06ac04380130246114c521809b1e32422c0418f96808b1b24304403f849e08c401f86c926ba004a01fc0850cd6093c116822f1fe208fc08081ab010e004c229803f14860114057809b024e424a022cc930089021e3118494808b006c2f380a70d6205cc0c9813902b616440db8b15174605b483f8044801f008c02b810f010e26c41a6859d001d008e07580230bfe03b2024c049270604940a080d7010a058451841419f460992092c12b0266366a024d38303d6035c04286bd0d82068402440eb81ae03ac051808501c2008a009c1010046048c0938141003605540928005059a42e485784af0b0a004c1018f9e824b0404092800b21710496092826682ab006c0808123024e18fc0a0d06f20e612bc12b8585003641dc834820305ba004c7c841278246139c103801a8247048c00d4125814603aa091d06d0c7e429a011c01b0b22008a053c101012500d60809095006a0492021c0431cee029a01dc67b0cfa00ea04dc09b0246330a060c197044d01de057812700ee2e3a011c023170501be0a08b1080ab01bc02a401980de0062003c06f018100060038000804301bc010409b80de026a06cc0d90001037e06f8000801b003400040a9815200020a9c2590001016e037805a808b01140004151a6ee00020a6c06f03ed005e0378016829701bc97e414993b600020a1c06f112504fe4648000826f01bc459413580de275a099c06f0f9904c63428000825b01bc5af412b80de48b2031c06f00c500a60378028825301bc66e412780de0852092c06f0651048e0378c8c824335c4000411f80de23d208ec06f18f5046e0378e64822f01bc1a2411580de325a088c06f1f61042e0378f5c821301bc679410780de2aca080d115000103ee037930081e34bcc00040ef8f0a0002076c6af000103ae3e0800081d3445c00040e78d4e0002072c6a500010386378800081bb1a8c00040db8d42000206bc699000103560378b20819701bc5ac40c980de23ca063c06f11d903160378b50817701bc5a740b980de30ea059c06f1a6502c60378a5c815f01bc1c840ad80de3542053c06f188d02960378d56814717e4000409f80de329a04ec06f05f502460378b56811b01bc5ad40898d5a0002042c6ab000102060378bba80ff01bc577407980de2cda03ac06f1ccd01c6037833280cb01bc45e4061823a3da202fc68f02d501760388a6280a301bc5a9404f960a0dd4025c06f1611010e037930f260d00ee0388a84804b187c048401f8542164a00dc079019e000400f9115012600ec2fc85e7003639cc7cd8043009635c402784e909da42c4850829b0886009481e8194809f01bc2fb8b5317262e441ba86250f3d012e000806f003e00ec2fc91150126006c7398f9b008624f4309804b214213b45a980e31621012e00f801b1ce600ec221819680872cbc5948b3109d213b43e1403b8002010c802801f1c8a391c35490b30d5e091c01d4043803639cc03c80cf049a09dc11e401b803642cc02190710c7a42d2021c00100de007c123801b00863f7c00286ad0cda42cc88a82fb054a48b485a91412472170c64b90908087000400f801b0d5e42cc88a82471c8a391c802803b846e01bc049893d0b6217a458c810316b5006e000806f003e44541238e450bce00ec802801b05f6035c7ae90710e5a184c177855915fd006e04e801b216a0004037905104f6007c88a809304da091c312828116322d6c5a38371118a424409c93230f661c640c9401b800209ac145803b003e091c00d800500861aac35e86c102ad010e000806f003e4454123866d121245045af90908037000400f809d222a024c01d900504463f4c03c806d009e1c543b780431d36021c222844300be42648508051076e0924389801b0fd23802021c043010100ee00f8079206a0e0c7f8824d0516017401d822d04564144002804b1d36013c38a82cf0806041478f82b120e1013e8fe8fac809701bc000801f206a3fc41c1805d007608ac002806d045a414410f824d03320a2c04e91151fa6021c2228443213242841db805f009602e43c382711e6d012e7e9801f013a021c02f82d300f2012c0278f1f1ee60ac40c490711f3613b406584a92169017e08f811b1f3602247b9405d803e02747e9808500ca01740308e9b21323c7c03f8f7301f60f3a00fc00100de023434c86ab0d7a1b0402f878100ea086c000806f011a017c34c86ab0d7a1b0403a900511920bec70b801f20e101d603a824c80bf))) (q (q (ReplayFast.packedGroup 6 0x1e8c3e580d30c720e7c052400580120124003823f01de054406b8681000a1544150801f0032019c3d090f722d23de401a401f800a004c0a8866d003e001a002c01301c200240248007047e03bc002802106c2072a010c1510d020064010400581c206ac0db83690706078c9f980050061008607080670f4243dc9a0916880331ac409080670f56034c08b4013849a001a004c00900262c540a880d7000e08fc0248b17230a2c62009c591009203bc00780430026393c02580190c8218f49638bda8033393c358910b0c2618d492a8c22802703bc0218e4f00921ac458b861313e240fc87b80150b1a2132007c007049a03bc019400780921ac4003800f002619e414985e90c2600640108b050d1e2b02010c00f0026001c0248679052617a430980190d6214fc0018883002a229436b401981aa023434780f1012200fc8d540138026032c024800f000e1ac4727823717563de434980211105004e0658049001e001c35885bd1c9e12ec72780490d622cbc58b8b8515fa017c081814515a600a4535400f809200bc00780070012012406286b1052617a4309811f01aa0234183815301e224a404880b113e241fc8ae81390026258c020400f800e01241ba823701ae054401c4009809e0122003c009000e054406b8049161e2c140258b191346220c41b8b170e0e025c5864009800e054406b80490cfa003c0048019005e168430986b1108a053a017c0cb06ea2cba00ccb3106ea0232007c00f012e001a007c00702a2048456980ef0cfa1a0406b80490d6201743e986b9108a2f6c8ab8883002a18949ac80d1020d001e0078037060e19f400c80490d1e001c07786b10076000c1a188710f6247b4310804523560cb4017802b0e12174413593a700f101161b5806b025900ee00c800700522b4a01bc019000e00dc0148ec2806f00dc7278b1500320124007868f01de46ac2aa802b015e04ea01bc019000e03bc1b5806b00850066024800f013a0064358803706ea011a01bc10b0102005c7ff40198fce19f400780490686000c8ab810b22a9003e02486b1001e027407b8fff026e184c2ea8b04801f012400a80ab000e1ac41b480290c4201f442a903f05d603fc007803701a9003e0078b14800f001c0248b2d14d22e0c58a81450d6241fc3098018800f017400380490076011452c800300a3184c49e4045816200ee10984f700a1001e003801705d603bc02486b1162e14fc4418ae901fe010c2c6884d002a1b6a003c03b00921ac4365804500a6001c09a404581de012435880b91d8601148854053809203bc01d86b100c6010c08e86132216012a024c0ef0125011e7278cb30095011698b8c5a807f1574028403d844202f201ac5631725005600a862516620354368803501ee027412680af025a2bac1778ff6806b035c01a8410806f028458f40158c4a1ac401b8cdf013e308c9b180f7179e332430b837d153e0d8c00a87ab24ae02da01bc03f01ae00f42f3829301ce058c01b403f8c4a2cc201ecb050c261ac401e80f70ba900f63688032806f189459885a9015100d606b80a3007a177a019cfa30c420d841408b6900ca1242017c4f100a100ae07f8b69096a0a040a586711925001603a8004804f0394002402581ba0012011c2a303ad00863208844803f1cc41fe82811fe207f459f401b80e20012009c6bf22d9003e2618c18801738445824009850a0142002c0eb014e001400480ed0bce025c01085f70d6207cc005800f15fe4af4598400f8fce393c2bc400b81c215542b1801e801300140538e4f004224f401c861300060a2458a4005801e002c7398009014e0404002938902de485409789bb019e3dd40968184800b004c007800b0012008c0248d0502ea0014036817303ca04ac0538101025a3a5c84a90690c56009c08291f5059d004e007800b1ce60d840de400f801639cc0048101025203ec72691cb015e022c8a0400b8182002607580490202002409581330226052c2fd800b001e006c009914d0cda0c3c04293850285006e00580090226008c09980eb257e110c074803f0285004e0028101025a3e5c9af802b2119003e0058009022604cc09585fb0202052c0248005051635f4739817303b2225c017811b209a3dbc78c80fd008e02d2005c0090226008c099812b0bf604040a5811101d6012405382b5056e002c0d3800f1afa245473981731eea0d6401b92e90026111484e84df170604248664013814e040407480f90d7e2e4c08a90790129003e011800902264484029812b0266044415a82b70016069c080814b0bf60124002828b001e02242218025121e006c0c9815b005e004a012c0230012003c04484430202044c8908053025604cc08882b5056e002c0d3814b0bf60124002828b1caa006c0378359002701dc2c58032801f00240958133022617ec04c400b8202002c16280e1027e0a8483240098012025c00480e1001e004c0f7859c80270384087805325d6030a004c023008a006c22284430202015c01280130246114c0419121021e014c061806f010e002448882a30581002622982bf0012061c2378034810f008c02280832242014c012810f018601bc221801308a635f414b86c90d7e174c0424083804601140128443003611140418d7d1ce6076444b859114d1020e00984531486048c888803589da2dca012c023008a) (ReplayFast.packedGroup 5 0x393c00380030216024c06a868f060e03143588007047e032c309892900122f6c0028007047e024c0658009016203140138625011a0064051802b03ae0f7c6cf8177015e42fa004c0090161000e00d8007000a000c0058b2f164e024c3588e4f0bce184c00a8bdb0ca21a2c0078aa68017024c3588e4f0bce0e7400a8b2f0c262152004c36b00d6047a001c0931c9e0dd418386b102ea179c25d80030c260024005800d109e452c31c83fe801b184c1ba8221001a18e44da839f0ef61f2c3b887a3049201344ae400d83da0dd434786d724aa220c442810d27c61e8c3d885670efe257402c874480170dd43128c7f1ef201b41108883110a1e8c3d8884312ba1d140268119049201cc3b7808f1d8100263098375060e278442688c1203e18e4441888500da08840f487a3108625740268119049201cc3b791b92352059404793e0800f002c0038093001201840058007012600241ba86b1000a179c5878b17230a0042004c04b018a001c04986b100160c1c00480211251002600380930d62002c004828b018e031400280270bce00a400c80cb07be347c0af801d10a220fc04687ab014643240bb81470c8a228c14e862d1e95001e0058005004e004c0258007016200a400680010122012c1478079029202ec06485e70012032c68f8851038100a602586b70c2a006400440078026001c010c6130195001e02581c3000e003632b800d0195004e000800b000a004c0148b15004200bc0038657001a2e8a017c613174500860008b15026205b40104029802600a4098802d002600a4098805d0016001418382130c16028c0a68a0314d500a6014805d005e13dc5b9402f8c2a084c52b80070cae0034535402d8426295a014c013001600140148013001600145868ad3004100a672780270bce18540108b0f003e1f4c41c815f162d00868e78027003f1acc01140138002393c04e80130cba2bea009c0d905de0934712400b8026002a00cc0b1036e02ea009c6b10cae024c582800d165d003e0078b308017002c5824011a2562c64007c0a302f1002e00285e715da2cba004c67d00fe09748aa400780ba19f435c802d0f5645540054005801e002433e8049000e08fc35880050d720a3c3d59155163d0016010800500120124003823f0c26185456a80130f42006403090f7016602b49a380108027184c0098021003e002403e809f0ce63252010c11f0091007e024811f000e0934003823f0012019c00c80490d62001433e87ab0d721e8487b80ef015e007c36b86350c7241f442493c2803f1a3c02d40198f4243dc0248f79003217d436b40198f4243dc0248f790d62002433e87ab0d72)) (q (ReplayFast.packedGroup 3 0x40068001000e1974121893c801b385c0034009800e08fc0028027001201745938369001a01ec3108dab1679003600f805c8013001c11f8005004e0034004807b002100260048005000e08fc0068001004e003c0098369036e2c9459d86211b55004e4388a5b14d629a430580a314da01a4532400f800e08fc03d4009800e08fc006800f048a0f7c18c8315027a01ec00280270012004635986b50046296a004c001000a179c1ef8007004e009442280df0b562a9c3d782ed0ca2168c0048e79007a13141954009965a0024598400f800224f2006c001028a42ac109807b1685002e001800100a90026051860a8007) (q (ReplayFast.packedGroup 2 0x2c0498b1700022c54587804b001a0f7c5868131005900360008b15161e182c0518b19019a01ec583400b80062c3c58b8005001a028c005400d9632013c312868b0c26393c5ed400b846a2c42004c0030096393c30b80170012024c4af8b0480132c3c00081591629000e001800100a2393c001800b0012) (ReplayFast.packedGroup 0 0x7047e0014001800915d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31130 : (runProg 6 (evenMask 217) (s31130,get4 s31130 0) p31130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h104 h106 h107 h114 h117 h119 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R Z7522 u28 28),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),(R Z4685 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,(R Z5270 u106 106),Z1779,Z1779⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6029,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z165 u20 20),Z3881,Z7712,(R Z165 u20 20)⟩,⟨(R u117 Z1058 117),(R Z4939 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,(R Z5402 u90 90),Z1957,Z1957⟩,⟨Z3018,Z6799,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5071 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 Z2248 44),(R Z5526 u114 114),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3322,Z6965,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z557 16),(R Z4367 u91 91),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1581,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1581,Z1581⟩,⟨(R Z2450 u107 107),(R (R Z5674 u107 107) u114 114),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3505,Z7182,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3737,(R Z7578 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1823 44),(R (R Z5320 u90 90) u91 91),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6273 u104 104),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4020,(R (R Z7749 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),(R Z4961 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),(R (R Z5434 u91 91) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3102,Z6856,Z3102,Z3102⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4183 u20 20) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1355,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1355,Z1355⟩,⟨Z2295,(R Z5560 u114 114),Z2295,Z2295⟩,⟨Z3372,(R Z6999 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z615,Z4469,Z615,Z615⟩,⟨Z1634,(R (R Z5171 u20 20) u84 84),Z1634,Z1634⟩,⟨(R u57 Z2509 57),Z5707,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z7258,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,Z7620,(R u1 Z37 1)⟩,⟨Z873,(R Z4812 u91 91),Z873,Z873⟩,⟨Z1848,(R Z5344 u90 90),Z1848,Z1848⟩,⟨(R u56 Z2891 56),(R Z6545 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z294,(R Z4084 u106 106),Z7776,Z294⟩,⟨Z1125,Z4995,Z1125,Z1125⟩,⟨(R u56 Z2042 56),(R Z5462 u91 91),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3203 126),Z6890,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z453,Z4227,Z453,Z453⟩,⟨Z1461,(R (R Z5107 u20 20) u84 84),Z1461,Z1461⟩,⟨(R Z2344 u125 125),(R Z5612 u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3420,(R Z7036 u119 119),Z3420,Z3420⟩⟩,⟨⟨Z651,(R (R Z4555 u106 106) u107 107),Z651,Z651⟩,⟨Z1680,(R Z5201 u90 90),Z1680,Z1680⟩,⟨Z2619,(R (R Z5760 u106 106) u107 107),Z2619,Z2619⟩,⟨Z3608,Z7337,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R Z7668 u104 104),(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4910 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u117 Z1903 117),(R (R Z5375 u90 90) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2948 57),(R (R Z6685 u104 104) u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7825 u104 104),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5042 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2161 u46 46),(R (R Z5497 u91 91) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z6916 u119 119),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z503,(R Z4283 u90 90),Z503,Z503⟩,⟨(R u126 Z1535 126),(R (R Z5127 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2412,(R Z5653 u106 106),Z2412,Z2412⟩,⟨Z3456,(R Z7063 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z703,(R Z4596 u107 107),Z703,Z703⟩,⟨Z1734,Z5245,Z1734,Z1734⟩,⟨(R Z2662 u119 119),(R Z5800 u107 107),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3644,(R Z7378 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R Z7529 u28 28),(R u1 Z7 1)⟩,⟨(R u16 Z762 16),Z4732,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1790,(R Z5278 u107 107),Z1790,Z1790⟩,⟨(R (R (R u117 Z2767 117) u119 119) u125 125),Z6079,(R (R (R u117 Z2767 117) u119 119) u125 125),(R (R (R u117 Z2767 117) u119 119) u125 125)⟩⟩,⟨⟨(R Z188 u84 84),Z3885,(R Z7722 u119 119),(R Z188 u84 84)⟩,⟨Z1070,(R Z4944 u90 90),Z1070,Z1070⟩,⟨Z1969,(R Z5410 u90 90),Z1969,Z1969⟩,⟨(R u57 Z3022 57),Z6812,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4160 u20 20) u84 84),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u57 Z1242 57),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2252 44),Z5540,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3327,Z6973,Z3327,Z3327⟩⟩,⟨⟨Z574,(R Z4384 u106 106),Z574,Z574⟩,⟨Z1589,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1589,Z1589⟩,⟨Z2454,Z5680,Z2454,Z2454⟩,⟨Z3522,(R Z7210 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,(R Z7590 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z830 1),(R (R Z4763 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u44 Z1827 44),(R Z5327 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2832 56),Z6377,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z268,(R (R Z4052 u20 20) u84 84),(R (R Z7754 u28 28) u104 104),Z268⟩,⟨Z1106,(R Z4970 u107 107),Z1106,Z1106⟩,⟨(R u7 Z1996 7),(R Z5438 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3119,(R Z6864 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4188 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1361,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1361,Z1361⟩,⟨(R Z2316 u46 46),Z5580,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3378,Z7006,Z3378,Z3378⟩⟩,⟨⟨Z625,(R Z4515 u106 106),Z625,Z625⟩,⟨Z1643,(R (R Z5177 u20 20) u84 84),Z1643,Z1643⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5715 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3569,(R Z7273 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,Z7636,(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R Z4853 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5352 u90 90),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6562 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z298,Z4092,Z7784,Z298⟩,⟨Z1129,Z5010,Z1129,Z1129⟩,⟨Z2052,(R (R (R Z5467 u91 91) u106 106) u114 114),Z2052,Z2052⟩,⟨(R u126 Z3207 126),Z6894,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z461,Z4248,Z461,Z461⟩,⟨(R Z1471 u30 30),(R (R Z5113 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2377 126),(R (R Z5619 u107 107) u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,Z7044,Z3427,Z3427⟩⟩,⟨⟨Z657,(R Z4563 u106 106),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5209 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2630,(R (R Z5768 u106 106) u114 114),Z2630,Z2630⟩,⟨Z3614,Z7347,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R Z7688 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z4914 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1914 117),(R (R Z5381 u90 90) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2955 121),Z6731,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4135 u20 20) u84 84),(R Z7846 u104 104),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2196 44),Z5510,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R Z3263 u119 119) u125 125),Z6921,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z519,(R Z4311 u90 90),Z519,Z519⟩,⟨(R u126 Z1546 126),(R (R Z5131 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2420,(R Z5657 u114 114),Z2420,Z2420⟩,⟨Z3471,Z7112,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4623,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5249 u107 107),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u56 Z2667 56),(R Z5816 u107 107),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3651,(R Z7390 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z7540,(R u1 Z13 1)⟩,⟨(R u16 Z773 16),(R (R Z4751 u20 20) u84 84),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1814,(R Z5301 u114 114),Z1814,Z1814⟩,⟨Z2772,Z6202,Z2772,Z2772⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z3978 u20 20) u84 84),(R (R Z7736 u28 28) u104 104),(R Z192 u84 84)⟩,⟨Z1080,(R Z4952 u91 91),Z1080,Z1080⟩,⟨(R Z1974 u104 104),(R (R Z5422 u91 91) u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3032 57),Z6832,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4166 u20 20) u84 84) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2256 44),(R Z5544 u106 106),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3339,(R Z6981 u119 119),Z3339,Z3339⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4419,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1601 u91 91),(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u44 (R u16 Z2472 16) 44),Z5686,(R u44 (R u16 Z2472 16) 44),(R u44 (R u16 Z2472 16) 44)⟩,⟨Z3530,(R Z7238 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R Z7595 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z4775 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R Z5333 u90 90),Z1831,Z1831⟩,⟨Z2843,Z6427,Z2843,Z2843⟩⟩,⟨⟨Z285,(R Z4060 u90 90),(R (R Z7760 u28 28) u104 104),Z285⟩,⟨Z1114,Z4978,Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R (R Z5444 u91 91) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6873 u119 119),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4199,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1439,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1439,Z1439⟩,⟨Z2321,Z5600,Z2321,Z2321⟩,⟨Z3385,Z7019,Z3385,Z3385⟩⟩,⟨⟨Z631,Z4524,Z631,Z631⟩,⟨(R Z1656 u80 80),(R (R Z5185 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2573,(R Z5732 u114 114),Z2573,Z2573⟩,⟨Z3575,Z7308,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R (R Z7647 u28 28) u104 104),(R u1 Z45 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4869 u107 107),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5356 u90 90),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u57 Z2939 57),(R Z6581 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4100 u114 114),(R Z7798 u104 104),(R u7 Z307 7)⟩,⟨(R u7 Z1139 7),(R Z5019 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),(R (R Z5473 u91 91) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3211,Z6899,Z3211,Z3211⟩⟩,⟨⟨Z477,(R Z4263 u90 90),Z477,Z477⟩,⟨Z1485,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1485,Z1485⟩,⟨(R u126 Z2390 126),(R Z5632 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,Z7054,Z3443,Z3443⟩⟩,⟨⟨Z686,(R Z4581 u106 106),Z686,Z686⟩,⟨(R u65 Z1703 65),(R Z5221 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R (R Z5777 u106 106) u114 114),Z2642,Z2642⟩,⟨Z3620,(R Z7356 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R (R Z7692 u28 28) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z4920 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1928,(R (R Z5388 u90 90) u107 107),Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z6741,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4139 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1202 56),(R (R Z5061 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2202,Z5514,Z2202,Z2202⟩,⟨(R u126 Z3302 126),Z6925,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4332 u91 91) u106 106),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1557,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1557,Z1557⟩,⟨Z2426,(R Z5664 u106 106),Z2426,Z2426⟩,⟨Z3489,(R Z7131 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z719 7),Z4644,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5256,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u56 Z2677 56),(R Z5855 u114 114),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3670,Z7495,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R Z7552 u104 104),(R u1 Z17 1)⟩,⟨(R u16 Z780 16),(R (R Z4755 u20 20) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1818,(R (R Z5316 u90 90) u91 91),Z1818,Z1818⟩,⟨(R u62 Z2789 62),Z6245,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4010 u106 106),(R (R Z7743 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z4957 u91 91) u107 107),Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z5429 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z6842 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4171 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2260 44),(R (R Z5553 u107 107) u114 114),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3353,(R Z6992 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4439,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1605 u91 91),(R (R Z5165 u20 20) u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2504 u80 80) u104 104),Z5692,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3545,(R Z7251 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,Z7612,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R (R Z4803 u91 91) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1836 44),(R Z5340 u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2882 56),(R Z6495 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z290,Z4071,(R (R Z7767 u28 28) u119 119),Z290⟩,⟨Z1119,Z4991,Z1119,Z1119⟩,⟨Z2035,(R Z5452 u91 91),Z2035,Z2035⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6885,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z440,(R Z4216 u106 106),Z440,Z440⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5103 u20 20) u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2334,(R (R Z5608 u106 106) u107 107),Z2334,Z2334⟩,⟨Z3412,Z7024,Z3412,Z3412⟩⟩,⟨⟨Z644,(R Z4532 u114 114),Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z5194 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2585,Z5752,Z2585,Z2585⟩,⟨Z3593,(R Z7322 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,Z7657,(R u65 Z65 65)⟩,⟨(R Z938 u20 20),(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1894 u53 53),(R (R Z5367 u90 90) u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2943 57),(R Z6653 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4122 u20 20) u84 84),(R Z7810 u104 104),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5027 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z5489 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3234 u64 64),Z6909,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4276 u90 90) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1497 u125 125),(R (R (R Z5121 u20 20) u84 84) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2403,(R Z5641 u114 114),Z2403,Z2403⟩,⟨Z3451,Z7059,Z3451,Z3451⟩⟩,⟨⟨(R Z699 u80 80),(R Z4591 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1718,Z5234,Z1718,Z1718⟩,⟨Z2649,(R (R Z5790 u107 107) u114 114),Z2649,Z2649⟩,⟨Z3635,(R Z7365 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3877,Z7698,Z141⟩,⟨Z1051,Z4932,Z1051,Z1051⟩,⟨(R Z1948 u46 46),(R Z5396 u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6757,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,(R (R Z4147 u20 20) u84 84),Z334,Z334⟩,⟨(R Z1229 u84 84),(R (R Z5065 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2244 44),Z5521,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3317,(R Z6931 u119 119),Z3317,Z3317⟩⟩,⟨⟨(R u44 Z550 44),(R Z4340 u91 91),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1569,(R (R Z5143 u20 20) u84 84),Z1569,Z1569⟩,⟨Z2441,(R Z5670 u106 106),Z2441,Z2441⟩,⟨Z3498,Z7139,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R Z4652 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1771,(R Z5262 u114 114),Z1771,Z1771⟩,⟨Z2700,Z6001,Z2700,Z2700⟩,⟨Z3675,Z7514,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R Z7525 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R Z4688 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1782,(R (R Z5271 u106 106) u114 114),Z1782,Z1782⟩,⟨(R u117 Z2755 117),Z6030,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R Z166 u20 20),Z3882,(R Z7713 u104 104),(R Z166 u20 20)⟩,⟨(R u117 Z1062 117),(R Z4940 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,(R (R Z5403 u90 90) u114 114),Z1959,Z1959⟩,⟨(R u57 Z3019 57),Z6800,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5072 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2249 44),Z5527,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3323,Z6968,Z3323,Z3323⟩⟩,⟨⟨(R u44 (R u16 Z559 16) 44),Z4371,(R u44 (R u16 Z559 16) 44),(R u44 (R u16 Z559 16) 44)⟩,⟨Z1582,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1582,Z1582⟩,⟨Z2451,(R Z5675 u107 107),Z2451,Z2451⟩,⟨Z3517,(R Z7183 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3738,Z7582,(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R Z4760 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1824,Z1824⟩,⟨(R u126 Z2818 126),Z6286,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4024,(R Z7751 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u30 30),(R Z4965 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),(R Z5435 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3106,(R Z6858 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4184 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1358,(R (R (R Z5090 u20 20) u84 84) u91 91),Z1358,Z1358⟩,⟨Z2308,Z5565,Z2308,Z2308⟩,⟨Z3373,Z7001,Z3373,Z3373⟩⟩,⟨⟨Z620,(R Z4478 u107 107),Z620,Z620⟩,⟨Z1637,(R (R (R Z5172 u20 20) u84 84) u114 114),Z1637,Z1637⟩,⟨(R u57 Z2515 57),(R (R Z5708 u106 106) u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3564,Z7259,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R Z7622 u119 119),(R u1 Z38 1)⟩,⟨Z882,(R Z4839 u106 106),Z882,Z882⟩,⟨Z1854,(R (R Z5346 u90 90) u114 114),Z1854,Z1854⟩,⟨(R u56 Z2897 56),(R Z6547 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z295,(R Z4087 u107 107),(R Z7777 u104 104),Z295⟩,⟨Z1126,(R Z4996 u114 114),Z1126,Z1126⟩,⟨(R u56 Z2044 56),(R Z5463 u91 91),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3204 126),(R Z6891 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z456,Z4228,Z456,Z456⟩,⟨Z1464,(R (R Z5108 u20 20) u84 84),Z1464,Z1464⟩,⟨(R Z2345 u125 125),(R Z5615 u106 106),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,Z7037,Z3422,Z3422⟩⟩,⟨⟨Z652,(R (R Z4556 u106 106) u107 107),Z652,Z652⟩,⟨(R u65 Z1689 65),(R (R Z5202 u90 90) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,(R (R Z5762 u106 106) u114 114),Z2620,Z2620⟩,⟨Z3609,(R Z7338 u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R Z7673 u104 104),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1905 117),(R (R (R Z5376 u90 90) u106 106) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2949 121),Z6713,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4130 u20 20) u84 84) u91 91),Z7830,(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5045 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2191 44),(R (R Z5498 u91 91) u114 114),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3259 u119 119) u125 125),Z6918,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z514,(R Z4284 u90 90),Z514,Z514⟩,⟨(R u126 Z1536 126),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2413,(R Z5654 u107 107),Z2413,Z2413⟩,⟨Z3458,Z7089,Z3458,Z3458⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4599 u107 107) u114 114),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1735,Z5246,Z1735,Z1735⟩,⟨(R Z2664 u119 119),(R Z5801 u107 107),(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3645,(R Z7383 u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R (R Z7530 u28 28) u119 119),(R u1 Z9 1)⟩,⟨(R u16 Z769 16),(R (R Z4733 u20 20) u84 84),(R u16 Z769 16),(R u16 Z769 16)⟩,⟨Z1791,(R (R Z5279 u107 107) u114 114),Z1791,Z1791⟩,⟨(R (R (R u117 Z2769 117) u119 119) u125 125),(R Z6083 u104 104),(R (R (R u117 Z2769 117) u119 119) u125 125),(R (R (R u117 Z2769 117) u119 119) u125 125)⟩⟩,⟨⟨Z189,Z3886,(R Z7733 u28 28),Z189⟩,⟨Z1076,(R (R Z4946 u90 90) u114 114),Z1076,Z1076⟩,⟨(R Z1971 u104 104),(R Z5418 u91 91),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3029 57),(R Z6813 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4162 u20 20) u84 84),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u57 Z1245 57),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2253 44),Z5541,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3328,Z6974,Z3328,Z3328⟩⟩,⟨⟨Z575,(R Z4387 u107 107),Z575,Z575⟩,⟨Z1594,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1594,Z1594⟩,⟨(R u44 Z2459 44),(R Z5681 u114 114),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3524,(R Z7217 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3753,(R Z7591 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R Z4766 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,(R (R Z5330 u90 90) u106 106),Z1828,Z1828⟩,⟨(R u56 Z2833 56),Z6379,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z269,Z4055,(R Z7756 u28 28),Z269⟩,⟨Z1108,Z4971,Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5441 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u108 108),Z6867,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4191 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5094 u20 20) u84 84) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2318 u46 46),Z5586,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3380,Z7010,Z3380,Z3380⟩⟩,⟨⟨Z626,(R Z4516 u106 106),Z626,Z626⟩,⟨Z1650,(R (R (R Z5178 u20 20) u84 84) u114 114),Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R Z5718 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R Z7278 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,Z7637,(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4859 u106 106) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1867 u104 104),(R (R Z5353 u90 90) u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2936 57),Z6577,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4095,Z7785,(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R (R Z5012 u106 106) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R (R Z5468 u91 91) u106 106),Z2083,Z2083⟩,⟨(R u126 Z3208 126),Z6895,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z462,Z4251,Z462,Z462⟩,⟨(R Z1472 u30 30),(R (R Z5114 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2382 126),(R Z5624 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z7046,Z3428,Z3428⟩⟩,⟨⟨(R u16 Z663 16),(R Z4564 u106 106),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u65 Z1698 65),(R (R Z5212 u91 91) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z5772 u106 106),Z2632,Z2632⟩,⟨Z3615,(R Z7348 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R Z7689 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R (R Z4915 u20 20) u84 84) u114 114),Z1023,Z1023⟩,⟨Z1919,(R (R Z5382 u90 90) u107 107),Z1919,Z1919⟩,⟨(R u121 Z2956 121),Z6732,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4136 u20 20) u84 84),(R Z7852 u119 119),(R u71 Z326 71)⟩,⟨Z1182,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1182,Z1182⟩,⟨(R u44 Z2197 44),(R Z5511 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u126 Z3291 126),(R Z6922 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4315 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1553,(R (R (R Z5132 u20 20) u84 84) u114 114),Z1553,Z1553⟩,⟨Z2422,Z5658,Z2422,Z2422⟩,⟨Z3472,(R Z7118 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4624,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1760 u106 106),Z5250,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2668,(R Z5823 u114 114),Z2668,Z2668⟩,⟨Z3661,(R (R Z7391 u104 104) u119 119),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R Z7541 u104 104),(R u1 Z14 1)⟩,⟨(R u16 Z774 16),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R Z1815 u107 107),Z5312,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6209,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z194,(R (R Z3980 u20 20) u84 84),(R Z7738 u28 28),Z194⟩,⟨Z1082,(R Z4953 u91 91),Z1082,Z1082⟩,⟨Z1975,(R Z5424 u91 91),Z1975,Z1975⟩,⟨(R u57 Z3033 57),Z6833,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4167 u20 20) u84 84) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 Z2257 44),(R Z5549 u106 106),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3341,(R Z6982 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4427,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1602 u91 91),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5687 u114 114),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3531,Z7242,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R (R Z7596 u28 28) u119 119),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z4789 u90 90) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1832 44),(R Z5335 u90 90),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2851 u53 53),Z6469,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z287,(R Z4061 u91 91),(R (R Z7761 u28 28) u104 104),Z287⟩,⟨Z1115,Z4986,Z1115,Z1115⟩,⟨(R (R Z2024 u104 104) u119 119),(R (R Z5445 u91 91) u107 107),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6875 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4203,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5100 u20 20) u84 84) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2323,(R Z5602 u114 114),Z2323,Z2323⟩,⟨Z3386,Z7020,Z3386,Z3386⟩⟩,⟨⟨Z632,Z4527,Z632,Z632⟩,⟨(R Z1658 u80 80),(R (R Z5186 u20 20) u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2576,Z5736,Z2576,Z2576⟩,⟨Z3579,Z7309,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R Z7649 u28 28),(R u65 Z62 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4870 u107 107) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1871,(R (R Z5357 u90 90) u114 114),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6594,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4116,Z7801,(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z5021 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,(R Z6900 u119 119),Z3231,Z3231⟩⟩,⟨⟨(R Z487 u90 90),(R Z4267 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1487,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1487,Z1487⟩,⟨(R u126 Z2394 126),Z5636,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,Z7055,Z3445,Z3445⟩⟩,⟨⟨Z687,(R Z4584 u106 106),Z687,Z687⟩,⟨(R u65 Z1704 65),Z5222,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,(R (R Z5778 u106 106) u114 114),Z2643,Z2643⟩,⟨Z3627,(R (R Z7357 u28 28) u104 104),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R Z7694 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4922 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,(R (R Z5389 u90 90) u107 107),Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6742,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4140 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),(R (R Z5062 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2207,(R Z5515 u114 114),Z2207,Z2207⟩,⟨(R u126 Z3303 126),Z6926,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4335 u91 91) u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1558,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1558,Z1558⟩,⟨Z2430,(R Z5665 u106 106),Z2430,Z2430⟩,⟨Z3491,(R (R Z7132 u28 28) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z720 7),Z4647,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5258 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u56 Z2678 56),(R Z5856 u114 114),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3671,Z7506,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R Z7556 u119 119),(R u1 Z18 1)⟩,⟨(R u16 Z782 16),(R (R Z4756 u20 20) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1819,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1819,Z1819⟩,⟨(R u62 Z2790 62),Z6247,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4012 u106 106),(R Z7745 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1092,(R Z4958 u91 91),Z1092,Z1092⟩,⟨(R u7 Z1984 7),(R Z5430 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3055 121),(R (R Z6843 u28 28) u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4172 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2264 44),(R Z5557 u107 107),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3355,(R Z6993 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z599,Z4443,Z599,Z599⟩,⟨Z1606,(R (R (R Z5166 u20 20) u84 84) u114 114),Z1606,Z1606⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R Z5693 u114 114),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨Z3546,(R (R Z7252 u28 28) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R Z7613 u104 104),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R (R Z4804 u91 91) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1837,(R Z5341 u90 90),Z1837,Z1837⟩,⟨(R u56 Z2884 56),Z6509,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z291,Z4079,(R (R Z7768 u28 28) u119 119),Z291⟩,⟨Z1121,(R Z4992 u106 106),Z1121,Z1121⟩,⟨(R u56 Z2036 56),(R Z5457 u91 91),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3200 126),Z6887,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z446,(R Z4219 u107 107),Z446,Z446⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5104 u20 20) u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2336,(R Z5609 u106 106),Z2336,Z2336⟩,⟨Z3413,(R Z7026 u119 119),Z3413,Z3413⟩⟩,⟨⟨Z646,Z4548,Z646,Z646⟩,⟨(R u1 Z1672 1),(R Z5195 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2586,(R (R Z5754 u106 106) u107 107),Z2586,Z2586⟩,⟨Z3594,Z7326,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,Z7661,(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R Z4907 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1895 u53 53),(R Z5372 u90 90),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2944 57),(R Z6655 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4123 u20 20) u84 84),Z7815,(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5030 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z5492 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3235 u64 64),Z6911,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4279 u90 90) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1498 u125 125),(R (R Z5122 u20 20) u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2404,(R Z5642 u114 114),Z2404,Z2404⟩,⟨Z3452,Z7060,Z3452,Z3452⟩⟩,⟨⟨(R Z700 u80 80),(R Z4592 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1720,Z5235,Z1720,Z1720⟩,⟨Z2659,(R Z5794 u107 107),Z2659,Z2659⟩,⟨Z3637,Z7371,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3878,Z7699,(R Z162 u20 20)⟩,⟨(R u117 Z1053 117),Z4935,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1949 u46 46),(R (R Z5397 u90 90) u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6758,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5066 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2245 44),(R Z5522 u106 106),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3318,Z6953,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z551 16),(R Z4343 u91 91),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1571,(R (R Z5146 u20 20) u84 84),Z1571,Z1571⟩,⟨Z2443,(R Z5671 u106 106),Z2443,Z2443⟩,⟨Z3500,(R Z7158 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),Z4668,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,Z5266,Z1773,Z1773⟩,⟨(R (R Z2713 u114 114) u120 120),Z6005,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3677,Z7516,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R (R Z7526 u28 28) u104 104),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R Z4691 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,(R Z5275 u106 106),Z1787,Z1787⟩,⟨(R u117 Z2764 117),Z6031,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z182,Z3883,(R Z7717 u119 119),Z182⟩,⟨(R u117 Z1064 117),(R (R Z4942 u90 90) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1960,(R (R Z5406 u90 90) u114 114),Z1960,Z1960⟩,⟨(R u57 Z3020 57),(R Z6808 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4158 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1235,Z1235⟩,⟨(R u44 Z2250 44),Z5530,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3325,Z6969,Z3325,Z3325⟩⟩,⟨⟨(R u44 Z561 44),Z4379,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1583,(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114),Z1583,Z1583⟩,⟨(R Z2452 u107 107),(R Z5678 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3519,Z7207,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3739,(R Z7588 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R (R Z4761 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R (R Z5325 u90 90) u91 91),Z1825,Z1825⟩,⟨(R u56 Z2830 56),Z6359,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z247,Z4042,(R Z7752 u28 28),Z247⟩,⟨Z1103,Z4966,Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5436 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3115,Z6861,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4186 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1359,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1359,Z1359⟩,⟨Z2310,Z5571,Z2310,Z2310⟩,⟨Z3375,Z7002,Z3375,Z3375⟩⟩,⟨⟨Z621,Z4486,Z621,Z621⟩,⟨Z1639,(R (R Z5173 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u57 Z2521 57),(R Z5710 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3566,Z7262,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,Z7630,(R u1 Z39 1)⟩,⟨Z884,(R Z4840 u107 107),Z884,Z884⟩,⟨Z1860,(R Z5350 u90 90),Z1860,Z1860⟩,⟨(R (R u56 Z2899 56) u64 64),(R (R Z6549 u28 28) u104 104),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z296,(R Z4088 u107 107),Z7779,Z296⟩,⟨Z1127,Z4997,Z1127,Z1127⟩,⟨(R u56 Z2046 56),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3205 126),Z6892,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z459,(R Z4231 u114 114),Z459,Z459⟩,⟨(R Z1469 u30 30),(R (R (R Z5109 u20 20) u84 84) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2346 u125 125),(R Z5616 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,Z7041,Z3424,Z3424⟩⟩,⟨⟨(R u16 Z653 16),(R Z4559 u106 106),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u65 Z1692 65),(R Z5207 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R Z5763 u106 106),Z2623,Z2623⟩,⟨Z3610,Z7340,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,Z7675,(R u65 Z71 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u117 Z1909 117),(R (R Z5377 u90 90) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2951 121),Z6715,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7831 u119 119),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5046 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2193 44),(R Z5502 u91 91),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3260 u125 125),Z6919,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z515,(R Z4288 u90 90),Z515,Z515⟩,⟨(R u126 Z1541 126),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z5655,Z2415,Z2415⟩,⟨Z3469,(R Z7097 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z705,(R Z4619 u107 107),Z705,Z705⟩,⟨Z1738,Z5247,Z1738,Z1738⟩,⟨(R Z2665 u119 119),(R (R Z5802 u107 107) u114 114),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3647,Z7386,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3713,Z7533,(R u1 Z11 1)⟩,⟨(R u16 Z770 16),(R Z4741 u106 106),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1797,(R Z5283 u107 107),Z1797,Z1797⟩,⟨(R (R u117 Z2770 117) u125 125),Z6103,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z190 u84 84),Z3923,(R Z7734 u28 28),(R Z190 u84 84)⟩,⟨Z1077,(R Z4947 u90 90),Z1077,Z1077⟩,⟨(R Z1972 u104 104),(R Z5420 u91 91),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3030 57),Z6823,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4163 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2254 44),(R (R Z5542 u106 106) u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3333,Z6976,Z3333,Z3333⟩⟩,⟨⟨Z580,Z4391,Z580,Z580⟩,⟨Z1595,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1595,Z1595⟩,⟨(R u44 (R u16 Z2461 16) 44),Z5682,(R u44 (R u16 Z2461 16) 44),(R u44 (R u16 Z2461 16) 44)⟩,⟨Z3527,Z7221,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R (R Z7592 u28 28) u104 104),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R Z4767 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1829 44),(R (R Z5331 u90 90) u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2834 56),(R Z6410 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z270,Z4056,(R Z7757 u28 28),Z270⟩,⟨Z1110,Z4972,Z1110,Z1110⟩,⟨(R u71 Z2016 71),(R Z5442 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3121 u108 108),(R Z6869 u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4192 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2319 u46 46),Z5590,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3382,Z7016,Z3382,Z3382⟩⟩,⟨⟨Z628,(R Z4519 u107 107),Z628,Z628⟩,⟨Z1654,(R (R (R Z5181 u20 20) u84 84) u114 114),Z1654,Z1654⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5719 u107 107) u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3572,(R Z7282 u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R Z7643 u28 28),(R u1 Z43 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4861 u106 106),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1868 u108 108),(R (R Z5354 u90 90) u107 107),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2937 57),Z6578,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4096,(R Z7788 u104 104),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5013 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R (R Z5471 u91 91) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),(R Z6896 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z464,(R (R Z4255 u90 90) u91 91),Z464,Z464⟩,⟨Z1475,(R (R Z5115 u20 20) u84 84),Z1475,Z1475⟩,⟨(R u126 Z2384 126),(R Z5626 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,Z7047,Z3430,Z3430⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4567 u106 106) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5214 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z5773 u106 106),Z2634,Z2634⟩,⟨Z3616,Z7350,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R Z7690 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R (R Z4916 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1924,(R (R Z5383 u90 90) u107 107),Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R Z6738 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4137 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1191 56),(R (R Z5059 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 Z2198 44),(R Z5512 u107 107),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3293 126),Z6923,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4319 u91 91),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1554,(R (R Z5136 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2423,Z5661,Z2423,Z2423⟩,⟨Z3475,Z7122,Z3475,Z3475⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4627 u114 114),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1761 u114 114),(R Z5252 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2671 56),(R Z5826 u114 114),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3663,(R Z7396 u119 119),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3726,Z7546,(R u1 Z15 1)⟩,⟨(R u16 Z777 16),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R Z1816 u107 107),(R (R Z5313 u90 90) u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6213 u104 104),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3988 u90 90),(R (R Z7740 u28 28) u119 119),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1083,(R Z4955 u91 91),Z1083,Z1083⟩,⟨(R Z1976 u104 104),(R (R Z5425 u91 91) u114 114),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3034 57),(R Z6834 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z4168 u20 20) u84 84) u114 114),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1296,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1296,Z1296⟩,⟨(R u44 Z2258 44),(R Z5550 u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3351,Z6986,Z3351,Z3351⟩⟩,⟨⟨(R Z596 u108 108),(R Z4431 u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1603,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1603,Z1603⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),Z5688,(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨Z3533,(R Z7247 u119 119),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,Z7599,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R Z4790 u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1833 44),(R Z5338 u90 90),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2879 56),Z6471,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z288,(R Z4063 u91 91),(R (R (R Z7762 u28 28) u104 104) u119 119),Z288⟩,⟨Z1116,Z4989,Z1116,Z1116⟩,⟨Z2032,(R Z5447 u91 91),Z2032,Z2032⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6876 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4211,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5101 u20 20) u84 84) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2330,Z5606,Z2330,Z2330⟩,⟨Z3388,(R Z7021 u119 119),Z3388,Z3388⟩⟩,⟨⟨Z635,Z4528,Z635,Z635⟩,⟨Z1659,(R (R Z5192 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2581,(R Z5738 u114 114),Z2581,Z2581⟩,⟨Z3589,Z7314,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7650 u28 28),(R u65 Z63 65)⟩,⟨Z917,(R (R Z4904 u20 20) u84 84),Z917,Z917⟩,⟨Z1873,(R Z5358 u90 90),Z1873,Z1873⟩,⟨(R u57 Z2941 57),(R Z6610 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4119,(R Z7803 u104 104),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R Z5022 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),(R (R Z5480 u91 91) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3232 u64 64),Z6901,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4271 u90 90),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1495 u125 125),(R (R Z5119 u20 20) u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2401,Z5637,Z2401,Z2401⟩,⟨Z3446,Z7056,Z3446,Z3446⟩⟩,⟨⟨Z695,(R Z4587 u106 106),Z695,Z695⟩,⟨Z1712,Z5227,Z1712,Z1712⟩,⟨Z2647,(R Z5781 u106 106),Z2647,Z2647⟩,⟨Z3632,(R Z7359 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R Z7695 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1047 u53 53),Z4929,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1937,(R Z5390 u90 90),Z1937,Z1937⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6754 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4142 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1210,Z1210⟩,⟨Z2215,Z5516,Z2215,Z2215⟩,⟨(R u126 Z3306 126),(R Z6927 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z546,(R (R Z4336 u91 91) u107 107),Z546,Z546⟩,⟨Z1560,(R (R Z5140 u20 20) u84 84),Z1560,Z1560⟩,⟨Z2435,(R (R Z5666 u106 106) u114 114),Z2435,Z2435⟩,⟨Z3493,(R Z7134 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z722 7),Z4648,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z5259 u107 107),Z1765,Z1765⟩,⟨Z2680,(R Z5915 u28 28),Z2680,Z2680⟩,⟨Z3672,(R Z7512 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7568 u28 28),(R u65 Z19 65)⟩,⟨(R u16 Z783 16),(R (R Z4757 u20 20) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u44 Z1820 44),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 Z2792 62),Z6269,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4014 u107 107),(R (R Z7747 u28 28) u119 119),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4959 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1986 7),(R Z5432 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z6846 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4181 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5087 u20 20) u84 84) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2267 44),(R Z5558 u107 107),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3357,(R Z6995 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z602,(R Z4447 u114 114),Z602,Z602⟩,⟨(R u16 Z1614 16),(R (R Z5167 u20 20) u84 84),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),(R Z5696 u114 114),(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,⟨Z3547,(R Z7254 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z7615,Z35⟩,⟨Z859,(R Z4806 u91 91),Z859,Z859⟩,⟨(R u44 Z1838 44),(R (R Z5342 u90 90) u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2885 56),Z6511,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z292,Z4080,Z7770,Z292⟩,⟨Z1123,(R Z4993 u107 107),Z1123,Z1123⟩,⟨(R u56 Z2038 56),(R (R Z5458 u91 91) u114 114),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3201 126),Z6888,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z450,(R Z4220 u107 107),Z450,Z450⟩,⟨Z1447,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1447,Z1447⟩,⟨Z2339,(R Z5610 u106 106),Z2339,Z2339⟩,⟨Z3415,(R Z7028 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z647,Z4551,Z647,Z647⟩,⟨(R u1 Z1674 1),(R (R Z5198 u90 90) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,(R (R (R Z5755 u106 106) u107 107) u114 114),Z2613,Z2613⟩,⟨Z3595,Z7332,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,Z7665,(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R (R Z4908 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1897 u53 53),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2946 57),(R Z6677 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7817 u119 119),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5035,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5493 u91 91),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3247,(R Z6912 u104 104),Z3247,Z3247⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4280 u90 90) u107 107),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1499 u125 125),(R (R Z5125 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2407,Z5646,Z2407,Z2407⟩,⟨Z3454,Z7061,Z3454,Z3454⟩⟩,⟨⟨(R Z701 u80 80),(R Z4594 u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1726,(R Z5241 u114 114),Z1726,Z1726⟩,⟨(R Z2660 u119 119),(R (R Z5796 u107 107) u114 114),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3641,Z7375,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z163,Z3879,Z7703,Z163⟩,⟨Z1054,Z4936,Z1054,Z1054⟩,⟨(R Z1950 u46 46),(R Z5398 u90 90),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6759 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5067 u20 20) u84 84) u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2246 44),(R Z5523 u107 107),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3319,(R Z6961 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u44 (R u16 Z553 16) 44),(R Z4344 u91 91),(R u44 (R u16 Z553 16) 44),(R u44 (R u16 Z553 16) 44)⟩,⟨Z1574,(R (R Z5147 u20 20) u84 84),Z1574,Z1574⟩,⟨(R Z2448 u107 107),(R Z5672 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3501,(R Z7162 u119 119),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),Z4671,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1776,(R (R Z5268 u106 106) u107 107),Z1776,Z1776⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6006,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3679,(R Z7517 u104 104),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R Z7528 u28 28),(R u1 Z6 1)⟩,⟨(R Z754 u80 80),Z4704,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1788,(R Z5276 u106 106),Z1788,Z1788⟩,⟨(R (R (R u117 Z2766 117) u119 119) u125 125),Z6077,(R (R (R u117 Z2766 117) u119 119) u125 125),(R (R (R u117 Z2766 117) u119 119) u125 125)⟩⟩,⟨⟨Z185,Z3884,(R Z7718 u104 104),Z185⟩,⟨(R u117 Z1067 117),(R (R Z4943 u90 90) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R (R Z5407 u90 90) u114 114),Z1968,Z1968⟩,⟨(R u57 Z3021 57),Z6811,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4159 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2251 44),Z5534,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3326,(R Z6970 u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u44 (R u16 Z564 16) 44),(R Z4383 u106 106),(R u44 (R u16 Z564 16) 44),(R u44 (R u16 Z564 16) 44)⟩,⟨Z1588,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1588,Z1588⟩,⟨(R Z2453 u107 107),(R Z5679 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3521,Z7209,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3741,(R Z7589 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z828 1),(R (R (R Z4762 u20 20) u84 84) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u44 Z1826 44),(R (R Z5326 u90 90) u91 91),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2831 56),(R Z6363 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z267,(R (R Z4051 u20 20) u84 84),(R (R Z7753 u28 28) u119 119),Z267⟩,⟨Z1105,Z4967,Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R (R Z5437 u91 91) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3118 u108 108),Z6863,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4187 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1360,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z1360,Z1360⟩,⟨Z2313,(R Z5576 u114 114),Z2313,Z2313⟩,⟨Z3376,Z7003,Z3376,Z3376⟩⟩,⟨⟨Z623,Z4487,Z623,Z623⟩,⟨Z1641,(R (R Z5176 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u57 Z2522 57),(R (R Z5711 u106 106) u114 114),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3568,Z7265,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R Z7631 u119 119),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),Z4842,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5351 u90 90),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6551 u28 28) u104 104),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z297,Z4091,(R Z7782 u104 104),Z297⟩,⟨Z1128,Z5000,Z1128,Z1128⟩,⟨(R u56 Z2047 56),(R (R Z5465 u91 91) u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3206 126),Z6893,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z460,Z4247,Z460,Z460⟩,⟨(R Z1470 u30 30),(R (R Z5110 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u125 125),(R Z5618 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,(R Z7043 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u16 Z654 16),(R Z4560 u106 106),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u65 Z1694 65),(R Z5208 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,(R Z5766 u106 106),Z2629,Z2629⟩,⟨Z3613,(R Z7342 u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7677 u119 119),Z88⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4913 u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u117 Z1911 117),(R (R Z5380 u90 90) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2952 121),Z6725,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z7834 u104 104),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z5056,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2194 44),(R Z5508 u91 91),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3261 u119 119) u125 125),Z6920,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z518,(R (R Z4291 u90 90) u114 114),Z518,Z518⟩,⟨(R u126 Z1542 126),(R (R Z5130 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2418,Z5656,Z2418,Z2418⟩,⟨Z3470,Z7101,Z3470,Z3470⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4620 u107 107),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1739,(R Z5248 u106 106),Z1739,Z1739⟩,⟨Z2666,(R (R Z5806 u107 107) u114 114),Z2666,Z2666⟩,⟨Z3649,(R Z7389 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,Z7539,(R u1 Z12 1)⟩,⟨(R u16 Z771 16),(R Z4742 u107 107),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R Z1813 u107 107),Z5296,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z6145,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R Z191 u84 84),Z3976,(R Z7735 u28 28),(R Z191 u84 84)⟩,⟨Z1079,(R Z4950 u90 90),Z1079,Z1079⟩,⟨(R Z1973 u104 104),(R (R Z5421 u91 91) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3031 57),(R Z6829 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4164 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2255 44),(R Z5543 u106 106),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3335,Z6979,Z3335,Z3335⟩⟩,⟨⟨Z586,(R Z4399 u114 114),Z586,Z586⟩,⟨(R Z1600 u91 91),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u16 Z2463 16),Z5685,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3528,Z7232,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7594 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4774 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,(R Z5332 u90 90),Z1830,Z1830⟩,⟨Z2842,Z6425,Z2842,Z2842⟩⟩,⟨⟨Z271,(R Z4059 u90 90),(R (R Z7758 u28 28) u119 119),Z271⟩,⟨Z1112,Z4977,Z1112,Z1112⟩,⟨(R u71 Z2018 71),(R Z5443 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3123 u108 108),Z6871,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4195 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5096 u20 20) u84 84) u91 91) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2320 u46 46),(R Z5592 u114 114),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3384,(R Z7017 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z629,Z4523,Z629,Z629⟩,⟨(R Z1655 u80 80),(R (R (R Z5182 u20 20) u84 84) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5723 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3574,(R Z7284 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R Z7646 u28 28),(R u1 Z44 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4862 u106 106) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5355 u90 90),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u57 Z2938 57),Z6579,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4099 u114 114),Z7794,(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5014 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R (R Z5472 u91 91) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6898,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z467,(R Z4259 u90 90),Z467,Z467⟩,⟨Z1484,(R (R Z5116 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u126 Z2388 126),Z5627,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,(R Z7048 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z683,(R (R Z4568 u106 106) u114 114),Z683,Z683⟩,⟨(R u65 Z1701 65),(R (R Z5216 u91 91) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,(R (R Z5774 u106 106) u114 114),Z2635,Z2635⟩,⟨Z3619,(R Z7354 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R Z7691 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1028,(R (R Z4919 u20 20) u84 84),Z1028,Z1028⟩,⟨Z1925,(R (R Z5385 u90 90) u107 107),Z1925,Z1925⟩,⟨(R u121 Z2961 121),Z6739,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4138 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1197 56),(R (R Z5060 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2200,Z5513,Z2200,Z2200⟩,⟨(R u126 Z3294 126),Z6924,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4331 u91 91) u106 106),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1555,(R (R Z5137 u20 20) u84 84),Z1555,Z1555⟩,⟨Z2425,(R (R Z5663 u106 106) u107 107),Z2425,Z2425⟩,⟨Z3488,(R Z7128 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z716 7),(R Z4628 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5253,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u56 Z2672 56),Z5852,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3665,(R Z7491 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R Z7547 u104 104),(R u1 Z16 1)⟩,⟨(R u16 Z779 16),(R (R Z4754 u20 20) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1817 u107 107),(R (R Z5314 u90 90) u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6226,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3992 u91 91),(R Z7742 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1086,(R (R Z4956 u91 91) u106 106),Z1086,Z1086⟩,⟨Z1977,(R Z5426 u91 91),Z1977,Z1977⟩,⟨(R u121 Z3045 121),(R Z6839 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z387,(R (R Z4170 u20 20) u84 84),Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2259 44),(R Z5552 u107 107),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3352,Z6989,Z3352,Z3352⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4435 u107 107),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1604 u91 91),(R (R (R Z5164 u20 20) u84 84) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2503 u80 80) u108 108),Z5691,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3534,(R Z7248 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,Z7606,(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R Z4802 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1835 44),(R Z5339 u90 90),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2881 56),(R Z6493 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z289,Z4067,(R Z7766 u28 28),Z289⟩,⟨Z1118,Z4990,Z1118,Z1118⟩,⟨(R u56 Z2033 56),(R (R Z5448 u91 91) u114 114),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u62 Z3181 62),Z6884,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z436,(R Z4215 u106 106),Z436,Z436⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5102 u20 20) u84 84),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2332,Z5607,Z2332,Z2332⟩,⟨Z3390,(R Z7022 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z637,(R Z4531 u114 114),Z637,Z637⟩,⟨(R u1 Z1663 1),(R (R Z5193 u90 90) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z5741 u114 114),Z2582,Z2582⟩,⟨Z3591,Z7320,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,Z7654,(R u65 Z64 65)⟩,⟨Z935,(R (R (R Z4905 u20 20) u84 84) u90 90),Z935,Z935⟩,⟨Z1893,(R Z5361 u90 90),Z1893,Z1893⟩,⟨(R u57 Z2942 57),(R Z6633 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4120,Z7806,(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R Z5023 u107 107) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),(R Z5487 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3233 u64 64),Z6908,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4275 u90 90) u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1496 u125 125),(R (R Z5120 u20 20) u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2402,(R Z5638 u114 114),Z2402,Z2402⟩,⟨Z3447,(R Z7058 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z696,(R Z4588 u106 106),Z696,Z696⟩,⟨Z1717,Z5233,Z1717,Z1717⟩,⟨Z2648,(R Z5788 u106 106),Z2648,Z2648⟩,⟨Z3633,Z7364,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R (R Z7696 u28 28) u119 119),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),(R Z4931 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1945 u46 46),(R (R Z5391 u90 90) u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6756,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4146 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1222,Z1222⟩,⟨(R u44 Z2243 44),Z5519,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3315 u120 120),Z6929,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4339 u91 91),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1566,(R (R (R Z5142 u20 20) u84 84) u114 114),Z1566,Z1566⟩,⟨Z2437,(R Z5667 u106 106),Z2437,Z2437⟩,⟨Z3495,(R (R Z7136 u28 28) u119 119),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z723 7),(R Z4651 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1766,Z5261,Z1766,Z1766⟩,⟨(R u56 Z2683 56),Z5947,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3674,Z7513,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7572,(R u65 Z20 65)⟩,⟨Z811,(R (R (R Z4758 u20 20) u84 84) u106 106),Z811,Z811⟩,⟨Z1822,(R (R Z5319 u90 90) u91 91),Z1822,Z1822⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6271,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4016 u107 107),(R Z7748 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z4960 u91 91) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1987 7),(R (R Z5433 u91 91) u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6850,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4182 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1353,Z1353⟩,⟨(R u44 Z2268 44),Z5559,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3359,(R (R Z6996 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z609,Z4467,Z609,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5170 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z5700,Z2507,Z2507⟩,⟨Z3550,(R (R Z7256 u28 28) u119 119),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,(R Z7618 u104 104),(R u1 Z36 1)⟩,⟨Z864,(R Z4808 u91 91),Z864,Z864⟩,⟨Z1847,(R (R Z5343 u90 90) u107 107),Z1847,Z1847⟩,⟨(R u56 Z2888 56),(R Z6538 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z293,(R Z4083 u106 106),(R Z7771 u104 104),Z293⟩,⟨Z1124,Z4994,Z1124,Z1124⟩,⟨Z2041,(R Z5459 u91 91),Z2041,Z2041⟩,⟨(R u126 Z3202 126),Z6889,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z452,Z4223,Z452,Z452⟩,⟨Z1459,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1459,Z1459⟩,⟨(R Z2342 u125 125),(R (R Z5611 u106 106) u114 114),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3417,(R Z7035 u119 119),Z3417,Z3417⟩⟩,⟨⟨Z649,(R (R Z4554 u106 106) u107 107),Z649,Z649⟩,⟨(R u1 Z1675 1),(R Z5200 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2617,(R (R Z5759 u106 106) u107 107),Z2617,Z2617⟩,⟨Z3596,Z7336,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7667,(R u65 Z68 65)⟩,⟨Z943,(R (R Z4909 u20 20) u84 84),Z943,Z943⟩,⟨(R u117 Z1900 117),(R (R Z5374 u90 90) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2947 57),(R Z6682 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7818 u104 104),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5040,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2151 44),(R (R Z5494 u91 91) u114 114),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3256,Z6914,Z3256,Z3256⟩⟩,⟨⟨Z493,(R Z4281 u90 90),Z493,Z493⟩,⟨(R u126 Z1530 126),(R (R Z5126 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2409,Z5652,Z2409,Z2409⟩,⟨Z3455,Z7062,Z3455,Z3455⟩⟩,⟨⟨(R Z702 u80 80),(R Z4595 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1729,Z5242,Z1729,Z1729⟩,⟨(R Z2661 u119 119),(R Z5797 u107 107),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3642,Z7377,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,Z7706,(R Z164 u20 20)⟩,⟨(R u117 Z1056 117),(R (R Z4937 u90 90) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,(R Z5401 u90 90),Z1955,Z1955⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6773,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4153 u20 20) u84 84) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),(R (R Z5068 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2247 44),Z5525,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3321,Z6964,Z3321,Z3321⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4347 u91 91) u114 114),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1577,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1577,Z1577⟩,⟨(R Z2449 u107 107),(R Z5673 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3503,(R Z7178 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),Z4672,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1777,(R Z5269 u106 106),Z1777,Z1777⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6007,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3689,Z7520,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31130 ok31130)
