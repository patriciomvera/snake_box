import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s17225 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 738675003700281370) (lf 155653) (lf 155653)) (lf 105015777091735) (lf 131407076245678) (lf 1130484879457419272)) (node (node (lf 10134659219) (lf 14497022040) (lf 10134659219) (lf 10134659219)) (lf 1026930679425286276) (lf 3195149) (lf 1130525562596212762)) (node (lf 990895282651824268) (lf 745555) (lf 3187075) (lf 1130514570432561222)) (node (lf 26941055131685) (lf 6241820701) (lf 119858981978166) (lf 7010429357724455305228))) (node (node (node (lf 10000343173) (lf 12349292570) (lf 10000343173) (lf 10000343173)) (lf 136352328261814) (lf 2056419) (lf 1130484879725854732)) (node (node (lf 14295408773) (lf 130855172161606) (lf 14295408773) (lf 14295408773)) (lf 48933166964745) (lf 3244321) (lf 1130496975964553252)) (node (lf 14966579351) (lf 121510330671253) (lf 7822284264148849655836) (lf 666607513789169672)) (node (lf 8707655931444491223180) (lf 1843297) (lf 8265096213702441074752) (lf 891789696731185164))) (node (node (node (lf 1206988891270283277) (lf 7305703376888051138596) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 105015575691422) (lf 16712130791) (lf 1130493676355878932)) (node (lf 14564139145) (lf 119860593516738) (lf 3408193) (lf 1130534359494672422)) (node (lf 15235080355) (lf 8120901717) (lf 126454307012636) (lf 747672307484590088)) (node (lf 11879702695) (lf 125909316706469) (lf 116561655005256) (lf 7231817312605183361044))) (node (node (node (lf 1140957193) (lf 130853024677926) (lf 1140957193) (lf 1140957193)) (lf 13356277955) (lf 1941725) (lf 1130512368188047382)) (node (lf 119857371906203) (lf 13893198023) (lf 3457381) (lf 1130525564072607792)) (node (lf 100067236438178) (lf 16711885001) (lf 119858310889516) (lf 7305703361494888349704)) (node (lf 12953460881) (lf 1108012517094375590) (lf 1785946) (lf 693636808134836246)))) (node (node (node (node (lf 1597573) (lf 882790193923620890) (lf 1597573) (lf 1597573)) (lf 105015642841239) (lf 974947) (lf 1130493675550572552)) (node (node (lf 10403111059) (lf 108864402407486) (lf 10403111059) (lf 10403111059)) (lf 6912811079) (lf 3211535) (lf 137999849668640)) (node (lf 4228128799) (lf 14698569923) (lf 3416479) (lf 1130522267282505802)) (node (lf 11068532859376786292772) (lf 15101305045) (lf 126456051843126) (lf 6051225687487578062860))) (node (node (node (lf 11074117765) (lf 792723697592205344) (lf 11074117765) (lf 11074117765)) (lf 12953559213) (lf 1859763) (lf 1130493675819008012)) (node (lf 10671546515) (lf 119310502125765) (lf 3457325) (lf 1130512369127571492)) (node (lf 10625612834976808796176) (lf 9003002017000365523092) (lf 109961632350236) (lf 6493929528659879837704)) (node (lf 1433647) (lf 15101321437) (lf 8412697187890150195264) (lf 91268860657676))) (node (node (node (lf 85771571798148) (lf 12349374500) (lf 85771571798148) (lf 85771571798148)) (lf 175926222913568) (lf 206716307161176) (lf 1130507970007253012)) (node (lf 118759605059720) (lf 119860593516738) (lf 3227975) (lf 1130511270018580522)) (node (lf 827429) (lf 66526963769429) (lf 105564659515436) (lf 6272631650169745866760)) (node (lf 12819226795) (lf 9003074083391570215076) (lf 9150593976835685220424) (lf 747678904554356756))) (node (node (node (lf 3288473609) (lf 12349423658) (lf 3288473609) (lf 3288473609)) (lf 13624729795) (lf 3162371) (lf 16845553686)) (node (lf 18143888236565) (lf 16040714439) (lf 3285391) (lf 138001998348358)) (node (lf 3288653861) (lf 122610379350227) (lf 109963377180726) (lf 12349145096)) (node (lf 100067571941522) (lf 7449976907) (lf 1884262) (lf 84672461881366)))) (node (node (node (node (lf 106663500726404) (lf 7305649328194964455450) (lf 106663500726404) (lf 106663500726404)) (lf 9076653869361651925158) (lf 2023669) (lf 138001058430984)) (node (node (lf 7748434236364146507923) (lf 130854635290686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 113263121064130) (lf 3162391) (lf 138001460477984)) (node (lf 6375596059) (lf 48933972254741) (lf 9150359765465805717532) (lf 16846143582)) (node (lf 95119232770189) (lf 1826911) (lf 8265042170506912530496) (lf 7231817308207136849932))) (node (node (node (lf 13221798021) (lf 11811553312) (lf 13221798021) (lf 13221798021)) (lf 1564735) (lf 2007269) (lf 138001058463756)) (node (lf 10134659209) (lf 14564270277) (lf 3473717) (lf 1130496976098770982)) (node (lf 1335331) (lf 5973270551) (lf 126454307012636) (lf 6272586614173472079880)) (node (lf 7449485359) (lf 1859683) (lf 126456722931776) (lf 972878683977744396))) (node (node (node (lf 1216014783430770704) (lf 7969786164642314584102) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 106115557171377) (lf 136905708437688) (lf 137998775877654)) (node (lf 6107144219) (lf 7449731147) (lf 3490133) (lf 1130525563669954602)) (node (lf 125355399856260) (lf 136904298930389) (lf 7822320301741961707564) (lf 90169080578056)) (node (lf 16040583343) (lf 13208400242012121219142) (lf 119860995244116) (lf 891794094777696276))) (node (node (node (lf 1187981) (lf 104465416306736) (lf 1187981) (lf 1187981)) (lf 15235375299) (lf 3227907) (lf 1130494776270176282)) (node (lf 86322065875085) (lf 1843407) (lf 3252619) (lf 1130511271360757822)) (node (lf 1400875) (lf 9224362949183415074970) (lf 116560447045686) (lf 7969903241739952013320)) (node (lf 1499191) (lf 893029) (lf 123159530176596) (lf 7305703369191469744150)))) (node (node (node (node (lf 2483101701) (lf 96767358402586) (lf 2483101701) (lf 2483101701)) (lf 9076653868811560468630) (lf 2056439) (lf 1130522262853320712)) (node (node (lf 14295408787) (lf 130855037943876) (lf 14295408787) (lf 14295408787)) (lf 126457663250626) (lf 3195163) (lf 138003608223776)) (node (lf 10671579287) (lf 119311307530437) (lf 8486322014807327686684) (lf 5682227753418909384712)) (node (lf 103915460010125) (lf 123160269373646) (lf 123158187999296) (lf 747674506507845644))) (node (node (node (lf 1155085) (lf 7969741127546529169444) (lf 1155085) (lf 1155085)) (lf 864796144030826654) (lf 8121147447) (lf 16845471756)) (node (lf 14564139159) (lf 972888033719779464) (lf 3408183) (lf 1130512369261789222)) (node (lf 11208532131) (lf 12618104422856315781190) (lf 8486484144393913319452) (lf 7305604282303086018568)) (node (lf 4228243495) (lf 15369789635) (lf 136352864600136) (lf 6051225691885624573972))) (node (node (node (lf 1433759) (lf 108862791794726) (lf 1433759) (lf 1433759)) (lf 106115624272048) (lf 25502253148) (lf 1130500273559961622)) (node (lf 120407060603027) (lf 1695947) (lf 3277151) (lf 1130507971886301232)) (node (lf 6912598055) (lf 16711885013) (lf 123156845821996) (lf 91268592222216)) (node (lf 11879702701) (lf 131407143297191) (lf 1736788) (lf 96766955749396))) (node (node (node (lf 1204243) (lf 130853695766576) (lf 1204243) (lf 1204243)) (lf 125908377182403) (lf 3178761) (lf 1130507970409906202)) (node (lf 846763051944411276) (lf 123159128375440) (lf 3449251) (lf 1130525565012131902)) (node (lf 11678351531) (lf 6241869909) (lf 1490998) (lf 130851011411976)) (node (lf 105015777091763) (lf 15906676909) (lf 126458870415456) (lf 7969849206241004863510))))) (node (node (node (node (node (lf 1161964990027153412) (lf 747682203089240090) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 101717107859607) (lf 1958065) (lf 1130485978969063432)) (node (node (lf 10403094675) (lf 107764890763326) (lf 10403094675) (lf 10403094675)) (lf 1630279) (lf 3244301) (lf 16845586458)) (node (lf 1302559) (lf 14698586323) (lf 3219847) (lf 1130525565549002822)) (node (lf 26941055131661) (lf 15101305051) (lf 8486511180285328752694) (lf 7305577262904345001996))) (node (node (node (lf 11074084997) (lf 7969849208440028119066) (lf 11074084997) (lf 11074084997)) (lf 4228210715) (lf 2056403) (lf 1130485979237498892)) (node (node (lf 954848892909928580) (lf 130856782774366) (lf 954848892909928580) (lf 954848892909928580)) (lf 48933166948361) (lf 3277089) (lf 1130500274499485732)) (node (lf 14966841503) (lf 9003002018649834406084) (lf 8412580074508629049372) (lf 81372987424776)) (node (lf 8707709976289488486540) (lf 53332690051105) (lf 8412670166292385923136) (lf 972854491231813644))) (node (node (node (lf 95118293082253) (lf 7969786163542802956324) (lf 95118293082253) (lf 95118293082253)) (lf 1581121) (lf 16712130743) (lf 1130494775867523092)) (node (lf 101165137297544) (lf 13826089154) (lf 3440961) (lf 1130500274902138922)) (node (lf 15235113123) (lf 6510288969) (lf 7379517379178834346028) (lf 792708304429383688)) (node (lf 12819243183) (lf 1099008066820260036) (lf 9150566955237920948296) (lf 7305604288900155785236))) (node (node (node (lf 2214731789) (lf 7305703380186586021930) (lf 2214731789) (lf 2214731789)) (lf 13624713411) (lf 1941693) (lf 1130514567211335702)) (node (lf 119857237680274) (lf 14966972619) (lf 3408231) (lf 16845766704)) (node (lf 126455515504802) (lf 1117015867454554312) (lf 7379562420672666271798) (lf 7453277314084833198088)) (node (lf 864788446912544912) (lf 1108016365720617126) (lf 126458870415456) (lf 7010456384819777716246)))) (node (node (node (node (lf 1335443) (lf 891797393312579610) (lf 1335443) (lf 1335443)) (lf 105015642742935) (lf 974931) (lf 1130494775062216712)) (node (node (lf 12013723795) (lf 8191327250706466537534) (lf 12013723795) (lf 12013723795)) (lf 6912860231) (lf 3244303) (lf 138000118136864)) (node (lf 6375612447) (lf 14698569875) (lf 3383707) (lf 1130525565817438282)) (node (lf 97318390292645) (lf 15101304989) (lf 136351656640566) (lf 6125012663782550487052))) (node (node (node (lf 13221601413) (lf 11006148640) (lf 13221601413) (lf 13221601413)) (lf 12953559197) (lf 1728691) (lf 1130494775330652172)) (node (lf 12282159251) (lf 14564270279) (lf 3309873) (lf 1130525563267301412)) (node (lf 10625756950164884652048) (lf 9003002018649834291348) (lf 8486403079600620503068) (lf 82472499068936)) (node (lf 3288719403) (lf 15101321433) (lf 119859653066816) (lf 7969759128750899150860))) (node (node (node (lf 94567664820356) (lf 130852890460196) (lf 94567664820356) (lf 94567664820356)) (lf 106115691421881) (lf 25233924214) (lf 1130514567077117972)) (node (lf 118759605043336) (lf 1695823) (lf 3457353) (lf 1130512369530224682)) (node (lf 125905692565667) (lf 66526426865737) (lf 8412580083304722071596) (lf 6493992579054663139336)) (node (lf 16040452267) (lf 1099008066820014244) (lf 123158724870216) (lf 101165002129428))) (node (node (node (lf 3288604689) (lf 107763548586026) (lf 3288604689) (lf 3288604689)) (lf 14161600707) (lf 3187075) (lf 1130534358420930582)) (node (lf 18143888236557) (lf 16040845519) (lf 3482023) (lf 138002266783818)) (node (lf 2617548809) (lf 122610245066907) (lf 8265042165009354391606) (lf 104462731952136)) (node (lf 2523172) (lf 7449894987) (lf 2031736) (lf 855766396733489174)))) (node (node (node (node (lf 1089541) (lf 7305658335394219212826) (lf 1089541) (lf 1089541)) (lf 9076653869361651925142) (lf 2056437) (lf 1130507969201946632)) (node (node (lf 1220629) (lf 108864805060676) (lf 1220629) (lf 1220629)) (lf 1035941177416278210) (lf 3227927) (lf 138001997414432)) (node (lf 4228112407) (lf 12544200349672429731908) (lf 94568469331996) (lf 1130534363252768862)) (node (lf 103915728511141) (lf 6510338139) (lf 109964048269376) (lf 7305604284502109274124))) (node (node (node (lf 1122313) (lf 13288128544) (lf 1122313) (lf 1122313)) (lf 4362592311) (lf 2007253) (lf 1130507969470382092)) (node (lf 12416376981) (lf 13490495625) (lf 3506485) (lf 1130500274633703462)) (node (lf 2617548835) (lf 6376022087) (lf 136349911810076) (lf 6493947543058389352456)) (node (lf 3154468903) (lf 827491) (lf 136352327729216) (lf 108861046964236))) (node (node (node (lf 1302673) (lf 96768163708966) (lf 1302673) (lf 1302673)) (lf 869299194305118384) (lf 1121531563521802424) (lf 1130493676490096662)) (node (lf 10404368998033204142098) (lf 6375989319) (lf 3539285) (lf 16845717546)) (node (lf 1026915284114751620) (lf 15101272277) (lf 8265042159511796252716) (lf 6272640657369000624136)) (node (lf 1450033) (lf 13208400242012121219110) (lf 123159530176596) (lf 972858889278324756))) (node (node (node (lf 11879456905) (lf 108863462883376) (lf 11879456905) (lf 11879456905)) (lf 1613893) (lf 3318163) (lf 1130496975293464602)) (node (lf 103914386186389) (lf 1843401) (lf 3375481) (lf 1130512370872401982)) (node (lf 3154485291) (lf 9224371956382669815962) (lf 119858981978166) (lf 111059801817096)) (node (lf 34638307581975) (lf 892973) (lf 126458065109076) (lf 7969786155846221561878)))) (node (node (node (node (lf 4630585349) (lf 855785094605422618) (lf 4630585349) (lf 4630585349)) (lf 12953526455) (lf 2023651) (lf 1130525561388253192)) (node (node (lf 117108525670547) (lf 111063962566726) (lf 117108525670547) (lf 117108525670547)) (lf 1646665) (lf 3244315) (lf 2056224)) (node (lf 12819095707) (lf 117112149942421) (lf 9150404801462079504412) (lf 630578716770140168)) (node (lf 130303739076749) (lf 123160269373598) (lf 125357211287616) (lf 101164465258508))) (node (node (node (lf 9887652997286160605188) (lf 91270471270436) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 105565935550638) (lf 974951) (lf 1130485979774369812)) (node (lf 12416360585) (lf 1663051) (lf 3522871) (lf 1130514568285077542)) (node (lf 11476967587) (lf 1777753) (lf 119857237147676) (lf 7969687068957837836296)) (node (lf 7449468967) (lf 15369789603) (lf 1638472) (lf 6125012668180596998164))) (node (node (node (lf 1695903) (lf 7969903258232626429990) (lf 1695903) (lf 1695903)) (lf 106115490054320) (lf 2056429) (lf 138001058545686)) (node (lf 120407194820755) (lf 1695943) (lf 3490145) (lf 1130512369932877872)) (node (lf 6912663591) (lf 136904298930377) (lf 126455380754476) (lf 6494019600652427411464)) (node (lf 12953460911) (lf 1108016365720846534) (lf 123159932829786) (lf 972878684514615316))) (node (node (node (lf 1543675923) (lf 12752191550) (lf 1543675923) (lf 1543675923)) (lf 125908377215173) (lf 3227913) (lf 1130511268944838682)) (node (lf 990878240020267148) (lf 1728595) (lf 3473785) (lf 16845881406)) (node (lf 11544125602) (lf 6241869853) (lf 8486457137089800208438) (lf 6051198665889813790732)) (node (lf 101717107957927) (lf 7449927759) (lf 136354475212896) (lf 8191210135125922136086))))) (node (node (node (node (node (lf 1204357) (lf 101165404782618) (lf 1204357) (lf 1204357)) (lf 135802102669479) (lf 1941681) (lf 1130488177992351752)) (node (node (lf 12013707411) (lf 7969885257028256448574) (lf 12013707411) (lf 12013707411)) (lf 5302198343) (lf 3260685) (lf 1130534358689366042)) (node (lf 2214846491) (lf 14295916739) (lf 3375485) (lf 16845946950)) (node (lf 24741897609229) (lf 14832853205) (lf 123157516910646) (lf 7969660049559096819724))) (node (node (node (lf 13221568645) (lf 118757591285786) (lf 13221568645) (lf 13221568645)) (lf 21072691226) (lf 2056371) (lf 1130488178260787212)) (node (lf 1237015) (lf 1477229061188665412) (lf 3293473) (lf 138001058660388)) (node (lf 999903581552459926) (lf 9003002018649834406036) (lf 8486367050803601473564) (lf 5682272789415183171592)) (node (lf 8707709974640019669132) (lf 53332690018337) (lf 8486457142587358347328) (lf 7969732107153134878732))) (node (node (node (lf 95118293049477) (lf 96768029491236) (lf 95118293049477) (lf 95118293049477)) (lf 35738356162593) (lf 16577781943) (lf 1130496974890811412)) (node (lf 118757323341960) (lf 14631420107) (lf 3506497) (lf 138001058709546)) (node (lf 1351717) (lf 8120967257) (lf 100067101294636) (lf 9127067656)) (node (lf 16040468655) (lf 1099008066820260004) (lf 119860189937736) (lf 7969687075554907602964))) (node (node (node (lf 3288473613) (lf 7969786166841337839658) (lf 3288473613) (lf 3288473613)) (lf 14161584323) (lf 1810621) (lf 1130522263792844822)) (node (lf 119857371898002) (lf 16040714443) (lf 3457383) (lf 1130534360165761072)) (node (lf 126456052375714) (lf 52232909840411) (lf 7822284278442500816950) (lf 7969786148149640167432)) (node (lf 12282388643) (lf 9076870067985174806694) (lf 1835104) (lf 7305604289999667413014)))) (node (node (node (node (lf 1597587) (lf 972862187813208090) (lf 1597587) (lf 1597587)) (lf 135802505322647) (lf 811091) (lf 1130496974085505032)) (node (node (lf 14161207443) (lf 118760007204926) (lf 14161207443) (lf 14161207443)) (lf 12027736546106405347394) (lf 3260687) (lf 138000520839200)) (node (lf 2080595991) (lf 1744981) (lf 94568469331996) (lf 16845979722)) (node (lf 97318390292621) (lf 14832803997) (lf 109964048269376) (lf 828747003226963980))) (node (node (node (lf 11074183301) (lf 792724797103849504) (lf 11074183301) (lf 11074183301)) (lf 12684992669) (lf 9224480056518695862450) (lf 1130496974353940492)) (node (lf 12282224791) (lf 13490512009) (lf 3375413) (lf 16845668388)) (node (lf 10625756967207516225552) (lf 6376071239) (lf 9150485866255372320796) (lf 693629111553441800)) (node (lf 3288719399) (lf 15101305049) (lf 8486511185782886891584) (lf 7969786150348663422988))) (node (node (node (lf 94568470151309) (lf 93469628776486) (lf 94568470151309) (lf 94568470151309)) (lf 106115691421873) (lf 25233924184) (lf 1130525562193559572)) (node (lf 1269787) (lf 5302214727) (lf 3195211) (lf 1130514568553513002)) (node (lf 125905692565637) (lf 66526963769417) (lf 105564659515436) (lf 7010501413119470108680)) (node (lf 12819226791) (lf 1892455) (lf 126457259802696) (lf 855765297221861396))) (node (node (node (lf 9731940489) (lf 108863060230186) (lf 9731940489) (lf 9731940489)) (lf 15235342531) (lf 3195139) (lf 137999044313114)) (node (lf 15944730714125) (lf 15101190345) (lf 3359091) (lf 138003608961118)) (node (lf 3288653833) (lf 9224371956933029675210) (lf 8486403093894271664182) (lf 107761266884616)) (node (lf 2523156) (lf 7449698347) (lf 9150566961834990714964) (lf 10066591766)))) (node (node (node (node (lf 872488965) (lf 7305703371390492999706) (lf 872488965) (lf 872488965)) (lf 9076626847213796245654) (lf 2007267) (lf 1130512367248523272)) (node (node (lf 5704491029) (lf 111063828348996) (lf 5704491029) (lf 5704491029)) (lf 126457260597442) (lf 3277079) (lf 138002265882656)) (node (lf 6375596055) (lf 12544200349672429731860) (lf 7379517370382741323804) (lf 16846274670)) (node (lf 97318390243469) (lf 12913153249393756454942) (lf 116561118134336) (lf 7969687071156861091852))) (node (node (node (lf 1188989885118226436) (lf 6494001601647080685604) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 106115691372719) (lf 8121147495) (lf 1130514566540247052)) (node (lf 14563860629) (lf 119310502109321) (lf 3522869) (lf 138001058676774)) (node (lf 2885984291) (lf 7986733127) (lf 1277980) (lf 828747002958528520)) (node (lf 4228243499) (lf 843875) (lf 116561655005256) (lf 130851279847436))) (node (node (node (lf 1433745) (lf 12349390886) (lf 1433745) (lf 1433745)) (lf 106115624304824) (lf 136905573990584) (lf 1130494776001740822)) (node (lf 87421711769747) (lf 7449731143) (lf 3490135) (lf 1130534359763107882)) (node (lf 1368103) (lf 136903762026697) (lf 116559775957036) (lf 6494001586253917896712)) (node (lf 4362477613) (lf 13208400238163494748198) (lf 126458065109076) (lf 90169885884436))) (node (node (node (lf 1187977) (lf 7969903263730184568880) (lf 1187977) (lf 1187977)) (lf 55531042054213) (lf 3449251) (lf 1130500273828397082)) (node (lf 121506572230797) (lf 1646737) (lf 3408249) (lf 1130514569895690302)) (node (lf 368683) (lf 1810525) (lf 123157516910646) (lf 8191327221019652587528)) (node (lf 1396180759832092710) (lf 1941733) (lf 126458467762266) (lf 96767089967126)))) (node (node (node (node (lf 2483134469) (lf 891813891624452122) (lf 2483134469) (lf 2483134469)) (lf 16711622839) (lf 2023635) (lf 16845438984)) (node (node (lf 10537312389) (lf 118760544075846) (lf 10537312389) (lf 10537312389)) (lf 48933166964805) (lf 3178785) (lf 138004682096672)) (node (lf 14966579355) (lf 121510599237829) (lf 100066027552796) (lf 76974940848136)) (node (lf 6936768500368374268044) (lf 123160269275294) (lf 126456722931776) (lf 855760899175350284))) (node (node (node (lf 1206980094371930116) (lf 7969759141945038684196) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 105565935550622) (lf 7986798647) (lf 1130488178797658132)) (node (lf 14563844233) (lf 6107553867) (lf 3359035) (lf 1130525563401519142)) (node (lf 11476983971) (lf 6510288981) (lf 123155772080156) (lf 84671522357256)) (node (lf 7449600047) (lf 1603340847750594628) (lf 8265096218100487585864) (lf 828747003763834900))) (node (node (node (lf 1695919) (lf 118758396592166) (lf 1695919) (lf 1695919)) (lf 1597507) (lf 2056413) (lf 1130507970141470742)) (node (lf 86871888846994) (lf 1827023) (lf 3514795) (lf 1130514568956166192)) (node (lf 10847144912193109418018) (lf 15101272265) (lf 136350985551916) (lf 93467615510536)) (node (lf 12953460909) (lf 1108016365720846502) (lf 126458467762266) (lf 108861583835156))) (node (node (node (lf 1812127763) (lf 972888582535184458) (lf 1812127763) (lf 1812127763)) (lf 125907571875973) (lf 3260681) (lf 1130512368456482842)) (node (lf 990895282651873428) (lf 696403) (lf 3506553) (lf 1130534361105285182)) (node (lf 11678343330) (lf 6510321749) (lf 116560447045686) (lf 6124985642184786214924)) (node (lf 101717107957911) (lf 16040911055) (lf 136354877866086) (lf 108861718052886))))) (node (node (node (node (node (lf 1335429) (lf 855768595756744730) (lf 1335429) (lf 1335429)) (lf 135802102669463) (lf 15973843120) (lf 137997836353544)) (node (node (lf 14161191059) (lf 8191246185913173721150) (lf 14161191059) (lf 14161191059)) (lf 56630151028807) (lf 3162383) (lf 137999715434528)) (node (lf 2214846487) (lf 14295916691) (lf 3391869) (lf 1130534361642156102)) (node (lf 26941055082509) (lf 14832853149) (lf 9150620988537844842550) (lf 81373255860236))) (node (node (node (lf 10000375941) (lf 747687700647411744) (lf 10000375941) (lf 10000375941)) (lf 21072527386) (lf 1859795) (lf 137998104789004)) (node (lf 1252030385236402194) (lf 13490512069) (lf 3260711) (lf 1130507971080994852)) (node (lf 53330676293661) (lf 9002984002601856041108) (lf 105563585773596) (lf 6051207670890045292552)) (node (lf 8707709976289488437388) (lf 1585320401323098144) (lf 116561118134336) (lf 90169349013516))) (node (node (node (lf 774704907479523460) (lf 972878685588357156) (lf 774704907479523460) (lf 774704907479523460)) (lf 175926223028272) (lf 2039929) (lf 1130500273425743892)) (node (lf 118759605059732) (lf 14631395522) (lf 3547567) (lf 1130507971483648042)) (node (lf 368677) (lf 8120901705) (lf 100067101294636) (lf 6125057697579801018376)) (node (lf 11745452199) (lf 1099004218327990436) (lf 8486511190180933402696) (lf 738671705165398036))) (node (node (node (lf 2214731785) (lf 972878685991010346) (lf 2214731785) (lf 2214731785)) (lf 15235326147) (lf 1126034063100707004) (lf 1130525562327777302)) (node (lf 1286173) (lf 14966972615) (lf 3539303) (lf 138001461477438)) (node (lf 126456052433063) (lf 12765570287955625000986) (lf 105565330604086) (lf 96766150443016)) (node (lf 12282388627) (lf 7449976931) (lf 1867876) (lf 7969687076654419230742)))) (node (node (node (node (lf 1597603) (lf 6493992588950267789338) (lf 1597603) (lf 1597603)) (lf 7010591510958326464662) (lf 203417570787410) (lf 1130500272620437512)) (node (node (lf 14161240211) (lf 122058542137406) (lf 14161240211) (lf 14161240211)) (lf 127007083520195) (lf 3293455) (lf 16845832224)) (node (lf 4228112411) (lf 46734814781461) (lf 8043555121041219354652) (lf 1130534361910591562)) (node (lf 103915460059301) (lf 1008927827197329564) (lf 7822320312737077985344) (lf 7010456379322219577356))) (node (node (node (lf 13221666949) (lf 11140382752) (lf 13221666949) (lf 13221666949)) (lf 105565801250972) (lf 2040053) (lf 1130500272888872972)) (node (lf 100066162565266) (lf 119310502125705) (lf 3391797) (lf 1130534359360454692)) (node (lf 10625756967207516209168) (lf 6376071191) (lf 109961632350236) (lf 6051225685288554807304)) (node (lf 4228259887) (lf 123709958095064) (lf 123158187999296) (lf 96766418878476))) (node (node (node (lf 94568470126724) (lf 7305703377987562766374) (lf 94568470126724) (lf 94568470126724)) (lf 106115691389105) (lf 136905708437720) (lf 1130488178931875862)) (node (lf 1946378259) (lf 6375989323) (lf 3391829) (lf 1130522265135022122)) (node (lf 94569074278532) (lf 123709622493385) (lf 109962706092076) (lf 7969732104954111623176)) (node (lf 16040452263) (lf 61029808136231) (lf 136352864600136) (lf 882786895388737556))) (node (node (node (lf 11879456909) (lf 972878686393663536) (lf 11879456909) (lf 11879456909)) (lf 14161633475) (lf 3219847) (lf 1130493676758532122)) (node (lf 18143888187405) (lf 1695945) (lf 3391859) (lf 2056376)) (node (lf 3288637449) (lf 9224371956933029675162) (lf 109963377180726) (lf 108860778528776)) (node (lf 20669825044) (lf 1941613) (lf 9150593983432754987092) (lf 6493992586751244533782)))) (node (node (node (node (lf 1409359877) (lf 7969786158045244817434) (lf 1409359877) (lf 1409359877)) (lf 9076653869361651826838) (lf 2007219) (lf 1130514566271811592)) (node (node (lf 10537312403) (lf 118760409858116) (lf 10537312403) (lf 10537312403)) (lf 126457663258823) (lf 3162395) (lf 138003205521440)) (node (lf 6375858207) (lf 12544200349672429617172) (lf 100066027552796) (lf 5460866824533992112136)) (node (lf 103915728511117) (lf 123710025195679) (lf 119859653066816) (lf 738667307118886924))) (node (node (node (lf 109960827576452) (lf 7305658340891777351716) (lf 109960827576452) (lf 109960827576452)) (lf 106115691372703) (lf 991351) (lf 1130525561656688652)) (node (lf 12416376969) (lf 14564270217) (lf 3359031) (lf 1130507971215212582)) (node (lf 2886000675) (lf 6375923735) (lf 8265123215508996046876) (lf 7010456377123196321800)) (node (lf 7449468971) (lf 15504023779) (lf 123158724870216) (lf 82473304375316))) (node (node (node (lf 1695889) (lf 104464745218086) (lf 1695889) (lf 1695889)) (lf 106115624304816) (lf 2056411) (lf 1130496975025029142)) (node (lf 120407194837147) (lf 7449862223) (lf 3440987) (lf 138001058758704)) (node (lf 3691372583) (lf 14564368585) (lf 119858310889516) (lf 7969741112153366380552)) (node (lf 11215908654132681342992) (lf 13208400242012120989734) (lf 136353669906516) (lf 91269397528596))) (node (node (node (lf 1450129) (lf 118759067680816) (lf 1450129) (lf 1450129)) (lf 125907571876035) (lf 3547567) (lf 138001058578458)) (node (lf 121506572181645) (lf 1843345) (lf 3424633) (lf 1130522266477199422)) (node (lf 95669055742114) (lf 6510321755) (lf 126456051843126) (lf 118756383326216)) (node (lf 1396180759832092694) (lf 1941677) (lf 136354072559706) (lf 7305766419586253045782)))) (node (node (node (node (lf 9463472261) (lf 972878684917268506) (lf 9463472261) (lf 9463472261)) (lf 16711688377) (lf 2023603) (lf 1130534357481406472)) (node (node (lf 14295474325) (lf 122059079008326) (lf 14295474325) (lf 14295474325)) (lf 40136939708425) (lf 3211553) (lf 1130494776941264932)) (node (lf 12819095703) (lf 119311307415701) (lf 105563585773596) (lf 5682263782215928414216)) (node (lf 8707709976289488486564) (lf 122610177917086) (lf 136352327729216) (lf 882782497342226444))) (node (node (node (lf 1206988890464952324) (lf 7010555471708161441828) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 105565935485086) (lf 974903) (lf 137998641659924)) (node (lf 14564139157) (lf 1486237360290619458) (lf 3391803) (lf 16845684774)) (node (lf 12013854883) (lf 5973385289) (lf 9150620974244193681436) (lf 738665108095631368)) (node (lf 11879702699) (lf 1603340847750594596) (lf 9150539933640156676168) (lf 7010456383720266088468))) (node (node (node (lf 113261375897744) (lf 122056931524646) (lf 113261375897744) (lf 113261375897744)) (lf 5033746499) (lf 2056381) (lf 1130511268676403222)) (node (lf 981871590655615122) (lf 1958095) (lf 3391845) (lf 1130522265537675312)) (node (lf 127005875298467) (lf 16711950553) (lf 1409068) (lf 7010555456314998652936)) (node (lf 11879686289) (lf 1071983720075411622) (lf 136354072559706) (lf 122055723565076))) (node (node (node (lf 5570256915) (lf 999917876880851032) (lf 5570256915) (lf 5570256915)) (lf 954873085387358340) (lf 3178765) (lf 1130514567479771162)) (node (lf 990895282651873420) (lf 6107603027) (lf 3539321) (lf 1130514570298343492)) (node (lf 1417261) (lf 6510321693) (lf 8486484158687564480566) (lf 828743704692031500)) (node (lf 105015777091751) (lf 16040911023) (lf 1130480481410842632) (lf 118757322850326))))))
set_option maxRecDepth 524288 in
private def p17225 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c47e86c2840308044bb418b8276062a4d6c1bf0d6106360c68178925724ac02849ab8276053a4acc45712b2029c03c80e28c63039c07580470c61062e0c5817a9353073c20349a781ce04a2490c139124118f6016863c934b018401d80351296120a4d1c07d014d0d9e1bb830107260d9a4d0c11b038608fa4cdc3fd084210644cd499f88be117422b81c103c6014c03780e1133b12f4041810092f7117c22e8457000a00b4014897a93370b6c1ed4999837e05f24cbc4210826116c1e2499591ce109420c80c30ac2084a25fc509097d264e03381070252029c48ec91d09410bb622b839905da0e7a4c8c2db131f0984148498d80de06540f1404780de0654023498b827a071c0be498987420e624c3c195009526164738668930707040b04981889625fe22c84f50a12141a4bec005003e25ee08080e292f3070446e44f988be117402c805309f2078a4bbc24f047513e60ca810089ef13e427b49758cf2239c32e497391ce19da267c509099d25c616486f492df05f4363496d849e19da4b5c6f505a21bf24b4c11b0481259e0bd81790016016425e48e78232239a078c45701e1259622b8015002e18cc32480f1810603c407149638ce60fb433f45138a261bba1cdc39b0c09258616f805e92bb06ac0d686b092af05bc34f4561810623b2289c1d30ac225240e8845f08ba258408d851301fa02ec0e9894912ae05bc30e49578d7e07440ff816102721ab231ec139029d144e28980530c7a238c31c868301d61a6a471c05311c518f6026862192ae18f431080e90c4918f607780eb0c79255e31f866d01da189a2b0c45f08ba255c0e8895d0176258408d80fd0a2608c422b81690ac203440a049618482086c11f495f8d2a041c331495d82da187249cc9390c9e0414328495b82061a2c08281070ce6239c32b4959814e01f403d863c92af074c49b495582460e7a4a9c4570d9a09a43654951814e195a4a7c16902da18224a6c4a1129713c423d4949851e1afa4a3c45705a20b5435d82690d71251622b8337073e1af20a0c1eb028208924a1c3cf0e09250602d8240927f01ac0348606927b07ac49dc4c3089524e6083810d0cd924de22d8406926b1aec1e787009267140c240493188ae19c433f83cf04d219f2282c40f08b2141427640478052011a497c2e7123124b608280eb00a200f4495c4870a0211fa494c45f08ba249e05880fc924b0b6448d491f85a20b54380491b88ae0b1236dc3370db5246622b839e9227002c0be46d7839205f2317c45705a20b54287c6dd04d21b6a255c493014d0a3e38a828f0956073422f850f04b608ec11f81f10416040c091811b1225143e38a828f0dae12ae48088eb039a117c22e845703fe09040b0805b0206048c08d800f027203fc16484ab12321a3433a862f0d461b0c37086dd01d60d940c2850e923324641f681b10d2a18d433f870b00d603ac16b846e9233117c22e80ff08ae18b435086730d161b34368818701d60d9428744ab823e23ac48c8656851f07341478139123e1c5422f84ab0206048c08f811b04b608ec0f8891a9247236c028491d89e2124a48dc6d7122706c432d868f0cee01f403580a71246236e24984f1091512ae0e6845f11b5123e028848f03ae11ce23984aa921f243c34081150c9d243e08681110ccd190609c8029029d0a3e0e6845f051e08fc12081ff04b50a3e489845f08b60734487819f0e2a1174210841900a6040c091811f023624740db864102c2058c0ff891b003e00dc02380fd012e004414783da8c831a8c329866f0d0e1aac03582d708de039c0748047004e1902491c6ed05ae0142490c1cd123f07fc0b0491d839a05840ff86c492371b5c0b786109233003c22b805b023e0b2448bc3ed0cc5244e22f845b039a243c0cf8912922b117c02988da9227001c488c0710095243e09e817c921b090c094490b849e07fc11d4909848607c411d490788be090411f89058436096a481c07d06ca034a480c45f08b6068c0d381c911f923fe0d388fd827605f247dc2e3073d23e624e812a88d701f423548f7847e017c12182cb11eb04a402888e591ca1272479c45701c123c602981e288df01f4028846b890e1224235846f093a1264095839301a523be0b686c091db046c25e48e788ae239a475c1c902f123a61cf871291cf022407248e58a02121a471c027008d238622b82d3059e1c1c134870e91bf014c02a824091bb04e40b048db84b608fa46cc2610529235e00488d5801e053a466c025116d12f622b80e4847b0b9c1cf423b847a016411d44bb83a2100402d823e88ef11dc25d4141919a12f209fc13f028210b2469c42f06aa113a261c4f5095f1424257447589ee11d42618246896f142c25b48d186c22322467c09f01f9233628584ac9197056c0fa48c9885e113a463c22b08cd23160e38176918710c41e1846106450b86002800d04fd09a61708269059123061148466917f113c2208298917b0bac02f4455885e115245dc073006d22e61d484668737185c1b2861a85270b6c153826105250e661cd805b073122de03a82b3006d22d616d82ad05250b0616c82c091670b6c15682908a0b142c28248b189ea137e28484de915f023c06f48ad884e10741f083db1157073c0b048a9869a1132453c305060e00422c8c345068e1642452c345068e15aa152c2890549) (ReplayFast.packedGroup 6 0x19244a946438026047c02d8457058a190a324c3cf0c75190e11184ef87da1bd2255c013023e000402c806700d2018433686910d1a189c0c6848584461a2a009c0130cd1120600981210cd111ae0ee88ea82e7048c348401380261a6a0aec50909de103a0abc233137d04ae22b85aa8027004c09586bf024605740b9846b094613a424680670206016c0b681570dc20144167891b0db911ee0b686e288d7040c0338129025a05740f8823b08be05cc12d8123000205b433a86e101d20e9432380bf0dbd05ce0ae81f1024625dc376817302d61a920b9c0010cee019c081805b031618c4362846b03660144167891b0dd5004e0b9801302b90e460ee825682e7004c000812b00b219c435b807d02e6264c31580e701d2190c471839104461ac2009c12b00261afa1c8c18d0322255c3594173800219c409580670206016407581290946088c27486b1090a05e40bf80150075004e00080670206016c02c845f08ba07cc33c864d00fa004c07380fd01fe05cc094802704ae1284251818d09e213a4363847108f612340d98051072200d4001829b050a097414886f28723014c00c89870d4d004e0f980128257090c24081f1047612ac0f9817300270e4400080a5024a115c0098399074204aa009c0530026005402486328257000433c8067020600d423d84f109421924095464d80b204c409b896e87230294000812508ae0a6c1c886f105461bdc1d583988723000405283910249192602980e901d6192425386328723016c22b839907561bdc198898f0de505ce00081f1047607cc052812500ce040c02d845701ce0e4409584a109e211ec0b9829b07320eac37b833105461bcc4c786f0872300040f8823b014a049422b898882e7117c22e800101fe07c411d81f30cf20294092839100ce00d400c816d02e6243231fc989025512ae121848103e208ec11986b6894f009c024448182ba1afa169c015090105760008683020605b403389a3092a13a424684a702ba05ac169415d82ba05ac4dd448181d600ea1e6c6d503161aba0aec1031346125427484a7091a019c02d8059026e06cc028815d079a10044b483fb0446048c37e42d38206016c02c86a3026e06cc028815d0c5e0f3420086e482e701640c6898d0d561a8409182230d4d055602d891a8003055402d805908ae1934169898b0d5a261408d810302e61b1c34580670c7e0144245848109e20004255463f931606f40d786d508061b0a240c98513161a2c033811b0d8e1934356810300a6016422b848709161404278847f093a124c05389b100f2090c12280e30d86039c0f1863f02fe00ea0b9c4810d5a261408d810302e600044b280a7036a248a0b9c4810c9a1ab44c2811b0206016422b817301c6002c03c80a7092a13a42468051036a06dc0b186fd07b20cdc37944818066019c49f897b0d1905ce0198173136a046c0b986d901ce193408180510c7e05d424046d9836a06ac36c417381ce193408d810302e625ec31f8051036a06dc20186fc8c7f1ab44c2811b11ce040c22b84250832121c245848d0a0213c42748479093a124c01a80a700f618fc4de812b0b02084c10e85f703da130c454463f8c4e03c431f497b80ce24944db869482e7039c4c5810300720184240817f02e6061402884870a0212744d7813912f6053a240c0610c9a261408d810300b600ec4d284810536140c2448051066e06d40db86f30dfa0f6414b464d93161ab44c2811d0236040c029805908ae1be434c86d100ce06d44e48051090e122c28084f108fe127424989b1014e090c1228079000201ec37080e30c9a078c07380f102fe00ec31b49c9823a271c492870a938f016c02c82cd05a21c0c38989c587b21002356c6ad023a1c42356c6ad02ab055435f48e1802a005c31580f10c850b4e16782d705a6238420083d9058a1c024e0c1bd0da926de1f689c08d5b1ab40f8805b00b2115c0b0800f05921c32356c98b0d5a0fb436949b380b22372356c1f1130a01640b383370e2a0f64382465382de1ab231dc29f051913e61e6816282ab047408d88e70206115c0aa86510cba199c03381b9136626dc27c80510c46121c00a850108fe05ac329818b0cae18ec07180e702ea00ea4dbc8e702aa05b432c4155806626dc0aa89b580ce24fc3464155936e26d4473811b084a10640aa8219023a040c02d805902da05ac370868d0d4625a427489bd137d270e16b88e09383100c34e49b780b205ac4db89b511ce046c212841902aa086408e810300b626ec4b484e9137e047434d89bd0e2126fe22b8580937b128c24a810308ae029c03c839301c6039c09549bb8d5a062c36949b98d16062c34349b780ce1a6a4d8c10308ae029c0948079136126d608d89b503e61bea472c05111ca04b24dac11b11ce26d40b6890c936b239c27c8623002a047433389b3023619740dc865100ce040c02c8051090e140424e847f00a6115c31d80e301ce04a401d824302fe078a31dc8e70ca2020c31d80ef007913e6473811d0cce26cc08d865d03721944033810300a2121c280849d01e205ac32984f9008d26ce22b82cf05a6198c13486609363039c071490d8db207cc32c44f981ce239c08186530ca2243427c49af8206014c02c845f08b60694343890d03c525a60d98137091a129c028815d079a0fec20088e10e2523f60e189688d47)) (q (ReplayFast.packedGroup 6 0xb1231fc9250c7d1a4e16c866f80ee017a32fc015007d192603386948c7f0d94386463585ca246a1ecc3d90e211416082869889f3093c37644998dba11c60b686ba87b30d9416f891b0e19033e22f845b02f205f402f813b019d0b4e0c08512819f01c40d3401987c21002009c713066e19aa000c00100ce249434a801313161a2c00c807f87da1a7200cc00100ce0b4a000c0130002016c02c8457003201fc33e8269138a22a203fc6490d46006403f812308ae11c203fc013131601fc351805900b6006424c8715036e0f6448586c480ff1a8c00983d90032033c03f898b0206014427c890b0e2a18d4282845704d20fb4375463580321ba2282c01313161b1227cc10300b6014c22b83eb08e3088c37986fd04d213ba1f5c48d09d21364365868b0da20e541d083a50d9e0aac17c425d8cce0d94331407f8032004c02d805908ae01fc091849908e209741f58269138a088c4b544a78cd60b4433143eb82460064009898b07d509764c586cb138a097224cc499036a06dc37989c50df912664c586c70d96271414644718206014403f80d108e2121c280849d0246040c22b82230c7e1a42238c48b09e2124c2438501093a048c009898b0d8e13e434543eb8d96088c37943a389e211c212ec95305a21b520b9c28d094d01fe00c83d90002004c4c58103008e033c03f812502e61c540db8051090e122c28084f1093a124c06883a30cce097434c43a381a2004c4c58019008e01fc0b98715036e0f64067810308ae0d941d182690d2a11bc33143a38032040c349846f0cc105ce1ec801300020494485801900b601644e286e880ff004c00c898b008e047c111807e819f115c20189c30e06271c09a407f88ae1bcc37c826906ca1bd2023c95306ca1b4200cc0010026262c08186a30d5600643428673074606dc02840198032011c03f86ab0d46004c4c58103019e0fac028850502e50fae023807f07b2004c08184890a061264069807d0cde1972067c019008e01fc35586a30026262c08180cf00a20fac282c123094f1b1c0db86fc87d7004c4c5817387d61c52067c07f0206115c2438501093a033c31f8172819f122c2788493090e140424e804707b2004c0008103024a242c34780cf04bb04a448489a2819f011c355801300b6016422b866706ca198c164825d04c6197a023c07f0d46004c4c5811f0d8e1bf4277801313161aac081807f0d461bf436381b700a2016c02c84570592097413186f08033033c00c8123008d0fae0db865707d30cdc36840478032047c1ec80131216196c19b86ec8033039c03f86ab0d460f64009898b02061b1c37e8691036e03ac02886330912011c28186a708da00621d1c6ab0d46004c000805b00b2115c45482c904ba098c33d43358d1603a4322415580b6014c22b82c5009218d41b2863680ff004c4c586ab02061a8c1468051091a13a426c848b09e2124c24485030932121c280849d02aa22a448f86d50d9a1a2c36984a709f21b441b2839501a60fac1f483a300fe0cd428244a78026262c02980e701d2129c322491f8d46055411188a98026262c00086ef92c61a1227cc0010026262c339810309f11b4e009898b0d160004339810308be117431680ff01d6132436884f98242195c4d182330251132622b83650a750a360da89c084bb122c27884c904ba003c14f84f905191abe0f881608d571a8c16a87148d47100c1ec469b82e61a6233fc90b0dd919be485865a87b31b8c1ec869a826b09a438540198026262c363805b08ae006409a800304ba0fb44b843d988b60f642034653923e1c1c166870e8c831be4090865c8c73121c02843d987b219240c1817f0026194c32086388c93004c240c98b0da50f66009898b0da6004c492805b00b210041ec8001020606ac24081230df6190c122867d0cfe0b34247464384461bea31dc2230da512ae36c81af0d8d120600980010ca61bbc4d9820303fe0492009c0130d7d0b4e03484030d19004e009816d08061b8a009c013023e0b4c16bc2d7037606f435b42d78d8206e437e42d38026047c02c82d30d821bf416b86d502fa04ec0b586ae85af0004111868485a7004c08f848100020b4c35e86f90d020b5c11186d085af01640be813b02d61aaa169c4ab0026047c081845f08ae0b5c16982570c76190c028848b09e2132432486a30d121adc35d866f0d651a8e02c816d02d61a8a337c24506ca16aa321c0010c5118ee16980010c8618a6338816d0ce90b4e16b84ab0002040c02d845705a619c4314867312c601441f682690592122c498867d04ba098c278867b099218ea314c0010667062c0b5866e85a7190c169868902d626e2169c2d70956040c028848b09e213243218649091a13a426c84870a0211fc0008059066622a431483650d9a05e40c6817f05a618d2314c10300b6108420c8395074a18a436586cf0556238e1ee82968c53000402c845f08ba115c0c6818b01fe14ec075816b0c5122a622f845d08ae1aec3588365031a03fc31586ad81d614ea199c2d70956040c028848b09e213243218649091a13a426c84570842106414183e50d5a1aec1b283950bea0ed41f4833506660e8c28246ad85ae040c02884870a0211fc02c83cf0d4205e40c6818b02fe05ac16986288d43115c36683650be9192602d805908ae0aec164800f04ba098c0be86c90d62) (ReplayFast.packedGroup 6 0xaae00c82ab13161ba41ec88e70dde17dc1f483ed002517de352866a8a8f1b7436183ed0dc90aae06782ab072a0b742fb42ab8666006416b849908ae000407280790016239c2778137073e006416b83330932239c2778457000203940058079026e151c199849911ce05b4155413780ba05f43714019819e000422b82df003218c40e789090cfa23cc072805f010604da318c6bf08f70ccc23d462980be04de22f845d026d1266067862880330b7c000845f08ba115c28288f301ca020c00c81cf00be04de038810080330b7c28285f7066613bc00c81cb026e12622fbc0cf0002115c1cf8394826f097c166865f0002239c02884890a0611b41e681370a8f251432a413788ae0004072808300f204dc001801702da191a1e6c3cd0d850066141842108320062282c0cf0d0512ae36c84ab0d850cce067800108ae100c19986790e2a0394006850507da0b0616086f48a0b0ccc28281bf0d8d0cce201800108ae0ccc2a3898b0382171416283d88a8f0ccc067800108ae18c42a38269059219f400680e48a8f18c420182d70666000422b8425083217dc47385c504320e7c0df88e7019e0e54287869d12a61aec33181f302ea07642a3469d88ae0004072807911ce0b441f686b10cae07cc053849509d2123402880670d15143e067839508ae0004072807911ce1c4c46d89c3092a13a4246850f00a118c6199800108ae0e7c492841908060ccc00084250bee239c2e28219037e18c434e83ed0ddf1c2c19b86628d3b239c00945f7800225941ec45c588be117422b85f687b3033c377433380020174199898b0b8a1a741ec45c580ba100c4c585c508ae0004072800b02c6108420c828307b51a4e32b89930d15171606780010d0a1a4c4b14333819e0b7402e800108ae0ccc1ec85c501ca002c0be869d857e0fb434982db0e01171616d867c866701740008693019e0e5420182d700ba000422b842508320ccc47380e50432002c03c817d0dc6019c31885c50d3918c620c842105060f9432186308667033c34286710666258a371c2cb0dc6014424584f10926236c1f686bb0cde198a46dc66b0cde1b02371c2cb0d62195c0f9805111b62542354c1130cd6198c352c3ed0cad19be0f980a68c871b541e786b08c631ac432b862f83e61622313c1b90d6117de47980e50106017c03781008a0b033c00084570cf21b1c48980e4872b044c08b866711ce1a02067c0cf00ce01a43468505019e019c1ca45058df6088c28245c587da1a52287c0670d391416067806900ce1a34067806100ce189a27cc4570842106414183cf07ca17d2277c0690dc5055e0b689468257055c09544cd848a04aa240c6d5131623ba09ac62f0dc9033e09a84ef019e133409a8907019f033c3218480819f033c09a8936819f13bc27c82df09de04d406783cc89f305b411186b689df04d437144d988ae143a266c16d1291033e00080ce879b05b435842ab8dc20cdc32c41b183621c520b9c95d03661aca09ac001026a07040b982cb0cdd05ce09a81c10002136409a81c1131600040b984cd048207c410582ab057e0f640db8051091613c424982db079913360b981350382262c000866f057e088c16d86f287b30b7c16d8706857f0b6c36541738002115c0b983d908061c5415f8337073e13e21ecc17305be1c5415f833705ba13e215fc173026a00040e082410416262c32b8693122d05ce09a81c1131600042018173057e1b1c38a869309dd0afe02882230912140c26681350382262c1ec80010d260afc36644d9821e248a1e6c9a30cc10afe12f82be8377043c08886f8826b000409a81bb0806070c38a89c305a21a4c329892f0e1506ee0dd813503860aae000866e837706ec16e82aa872b00040e1823f049e1a3a0ddc2df026a1c540e18001047e093c35a8001026a070c11f824f048606ec028848702d6140434786a5093a18c409442ab8222141209ac6fb0002115c15582cb073e0b2c22b840313861c4c16a82d1026a25a2155c6e900021aa4155807700be088c4d642ab821e1aa420182d700a2123427484d9079a088c0008971021e100c1ec8001084210641ca807700be06fc155829b11c50aae1ec84570832171415586cf11920d142fb497b81d613221e6c3d90002115c210841907ca0f344b4497192ca1b42354c2df12e20b6c35449718842106414183e50d7e0f6422b83cd879a25be1e785f4879b088c1e6496984461b2c4b2c1bf02f2077c02f46a98d72088c365818b02d61aa2498c6b1031a18aa319c633031a1b1a485c00d058d1c4638883370cd1241e0e88001120d0f661ec84570002242c1cf4923819a041449c8691123f082c120491b83861a4a48cc4570591242e16e83d8836306c40dd86b28c4f1a2c0c686269153108420c88a89213073c4e248a9838a006237ec2e305891bc600089188dd30004355c4570cff0b741cf43cd8daa262c360816b0799197e0d781b90d65033e0e580ce8c7f0bac1cf43d9924a0f6227cc4f90cfd0f6631f83d900ce1a620c6c1bf03190f661ec863f0e16197c37c86ab0cff1af433f828e8d5718fc27cc6ab0002070c27c823e8cbf0f6431f87130cbe262c369465f87b218fc389865f0da70fb4368465f8c7e1af41ec871305a2043c0de80510cbe1aae0b686e08cbf121c280847f0c7e06fc0c681790c6e05fc32f46a385b2))) (q (q (ReplayFast.packedGroup 6 0x1adc02d88a90e2a1bcc1e7841908420f9422f845d08ae0294320869106ca0fb43638633031a03ac07f8538802f004c00b805b11521c3c49a841908420f9422f845d08ae17d411180d10d9a15040c680fe802f004c02d88a9083210841f2805908be1174212801704321c5401f8171031606340bc817d01fe05fc098813502ae1ae432a868912621a7c12f807d01d60074031800300d200ea0abc1f30cd104d635f894308ae15fc0688518807f00fc09a86be802f1064009805b1152117c212812102ae02dc1088255002e04aa09ac1f30446195a01fc2230269006600082230c19004e3418019037e011c00c8171002618cc0c586a7003a100c4b586f505ae06fc0be81310de6097c01f865d00fa0434001846d0a06122402880630d2100fe000803f0c25004e00c81bf0026011e03b82db00bd00fe00c81bf007e05f2009c019037e06dc212841903620864201842107ca004c35d86630e1e24d43174013880610640d884250432115c00980470bc1004e20c842107ca1afc22b81bb0afe250c009870683770d9438989430b1106c600c81bf036206de03b81b585ba017a0d8c403003206fc0be803f02af106421083e50002115c305861f0c2a0e6c4b740698746120a01fc00b084a106405b8211015d006e495803e8033006400d8683021e1bd406786c6803701a433c801b072901a60dd801b925e006a023c36504ba07cc35e40198032100c01980690033100c34184250832006410c84570d8e1ac432b81f3026a0a0c11e8046826f007c01b404788ae011c2c041358842106436583e50c86162200cc019080600cc034c2230d0500ce06786f480331b3420186d505a2000430680730ce6006422f845d0d1600cc034805100c618b400f8927009101a622b839f0daa0b44000860d00e61ac4368836509f20faa019c42108320afc16e82db0c861b441f286a0803300640da81b30d6d006631386c6802f0d9437640018002005c00c8069039a08fc120824303e2082c09a8137127200cc17185c4826f04d40348137002d04d600b80690002073412081ff047e117c12d8505002e01a400081cd0482082c0f8823f0486262c2e2815700660bac38a4069802e000422b813500d2039400682c900ba0b8c11f8241048607c40194135802e000422b806901ca002c36b806911ce04d438a81578032256c1f6895e826b005c000845703a208fc120824303e218fc019c4570002039403c88f301ce239c00c80331326045434c40338ca2042c333401b85d622a200cc017006604d400c801b026f18d4147401b802e00cc09a801900020734120820b03e208fc121898b08ae04dc47980e500361714073807905ca1a4c0db8714826f00040198017026a09a400c4135802e000448d84ee803300cc0008457003201a4072800d0592017416582e5036204d2019c0170002115c09b898b039a08fc120824303e2082c019864902ae23cc07284ef01ce01e42018693019f0fb438a4033802e04dc00081cd048207fc4c5828d019e000400b824100662652067c0cf07b219cc0d584030ce90a3600b81370002073412081ff047e117c146825b0037115c00080e500f2002c47980e7002e0734120820b0b8a015c16588f700a2006c328428d802e04dc0008269839a09040ff80cf0ced04de00b8425083204dc0ab88e709de05ce4d088fd049e08520abc067019e19b209bc0170002115c2128419026e06a411f8241048607c40ab88e711e6039410a80e7001601e4127817d02e61a4a0abc017000206a411f80cf0ce206b44b68674826f005c000845700d2039400586d7026e0064134871502ae151a134c137059601a400088f3002e15840e88628826f006400b8069026a07240e885470e2a0f341f68470826b115c00080e500f223cc07388e7002e08fc120824303e20144243848b0a0213c424e84930252029c32840698932006600b80cf0002109420c81c3047e090412789730429005e067800108ae005c33c80e5001a0b04067801712ea19e422b800101ca01e4005833309de11ec35b898b0d8e12ac1f68715039e01a400c801b00a101a616582cd12121bca00dc48b09e2124c35780a68033041c34840178666033c0008457002e04d44c584ab0c6a04dc22b8269019e000400d80190cf9006e22b800100360064067800108ae193c16c8337073e1a0200dc0cf11ce19d4342806905aa0144243850108f20b6448c82630cf6006c14f8034826f23ec1ca41358666005c22b80010932006648580e4802f006409a898b07b2239c3548019026a262c1ec8457000203940418079001a002c19984ef11ce0a3415583e90e02198c3258017026e014416589c3073e1c2a09bc487091614042788479092600d4053829b03e204da1f4c019026a262c1ec8457000203940418079001a002c19984ef11ce0a3415583e900a20b2c16782d111d10fa64c5848709161404278847909261c541f686cb0c8a254400b81f1006a0a6c09bc16100ba0a4209ac2ab0666033c00084570932239c09a8113072a08f4330413586660aac09a847109b104d600c82d70666126447384ef08ae0004072800b00f204dc1f481710a1e04d416884808a1f259c0bf84570002039403c88f301ce13bc4738051090e122c28084f108fe124c287816d11c200ec315819112ad143e32c866f0d650fa634e86f10a1d) (ReplayFast.packedGroup 6 0x1a40688283084a1064473821308be094c22e845708b604ac15e81ff131601e425e80e300b2014c08e8161006e04e40cf804b020202f401980510d1d01e614188e708421064005808302c205940638055039e05c401b406b80ca061c00e803a80d3004c066800100d225d430980bb01821bdc035811d065e1be2035c013019a25d400086130506117c22e88f3020201b401b82ad06621bca034c01311ce000403486170cc602ec060870900d60474197870a80d71c2447386630002185c141845f08ba23cc080806d006e0cbc176870a80d3006c034898b0956117c12b801300f60a0c05d80c1006601fc02c8053023a00dc05380510d2e0cbc34c40518226262c03d807900d6091402840a7859e271a028c45700a2038c07388f480f31b7c19786e080a3002c03c816103e2029c24a84e9091a014403582ad0db61b8203fc0130036117c12b898b095601ec019828308ba23cc080806d006e033c03f8697065e0bb434c40cf8596017c0e782ad0ca501fe00988f301ce006c22f8257131612ac03d8033022601fc035824511e901fe009845f08ba23cc080806d0036262c2a381cf12c100ce00d898b0956004c473807f059a129c019866080f7239c000860f127e180c3038113048a033c300807b01e2047430d82cf00a2121c245850109e21274249812d014e07c41c9812a81e3000422b88f301ce04a425184e9091a014416582cf073e186a067c0010c1a183c22f845b01e217fc0d181830a9901a637d801311ce109420c821908be006c12b800108ba104c21180690c2e1aec36e86950cc60a0c05d81f3048a192c06083250e12159418888b70dfd01a6009801b11ce109420c821908be095c03480c1082606ea03fc8e70ca21964084806b048a01442438501093a04b40948665074a039c333811d11e501a609582bd0cbe239c00084570c16183c49f86030c0e07cc089824500a2121c245850109e2127424980690c02020c4d380e280d301ec053401b8036262c00988e708be109420c845b00d20954109899f12f2260c0d28269000e03c40378037056e031a034c70d00360704134807300260a0c05d80c1006e262c20188b703620bcc03480cf00fe1a2a067c0cf0826117421183250c8a1b3c36483a5062217c2134c01b1316000430b823d8c1a100c1f6861e836304740db40d18002184200dc01300361bd4000861308be117422b80d1031a06fc0be800b01c6040405d86e68037004c47384250832086400d845f08ba115c0d8818d037e08f20d8c01311ce109420c8219080606c4134428380420a0a134c8e704d21baa0d8c01b00e602ec0d8828388be117422b897c8363239c22b8037055a0bcc1cc81b084d317dc2bc81f30d620fb4360423d82fa002c0718101017607fe32d857903e61ad20ddc44f044106c638887048037000430586170c0e06e408484030c3e0b441f6860d12ce062c0c6817f0c1217fc031801d0035004e009868282e30abc1ed401380261bea0abc0ab012104d60298057073d004e009898b0c7504c6000861c81a31b1c05bc403019d01a6369871280670ba448440138d06004c37d40198396100200bc023006d004e09880130cbe117c212841904ae006400b86bb0dba1a54122806b00d21c2c0908219016e198a00bc01900b2117c00982570262005c090803302f204dc0c880d10d121a340b4868681a305fc2128419043204ac32f810f01a2091403582bd091d0346212841904321acc48685788067109420c821908be095c2a38485048a17dc01983ed0d6202de0f985668067088c36a401788be004c12b8001002e00cc307401988be004c12b81310cbe115c00c86dd0d2a091403580690cfe1c2a034c695021e115c4e180510b56121c0688501093a04a200cc01302ae1aac00bc45f0026095c098801700d2006405b81350d79006622f8257084a106400c8698816f01b400f845f04ae05c422f8257026a091405b842108320f9438183cf0b6105c63898365099901a600084570c0e0e6c12285aa802f117c12b845d01fe01a40b8845f08ba03fc034869906ca132400b80bb0c4105c612281350c6e03ac29340698002181c034861a82af117c12b800108ae183c09a867f0dc104de22f845b11fe05e209ac42508320062098c0130c76072c0be813b000e108420c813500a6016c20081370262055a09bc00f0002108420c860f11660f8209ac45b08be072c0bc817d0276069c09b813502af00044a7860a826f0004307813580da2582098c3e1016f0ab401b403f891a0142019c42508321b8400cc365002e04ac05b8218802f117c21284190422094c09540138d06004c02c80010842106400b80190c26100c01986c702fa003c09a40338032100c01940198e1a100c16b80170026016421084190032062c0c6817d001e04d4000861f0c0e18242ff82d1003a018c4964019802604c400b805300320ab409b84250832086401f413587ba22d2098c017002601640908131055a24a40ab8007003e05f409a415780a600da09ac2230c5a1a2c4bd86d08263000422f845d0c36181c111860d031a03fc034c97b0bfd00fe22f845d01fe088c34586b10c5a195c07581f30a2d005e009810300b622a432982d7002e1bd435b87150de6193412f803f0cba01f41f686c70c66062c353801d000611b4281848900a20cdc031869a807f)) (q (ReplayFast.packedGroup 6 0x1d603a80368c17024c0f64609876a10d40ae8604828709c4131828e8277050c09d82ba857b0af40f640df84e60a3a044c1190112037a2a6c54d0891181e263844c8c0b13d42254603876e181218ac6030629181622083da88a30bf422844118822119a228c095086e114215ac0c7056a030a18bc095062e180e25481ee8a8f072c20344e192fe1132151c547054509d61f88274869f0e241a744d9823e1382246c37d091904ce0388132864f01bc19342c988ae038c00680e100b60b2408d8012811f0474047401f803e13621e5c11d079518060e081668bff04e40b245fd80e20132251c02d01450c4618884a3101917de1c482b686d710ec21b85fc834311141db83da811f023c1b5406d80da06822e2c303055d16ae08e84868aff04f446244f989f205b42bf4479871611e2189c37905fe0c4a1d3c37905fe0e9a2c0c3ad08cd13160a78268889f1b5c12b43a7899e0c4a188c0ef01d21e52124c249074e0c44262433982e2119a176c33905da113a2bfc16b108106ce2138200835b06b40d9875a8acb0fd426a454d898607b2151c893054622722a3c29f0542225a29cc85d02da21da14ec76f053a1db229bc93b03d914660c181870e91143e0c2875a85a70b4c07d401b80360552285c3b307e20efa277c3b705750f8e277875887bf0f8c20d83de8a13142440580ed0f41142607780e90f2511ee218847a8a0f141c390871701d61c7a283c5070e3603b4396450781de03a438c450587ea0a3a281c22903ba096a280c3f908cd13f617e831289f320dc0b7884e89ef05a40b5876485a30b440f544f190be227c1e788a289df05a43b344ed88ce0e3413f44eb876e0f82274c009001e229c12244e5906205b441744e1839a247a1b5c36b01c9137609f816089b709c4216408d811a02ba26cc06d006d0ae6079848685330a6415c44d7860a0a0213ac275077b0ecc1de440b881612d2013c02701f913561db828e88df0aec147803108dd09de13b827d0021134e1a9846a89a3056c42a44cd888207fa0f9c35f03e5132e3e587bd01d61dfa258c32309fe11221a7c34f04790b4616884b089931f1c075877a898f13d425781ea897b0ecc1df44b5862a07b4254c32309a5129e25484a70f9a03b43ce44ab897e12e2254c8070f7e03bc3c744a781d203ac3c044a381da1e8a24dc1c7027a058a24cc1c10272058a099c911045a0122001c1330005125e458844a8387070c11c44958392017a249c4450859124608c8089015d12061c48480891b0bf419e831489170e2411e4489888607fa243c08301b91216213828e89070c0c11e4481875e096c1b9825488f70fd42334479845a0fdc2334471805611be131827e88db232420d82ba88d70e1418182b688d30c0c1004459884e0aec147803104ca09fa228c34108a20c52229c27b11851146175844f89fa1122217c4f50891104e1dd83b90021103e04f82b6880b25fc224436786ce135c27b844887d700140a743e984c20aa414843e5805601221ecc38b02010f3608c808901b90f2e1b588ae87930b741ce426d871a119a135c26d04d610b21e3c21704fd0f1608f805e878709442334027804e012a0e2c1c503c50e9620284668747078c1cdc05d05f10e560378029130d0dce0e18123036d0b9e09182e686e30204057407f823e01fa173c1d11179066e13082e7052106660cd819908cd0dbe217846686db0c9447c43358052012215ec2bd09590a6616d82988343007c024419d8342118c0ce4267805201c4024421784ce0994216420f841e107c10b4333822211ba195c42f117d0ca6016814e864f015448a42bf8a120afa192c5010c71000e28080028647131c25a431189ba136a176c4dd09a90bae26e84d085af13ac27242d589d6132a168c4eb09c10af628582bc858313a425142bf8a0e116215ec4ed081d000e2348002857710c41e242b788660c92157c45706dd0ab622b83708557115c1b6428f88620f0a146c43107950a0e21883c684d310c41e4425d88660caa122c433064d08f62198322840310cc19441ff885e11420f9c42f08a507c622b837280370aec00d41bb888223220d8c02311750636000861e82e7000430d4171800218620aac0010c2d04ae00086148253000430740fb8002183207cc0010c1503c6000860881a7000430340cf8002180a05ec0010bfd02de0008604814f0004309407f83a2258203dc4b109d612a203cc229033d01a607d846501f101460878051123a04a2028c10f03e6268a019c1af03ad006e00984250832006c47381728037004c00d823b08d6006c00989770065006e00981c3084a106400d8215023e08fc235801b006702dc362401b83e2006c00981c3049e08fc0918201127208c422f845d0066062c0c688eb133203fc0bf800700a202ec4ac86210922124c28084f108fe126c034866d12061a6a034c17f00f201a4312407980fa034c0aa806980c60102028c0010c0a181c1cd86090bfe01f400e80eb00c600ec069847f0a02125a019c0130386093c11f8033024602dc22f845d08ae19cc34586d106ca030405d83af0d9e03f419a83a50a6d00ce000823c8037004c100801b002608040e1824f047e048c327825d0ca2117c22e8457031a03fc35686228037100c2fb401380d21bac009801b00d2109420c88e704261b9c0ff8033131612aa019c0130036) (ReplayFast.packedGroup 6 0x5d413281eb028a09a42138423055909961328069084703341134265805e03cc13f826505590b3631082cc831305d40c442d38c860b4c211848a8bdb00dc06244c7898e11222efc353075d157e328855e817b04a40e480bc860b09e418282008a27194c2f241818bbe0fd4289417182e221943d68185108505c60b88181030e1eaa0b8c7a5030620f2078c129002605c407845df813a0ca22c5c467133a03fa262c4c50585033e02e80ce8ac30fd42b2863509dd0e8e029863881a70e8c1c5838d07ea034c31a85650a271974311840681a70e8c02183f509de0e2c1c680d309db188c32e44bb80b223c21d1c09d07160ca603b83a2838b188c0e241e387ea0aea067c05703c5027602183f5086208ac04e838b0c8603fc08080cf0ac20e4204ec22b00860fd4218809d071a119c19483f5071a033a0e4c8eb0a26060c07d40cf886208ac233842105a60724134409d8456010c1fa8431019e027423381c9065307744808256839308ac07f810109760ca204ec043013a08ac1fa81dd0346095c0e4850304360904029865c823301a4062811901c90e6e02a839a88e3046c072409d819e0fd4238809d029e003c1dd827f051d11c61c380cf008601a41f580e500a6005c08c861287d7002c1f5444f90b61dc40b68874864f00c414740cf8456010c1fa8431019e119c210826905a703fc08084bb01061584017801304c60042067c04305a60fd42778623070e0aec146865d07720b840ed827f019e1002169c04301a70e1c1fa82bb051a101c1dc82e100ee0be413f80cf80b600bc324404b83ba069a021c0d30456007c1fa8431019e0e34233842108ae010c134802b0d46004c02580f1071a08ac127812902e20b4c25d88ce8097140c193804a8087034c21883f50456033c1c684670086113c276832708e113b6069843107ea08ac1c6846708421064211824f1242027c1fa820104f20ba420382f1032911c601485030095010e069843107ea08ac067838d08ce007c068844f049e233c01483f50976053c021865c889f10c41fa822b071a119c22b86a30025033e1fa80cf0cae18ba169c1dd089e067a0b8c8eb05a5033e069822b003e0fd421881710716190c0678421051d033e067866c82e3034c115801f07ea10c423880f708ce034405f834302e111c6069822b003e11c402181dd04ae0e6c281821b0c82090225dc00f0016115c07288ed00b624640094471805224421efc0970cd10b362ef82bf09ea1912095c21101720862069c12b01a60fd41668029029e0eec147419583a210020c8c09701210636119858a8257034c2b2801f07ea10c4116819502560e2c321842108ae09a416381910976055407d83ed031904ae02180d307ea04ac14642cd81a618ba06cc38706160364166833385c60ab2166c387055e036400841a186020bf42f6419587ea0ee4069828e81af035c157412b832a1972069c02b003e0fd421884ed09de06841c5866d045a010c0a581950332033c203899b04f20ffc008805f01361962067c47100560fd40738431008606440ca819904fe0b842038155002603ec476812904c201fc17380b7127e06ac09580cf02e6034c1668332834319b427683f509de010c0a581a107fa0be20d0c2f900ba0b6c1ef81a102c119460a386508cdf21bc423818110cd13b6276866c8cbf079432f44bb8976119a336c02b122119ae09080c88cd30884333c0ab0189188e02a8057080113b627682d985b2188a32fc1e7002113b62768195008608b41fa84310cbe1972332c8710ed605b442b46638e560cdc3b74661839e058a32fc643080e12ee25d80128cbb0be416f84068cb70e7402c84008cb3035407e46578056195613f83b9057513b601584ec8ca70df42ec44ed845a0fd421882bb08420ee427646518c0e17aa327c5930696169a326c085010e10b2325c38d0201192607280688c8f0e1c15546458c2e112a321c38b08cd190608f861386c603122efc6130bb115461a083470aa10efe20e840e86b711041ad43798bbe0de42eb42d185a20efa1b3c34506cd10be21c842e8c77027c1ac82b6897b0b4425e43d382b60f4a26ec1cf09b90d9e21b83668c73016c17c461986c2186231bc2bb051e18d601888d504fd18ce09c83e08c63015c1ce42e385c60b0a2edc3f509dd17462ed85d08c5f0fd4146462d87e61512315c3f30aa918a6003800f04fd0e9e1d38628892710c41db84928c530fcc2ab45ef87e615622e4c439086a15ea2dec43903e90d0e2de833d068a0d0a2dec5bd068217222dec5ef068e16f2313c29107bd172619f85c886870d0c2df4625887210d42c4462384c60b0a310c3f30abd182e1c6809f06ae097217dc2fb0c150f761fa836e8633107418c88c885d30f841ee82e90521182e30582008c3f051c0f5461d813e097230dc3590c33087c22a45978382101a1bbc59906ee165a2a3c3f50a8d185e21a85e88aa70d1c2a946158b320dfc28f44c587ea13122e8c6150ba111d623a844a892f0fc424b83bc8c2b0ddc2e9461386f21782217c15d085d176e1bc837d0bb5122610e84888a8f1314306435b86b6232226dc4350895013e014804e84df09bc26d44c5801e002426241bf80ee078a0bbc177037e151a262c27104c61312308c095081515361f8859a8817102c2a6460f833e099c0d1460d85b20b0a11fc11b047d)))) (q (q (q (ReplayFast.packedGroup 6 0x3ee0e5817c816710f40ad81f480fb0b6c14b405180a203b4074879e80a31e440778808807b00f43c1403980721df2020c7850f8a03ac3e9403d8fa203ac3e140398f7603ac3e440358f3603a43c6403381da201200ec16d0f51000e05982e3119a00e416c819b003a000c009812912020722001c0350712066c21984671182018c466803305c602cc12183a1025e128424f893305b2054c0c18187063e0ebc24e894b0b56000c00e84a508e601f401e863d00a100f60318041007a005428c874a80fb092c064405180a2075c03e816d0eb901f6096875280a30144429406b82ce058c102813e806b066c1c484331182119c03188cd00660b8c0598243074204bc250849f1266060c0c3831f075e252c2d5801d005e03241258034803b0e2418f8433026201aa001c01d007605fc0c2800303b605e407d806b87860322001c01d007605fc03581af021203fc39987630ec215fc03e825f00061d52084c18502fe051401c81090afe05c415088628337061c16c819b05c506be3f9872905421fc20cdc389063e0ebc231843305ba116c1d2825702460c6c2d582ad073d061e171831f0636103a0c1c2f31321054e01982f305c6027c294405180c619943fa8051103104b600a803b0306213201ac0630afe26ac0968153030e1d1c41c8837054200d20c3c16d0e9a1c9c028872e82a71fbc41f880f00a220d2096c06300d604243af87330e5201443aa4109806a05ac27c82a110a102ce17180b305b20e2418f83af02420c6c08482ad05721202084c389063e0ebc090867e81ff0074035850f007502de11580fe807f1f7c19b87dc80670b8c1c48033119a039c075803f063e0ebc2d580b70496066c39a80eb08120a8440e40b787120c7c1d780e70b5610cc019829b119a03ac05b803f0212096c4c88153025a1ce20a9c12d102a09440b689211025042612683a4807f00cc4668389007e0b8c18f83af01ce16ac18f829b01d62644096881c807f0e242ef8033053603bc07580e7119a0e241d5803f056e26441e587c30e3e0a843e2403f81ce16ac0738433071200cc14d88cd01d602dc16e818704ae00bc11484630756090c1d0815304f204b408483eb057600fc1db8292821308a4231801107760aec31e82910e7220540b68812810304243f1403f810200fa0a9c02f05360a04007800d04c2054c128812d904a0a8439e403f80c60834083812d0582094419882851046205c0d7803e84a31ce4408816f1029083639287e705421f920c3c251074902de16480b6806700cc23182e301d6061c106825b01661fa40198463041a0b8c12b8389063e0ebc09180e7090d0836019846308b60e2421983a4830f0e24171831f075e039c4668243074216ac0c341b983720c920ebc1830356075a0c3c107014a03ac031858b025a12844a5803506621ce4081c2a7132100ce1c48063119a03ac171831f075e039c21985ab016e119c12183a1006600d423e82c1025a040c0848107030e206c1c4831f075e039c2d582dd063610cc0648371041208341cf82af085910260738408830f092c05987e280670e2403188cd01d60b8c18f83af01ce10cc2d580b71182119c017824307421874084812d094a11cc01986210e66060c0c3873113561cba310c0b708661882019c0b7006618861e187348067090c01987328c3b1cdc1258734806b005401a458b80c61cec3f38015020e162c09642e3919a02361c4835301960ebc06282b70436048404641538062004413c8152838f0fe4147413d827a071c0b0426384c60b8a03cc3f700f1184e0e78166881303bc07587db0b56207a168c93d08120b420a9c03102a5057e0af814e855f109c15782ad04e20b8a2fbc4570bed181e11b8258872308a41c841b5824606d20cdc2a7033517161c285c487af056c1eb45f7870e0dba254c4a90919135613d83f909a9103e1c6840e8b6702540f6458b929a00d22b0c27b0a0907d611981f48abf0fdc0ee8406836706cc134455187ea09ec26a4483871a18ea1dec3f1077906361fc818c88470e1424141f3888608740f943df805e09fa1ecc3530bed0efe1518776874f02ac10a4339877209e414743078caa0a32169c4290836084a162c4f5074e18aa069c303060e039204bc2c70025010e04b80d3045a010c04f864a831b0eec0a582ba827704ec0be418b87fe05f204bc0970bd502760c685b2812f034c116804307ea10c404e818b0c860f6407f858b08ae025c238805b034f0b14009418b8086034c116809d034e052c1fa843106c60d0c0c581a303620ce20c5c18b0aa102761c5809d06c60d0c44041a787ea06940d383bf057509961dd81e2813b0fd413282d301a6010c11682650846052c0a6809d07160fd41b1855103620f7c008455183460e6c0be442387ea06940d38269077f07641dd817c85a70ee414742cd812e055a132c38b01a608b402183f5068609940078181028a181a132c22d07ea09fc003814d030306940d381d902f9046604f8353075e01a404782b681a704642b2818104f20fd42778031076e157c069814f02720cec1df82e88303158408cc5eb0302157c19d80d300860fd4218826505a6151c08c830308d603cc15641198abe099402180d30676060430e833b119a027c2fb83070231099621883f50302157c06980430a8e0b3422b86430aa2191427a84af097e) (ReplayFast.packedGroup 6 0xbf427e80df02b901a6047809b02ea111c0348439061a193c22484f509be166c13a858c81fb10e429b408f813605d4223806901fa023c32740fd887205d4223806901fa112427a84df095e052207ec595071608b4080804506220d4c26b82e480d30e2c1ae8477092203f403483af024204cc00280ae82eb10e4242409f888e010a04dc599013e026c24c859506fa0bf421c82250c12167204fc599013610e42cd83f10526165204dc4390136164414c860481370bec04f8439088e026c202817506ed026e04d83b282eb0e341828333019a10e422484f5097e111c04d81750a910cce18183330b890bee2cd838d05f50a66305827309be0ef414c859a82d310e40f5847502d216f204dc38d0086049413b827b031a053404d41498292187c2a541498292142a1d9c3f30a910dc617e860886030ed41fd828b07a10ae61448189868a062208dc11b01c1002e006800a841308241804183887a060a149c37d057107060e0837081a7034c14942fb889a13d425784df07660bec1de441791121dac14f888287ef1744270437b868e10ba19ac52306f616a2092c27b0c5d02a606a80a90249075e11483f7066a01e20d7c341093903fe20b81d6807300e407f81af10050d262f983490bf114162c183490af51406466862e89f30fd421888c689d715d41be857086ff145c1bf857489cf14d41c085d889cb16541c0851e89bb18cc45644cb8ae20e0428b446b866a067a1f7c3ef0cb90e161c2846a89930fcc2a743ef80e2068a112c44909ea12bc20283ef044a13ba176c38305d9129611682e28937126c25244bd876e13ac13082e881bf0ec406f44ab919a032a02ac05507c912960b181c1033d0f66453809907b106760c6819d0519128610d8502893f0bdc17883c4853309ec305423789160764177420f82c619842cb40bb817e02ec14c40ad843608dc056820e893b0d142f84499868a0d042d044958bde0d243154335866a068a249c3bb013101ae0e0806a818f041c0f840b7868a16b203ac38308cd008606380c9004201d2013c027016d0e16181838508a30bb404182ac874f014c31840bd803602f2177c2ef05ea017a1cec39d023a0ab20f3c38108a1044e0f383a68137026c089448b88c2101a217c3410b81061621781850ac510be119856e86ab14a41bf85b685f709cc17d842e82330d142a9408f871a0464188809f06a60b941d7802b011e0d52037c06f009900fe01f87b6890f0d644644485812614da234c38508d1114e415874502d620ba1f0c26d01de00721aac0fd026601a2087c10f0ff50cc61a9848a861705bc3ab4309821e1fe20ebc429083e109421583e109ba075a172c38d04b9091620d841d06aa114a100c3f506b211b20e4c357048904e61dd81390575054625781eb02ba05141d881e281db072407680ef01d21e22089c8a70401043e0878337065e2212087c8870662222a086c457085a041e18583090021021e043849302a100be251802f04d10416144803c8103020408681070226201a040c081020a043c3f5408181021f82161c2e5058511ce2b582890b05045644c886b07da2252085c10b022a1fb213bc3f908e6063413b4481865a0cbc3fb447d845a14ca112c14503d5055e0f381568167089425580b288ef0884063419d87b60672051c0a3018911ce239828e8147003400480a288e7104c0a6828c882b1054293443385c200ba112c23304491056119851c881f10a409f43d382920f4a204c46508c60abc13443018116047a176c2c70559062621b830107260bb204cc0990142004206cc3f30311002e00580d88493105412440bd920202f203cc1dd00f10f8e10d860680970fdc02543db80e20f921ebc3f703010f4e1f884bc81b3001406c411987160462025c229009509ae08d84948493106c214842104d5049e093824882a70fdc0a943cb82b60f521cbc43d11950dc60b1849907760aea1a7c4410c0613ac27781cf11b90c6e21f828907ad0c5e0f980ae86230d4c20742e38862140216dc3890bbd094e0ad8858842b08a41294213919a03120e6c5a7012a149a0cec0fb033904fe1098215039a04fa168c43913010b26090839c83cb10a40f381e504ee1412163c0dd01c6047415542c187020c5a0c2c2330b25060e465818503050a6e114829a84d709ac14a40d7872e035a15cc34908090ade15b82b90e8605ac41642b982de05a43a042b790521cfc0b6882684e309c416342a790c2212c0b5877884a70774129424584f60914213850485370fdc01a42118852106c10842978456095a09fc13f02c5047e08f80ae85270adc2078486806700cc26542858b6208cc2c440d7870e035a017c02f014509261bf82488503212442a816b0ed100763d7801d0e3909b6272874484bf1f64391816d0fad09462be82330b4d089e16e83a3073901ce039820d804a00da102c2a7051d0106188804083eb09ec242834e83af107c21483da839313243dc40ed8f2e200407687c6835f03b43cc403d8a1200f20d2c3830559066e0d2806f0091061e1bf82be830b11dc273417582ea089a0c1c43d07a5059e3098601080d054e219822d04d904be0a482d0825b0fe415d410982120f8c3a84109821205b40b58844821320ec0b7885281e3117c22d819f01e100d62198457070a119a019c109006600d2084c0ef006903fe07780e90f15)) (q (ReplayFast.packedGroup 6 0x2c086404582a6099411683f507ae0114183409f889a0b141fb409b813e01b204cc6d7033d023606f806d811a01b409283470b750236036812507ea026404d827304d203b41dc85e50bd216ec1448189011a178204dc617089213ec16a809a813301b409280990c2e112427d82d504e6026e2f482a50b7502661fa8269084e0cc2046c09908d101b604681af00d9023603682f306f501b631785d90c2e139c139844909ea133c27e402f826612544c0401f8bb60064017801f00da093c1fa81e30c5e0994107841b077209f4089801080df109c210840e80db007c1fa862f04ca083c1598108805f176c00c821b00de03f200fc447008600bc0ee801f0136023401780190bb601b2046c37b003d00be2238043003e0064017809b04360292017c019005e08ac482402f888e007c1a18019003e0cec10d890508c611941d7802105ba0f3405582bf055e00bc2558408803f027c00f4027871608ac013401f8bb6007a032c64d005d007e03281dd003d01be12a846303c60704108401f8032019400f83f5051a086c0f0806f041a185c22484f511020c7c257829f0c3e1432036c2db05ba13141fa80b1038202b200fc62f003e18a403281e103b608340b1828080cb176c223806d011a0064032821b014102961f1838906a60b6c16e80b1057e098c211406580da006400f825b00ca029412c80b7119a034a05bc45f08620a0c05b8427085202d409f40d3863e030c1058108814b106c0f14065803201b400f854704b611941f180b1014a17f4121838501a60e6403240b186a60b6c1c2867e80cb19bc43787b110ce21f440f887f00ca06ac1678111091d02961cd817880db111c021801900da0fe4114819f0436099436b821480db111c00c801f04ca05ec036836307c617f40b8850d014a0b8421980dd008102962188283084e1084214841b027e0f3412c84d902ea02c4020406d87ea01b41348421083610c421380190852007c09f80a501f901b6074822b00d903f610d825881d310cc00c82f7041a086c12c80c3014b08d424f40a18452096a00fc21b0033111c00f808d00d2006405285db014213ac316827a814b01a405280198bb6006403c40a5803e0294223808c814b176c1fa80a50142174421c844b04f614dc27a862b092a133c14e8273061e03f2052c01f070e01a422b84f88143007c036822b00d1023609280428033157c16f801880db0fd421889970c85007e00f806d0ae2007c036806901d2012c05080a5011903a62ed801f00da172412e8554814b0d1c2da408d80d202942ed801f00da172422484f3096e17540ad808d0b79029600f806d02321552050c2f507ca18ba036c341003e01b4265840b012a145a036c5db04ca05940348439089613d42578537012a187c28681dd009601b4084408d84620e4200fc125014201a4114808d0096077400f80e904ae08c4452833b0872112c27984b703ee029424280c481d301a405080790096007c0ee829b0bb608a4046825701d215d42b48577057215ca074c231027a0adc22684f3096e13d425785db0b7a056c2f185dd0a620d9c07481ec823310e4258861e814302342ed8119030e028412e843508720dfc151418782320b4422684f505ae061c28642d7811a1562168c44d0986187a08cc5db011a0b4408c82d7069a132216bc5e30c3e130c26d42d18992113427a84af0c3e13ec16b85db0ab6151421a815b06360a241f383d484bb24ec30f40a18ab20d341aa82d10a85023609285db07120d4c17b808d041a00dc050825c811b01a404680930c4a14da15fc3af12aa0962151c2d10b060d342b6429f80660f34061405580aa05f214ec3f30c560c4c2ab4213875e0484109410d8826043213dc4e104f6260214cc43f0876161a03bc07705f1094e144825285270304075427b886a10e42824105882a06140828284846716bc119858484bf097c2fc419b8336067a13ac60d03e101d622b807484bf0e4c2fa422588ae069a01ec507054200f201cc0390a0d07d60fa83be81d70f8412f4051807a141c14f80510f0e089407587c0844b1f3c14f87d081db0fd41dd8268807303b40b5803882eb05d427b874f02da210a0bac851061620e2031c06311c904561128115053e05d2112c7730eba0fb43bc41f585460a720d9c427083a1372001c26d000600720bac8a111360fb4436416980ba25020aec4b9072d052622b838705c504ce21a834880d301a42bc4101886e112a07ec15d076209a205dc277008502de23284630365026e1a383450b6d023e179804280d301a421c844b09e612dc27a84af046605a2034c069011e026c2238221016e16541a080bb06ba220205bc3f503ea16341a383531101026e04d80690872112c27a84af016e148c2d985a2816f0fc427282d08137023c0348439089613d41c4835301fa024c269825d04e6125c19a809a811f023c03480b6817710e422484fb05ae13d425781eb028a176c08085b30b1e02ec2d241018a420dc429240b7816e10e42c8844909f60b5c27a84af03d605142ed858d0b3a02ee1da8289079502de21c8591089213d430a809b8a9a0afa047c069013602dc21c8499089213d41fa8615093210e40478594816f0fd41ab827b039215440928339017617fc440885502b602da04dc0690c2a10e42cd83f1130101a604d806901bf0bcc04f408f899e) (ReplayFast.packedGroup 6 0xa3c004846f00260d7c22c8431085a08840fd84bd075a000c1af822103f60fd415d835305e60a3c3148025029e02fc0a2843108f606640c9814b052611f2004c3f5000e0a3c001835305e60094170862908de0aec1af80230012004c02184a3018602240a7801908f6063c0ad4019875a000a004c3f5000e0a3c001835305e60aec22c835f05e60b840118431011e128c06880c3041210b2003c00306a60bcc1fa84210776001c1838009071612940a74009876e0eec1fa820f05e6000c21080070046002400c808901860074214835f0442046c095401d86a60fd41838431029e08a42c0400980060d4c1fa82f3000e0c1c1dd80bf0012000c05f80b50862001c1db801d00de01a200ec00301260d4c1fa82f3060e05141af833b03420de418a85d68033000c1a983f505e6001c1838421086210a41e383b704920eec1dc83b108b20d7c01180190022055c0348299003a16fc2e180f10a59007613380510a65006621483f5060e0eec1dc84590022024405c80098a06053a003c00900060d7c21483bb000a001c1fa828d029a00b41db820f0052023c071801902560eb41fa83bb02ee0edc10782f3000609241388421004610c41d082f1003a0f0c201811500661454268852a803b090c1fa83bb076e083c124840704b2100405c81a901020084028826d003a04bc2a0828700c500861db8249052609b400e812f0a560a2c031401980460fd400c824b049a030c17b807f080d00661fa8003084210c42c0400980060d7c00383f5051a0534210808f086208bc2c0400780060d7c179804300060d7c018802b07720bcc1a983df000a008c1d6827107ea11641638019076e0eec1fa820f0071000e1fa8021004a106c46483f50042009400182f300120edc14a83af000e0e241c58023007a006431783db07be03140658089008208840448203007300e429940418096086c1078118807b0fd4010802500060bcc00483b7052a0ebc1ba8023029a00c40fa84c906d626042e74025864e0aea010c2f307ea000c1d783890716117417b802308620c1c010828f004a0fd4010828f00060ebc1c482f304fe098417082f707160124011845503e6087c21985ed0112047c020803d082a057c4464041830a129c297402584fe18a40a78433018a032c0128221040e07f410b403d807a0102010c2f30046000c1d7838b07120fd4183841b077223241db8295078207d401040258abe01fc1c8402385e6000c1fa843100460aec31784210852106c01282db078d008e179802305ee00da013c7a70f5205ac38e40218b7214a40f385b4800719fc01386fd0246004c0018391004202f404e40278862000c37e8123002611e41c8812100a6063401083f505e6101c05883ab075202642b2814d002e0324110821301d2021c2514021800619fc01081230721008600186fd07ea19fc02d812300260084058813d080d00861fa84310bb615940dd844106b613340aa814d097a0d440fd83c68007008400183ab0375000e00183f501be19fc05884068043000c027859f00f61572001c00305e61bf41fa84310752101c33f837302420eac0098020800718fc08e81350162176c2b28031004e013402c82f30806233446b80b711ba000c13f404f875200641fa8067026a19fc02c805b023a009c02782f3002e058405880bd080d0586179801911ae159405b803111ba09fc31384030005019e1fa8447086204d406f82f3080e010c17882e7045e019a04ec3a908620e9409084bb032604b42ed842700d6027209ec3f508620ea41d583a50cfe11b40c984ba80430f0c01040bd85e61bf400c813d072a06c405e413d80320fd4218813d032622e209ec161088e10c41d4813d074905860ed801903620fd421883a9036e0eac1e1866a82bf1dac150888882b721ec410822310d105561db828f07d20d3a0a3c8790ef205bc425409d8442027443d400f823a003c0084139873a0e62094c2dd0591043e09c88aa81f31f54391816b0fad02f600980bd12420342078c2ff012a0af2033c1a708cd015e033836c8037043c184400f884e10a404840018012003400784570002015c0a380f9124a004c0aa801b0476237c0b486d708e204a412181ad01e2235c0bf893703a20b9c1e28173121e24fc167848e828f116c4c189a902c1015e01b805711be089202ec3b708820ba446e805d039e0a4430140d98292085203dc1d5028e036403d861e82a70cb419b87fe8297185c49e41498722088209fc14d02960042035c41b085201ac169413d808608ba099c3f5024904be439876f02da2162092c1430c19046601c851b0a2214b429f81470512056c41b4113806200ac0c041118476004a087c481021d0436137860c81fb0e8c06e83c903e103b615a828e81d30e241a983d9114e09e411e40df8976033c1cf40d387ea15840e48339092502de22285650bb612f4018815e8163016402d8400815b106420840ab8f520f3c3d940a591120f3c42b40a18b5e169c0e6848c813f10ec180409b848a234a043c085010d02661fc819c811b07740eb406b80d60862036c34b0c2100be00c85e707e204ba00fc22d029100662ed806d013600bc13b826503c60fe400f8019083610a4213822d093602ac166821913420262017c09b024a18bc046809b04fa09cc03681e304ca10a420d80a10ba200bc04f40a18862))) (q (q (ReplayFast.packedGroup 6 0x106c46481ff07f203040c683b7041e0424133848906c20e8c1cd8239000d0046000841b090d003e0008421003e005c23d800f031a0fe414681130079003e1fc801f002e00042108431006a010c307841b119207fc06081d903a60cec0c683b7041e109c010800d028a0f04005800f019a0f3411f801100d6036c46880470062006409380b3082a105c2b44019828206141298566802f0004210841b0852109c2188465002e0434155400783fe2324244802b082a1992000c00707f20aec00081930912101c16f8003005200561cd8400800f0fe415d80010326101c16f81c7119a08b4232800d00420634001809b056206ec464820f083a110c13b803302660ab409c803e80030fe40e380150032000400388d104ee04cc20e82b1119a00cc00581f080670f3404180c4800f000c003846f05c203f2016c0b101b9000600c801500060e3c1fc800d002a1224012800106dd00964688033015900661fc8019015a121a00cc3f9038e0c740dd801501360c8401b88c9088600341ed803500060e8c0708105001a08ec0018399094e00b444740158006071c012848907f217dc0068021031a0e6411d8133022211ec00c81bb041e00540218039046e17dc4668403034603d401fc23b0cca00ee128833d0a72113c2f0877506ca1cea01cc0a904ed00560dd8014803312241b08019002b071c466800d04760fe415d80030046076400a828500a9009618c848280230ee40c683f9027e0044089828c8043000c2448020801f09d40a181f080170634012805902fa048408e8053002e002c006800307f20e6422b802f07ba17dc01a8369001e11ac0a281d3004e09dc0488093091200840f784b3095e0bac2608039007e094201cc247014100be01785ea804b000c1e4400f8242014c0c683f9025a0a340c083b902260f9407b800e802f000c1fc8465004a04b4146842705ba005a012c00307f2064c20382dd004a0edc32d402585ba119400181c705b204e40a6818d0006041c1cc400b801610a416e842b000611940e3801785b204e2005c00307320e9c1fc8429038e107c212800b002e083409480030192030c18f804b0bee0d8a00bc42907f209dc042808b01d9002e20f800d001623440f28220801710a40e3841f041a002c10e88c906b20122005c3f9085200940068003001608840fe865f0672005a013c003044d0016018845305be00e401380a501f203bc00240338006026c1c7401786c6028a006c4a107f200340c68016801b0fe413b82f50abe0b7c0068079011a0e4403f81d10482065406a83b7040a03fc0d98190801b157c0c6800303160032018c031006500561fa804d026201444c683f5009a015403e81670006039c1c38399000b100c0df807709e20014020817f0596045c00a8061007611fc19281b9037a218202bc3f5009a015403e8133030a100c08a405580fa0fd40b3800300aa0e1c1cc888f04be0294201889080ab029c028c3f5094a0714027c1bf080d01360d880730519012e218806480930b8431481e8808706341fa813b01f6076420340418eb21dbc1e78778807f12a40f7400b801602ea01ec4610336118402a8180805b00b429e4039854e18040a34037852a236427440338be615042e682fd07020cfc25a40318a8202542f9402f805e05140f5832309fe0402016c3930a75005e0018016805702fc14940018476115c000809680530fd4015402389da122a010c02107f200a4011802b8aca176c1a7826100b900a6468841b0882078c1198145005a178a011c5f90042008c1108227005200c42e9843b00fa008c0c68165005608ec01980a5030500ce206815102b900ae0158473067e0bf444f8859113a05440ac80b9018202fc271810b0cc600fc4198095013e015a018c0290042008c1108201028a00b60f584ad096e0e5c2c2402b8ad6171c21e8397097212bc0a881eb05fa051410085d2805300841194023847608cc43d400d8a06087c01181dd05ea003200bc0170dae0e42010c0210a06087c2fd402187f200a42b285db028a157c1fe83ff021e161421c8021074613540d784c6804308a4466813105c6111c0ee805f05de01c402185cb0a7a008419080ea8053111c0ee8023005200360158297001900ae2af82df032900360ee855f0132053416f818d04520fe4133865d011a09dc0e5800d026e0b0c1718391071e06d413580c680530634281844707f20bd40a486d7002d008e0c683f901a6005c36b80d88043144c03685d2803b06ec00cc3f50aca0d3c154826100ba13ba00bc22903ba0fba002c0ab0f69000e179800302660e0c1fa8007055600141d582f7002e0694248801907ea001c00e4017802e140200ec45101890016001838307ea001c00c82f7024a0aac17684510756001401b8666803310c41fa800300ea002c00f82f305e20bdc02184c5000e191c06b81a507560c5c079846d002e0312003c30308b1000e001800706a60fd420d828f04e60cec00c844d09ea133c2f083130bb10066218800708320fd420d82bb00060d4c179828f0c5200940a7847906be09cc0a2833b0a660b042eb401387ea002620d8636800f0bcc1fa800306a6001c15d828f004a18a413f80090026140c46b4013803a086c000400980060bcc1fa80070012004c1a9845906be008c0988431085a07e4110401380060d4c17983f5000e) (ReplayFast.packedGroup 3 0x8ec1fa8407021e000c003800b06c22344069813308da107420d83eb05560a3c058800480170fd420382df00060052003c465000e002c00183f50045002e00083f5080e0d844688025026611b420e81f107d600b2003c4650002122411d83f5080e043c00185f7071a04cc058802306c22344236841b07d60a3c002c0e50566199401d82328003000c1fa800d00020014210841b076e12940ff8043043a234402283a307360f0411c805700450016001800d0002108420d88c903fe0044007838f07f20dbc00580c1031a0edc107800703be07640c98197051a040c15880bf0746122417c82390009001e001800d0002)) (q (ReplayFast.packedGroup 2 0x74000800500060fd40034009804e0012003c3c900b202c40274005800a186c0008619043e004c0ff40058912000c000800506520fd400e8167000a000425d81c3019e0d8423688d707d6071419580af00360a1427881530ffa0cbc44e400580020fd4244801d000a087c30d8619001207fa002c0010912) (ReplayFast.packedGroup 0 0x41e985e6800300bc24480090c32)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17225 : (runProg 6 (evenMask 217) (s17225,get4 s17225 0) p17225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h52 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4549 u38 38) u63 63) u102 102) u127 127)
  have u67 := (R (R (R (R Z4550 u38 38) u63 63) u102 102) u127 127)
  have u5 := (R (R (R (R Z4551 u38 38) u63 63) u102 102) u127 127)
  have u69 := (R (R (R (R Z4552 u38 38) u63 63) u102 102) u127 127)
  have u26 := (R (R (R (R (R Z5372 u38 38) u63 63) u90 90) u102 102) u127 127)
  have u29 := (R (R (R (R (R Z5541 u38 38) u63 63) u93 93) u102 102) u127 127)
  have u43 := (R (R (R (R (R Z5724 u38 38) u63 63) u102 102) u107 107) u127 127)
  have u53 := (R (R (R (R (R Z5749 u38 38) u63 63) u102 102) u117 117) u127 127)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s17225 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7293 u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1373,(R (R Z2877 u117 117) u127 127),Z5960⟩,⟨⟨(R u65 Z415 65),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1761 u102 102),Z3373,Z6284⟩,⟨(R Z704 u80 80),(R u57 (R u43 Z2095 43) 57),Z3866,Z6632⟩,⟨Z1077,(R u62 Z2367 62),(R (R Z5487 u63 63) u127 127),Z6892⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1442 u84 84) u90 90),(R u121 Z2958 121),Z6032⟩,⟨⟨(R u76 Z481 76),(R (R Z7832 u52 52) u116 116),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1827,Z3471,Z6356⟩,⟨(R u71 Z749 71),Z2180,Z4981,(R Z6733 u80 80)⟩,⟨Z1125,Z2454,Z5610,(R Z6939 u80 80)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z7515,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,(R (R Z1605 u93 93) u127 127),(R u121 Z3046 121),Z6116⟩,⟨(R u76 Z592 76),(R (R Z1919 u69 69) u102 102),Z3615,Z6448⟩,⟨(R u65 Z853 65),(R u43 Z2245 43),(R (R Z5050 u63 63) u127 127),(R Z6780 u80 80)⟩,⟨(R u71 Z1161 71),Z2596,(R (R Z5671 u63 63) u127 127),Z7060⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z7632 u52 52) u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1689 65),(R u126 Z3207 126),Z6208⟩,⟨(R (R Z649 u69 69) u93 93),(R u71 Z2016 71),Z3780,Z6524⟩,⟨(R (R Z964 u67 67) u84 84),(R u76 Z2288 76),(R (R Z5291 u63 63) u127 127),Z6832⟩,⟨(R u120 Z1228 120),(R Z2663 u116 116),(R (R (R (R Z5731 u38 38) u63 63) u102 102) u127 127),(R Z7173 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7299 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1379,(R u57 Z2939 57),Z5976⟩,⟨⟨(R u65 Z424 65),(R (R Z7780 u52 52) u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u43 Z1773 43),Z3384,(R Z6300 u80 80)⟩,⟨(R u7 Z713 7),(R u121 Z2126 121),Z3875,Z6660⟩,⟨(R Z1098 u30 30),(R u126 Z2386 126),(R (R Z5502 u63 63) u127 127),Z6918⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7400 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u126 Z1541 126),(R u121 Z2962 121),Z6048⟩,⟨(R u76 Z520 76),Z1846,Z3531,Z6376⟩,⟨(R Z779 u12 12),Z2187,(R (R Z4991 u38 38) u102 102),Z6753⟩,⟨Z1129,(R u104 Z2482 104),Z5626,(R (R Z6969 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R (R Z7529 u28 28) u52 52) u116 116),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64),Z6136⟩,⟨(R (R u76 Z597 76) u80 80),(R (R Z1923 u69 69) u117 117),Z3645,Z6464⟩,⟨(R u26 (R u20 Z879 20) 26),Z2254,(R (R Z5236 u38 38) u102 102),Z6794⟩,⟨(R u71 Z1169 71),Z2611,Z5691,(R Z7069 u80 80)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1698 65),Z3317,(R (R Z6228 u52 52) u116 116)⟩,⟨Z653,(R u71 Z2022 71),Z3823,(R Z6544 u28 28)⟩,⟨(R u20 Z971 20),Z2322,(R (R Z5443 u38 38) u102 102),(R (R (R Z6846 u28 28) u52 52) u116 116)⟩,⟨(R (R Z1282 u90 90) u93 93),(R u53 Z2722 53),(R (R (R (R Z5746 u38 38) u63 63) u102 102) u127 127),(R (R Z7186 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7313,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1389,(R u121 Z2949 121),(R Z5992 u28 28)⟩,⟨⟨Z436,(R (R Z7796 u52 52) u116 116),Z436,Z436⟩,(R (R Z1813 u67 67) u107 107),Z3422,(R Z6316 u80 80)⟩,⟨(R u7 Z720 7),Z2151,Z4935,(R (R Z6704 u52 52) u116 116)⟩,⟨Z1108,Z2401,Z5591,Z6924⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z7442 u52 52) u80 80) u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1553,(R u126 (R u121 Z2996 121) 126),(R Z6064 u28 28)⟩,⟨(R u76 Z574 76),(R u104 Z1855 104),Z3568,Z6404⟩,⟨Z811,(R u43 Z2198 43),(R (R Z5007 u38 38) u102 102),Z6767⟩,⟨(R u7 Z1139 7),Z2507,(R (R Z5646 u63 63) u127 127),(R Z6997 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7584,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1643,(R (R Z3119 u116 116) u128 128),(R Z6176 u80 80)⟩,⟨(R u29 Z609 29),(R u7 Z1993 7),Z3713,Z6484⟩,⟨(R (R Z914 u84 84) u90 90),Z2280,Z5248,(R (R Z6804 u52 52) u116 116)⟩,⟨(R u71 Z1175 71),(R Z2634 u52 52),(R (R Z5709 u38 38) u102 102),(R Z7075 u80 80)⟩⟩,⟨⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z7703 u52 52) u116 116),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,(R u65 Z1704 65),Z3321,Z6244⟩,⟨Z683,(R u120 (R u104 Z2064 104) 120),Z3854,Z6572⟩,⟨Z1023,Z2346,(R (R Z5454 u38 38) u102 102),Z6870⟩,⟨Z1341,(R u62 (R u53 Z2777 53) 62),(R (R Z5773 u63 63) u127 127),Z7241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7351 u52 52) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1393,(R u121 Z2954 121),Z6016⟩,⟨⟨(R u76 Z470 76),(R (R Z7817 u52 52) u116 116),(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R Z1817 u67 67) u107 107),Z3443,(R Z6340 u80 80)⟩,⟨(R u71 Z742 71),Z2164,Z4961,Z6715⟩,⟨Z1119,(R (R Z2448 u107 107) u127 127),(R (R Z5601 u38 38) u102 102),(R Z6933 u80 80)⟩⟩,⟨⟨⟨Z247,Z7497,Z247,Z247⟩,(R Z1600 u93 93),(R u57 Z3022 57),(R (R Z6096 u52 52) u116 116)⟩,⟨(R u76 Z582 76),(R Z1868 u116 116),Z3574,Z6424⟩,⟨(R u65 Z840 65),(R u43 Z2210 43),Z5031,Z6772⟩,⟨(R u7 Z1146 7),(R u121 Z2541 121),(R (R Z5661 u38 38) u102 102),Z7054⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z7616 u52 52) u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1657 u80 80) u128 128),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6192⟩,⟨Z632,(R u104 (R u71 Z2007 71) 104),Z3754,Z6500⟩,⟨(R u20 Z924 20),(R u76 Z2284 76),(R (R Z5261 u38 38) u102 102),(R (R Z6816 u52 52) u116 116)⟩,⟨(R u120 Z1212 120),Z2658,(R (R (R (R Z5716 u38 38) u63 63) u102 102) u127 127),(R (R Z7126 u52 52) u116 116)⟩⟩,⟨⟨⟨Z387,(R (R Z7732 u52 52) u116 116),Z387,Z387⟩,Z1746,Z3351,Z6260⟩,⟨(R Z699 u80 80),(R u104 (R Z2078 u102 102) 104),Z3861,Z6592⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R u62 Z2354 62),(R (R (R (R Z5463 u38 38) u63 63) u102 102) u127 127),(R (R Z6883 u52 52) u116 116)⟩,⟨Z1368,(R u126 Z2816 126),(R (R Z5846 u63 63) u127 127),Z7261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7294 u80 80),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1375,(R u120 (R u104 Z2914 104) 120),Z5964⟩,⟨⟨(R u65 Z418 65),(R (R Z7774 u52 52) u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1765,Z3375,(R (R Z6288 u52 52) u116 116)⟩,⟨Z705,(R u121 Z2115 121),Z3868,Z6644⟩,⟨Z1079,(R u126 Z2377 126),Z5489,Z6894⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7366,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1461 29),(R u121 Z2959 121),Z6036⟩,⟨⟨(R Z491 u90 90),(R (R Z7852 u52 52) u116 116),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1833,Z3472,Z6360⟩,⟨(R u71 Z751 71),Z2183,Z4985,(R (R Z6746 u52 52) u116 116)⟩,⟨Z1126,Z2458,Z5611,(R Z6942 u80 80)⟩⟩,⟨⟨⟨Z287,Z7518,Z287,Z287⟩,Z1606,(R u121 Z3048 121),Z6120⟩,⟨(R (R u76 Z593 76) u80 80),(R (R (R Z1920 u69 69) u102 102) u117 117),Z3616,Z6452⟩,⟨(R u65 Z856 65),(R u43 Z2247 43),Z5210,(R Z6782 u80 80)⟩,⟨(R u71 Z1163 71),(R Z2607 u116 116),Z5685,Z7061⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7636,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1692 65),(R u126 Z3208 126),Z6212⟩,⟨(R (R Z650 u69 69) u93 93),(R u71 Z2018 71),Z3786,(R (R Z6528 u52 52) u116 116)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z2289 u107 107),Z5431,Z6833⟩,⟨(R Z1229 u84 84),(R Z2664 u116 116),(R (R Z5733 u38 38) u102 102),Z7179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7300 u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1384,(R u57 Z2940 57),Z5980⟩,⟨⟨(R u65 Z427 65),Z7791,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u43 Z1782 43),Z3385,(R Z6304 u80 80)⟩,⟨(R u7 Z714 7),(R u121 Z2128 121),Z3881,Z6664⟩,⟨Z1103,(R u126 Z2390 126),(R (R Z5508 u63 63) u127 127),Z6919⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7409 u52 52) u80 80) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u126 Z1542 126),(R u121 Z2963 121),Z6052⟩,⟨(R u76 Z522 76),(R u104 Z1849 104),Z3550,Z6392⟩,⟨(R Z780 u12 12),Z2188,Z4997,(R (R Z6762 u52 52) u116 116)⟩,⟨(R u7 Z1132 7),(R u104 Z2485 104),(R (R Z5631 u63 63) u127 127),Z6978⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z7566 u52 52) u116 116),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1633,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6148⟩,⟨(R (R u76 Z598 76) u80 80),Z1977,Z3656,Z6468⟩,⟨Z897,Z2256,Z5241,Z6795⟩,⟨(R u71 Z1171 71),(R Z2612 u116 116),(R (R Z5692 u63 63) u127 127),(R (R Z7072 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z7665 u52 52) u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1700 65),Z3318,Z6232⟩,⟨Z654,(R u71 Z2023 71),Z3830,(R Z6548 u28 28)⟩,⟨(R u20 Z973 20),Z2334,Z5447,(R (R Z6854 u52 52) u116 116)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u53 Z2731 53),(R (R (R (R Z5752 u38 38) u63 63) u102 102) u127 127),(R Z7193 u80 80)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7325,Z35,Z35⟩,Z1390,(R u121 Z2950 121),Z5996⟩,⟨⟨Z440,(R (R Z7801 u52 52) u116 116),Z440,Z440⟩,(R Z1814 u67 67),Z3425,(R Z6324 u80 80)⟩,⟨(R u7 Z722 7),(R Z2157 u58 58),(R (R Z4936 u63 63) u127 127),Z6708⟩,⟨Z1113,(R u43 Z2402 43),(R (R Z5597 u63 63) u127 127),Z6925⟩⟩,⟨⟨⟨Z141,(R (R (R Z7472 u52 52) u80 80) u116 116),Z141,Z141⟩,(R u29 Z1554 29),(R u126 (R u121 Z2997 121) 126),Z6068⟩,⟨(R u76 Z575 76),(R u104 Z1857 104),Z3569,Z6408⟩,⟨(R u1 Z814 1),(R u43 Z2200 43),(R (R Z5010 u38 38) u102 102),Z6768⟩,⟨(R u7 Z1141 7),(R u57 (R u53 Z2512 53) 57),(R (R Z5652 u63 63) u127 127),(R (R Z7020 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7586 u52 52) u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1654 u128 128),(R Z3120 u128 128),Z6180⟩,⟨(R Z621 u5 5),(R u7 Z1995 7),Z3715,(R (R Z6488 u52 52) u116 116)⟩,⟨(R Z915 u90 90),(R u76 Z2281 76),Z5251,Z6806⟩,⟨Z1182,(R Z2635 u52 52),(R (R Z5710 u38 38) u102 102),(R Z7078 u80 80)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z7716 u52 52) u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1712,Z3326,Z6248⟩,⟨Z684,(R u120 (R u104 Z2073 104) 120),Z3858,Z6576⟩,⟨(R u53 Z1027 53),Z2347,(R (R Z5456 u38 38) u102 102),(R (R Z6872 u52 52) u116 116)⟩,⟨Z1358,(R u62 (R u53 Z2781 53) 62),(R (R Z5782 u63 63) u127 127),Z7244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7353 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u76 Z1426 76),(R u121 Z2955 121),Z6020⟩,⟨⟨Z473,(R (R Z7821 u52 52) u116 116),Z473,Z473⟩,Z1818,Z3445,(R (R (R Z6344 u52 52) u80 80) u116 116)⟩,⟨(R u71 Z745 71),Z2171,Z4964,(R Z6716 u80 80)⟩,⟨Z1121,(R (R Z2450 u107 107) u127 127),(R (R Z5602 u38 38) u102 102),(R (R Z6936 u28 28) u80 80)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z7499 u52 52) u116 116),(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1601 u93 93) u127 127),(R u57 (R u43 Z3032 43) 57),Z6104⟩,⟨(R u76 Z586 76),Z1871,Z3579,Z6428⟩,⟨(R u65 Z843 65),Z2242,(R (R Z5035 u63 63) u127 127),Z6775⟩,⟨(R u7 Z1148 7),(R u121 Z2542 121),(R (R (R (R Z5662 u38 38) u63 63) u102 102) u127 127),Z7055⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7619,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1658 u80 80) u128 128),(R u126 Z3197 126),(R Z6196 u28 28)⟩,⟨Z638,(R u104 (R u71 Z2010 71) 104),Z3762,Z6508⟩,⟨(R u20 Z926 20),Z2285,(R (R Z5263 u38 38) u102 102),Z6818⟩,⟨(R u120 Z1217 120),(R Z2660 u116 116),(R (R Z5725 u38 38) u102 102),(R Z7133 u28 28)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1752,Z3353,Z6264⟩,⟨(R Z700 u80 80),Z2083,Z3862,(R (R Z6596 u52 52) u116 116)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u62 Z2358 62),Z5468,Z6887⟩,⟨Z1369,(R u53 Z2837 53),(R (R Z5852 u63 63) u127 127),Z7262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7297 u28 28) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1376,(R u120 (R u104 Z2920 104) 120),Z5968⟩,⟨⟨(R u65 Z421 65),Z7778,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u43 Z1770 43),Z3376,Z6292⟩,⟨(R u7 Z707 7),(R u121 Z2117 121),Z3873,(R (R Z6648 u52 52) u116 116)⟩,⟨Z1082,(R u126 Z2380 126),(R (R Z5493 u63 63) u127 127),Z6897⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7393 u52 52) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R u121 Z2960 121),Z6040⟩,⟨Z493,(R (R Z1839 u40 40) u52 52),Z3473,(R Z6364 u28 28)⟩,⟨(R Z754 u80 80),Z2185,Z4986,Z6748⟩,⟨Z1127,Z2461,Z5612,Z6955⟩⟩,⟨⟨⟨Z290,(R (R Z7520 u52 52) u116 116),Z290,Z290⟩,Z1614,(R u121 Z3059 121),Z6124⟩,⟨(R (R u76 Z594 76) u80 80),(R (R (R Z1921 u69 69) u102 102) u117 117),Z3618,(R Z6456 u28 28)⟩,⟨Z864,(R u43 Z2248 43),(R (R Z5211 u38 38) u102 102),(R (R (R Z6791 u52 52) u80 80) u116 116)⟩,⟨(R u71 Z1165 71),(R Z2608 u116 116),(R (R Z5686 u63 63) u127 127),Z7064⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7639,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1694 65),(R u126 Z3209 126),Z6220⟩,⟨(R (R Z651 u69 69) u93 93),(R u71 Z2019 71),Z3789,Z6532⟩,⟨(R (R Z967 u67 67) u84 84),Z2310,Z5433,Z6835⟩,⟨(R u121 Z1276 121),Z2665,(R (R (R (R Z5737 u38 38) u63 63) u102 102) u127 127),Z7181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7303 u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1386,(R u57 Z2945 57),Z5984⟩,⟨⟨(R u65 Z428 65),(R (R Z7792 u52 52) u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1788 u3 3),Z3386,(R Z6308 u80 80)⟩,⟨(R u7 Z716 7),Z2136,(R (R Z4926 u38 38) u102 102),(R (R Z6668 u52 52) u116 116)⟩,⟨Z1105,(R u126 Z2393 126),(R (R Z5587 u38 38) u102 102),(R Z6922 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7412 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u126 Z1546 126),(R u121 Z2964 121),Z6056⟩,⟨(R u76 Z525 76),(R u104 Z1851 104),Z3563,(R (R Z6396 u52 52) u116 116)⟩,⟨(R Z783 u12 12),(R u43 Z2194 43),Z5000,(R Z6764 u80 80)⟩,⟨(R u7 Z1135 7),(R u104 Z2491 104),Z5633,Z6988⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z7576 u52 52) u116 116),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1634,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6160⟩,⟨Z599,(R u7 Z1990 7),Z3663,Z6472⟩,⟨Z909,Z2259,(R (R Z5246 u63 63) u127 127),Z6797⟩,⟨(R u71 Z1172 71),Z2613,(R (R Z5701 u63 63) u127 127),(R Z7073 u80 80)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z7671 u52 52) u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1701 65),Z3319,(R Z6236 u80 80)⟩,⟨Z657,(R u104 Z2061 104),Z3833,(R Z6560 u28 28)⟩,⟨(R u20 Z976 20),Z2342,Z5449,(R (R Z6861 u52 52) u116 116)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u53 Z2735 53),Z5766,(R (R (R Z7200 u52 52) u80 80) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7346,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1391,(R u121 Z2951 121),Z6004⟩,⟨⟨(R u26 Z459 26),(R (R Z7806 u52 52) u116 116),(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1815 u67 67) u107 107),Z3427,(R Z6328 u80 80)⟩,⟨(R u7 Z723 7),(R Z2159 u58 58),Z4954,(R (R Z6712 u52 52) u116 116)⟩,⟨Z1114,(R Z2425 u63 63),(R (R Z5598 u38 38) u102 102),Z6928⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z7490,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,Z1584,(R u57 Z3020 57),Z6080⟩,⟨(R u76 Z576 76),Z1859,Z3570,(R Z6412 u28 28)⟩,⟨(R u1 Z817 1),(R u43 Z2206 43),(R (R (R (R Z5011 u38 38) u63 63) u102 102) u127 127),(R Z6769 u28 28)⟩,⟨(R u7 Z1143 7),(R u57 (R u53 Z2518 53) 57),(R (R Z5653 u38 38) u102 102),(R (R Z7036 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1655 u80 80) u128 128),(R (R Z3123 u116 116) u128 128),Z6184⟩,⟨Z626,(R u7 Z1996 7),Z3722,Z6492⟩,⟨Z917,Z2282,(R (R Z5258 u38 38) u102 102),Z6807⟩,⟨(R u20 Z1193 20),(R Z2637 u52 52),(R (R Z5712 u38 38) u102 102),(R (R Z7093 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u104 (R u71 Z367 71) 104),Z7719,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,Z1726,Z3333,Z6252⟩,⟨Z687,(R u120 (R u104 Z2075 104) 120),Z3859,Z6580⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2348,(R (R Z5457 u38 38) u102 102),Z6878⟩,⟨(R (R Z1363 u25 25) u28 28),(R u126 (R u120 Z2809 120) 126),(R (R Z5831 u63 63) u127 127),(R (R Z7246 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7355 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u76 Z1430 76),(R u121 Z2956 121),(R (R Z6024 u52 52) u116 116)⟩,⟨⟨(R u76 Z477 76),(R (R Z7828 u52 52) u116 116),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1820,Z3469,(R Z6348 u80 80)⟩,⟨(R u71 Z746 71),Z2173,(R (R Z4965 u63 63) u127 127),(R (R Z6729 u52 52) u116 116)⟩,⟨Z1123,(R (R Z2452 u107 107) u127 127),(R (R Z5603 u38 38) u102 102),(R Z6937 u80 80)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z7508,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R (R Z1602 u93 93) u127 127),(R u57 Z3033 57),Z6108⟩,⟨(R u76 Z587 76),(R u53 Z1885 53),Z3589,Z6440⟩,⟨(R u65 Z849 65),(R u43 Z2243 43),(R (R Z5041 u63 63) u127 127),(R (R Z6777 u52 52) u116 116)⟩,⟨(R u7 Z1149 7),(R (R Z2581 u52 52) u58 58),Z5665,(R Z7058 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z7628 u52 52) u116 116),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1659,(R u126 Z3198 126),Z6200⟩,⟨(R (R Z646 u69 69) u93 93),(R u104 (R u71 Z2012 71) 104),Z3763,Z6512⟩,⟨(R Z943 u3 3),(R u76 Z2286 76),(R (R Z5266 u38 38) u102 102),(R (R Z6827 u52 52) u116 116)⟩,⟨(R u120 Z1223 120),(R Z2661 u116 116),(R (R Z5727 u38 38) u102 102),(R (R Z7156 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z7755 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1754,Z3355,Z6268⟩,⟨(R Z701 u80 80),(R u57 (R u43 Z2086 43) 57),Z3863,Z6600⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u62 Z2360 62),(R (R Z5472 u63 63) u127 127),Z6888⟩,⟨Z1370,(R u120 Z2857 120),(R (R Z5868 u63 63) u127 127),(R (R Z7276 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7298 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1377,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z5972 u80 80)⟩,⟨⟨(R u65 Z422 65),Z7779,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1771,Z3382,(R Z6296 u80 80)⟩,⟨(R u7 Z710 7),(R u121 Z2119 121),Z3874,Z6652⟩,⟨Z1088,(R u126 Z2384 126),Z5501,(R (R Z6899 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7398 u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R u121 Z2961 121),(R Z6044 u80 80)⟩,⟨(R (R Z514 u3 3) u12 12),(R u104 Z1845 104),Z3503,Z6368⟩,⟨Z774,Z2186,(R (R Z4990 u63 63) u127 127),Z6750⟩,⟨Z1128,(R (R Z2480 u40 40) u64 64),(R (R Z5616 u63 63) u127 127),(R (R Z6957 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7527 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3071,Z6128⟩,⟨(R (R u76 Z595 76) u80 80),(R (R (R Z1922 u69 69) u102 102) u117 117),Z3620,Z6460⟩,⟨(R u26 (R u20 Z875 20) 26),(R u43 Z2250 43),(R (R Z5221 u63 63) u127 127),Z6793⟩,⟨(R u71 Z1167 71),(R Z2610 u116 116),Z5688,(R Z7068 u80 80)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7648 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1695 65),(R (R u126 Z3210 126) u128 128),Z6224⟩,⟨Z652,(R u71 Z2021 71),Z3792,(R Z6536 u28 28)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z2318 u61 61),(R (R Z5442 u63 63) u127 127),(R (R Z6837 u52 52) u116 116)⟩,⟨(R u121 Z1277 121),(R u53 Z2720 53),(R (R (R (R Z5742 u38 38) u63 63) u102 102) u127 127),Z7184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7309,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1388,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z5988⟩,⟨⟨(R u65 Z431 65),(R (R Z7794 u52 52) u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1794,Z3388,(R (R Z6312 u28 28) u80 80)⟩,⟨(R u7 Z719 7),Z2145,Z4929,Z6672⟩,⟨Z1107,(R Z2396 u102 102),Z5588,Z6923⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z7421 u52 52) u80 80) u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1547 u90 90) u93 93),(R u126 (R u121 Z2992 121) 126),Z6060⟩,⟨(R (R Z545 u67 67) u107 107),Z1853,Z3564,Z6400⟩,⟨(R Z784 u12 12),(R u43 Z2196 43),(R (R Z5001 u63 63) u127 127),Z6765⟩,⟨(R u7 Z1137 7),(R (R Z2503 u80 80) u128 128),(R (R Z5637 u63 63) u127 127),(R (R Z6990 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7581,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1637,(R (R Z3118 u116 116) u128 128),Z6172⟩,⟨(R u29 Z605 29),(R u7 Z1992 7),Z3708,Z6480⟩,⟨(R (R Z911 u84 84) u90 90),Z2279,(R (R Z5247 u38 38) u102 102),Z6802⟩,⟨(R u71 Z1174 71),Z2632,(R (R Z5707 u63 63) u127 127),(R Z7074 u80 80)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7693 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1703 65),Z3320,Z6240⟩,⟨Z663,(R u120 (R u104 Z2062 104) 120),Z3835,(R (R (R Z6564 u28 28) u52 52) u116 116)⟩,⟨(R u20 Z982 20),Z2344,(R (R Z5453 u63 63) u127 127),(R (R Z6867 u52 52) u116 116)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2772,Z5772,Z7204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7349,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1392,(R u121 Z2953 121),Z6008⟩,⟨⟨(R u76 Z467 76),(R (R Z7813 u52 52) u116 116),(R u76 Z467 76),(R u76 Z467 76)⟩,(R (R Z1816 u67 67) u107 107),Z3441,(R Z6336 u80 80)⟩,⟨(R u7 Z725 7),(R Z2162 u58 58),(R (R Z4955 u38 38) u102 102),Z6713⟩,⟨Z1116,Z2431,(R (R Z5600 u38 38) u102 102),(R Z6932 u80 80)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z7494,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1585,(R u57 (R u43 Z3021 43) 57),Z6092⟩,⟨(R u76 Z580 76),(R u104 Z1862 104),Z3572,Z6416⟩,⟨(R u1 Z823 1),(R u43 Z2207 43),Z5029,Z6770⟩,⟨(R u7 Z1145 7),(R u121 Z2535 121),(R (R Z5656 u38 38) u102 102),(R (R Z7051 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z7603 u52 52) u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1656 u80 80) u128 128),(R u126 (R u121 Z3156 121) 126),Z6188⟩,⟨Z629,(R u7 Z1997 7),Z3737,(R Z6496 u28 28)⟩,⟨(R u20 Z922 20),(R u76 Z2283 76),(R (R Z5260 u38 38) u102 102),Z6814⟩,⟨(R Z1206 u56 56),(R Z2638 u52 52),(R (R Z5715 u38 38) u102 102),(R (R Z7105 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z7728 u52 52) u116 116),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,Z1741,Z3339,(R Z6256 u28 28)⟩,⟨Z696,(R u120 (R u104 Z2076 104) 120),Z3860,Z6588⟩,⟨(R (R Z1072 u69 69) u117 117),(R u62 Z2351 62),(R (R Z5459 u38 38) u102 102),(R (R Z6879 u52 52) u116 116)⟩,⟨(R (R Z1364 u25 25) u28 28),(R u126 (R u120 Z2813 120) 126),(R (R Z5837 u63 63) u127 127),Z7258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7358 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u76 Z1439 76),(R u121 Z2957 121),Z6028⟩,⟨⟨(R u76 Z479 76),(R (R Z7830 u52 52) u116 116),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1822,Z3470,Z6352⟩,⟨(R u71 Z748 71),Z2177,(R (R Z4980 u38 38) u102 102),Z6732⟩,⟨Z1124,(R (R Z2453 u107 107) u127 127),(R (R Z5606 u38 38) u102 102),(R Z6938 u80 80)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z7513,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R (R Z1603 u93 93) u127 127),(R u57 (R u43 Z3034 43) 57),(R Z6112 u80 80)⟩,⟨(R u76 Z588 76),(R (R Z1893 u5 5) u38 38),Z3591,(R (R Z6444 u52 52) u116 116)⟩,⟨(R u65 Z851 65),(R u43 Z2244 43),Z5049,(R Z6779 u80 80)⟩,⟨(R u71 Z1158 71),(R (R Z2582 u52 52) u58 58),Z5670,Z7059⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z7630 u52 52) u116 116),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u1 Z1672 1),(R u126 Z3199 126),Z6204⟩,⟨(R Z647 u69 69),(R u104 (R u71 Z2013 71) 104),Z3776,Z6520⟩,⟨Z958,(R u76 Z2287 76),(R (R (R (R Z5267 u38 38) u63 63) u102 102) u127 127),Z6830⟩,⟨(R u120 Z1224 120),(R Z2662 u116 116),(R (R Z5730 u38 38) u102 102),(R (R Z7170 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z405 1),(R Z7763 u28 28),(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1760 u102 102),Z3372,Z6272⟩,⟨(R Z702 u80 80),(R u57 Z2089 57),Z3864,Z6608⟩,⟨Z1076,(R u62 Z2364 62),Z5483,(R Z6891 u28 28)⟩,⟨Z1372,(R u120 Z2858 120),Z5956,(R (R Z7288 u52 52) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17225 ok17225)
