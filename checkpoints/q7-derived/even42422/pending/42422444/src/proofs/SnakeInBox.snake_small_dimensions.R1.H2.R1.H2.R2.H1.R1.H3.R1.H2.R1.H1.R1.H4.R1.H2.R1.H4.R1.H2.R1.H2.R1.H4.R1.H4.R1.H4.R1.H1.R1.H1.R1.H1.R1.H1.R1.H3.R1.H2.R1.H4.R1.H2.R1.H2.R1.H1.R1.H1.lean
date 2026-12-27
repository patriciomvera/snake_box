import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s36376 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 6051225692985136201750) (lf 90117)) (node (lf 15101075617) (lf 139647037456470) (lf 999906881227702320) (lf 15101075617)) (node (lf 14161584323) (lf 9150566947541339553850) (lf 14161584323) (lf 14161584323)) (node (lf 8121032777) (lf 720657306387382280) (lf 8121032777) (lf 8121032777))) (node (node (lf 95117487743109) (lf 774704906874748956) (lf 7453223280784909303834) (lf 95117487743109)) (node (lf 11611234467) (lf 1116978477548503068) (lf 8560226107782356140102) (lf 11611234467)) (node (lf 7449862223) (lf 1117019159478976596) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 936839987327189000) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190509587) (lf 105557411659787) (lf 8191264183819008819232) (lf 46731190509587)) (node (lf 3959857203) (lf 1116987273641639980) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961290) (lf 1103475377126588436) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 7305586270103599759372) (lf 3514795) (lf 3514795))) (node (node (lf 10478164982626875768844) (lf 1144016569262653498) (lf 7969786164642314584102) (lf 10478164982626875768844)) (node (lf 12685107357) (lf 837769591081353270) (lf 12685107357) (lf 12685107357)) (node (lf 53332690051105) (lf 134702523793446) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309873) (lf 7969885229540465754124) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138823) (lf 3539301) (lf 7453223278585886048278) (lf 1138823)) (node (lf 12013854883) (lf 1117015862219309152) (lf 999903583229689918) (lf 12013854883)) (node (lf 56629748359235) (lf 1035933474257272896) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826438291535) (lf 765694402843820040) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81605370723245044590002182) (lf 85767544340491) (lf 107764488814618) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 9150620974244193681436) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 9371981937213971415130) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 13154844680) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 126452897726516) (lf 7969759141945038684196) (lf 12282159251)) (node (lf 34638307581975) (lf 1116992771199516724) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253801626) (lf 1103486372377247766) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 6051252709085342334988) (lf 3260687) (lf 3260687))) (node (node (lf 6936696433977169445004) (lf 9060384840) (lf 891820489499525158) (lf 6936696433977169445004)) (node (lf 96114251522628260181950494) (lf 1008906378532159542) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709890896033) (lf 1103500667370799146) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506491) (lf 7010456383720266088468) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3506547) (lf 909828289865531414) (lf 2483200005)) (node (lf 1368103) (lf 9371720694350722990108) (lf 1071967774337515594) (lf 1368103)) (node (lf 57730333745223) (lf 119852807913544) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927409) (lf 107762474500104) (lf 16040927409) (lf 16040927409))) (node (node (lf 1187857) (lf 1144000075715018763) (lf 7969903251635556663322) (lf 1187857)) (node (lf 3154468903) (lf 8043600165833586163756) (lf 3154468903) (lf 3154468903)) (node (lf 1531274456747122708) (lf 134701583253512) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1007709) (lf 118760409858056) (lf 1007709) (lf 1007709))) (node (node (lf 118759605059732) (lf 100061329932299) (lf 999900283352629284) (lf 118759605059732)) (node (lf 135802505322647) (lf 1035933474257109044) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304989) (lf 134703329001498) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 6272640659568023879692) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 136348770959432) (lf 7969930279830390702118) (lf 6375858207)) (node (lf 140200551833759) (lf 8486484158687564480566) (lf 140200551833759) (lf 140200551833759)) (node (lf 195720049868836) (lf 1103509464806129726) (lf 195720049868836) (lf 195720049868836)) (node (lf 3211591) (lf 6494001592850987663380) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 8191327228716233981974) (lf 9740205138888510980100)) (node (lf 3288637449) (lf 9150404801462079504412) (lf 8560289153779092930622) (lf 3288637449)) (node (lf 981897982089117834) (lf 1144037459110920264) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 792723697592205320) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 981879282806915079) (lf 7453232291282698944544) (lf 14027202705)) (node (lf 1450033) (lf 94563637723180) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 1103472078054785036) (lf 66526963769431) (lf 66526963769431)) (node (lf 140203773386943) (lf 1044949469739221000) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073868947) (lf 102263641669690) (lf 8781559996377811468324) (lf 120409073868947)) (node (lf 11585104751532957909018) (lf 119852807929908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658223678075989245982) (lf 1103503965234642976) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408169) (lf 7305703363693911605260) (lf 3408169) (lf 3408169))) (node (node (lf 10625756950164884652048) (lf 136347495596043) (lf 7674755355251759988778) (lf 10625756950164884652048)) (node (lf 106115691389089) (lf 1008908577555415098) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777063) (lf 972888578441543754) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 999900282278887444) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286727) (lf 3342687) (lf 7453178242589612261398) (lf 286727)) (node (lf 2885984291) (lf 1008926172627337306) (lf 8191246178216592326704) (lf 2885984291)) (node (lf 15235342531) (lf 9371981919621785370682) (lf 15235342531) (lf 15235342531)) (node (lf 16712016103) (lf 101165002031112) (lf 16712016103) (lf 16712016103))) (node (node (lf 702640716170477700) (lf 85771235524636) (lf 7305658335394219212826) (lf 702640716170477700)) (node (lf 6862972516324592599178) (lf 1008892084881096732) (lf 8560289158177139441734) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 1035947767908483158) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 792726996127137800) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182836931262867980292) (lf 9328721972) (lf 6272640672762163413028) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 8486511174787770613804) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825607806998102042) (lf 1103492969312894996) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 6125012663782550487052) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682651) (lf 105562445086784) (lf 891813892429758502) (lf 121506840682651)) (node (lf 864795044787617948) (lf 8486340043499488362550) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332287299617) (lf 1103490771497566246) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 8560199054298754662412) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3457383) (lf 7453232285785140805654) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1117019159478976519) (lf 114362364133456) (lf 8338730055520019054755)) (node (lf 56630151012419) (lf 1035933474257289280) (lf 56630151012419) (lf 56630151012419)) (node (lf 13503584176538181550126) (lf 909809593067159560) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433745) (lf 85771235803164) (lf 999900282681540634) (lf 1433745)) (node (lf 97318390243469) (lf 837764092583641132) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (node (lf 206716307046488) (lf 118759604551688) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12416376981) (lf 136348770959412) (lf 7305703376888051138596) (lf 12416376981)) (node (lf 11437512784544503578646) (lf 102260219002932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321755) (lf 1103496267982045206) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 882793497290342412) (lf 3195157) (lf 3195157))) (node (node (lf 8117414155484147122316) (lf 119855827861576) (lf 999906880556613670) (lf 8117414155484147122316)) (node (lf 140200686117051) (lf 100061330178102) (lf 140200686117051) (lf 140200686117051)) (node (lf 1013431976714698912) (lf 1103492971191943216) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244351) (lf 6272613642368306118676) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 7453340372176197894166) (lf 11074183301)) (node (lf 127005875298467) (lf 85767544537116) (lf 1044953873154637912) (lf 127005875298467)) (node (lf 48933703852041) (lf 139646433132616) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973810352) (lf 747685501624123400) (lf 15973810352) (lf 15973810352))) (node (node (lf 5435957261) (lf 819749693805658123) (lf 6125057710773940551712) (lf 5435957261)) (node (lf 7449468967) (lf 837764094328520748) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 134703462531080) (lf 48934106488855) (lf 48934106488855)) (node (lf 1810621) (lf 909835981346619400) (lf 1810621) (lf 1810621))) (node (node (lf 50031738724379) (lf 1008906381149601846) (lf 7969849213937586257956) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 5771952180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034767) (lf 1103500666297057306) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440925) (lf 7453232280287582666764) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 139647305891912) (lf 8560289140584953397286) (lf 14966595743)) (node (lf 9371810785588751483038) (lf 9150593966940080570422) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 111063828750410) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 7674593213570546450452) (lf 3424585) (lf 3424585)))) (node (node (node (lf 352267) (lf 3383707) (lf 6272613645666841002010) (lf 352267)) (node (lf 1333122667527847972) (lf 9150422815860589019164) (lf 999907982081507398) (lf 1333122667527847972)) (node (lf 1495245659191197708) (lf 119852807929940) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 2007267) (lf 891802890870751240) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1008900880973791243) (lf 7453250305681208459296) (lf 1812111379)) (node (lf 4362477585) (lf 1035922479140896812) (lf 4362477585) (lf 4362477585)) (node (lf 66526426865737) (lf 134702523580428) (lf 66526426865737) (lf 66526426865737)) (node (lf 140203706269886) (lf 1044957166320730120) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 8043618171440365453450) (lf 102263910203450) (lf 8560262117887677497380) (lf 8043618171440365453450)) (node (lf 105016045559963) (lf 139646433148980) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862863) (lf 1103475378200330276) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 909828289194442764) (lf 3195179) (lf 3195179))) (node (node (lf 123705863954589) (lf 119855827861590) (lf 107764488994864) (lf 123705863954589)) (node (lf 106115557105825) (lf 102260353433658) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394278) (lf 1103509466550960216) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473749) (lf 972885281584381972) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 7453205264187376533526) (lf 286739)) (node (lf 6644097059) (lf 1144034161180262490) (lf 8781560002974881234992) (lf 6644097059)) (node (lf 13222035588) (lf 981890277923422272) (lf 13222035588) (lf 13222035588)) (node (lf 16040681643) (lf 936830091722391560) (lf 16040681643) (lf 16040681643))) (node (node (lf 139275) (lf 837755296490422283) (lf 828755800259641370) (lf 139275)) (node (lf 24741897609229) (lf 1008892084881113116) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1117015860944044118) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 999892582073188360) (lf 7986798647) (lf 7986798647))) (node (node (lf 85771907383428) (lf 9060401204) (lf 7305658340891777351716) (lf 85771907383428)) (node (lf 837769598262853778) (lf 837769590141796404) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439131) (lf 1103509461987557396) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 7010456379322219577356) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 981890281211904064) (lf 999900283486847014) (lf 103914386186381)) (node (lf 35738356211759) (lf 864791189785149494) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944727638820388896) (lf 1103500667102363686) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408183) (lf 8560289126291302236172) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3285391) (lf 8560036930209727168534) (lf 1597587)) (node (lf 434213) (lf 1144040757645852683) (lf 909835988728627270) (lf 434213)) (node (lf 113263053914246) (lf 8486484164185122619456) (lf 113263053914246) (lf 113263053914246)) (node (lf 1958063) (lf 1044917583901540360) (lf 1958063) (lf 1958063))) (node (node (lf 1695883) (lf 1008892084880637963) (lf 8560145018799807512602) (lf 1695883)) (node (lf 792728653582860428) (lf 94563771777068) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 16443277435) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 107764890714120) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139159) (lf 837769595577647158) (lf 8560081973902582349860) (lf 14564139159)) (node (lf 105015777091751) (lf 1035930175722176564) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 1103512760656707606) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 6272631652368769122316) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 123151745351691) (lf 7969885243834116915238) (lf 2214846487)) (node (lf 140200686117039) (lf 1116992771199762486) (lf 140200686117039) (lf 140200686117039)) (node (lf 843875) (lf 134703463465030) (lf 843875) (lf 843875)) (node (lf 3350935) (lf 7453205263087864905748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3506553) (lf 891820488425783318) (lf 73735)) (node (lf 1035927981531652230) (lf 1035913683047710748) (lf 7453376422963449479230) (lf 1035927981531652230)) (node (lf 12101532530700077023240) (lf 136347495612488) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1007735) (lf 891800691847462920) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 864785690750451723) (lf 882795697655808032) (lf 3288604689)) (node (lf 12819243183) (lf 9150422824656682041388) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 134704670638088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529118) (lf 1044943972181000200) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590957988797898440714) (lf 1035927976698888203) (lf 972885282658123812) (lf 85232590957988797898440714)) (node (lf 136902151184567) (lf 136347495497780) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701903) (lf 1103473178908606496) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178785) (lf 7010528436916257636364) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 119855827861588) (lf 936849888971980842) (lf 12819095703)) (node (lf 35738356162593) (lf 864793388674187322) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 134705074176094) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260747) (lf 7453250299084138692628) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1400971) (lf 3506559) (lf 7305631313796454940698) (lf 1400971)) (node (lf 32438747504683) (lf 8265006121918684200988) (lf 972891881875374160) (lf 32438747504683)) (node (lf 5436465223) (lf 139646433149012) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 1044925280483049480) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 1116987273641295883) (lf 909828290536620064) (lf 10403094675)) (node (lf 12953460911) (lf 981879282807242796) (lf 12953460911) (lf 12953460911)) (node (lf 16644833497) (lf 1103496267310956556) (lf 16644833497) (lf 16644833497)) (node (lf 3219847) (lf 6272559594774731063308) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236557) (lf 981886982677020730) (lf 7010528451209908797478) (lf 18143888236557)) (node (lf 102816351084699) (lf 1144034160575987764) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144037465621479630) (lf 134703329083428) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326251) (lf 8191210129628363997196) (lf 3326251) (lf 3326251))) (node (node (lf 10805813393) (lf 123151745466379) (lf 972878686393663536) (lf 10805813393)) (node (lf 869299194305052832) (lf 1116994970223018042) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9076870067985174806694) (lf 720652908340805640) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408215) (lf 7969885233938512265236) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 6493992586751244533782) (lf 1138821)) (node (lf 11476967587) (lf 1035951066443415563) (lf 107764891713598) (lf 11476967587)) (node (lf 1613956) (lf 1144019866924679232) (lf 1613956) (lf 1613956)) (node (lf 15973564586) (lf 693636807732150280) (lf 15973564586) (lf 15973564586))) (node (node (lf 253963) (lf 85770967253020) (lf 7674611231267590848538) (lf 253963)) (node (lf 1351104630041640972) (lf 8486484144393913319452) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465225) (lf 8486511200076538052698) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 909823886718533640) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777031044682629126) (lf 119856096297012) (lf 6494019616045590200356) (lf 10256777031044682629126)) (node (lf 169328347742228) (lf 100061329932340) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 1103472078725873686) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 7674539165976971395084) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638221) (lf 1035933476740448320) (lf 7453340380972290916390) (lf 103914654638221)) (node (lf 69823216705591) (lf 9371810780636921724982) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 107763549036586) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359035) (lf 8191029990041315360788) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 7453277321781414592534) (lf 1409359877)) (node (lf 94569074278532) (lf 1144050654123114616) (lf 1044943977549987910) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 9150620994035402981440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718439) (lf 765696601867108360) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433759) (lf 1035913685531148316) (lf 7453376403172240179226) (lf 1433759)) (node (lf 3288719403) (lf 1116987273641361452) (lf 3288719403) (lf 3288719403)) (node (lf 1531274456747122770) (lf 134700509380616) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1121530463204868280) (lf 999903577189629960) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14564139169) (lf 100064618512438) (lf 891813892295540772) (lf 14564139169)) (node (lf 105015642841255) (lf 105558753935412) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820701) (lf 1103475377529241626) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 7305649320498383061004) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 126450682888203) (lf 7969903258232626429990) (lf 4228112411)) (node (lf 140200551866551) (lf 1035927976699150390) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504007363) (lf 134703329296446) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 882795696850501652) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1237127) (lf 3375485) (lf 7674755344256643710998) (lf 1237127)) (node (lf 7046750245) (lf 819740899860201500) (lf 7674755366246876266558) (lf 7046750245)) (node (lf 6107521091) (lf 1117012562409111624) (lf 6107521091) (lf 6107521091)) (node (lf 1007715) (lf 999887084514967560) (lf 1007715) (lf 1007715))) (node (node (lf 11879456909) (lf 94563637493771) (lf 8560027928508030550048) (lf 11879456909)) (node (lf 16040452267) (lf 8043645201829859950636) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 1103463281961631756) (lf 53332287348821) (lf 53332287348821)) (node (lf 115457101795695841518534718) (lf 1044946171204288520) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 102814874558611) (lf 1144014369366392843) (lf 7969885242734605287460) (lf 102814874558611)) (node (lf 1531963) (lf 123151745450036) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 134703329050656) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293473) (lf 8191120057635816423436) (lf 3293473) (lf 3293473))) (node (node (lf 53330676293663) (lf 123154631229524) (lf 936856486041747498) (lf 53330676293663)) (node (lf 175926222913568) (lf 9150449853951027707962) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798886) (lf 1103496271203270726) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440973) (lf 7969786154746709934100) (lf 3440973) (lf 3440973)))) (node (node (node (lf 3020038157) (lf 102263909990407) (lf 6493992588950267789338) (lf 3020038157)) (node (lf 10994520702001000833034) (lf 85767678918684) (lf 1044953873959944280) (lf 10994520702001000833034)) (node (lf 6375989323) (lf 1144034160575987796) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 855775192826560520) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 100059182432267) (lf 999906880153960480) (lf 12013756563)) (node (lf 12953460881) (lf 1144008871808499756) (lf 12953460881) (lf 12953460881)) (node (lf 51133398278171) (lf 1103466581033435156) (lf 51133398278171) (lf 51133398278171)) (node (lf 3285391) (lf 7453151215494289850380) (lf 3285391) (lf 3285391))) (node (node (lf 51129505521677) (lf 1035930178205564986) (lf 8560054953404329705510) (lf 51129505521677)) (node (lf 846779546229620890) (lf 1117019159478976564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1144037465621381278) (lf 1103500666968145956) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3457325) (lf 972885281047511052) (lf 3457325) (lf 3457325))) (node (node (lf 123705863938193) (lf 126453166162006) (lf 7969849220534656024624) (lf 123705863938193)) (node (lf 5033746499) (lf 1035930175722405946) (lf 5033746499) (lf 5033746499)) (node (lf 860263) (lf 909804095508938760) (lf 860263) (lf 860263)) (node (lf 3359067) (lf 8560199058696801173524) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 6125012669280108625942) (lf 155653)) (node (lf 123708011454609) (lf 139646433148939) (lf 7453376415266868084784) (lf 123708011454609)) (node (lf 15235326147) (lf 9371927876426256826426) (lf 15235326147) (lf 15235326147)) (node (lf 991337) (lf 738671705165299720) (lf 991337) (lf 991337))) (node (node (lf 95118293082253) (lf 774704900767711243) (lf 8560027925209495666714) (lf 95118293082253)) (node (lf 12550774955) (lf 1144000075715379228) (lf 8781587036667273412678) (lf 12550774955)) (node (lf 14027448523) (lf 1144040757645852756) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 972868784883023880) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190509573) (lf 105562444922932) (lf 8560199065293870940192) (lf 46731190509573)) (node (lf 3959873587) (lf 1144008871808516140) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 1103486372243030036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 7453160222693544607756) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397525) (lf 105562176553024) (lf 8560081975002093977638) (lf 88521223397525)) (node (lf 12953559213) (lf 837769591886659638) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 101166210834470) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 8560181039900245147660) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3359079) (lf 6494001593950499291158) (lf 1204359)) (node (lf 15235080355) (lf 1144037459715145824) (lf 1044939579503476798) (lf 15235080355)) (node (lf 47834058006599) (lf 1116998268757901376) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438291503) (lf 792716001010696200) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187979) (lf 85771235786780) (lf 891813891624452122) (lf 1187979)) (node (lf 103915460059301) (lf 9371981903129110954012) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206735) (lf 9372063002007264231514) (lf 15101206735) (lf 15101206735)) (node (lf 1693419988264484952) (lf 108863999754248) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282224791) (lf 126450682724363) (lf 828759099465662500) (lf 12282224791)) (node (lf 65425170161687) (lf 1144014369366392884) (lf 65425170161687) (lf 65425170161687)) (node (lf 990912328639266970) (lf 134703328968726) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 6125039685380314759180) (lf 3293455) (lf 3293455))) (node (node (lf 8117288054694580748428) (lf 9328820296) (lf 909834888009039910) (lf 8117288054694580748428)) (node (lf 106115691405495) (lf 1035927976699035702) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709622460577) (lf 1103509463463952426) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522875) (lf 882790199292280852) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 999900282413105174) (lf 10000375941)) (node (lf 3691372583) (lf 819740897712701468) (lf 972891881070067792) (lf 3691372583)) (node (lf 48933166964745) (lf 123151745450056) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040730801) (lf 909811792090447880) (lf 16040730801) (lf 16040730801))) (node (node (lf 1140957193) (lf 1144000076588236828) (lf 8560199061995336056858) (lf 1140957193)) (node (lf 4228243499) (lf 8486322023603420708908) (lf 4228243499) (lf 4228243499)) (node (lf 48934106587159) (lf 16443179016) (lf 48934106587159) (lf 48934106587159)) (node (lf 25502367836) (lf 122058944790536) (lf 25502367836) (lf 25502367836))) (node (node (lf 118759605141654) (lf 100064886964278) (lf 1044936279626416164) (lf 118759605141654)) (node (lf 7010591510958326464662) (lf 1116998268757737524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160135155868) (lf 1103492969715548186) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326235) (lf 828753600296828940) (lf 3326235) (lf 3326235))) (node (node (lf 10805829787) (lf 139646433034247) (lf 8191291208715307974694) (lf 10805829787)) (node (lf 7084410014100092207262) (lf 9150566945342316298294) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 195720049868836) (lf 134703463563334) (lf 195720049868836) (lf 195720049868836)) (node (lf 3227975) (lf 882796796362145812) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 3506557) (lf 8560262110191096102934) (lf 1138699)) (node (lf 7046832165) (lf 9371765730346996776988) (lf 909835989533933638) (lf 7046832165)) (node (lf 5436432397) (lf 1117019159478976584) (lf 5436432397) (lf 5436432397)) (node (lf 679987) (lf 101166075904008) (lf 679987) (lf 679987))) (node (node (lf 936845490254913676) (lf 981879282806915083) (lf 8191102054232423186464) (lf 936845490254913676)) (node (lf 35737416622125) (lf 94563771940908) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882121) (lf 1103473177566429196) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243271902) (lf 999917870841004040) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6862900449933387776138) (lf 102259413696523) (lf 7969930278730879074340) (lf 6862900449933387776138)) (node (lf 11585104751532957843482) (lf 123151745466420) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025195727) (lf 1103509462792863776) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 7453277316283856453644) (lf 3457321) (lf 3457321))) (node (node (lf 10625756967207516225552) (lf 136348770959444) (lf 7969903260431649685546) (lf 10625756967207516225552)) (node (lf 106115691323553) (lf 1035930175722291258) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 1103500669920936016) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375445) (lf 7453340371076686266388) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 8191048005539336503318) (lf 155659)) (node (lf 6644080675) (lf 1035947767908483083) (lf 7674755358550294872112) (lf 6644080675)) (node (lf 14161633475) (lf 9372062984415078187066) (lf 14161633475) (lf 14161633475)) (node (lf 16644907238) (lf 107762071797768) (lf 16644907238) (lf 16644907238))) (node (node (lf 774698310208405636) (lf 819740897712504843) (lf 7453232287984164061210) (lf 774698310208405636)) (node (lf 1417261) (lf 1035913683047972892) (lf 8191327260602071187536) (lf 1417261)) (node (lf 13893198023) (lf 1117012562409111638) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 855777391849848840) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981046450943836164) (lf 5637570567) (lf 6494001601647080685604) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 9150593961442522431532) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350227) (lf 1103496267847827476) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227913) (lf 6272586616372495335436) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 105562176667712) (lf 909828290939273254) (lf 86322065875085)) (node (lf 1564735) (lf 9150422830154240180278) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1103492970520854566) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506485) (lf 8781559983183671934988) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3539303) (lf 7674593214670058078230) (lf 1335435)) (node (lf 1351717) (lf 1117019159478976523) (lf 118760410644568) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1116998268757917760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958119) (lf 936831191234035720) (lf 1958119) (lf 1958119))) (node (node (lf 1695889) (lf 981870486713761803) (lf 7305766421785276301338) (lf 1695889)) (node (lf 103915728511117) (lf 864785690750517292) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 9372063008604333998182) (lf 5839167571) (lf 5839167571)) (node (lf 136905775456473) (lf 122058139484168) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563860629) (lf 139646432870411) (lf 7453277329477995986980) (lf 14563860629)) (node (lf 11437512784544503480342) (lf 102260353220660) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869909) (lf 1103500666028621846) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 7305631306099873546252) (lf 3227925) (lf 3227925))) (node (node (lf 8117414157133615890572) (lf 119852807815179) (lf 1044942876830400550) (lf 8117414157133615890572)) (node (lf 106115691372719) (lf 981884780365381686) (lf 106115691372719) (lf 106115691372719)) (node (lf 1013431976446263456) (lf 909823890007081008) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277119) (lf 828750302298767380) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 7969849206241004863510) (lf 13221666949)) (node (lf 819750800901554310) (lf 85767678754844) (lf 1044957171689521246) (lf 819750800901554310)) (node (lf 57729796874249) (lf 119852807929928) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973613744) (lf 765699900402040840) (lf 15973613744) (lf 15973613744))) (node (node (lf 2214731785) (lf 819749699509993516) (lf 6272631663363885400096) (lf 2214731785)) (node (lf 7449600047) (lf 837764094462738476) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470535) (lf 134703730999304) (lf 52232641470535) (lf 52232641470535)) (node (lf 16376365244) (lf 936857579513495560) (lf 16376365244) (lf 16376365244))) (node (node (lf 85231410240267290920763402) (lf 1008906378532012043) (lf 8560145024297365651492) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 119852807815220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 972862190162477082) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473693) (lf 8191102043237306908684) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 9060401236) (lf 7453277332776530870314) (lf 10671579287)) (node (lf 9371810785588483047582) (lf 9150620988537844842550) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 57731273482279) (lf 134704134651984) (lf 57731273482279) (lf 57731273482279)) (node (lf 3457353) (lf 7969741118750436147220) (lf 3457353) (lf 3457353)))) (node (node (node (lf 614411) (lf 3408255) (lf 828750302701420570) (lf 614411)) (node (lf 1333122666856742920) (lf 864776895194464284) (lf 1044943978355294278) (lf 1333122666856742920)) (node (lf 182525104832524) (lf 123151745466452) (lf 182525104832524) (lf 182525104832524)) (node (lf 2007251) (lf 909817289648668680) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 1008900883859898412) (lf 882802294725672992) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 1116987273641525292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769417) (lf 134703328886796) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 1071978764487606280) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 102260353220619) (lf 8781623046772594769956) (lf 8043618172539877081226)) (node (lf 103916399583387) (lf 1008926169741606964) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202833862815) (lf 1103478676735262756) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 882809989965004812) (lf 3244331) (lf 3244331))) (node (node (lf 12953329823) (lf 119852807929867) (lf 891813893100847152) (lf 12953329823)) (node (lf 106115288670369) (lf 981886979388637242) (lf 106115288670369) (lf 106115288670369)) (node (lf 8781695141208057757862) (lf 1103512766159634536) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490133) (lf 999906879348654100) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 8560009908611962896406) (lf 548883)) (node (lf 3422904355) (lf 1144034160575987723) (lf 7969930285327948841008) (lf 3422904355)) (node (lf 13222035588) (lf 1008911876090298432) (lf 13222035588) (lf 13222035588)) (node (lf 15235375275) (lf 972858889278226440) (lf 15235375275) (lf 15235375275))) (node (node (lf 253969) (lf 837755301926486044) (lf 7010528444612839030810) (lf 253969)) (node (lf 26941055082509) (lf 1035913683047989276) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1117019159478976598) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 101166881308680) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 5771788299) (lf 7453232293481722200100) (lf 1237015)) (node (lf 169328347856932) (lf 864791188308672564) (lf 169328347856932) (lf 169328347856932)) (node (lf 121510733373595) (lf 1103512760522489876) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 882790198755409932) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230797) (lf 1008911876090232843) (lf 1044936279760633894) (lf 121506572230797)) (node (lf 35738356211743) (lf 8043645207327418089526) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025212113) (lf 972868787232243750) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424567) (lf 8781695091172493295628) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3309935) (lf 7305676347593705472022) (lf 1597603)) (node (lf 3557138469) (lf 1144040758518464614) (lf 936857586492899398) (lf 3557138469)) (node (lf 1035941177349128326) (lf 9150566950839874437184) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718439) (lf 720660604922314760) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302663) (lf 1008892087766876188) (lf 909834887203733530) (lf 1302663)) (node (lf 846773498580123788) (lf 981879282806980652) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569875) (lf 134699569741832) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521933528) (lf 891817184522125320) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416458901) (lf 864791188308672523) (lf 8781442902787499622436) (lf 12416458901)) (node (lf 105015777091735) (lf 1116994970222805044) (lf 105015777091735) (lf 105015777091735)) (node (lf 794717) (lf 1103469879971020826) (lf 794717) (lf 794717)) (node (lf 3277079) (lf 828752500785184780) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 123154631229512) (lf 8191246172719034187814) (lf 4228128799)) (node (lf 140200686117023) (lf 1144014369366638646) (lf 140200686117023) (lf 140200686117023)) (node (lf 811075) (lf 134703731900490) (lf 811075) (lf 811075)) (node (lf 3375425) (lf 6125057704176870785044) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3539321) (lf 936856484699570198) (lf 188423)) (node (lf 8486322024707295297670) (lf 1116978477548339228) (lf 7674737351848366751806) (lf 8486322024707295297670)) (node (lf 12101532535098123534344) (lf 139646433149000) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 974947) (lf 909815090625380360) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 94567060275244) (lf 7453223284083444187168) (lf 5436088337)) (node (lf 16040468655) (lf 9371783753541599313964) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 134705073340424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529086) (lf 936859778536783880) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590957989897410068490) (lf 1035927979182309430) (lf 1044942876696182820) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 139646433034292) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701855) (lf 747685507328426016) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211553) (lf 7305676342096147333132) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 119852807913483) (lf 999900283755282474) (lf 14966579351)) (node (lf 175926223028272) (lf 864793388808405050) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365639) (lf 122058945028190) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293515) (lf 882802293920366612) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1663115) (lf 3539327) (lf 7453205266386399789082) (lf 1663115)) (node (lf 32438613270563) (lf 8486367050803601473564) (lf 999913479639646288) (lf 32438613270563)) (node (lf 6376005711) (lf 1008926169741606996) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 765703198936973320) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1116987274916986924) (lf 7453340377673756033056) (lf 12013707411)) (node (lf 106114751766673) (lf 1008900880974118956) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 1103500665357533196) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 828743704692031500) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521691) (lf 1008908580441292858) (lf 7453250308979743342630) (lf 51129505521691)) (node (lf 855787295844221098) (lf 1035951066443415604) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1008928926708908190) (lf 1103490771363348516) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375405) (lf 8560145011103226118156) (lf 3375405) (lf 3375405))) (node (node (lf 12953329821) (lf 123154631229526) (lf 1044936280431722544) (lf 12953329821)) (node (lf 869299194036617376) (lf 1144016568389894202) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1908841) (lf 765688905285599240) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 8191246162823429537812) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 828752501456273430) (lf 1204357)) (node (lf 12013838499) (lf 1035951068926492768) (lf 891817192172601406) (lf 12013838499)) (node (lf 1630279) (lf 105558888316992) (lf 1630279) (lf 1630279)) (node (lf 15168258218) (lf 720658405899026440) (lf 15168258218) (lf 15168258218))) (node (node (lf 385035) (lf 85766739034123) (lf 8191120065332397817882) (lf 385035)) (node (lf 1351106279510409228) (lf 9150566931048665137180) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6510223439) (lf 9150593986731289870426) (lf 6510223439) (lf 6510223439)) (node (lf 17114783975) (lf 972874282441244680) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777044239291965446) (lf 123151745187847) (lf 828755800930730020) (lf 10256777044239291965446)) (node (lf 1499191) (lf 981884780365135924) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1103473178237517846) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 7969687071156861091852) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682637) (lf 1116998268757737483) (lf 7969849215037097885734) (lf 121506840682637)) (node (lf 69823216672799) (lf 100061195862070) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025113761) (lf 1103490771766001706) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 6125012668180596998164) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 7969786155846221561878) (lf 2483101701)) (node (lf 11074289796) (lf 774704901304713244) (lf 936859785516154954) (lf 11074289796)) (node (lf 48933703852103) (lf 9371981922920320254016) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114718415) (lf 792718200033984520) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695903) (lf 1116978478555529244) (lf 7674737332057157451802) (lf 1695903)) (node (lf 3288719399) (lf 1144008871808237612) (lf 3288719399) (lf 3288719399)) (node (lf 12544200349672429731860) (lf 134700912082952) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1040507) (lf 108864805060616) (lf 1040507) (lf 1040507))) (node (node (lf 101165808402580) (lf 100061195714571) (lf 909828290805055524) (lf 101165808402580)) (node (lf 105015642841239) (lf 105558888153140) (lf 105015642841239) (lf 105015642841239)) (node (lf 761885) (lf 765696607303057434) (lf 761885) (lf 761885)) (node (lf 3195163) (lf 7453223273088327909388) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 136347495497735) (lf 8191264187117543702566) (lf 6375596059)) (node (lf 140200551866543) (lf 1116992771199778870) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859779) (lf 1103496270666399806) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 7453223277486374420500) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3391869) (lf 8560199059796312801302) (lf 1368199)) (node (lf 3288653833) (lf 8043600157037493141532) (lf 8560199081786545356862) (lf 3288653833)) (node (lf 12175256455500754599946) (lf 1144034160575987784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007699) (lf 1044923081459761160) (lf 1007699) (lf 1007699))) (node (node (lf 14026940557) (lf 94567328809004) (lf 6272640670563140157472) (lf 14026940557)) (node (lf 12819226791) (lf 8265006130714777223212) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 1103464381473275916) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310388959) (lf 1071967769371164680) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120407060603027) (lf 1144014370239397942) (lf 8560181053094384680996) (lf 120407060603027)) (node (lf 34638576050203) (lf 126450682986548) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418639) (lf 891800695404544032) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 8560054939110678544396) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293661) (lf 126452897726548) (lf 7674737340853250474026) (lf 53330676293661)) (node (lf 106115691421881) (lf 102260219117626) (lf 106115691421881) (lf 106115691421881)) (node (lf 108203214755541699262988326) (lf 1103500669249847366) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457357) (lf 107764488765460) (lf 3457357) (lf 3457357)))) (node (node (node (lf 3020005381) (lf 9060401163) (lf 828752501724708890) (lf 3020005381)) (node (lf 10994520702000933650442) (lf 981870486714122268) (lf 1044957172494827614) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 1035951066443415636) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 107763279904776) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161240211) (lf 100064886702132) (lf 1044942876427747360) (lf 14161240211)) (node (lf 864788446912544912) (lf 981879282807259180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909905995) (lf 1103469879568367636) (lf 52232909905995) (lf 52232909905995)) (node (lf 3318163) (lf 5682272791614206427148) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875818004) (lf 1116994970222805003) (lf 828759099599880230) (lf 10478164982626875818004)) (node (lf 855786745484361882) (lf 1144040757645852724) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144036915530023070) (lf 1103503965503078436) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3506477) (lf 1044942875085570060) (lf 3506477) (lf 3506477))) (node (node (lf 123708011454621) (lf 136348502523990) (lf 891820490170613808) (lf 123708011454621)) (node (lf 6644392003) (lf 1116994970223034426) (lf 6644392003) (lf 6644392003)) (node (lf 66527500755017) (lf 999876089398525960) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391835) (lf 7969930269934786052116) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 6272586621870053474326) (lf 286725)) (node (lf 8265006124671624773776) (lf 139647305891926) (lf 7674737344151785357360) (lf 8265006124671624773776)) (node (lf 13624729795) (lf 9150593969139103825978) (lf 13624729795) (lf 13624729795)) (node (lf 860233) (lf 747678904554258440) (lf 860233) (lf 860233))) (node (node (lf 95118293049477) (lf 774704907143184412) (lf 6272640667264605274138) (lf 95118293049477)) (node (lf 12550791339) (lf 85767679016988) (lf 8191327255104513048646) (lf 12550791339)) (node (lf 14027448519) (lf 1144050653250650196) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 999890383049900040) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 9060286516) (lf 8781559994178788212768) (lf 46732801187861)) (node (lf 3959840803) (lf 8486484153190006341676) (lf 3959840803) (lf 3959840803)) (node (lf 104576584825608357357895706) (lf 134703328952340) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 5903651734897633214476) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 105558753935367) (lf 855785095410728998) (lf 88521223397517)) (node (lf 12953559197) (lf 837769592020877366) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018337) (lf 134703329099814) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391797) (lf 8781541968785162420236) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3408231) (lf 7010510428015306260502) (lf 1335431)) (node (lf 12013887651) (lf 1144037459110920203) (lf 108864805994566) (lf 12013887651)) (node (lf 56630151028807) (lf 1144019866924777536) (lf 56630151028807) (lf 56630151028807)) (node (lf 1648378493358686254) (lf 107762206031880) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187975) (lf 85770967367708) (lf 909828290133966874) (lf 1187975)) (node (lf 95119232770189) (lf 9372062967922403770396) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 9150621011627589025888) (lf 15101206673) (lf 15101206673)) (node (lf 206716307161192) (lf 111063023042568) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 819742003734659206) (lf 126453166161972) (lf 7010555471708161441828) (lf 819742003734659206)) (node (lf 11437260579116744491030) (lf 864793387331960884) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999919527894007962) (lf 107762206859286) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 6272613637970259607564) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615939732) (lf 9060401224) (lf 936856485773312038) (lf 8117414157133615939732)) (node (lf 106115691405487) (lf 1116992771199664182) (lf 106115691405487) (lf 106115691405487)) (node (lf 1013431976714764496) (lf 1103512761998884906) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162431) (lf 7453178241490100633620) (lf 3162431) (lf 3162431)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 1044936278686892054) (lf 11074117765)) (node (lf 6912663591) (lf 864776894657495068) (lf 999913478834339920) (lf 6912663591)) (node (lf 57729259986953) (lf 126450682986568) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638077617) (lf 936833390257324040) (lf 15638077617) (lf 15638077617))) (node (node (lf 2214731789) (lf 94561490010123) (lf 8781559990880253329434) (lf 2214731789)) (node (lf 7449468971) (lf 9371765739143089799212) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 134702925594632) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007261) (lf 127556503011336) (lf 2007261) (lf 2007261))) (node (node (lf 118759605141652) (lf 981884780365135883) (lf 1071957877390688292) (lf 118759605141652)) (node (lf 9076653869361651925158) (lf 1144019866924613684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 909811795379175450) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 882796795825274892) (lf 3375389) (lf 3375389))) (node (node (lf 10805829783) (lf 139647037456456) (lf 8191327237512327004198) (lf 10805829783)) (node (lf 9371810785588751548590) (lf 9371927874227233570870) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 23891558436) (lf 108864805494854) (lf 23891558436) (lf 23891558436)) (node (lf 3260743) (lf 7305658332095684329492) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 3539325) (lf 8560289131788860375062) (lf 106507)) (node (lf 7046733833) (lf 837755297430192156) (lf 936857587298205766) (lf 7046733833)) (node (lf 182525104881738) (lf 1144040757645852744) (lf 182525104881738) (lf 182525104881738)) (node (lf 13651140118577370775602) (lf 855774093314916360) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1204243) (lf 981879286095626284) (lf 8560036935707285307424) (lf 1204243)) (node (lf 4362477613) (lf 981879282807144492) (lf 4362477613) (lf 4362477613)) (node (lf 53332287332425) (lf 747674512212148236) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204243271870) (lf 1044953867785797640) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 8043492070650799079562) (lf 102263910105146) (lf 8560226089090658467876) (lf 8043492070650799079562)) (node (lf 11585104749883086422042) (lf 126450683002932) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862875) (lf 1103512761327796256) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522857) (lf 7969786150348663422988) (lf 3522857) (lf 3522857))) (node (node (lf 10805829789) (lf 139646433132555) (lf 8560199070791429079082) (lf 10805829789)) (node (lf 106115557171377) (lf 1116994970222919738) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 1103509466014089296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 891820488291565588) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 6125039690877872898070) (lf 286731)) (node (lf 2886000675) (lf 1117012562409111563) (lf 7969903263730184568880) (lf 2886000675)) (node (lf 15235375299) (lf 105558754000960) (lf 15235375299) (lf 15235375299)) (node (lf 16040878283) (lf 891794094777597960) (lf 16040878283) (lf 16040878283))) (node (node (lf 774704907479523466) (lf 819740903416971292) (lf 8191102050933888303130) (lf 774704907479523466)) (node (lf 26941055131685) (lf 1116978477548601372) (lf 8560262142076933308496) (lf 26941055131685)) (node (lf 14966972619) (lf 1144034160575987798) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 107763548373000) (lf 8523800631) (lf 8523800631))) (node (node (lf 10537312403) (lf 5637570571) (lf 828753601907441700) (lf 10537312403)) (node (lf 12550824099) (lf 9150620983040286703660) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 1103500665894404116) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 6493947545257412608012) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186389) (lf 105558888153099) (lf 936849888703545382) (lf 103914386186389)) (node (lf 35738356244535) (lf 864791188845625398) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517664) (lf 909818392448942118) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522869) (lf 8191327223218675843084) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3162479) (lf 7969741119849947774998) (lf 1597579)) (node (lf 3557138469) (lf 1117019160754192486) (lf 122058945527902) (lf 3557138469)) (node (lf 98531217821735768226848774) (lf 1144019866924793920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2089199) (lf 972859988789870600) (lf 2089199) (lf 2089199))) (node (node (lf 1302667) (lf 981870490002604060) (lf 7453340374375221149722) (lf 1302667)) (node (lf 103915460010125) (lf 94562832252972) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 134700912828448) (lf 6107603027) (lf 6107603027)) (node (lf 136905775456441) (lf 127555697704968) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416458903) (lf 139647305891892) (lf 7674638258362913259556) (lf 12416458903)) (node (lf 105015777091763) (lf 981886979388424244) (lf 105015777091763) (lf 105015777091763)) (node (lf 761947) (lf 1103503964563554326) (lf 761947) (lf 761947)) (node (lf 3162391) (lf 7453205258689818394636) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 119856096297032) (lf 7453376409769309945894) (lf 1302559)) (node (lf 106115691372703) (lf 1008906378532257846) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013430876934635680) (lf 16443277496) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309887) (lf 7010483405318030360596) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 8191210135125922136086) (lf 13221798021)) (node (lf 1035923583015338118) (lf 981870486713958428) (lf 891820491110137918) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 123151745466440) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857454665904) (lf 792721498568917000) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 3288473609) (lf 837764092583575563) (lf 6493992592248802672672) (lf 3288473609)) (node (lf 11879702699) (lf 8043618180232095678508) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 111058929401864) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089087) (lf 972886377069330440) (lf 2089087) (lf 2089087))) (node (node (lf 85232590831888008332066826) (lf 1008906381418037302) (lf 891820489365307428) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 123151745351732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 1103509462390210586) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490077) (lf 8560036924712169029644) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 5772050443) (lf 7969786166841337839658) (lf 12819095707)) (node (lf 9371806279240076607646) (lf 9371981917422762115126) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 61029942616135) (lf 134704671522904) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490121) (lf 8191102047635353419796) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1155211) (lf 3441023) (lf 7010483408616565243930) (lf 1155211)) (node (lf 1333122667527831560) (lf 864776895999770652) (lf 1071965576119566406) (lf 1333122667527831560)) (node (lf 182525104881676) (lf 126450683002964) (lf 182525104881676) (lf 182525104881676)) (node (lf 2007219) (lf 936838887815544840) (lf 2007219) (lf 2007219))) (node (node (lf 5570256915) (lf 1035922479140667403) (lf 7453277327278972731424) (lf 5570256915)) (node (lf 106114751783085) (lf 1144008871808401452) (lf 106114751783085) (lf 106114751783085)) (node (lf 12691900407449987498056) (lf 107761535770636) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 102263910219834) (lf 6494019617145101828134) (lf 1286173)) (node (lf 105015911276715) (lf 1035947767908483124) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699612367) (lf 134702523777060) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260715) (lf 7305766414088694906892) (lf 3260715) (lf 3260715))) (node (node (lf 15100813471) (lf 119856096297046) (lf 909828291610361904) (lf 15100813471)) (node (lf 869299194305118384) (lf 1008908577555513402) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076843046387410583718) (lf 675616911396012040) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539285) (lf 1044942875622440980) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 6125057705276382412822) (lf 77978150488493595035746308)) (node (lf 6644129827) (lf 1144034161448697946) (lf 8191291214212866113584) (lf 6644129827)) (node (lf 13222035588) (lf 1035933474257174592) (lf 13222035588) (lf 13222035588)) (node (lf 15973761226) (lf 999880487445102600) (lf 15973761226) (lf 15973761226))) (node (node (lf 385041) (lf 864776894657298443) (lf 7305676349792728727578) (lf 385041)) (node (lf 11068262641749675245580) (lf 1116978477548617756) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1144040757645852758) (lf 16040845519) (lf 16040845519)) (node (lf 17114800375) (lf 107763951075336) (lf 17114800375) (lf 17114800375))) (node (node (lf 47832447049751) (lf 9328836660) (lf 7969741127546529169444) (lf 47832447049751)) (node (lf 169328347856916) (lf 100060390408244) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066955) (lf 1103466581167652886) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 7305604284502109274124) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 1035933476472012864) (lf 882809991709835302) (lf 88521223348365)) (node (lf 69823350956087) (lf 8486367065097252634678) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212065) (lf 1103509463195516966) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473719) (lf 6051207677487115059220) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7453250300183650320406) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 1144050653854679160) (lf 972886383511928902) (lf 94569074278532)) (node (lf 126457193447558) (lf 8486511185782886891584) (lf 126457193447558) (lf 126457193447558)) (node (lf 17114718415) (lf 738675003700232200) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433735) (lf 1035913685262712860) (lf 936856484968005658) (lf 1433735)) (node (lf 846771849111306380) (lf 1008900880973856812) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119860928987282) (lf 134700106678280) (lf 119860928987282) (lf 119860928987282)) (node (lf 1121531563521933496) (lf 909831583300042760) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563942549) (lf 100064618414134) (lf 855785095276511268) (lf 14563942549)) (node (lf 101717107859607) (lf 1144016568389681204) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 1103472078994309146) (lf 6510321693) (lf 6510321693)) (node (lf 3293463) (lf 7010501415318493364236) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 126450682888199) (lf 8560181054193896308774) (lf 6375612447)) (node (lf 105015911309487) (lf 981884780365398070) (lf 105015911309487) (lf 105015911309487)) (node (lf 811043) (lf 134704134553680) (lf 811043) (lf 811043)) (node (lf 3408193) (lf 6493992585651732906004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3187075) (lf 7674737329858134196246) (lf 319495)) (node (lf 3288653861) (lf 819740898920677404) (lf 7969885257028256448574) (lf 3288653861)) (node (lf 99135754527527676485877768) (lf 1008926169741606984) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 974931) (lf 936836688792256520) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 94562832187403) (lf 7969732118148251156512) (lf 5436219409)) (node (lf 11745452199) (lf 864785692092792876) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 134705744510984) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14093884496544902398014) (lf 972888576092618760) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102815008792731) (lf 1116992771199516683) (lf 1071964474460454948) (lf 102815008792731)) (node (lf 16711688377) (lf 5772050484) (lf 16711688377) (lf 16711688377)) (node (lf 52232909938767) (lf 1103475377931894816) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 7453250294686092181516) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 119856096297044) (lf 7453340383171314171946) (lf 14966841503)) (node (lf 175926223028256) (lf 8043645209526441345082) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 134705745264744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 7305703368091958116372) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155085) (lf 85770966892555) (lf 6125057707475405668378) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 9150449837458353291292) (lf 1044949475913433168) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1035947767908483156) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 792724797103849480) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1144008871808172043) (lf 7969849211738563002400) (lf 14161191059)) (node (lf 12953460909) (lf 1035922479140995116) (lf 12953460909) (lf 12953460909)) (node (lf 52233044189259) (lf 1103509461450686476) (lf 52233044189259) (lf 52233044189259)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 1035930177937129530) (lf 7674611237864660615206) (lf 15944730714125)) (node (lf 855787295844221082) (lf 1117015860944044084) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144037465621479582) (lf 1103492970386636836) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3391789) (lf 891820487754694668) (lf 3391789) (lf 3391789))) (node (node (lf 15100813469) (lf 126452897726550) (lf 1071957878195994672) (lf 15100813469)) (node (lf 869298094524989600) (lf 981886979388653626) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 8121032807) (lf 855760899175186440) (lf 8121032807) (lf 8121032807)) (node (lf 3490135) (lf 8560181044298291658772) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 7010501420816051503126) (lf 1335429)) (node (lf 15235063971) (lf 1117015861950873696) (lf 909831590682116158) (lf 15235063971)) (node (lf 43435608825923) (lf 981890277923520576) (lf 43435608825923) (lf 43435608825923)) (node (lf 130857051963562) (lf 738672804676943880) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 385055) (lf 85771235688476) (lf 8781415875692177211418) (lf 385055)) (node (lf 97318390292645) (lf 8486511165991677591580) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 9371954915616207143002) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783927) (lf 1044931877552914440) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546408279781031942) (lf 123151745187851) (lf 7010528450110397169700) (lf 84023517546408279781031942)) (node (lf 34638307680279) (lf 1008906378532012084) (lf 34638307680279) (lf 34638307680279)) (node (lf 999920078253867210) (lf 1103475377260806166) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 8191048000041778364428) (lf 3211535) (lf 3211535))) (node (node (lf 103914386137229) (lf 1116998270033264704) (lf 8191210143922015158310) (lf 103914386137229)) (node (lf 96111964126363120197550110) (lf 100061330079798) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709890961617) (lf 1103492970789290026) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440955) (lf 6272586620770541846548) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3424627) (lf 8191147084731138834454) (lf 1409392645)) (node (lf 94569074278532) (lf 774704902646890524) (lf 999910180299456586) (lf 94569074278532)) (node (lf 57729796874311) (lf 9372062987713613070400) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773452463) (lf 101165404733448) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695919) (lf 1116978477548142603) (lf 7969885237237047148570) (lf 1695919)) (node (lf 4228259887) (lf 7084369473998944649260) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 134701180551176) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1007707) (lf 111063828348936) (lf 1007707) (lf 1007707))) (node (node (lf 118757994446996) (lf 100064886947894) (lf 936849888569327652) (lf 118757994446996)) (node (lf 100617327796375) (lf 981890277923356724) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 134702523695130) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 7969732107153134878732) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 136348502523976) (lf 8560199068592405823526) (lf 4228112407)) (node (lf 140200551866527) (lf 1144014369366655030) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859747) (lf 1103500668712976446) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3416479) (lf 8781559988681230073878) (lf 1630343)) (node (lf 7046832167) (lf 8264961085922410414108) (lf 8781560010671462629438) (lf 7046832167)) (node (lf 14698537163) (lf 1035951066443415624) (lf 14698537163) (lf 14698537163)) (node (lf 1007667) (lf 747687700647411720) (lf 1007667) (lf 1007667))) (node (node (lf 11879587985) (lf 94563771711499) (lf 6494001599448057430048) (lf 11879587985)) (node (lf 16040452263) (lf 8486367059599694495788) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 1103466580496564236) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310388927) (lf 972891874627551240) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073885339) (lf 864793387331960843) (lf 7674755351953225105444) (lf 120409073885339)) (node (lf 32439015923739) (lf 136347495596084) (lf 32439015923739) (lf 32439015923739)) (node (lf 105784551419033653416149022) (lf 1103492970118201376) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 7010555458514021908492) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293649) (lf 126450682986507) (lf 8560181056392919564330) (lf 53330676293649)) (node (lf 106115691421873) (lf 102260353335354) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777123) (lf 1103509465343000646) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490125) (lf 909828289731313684) (lf 3490125) (lf 3490125)))) (node (node (node (lf 3020136461) (lf 123154362793995) (lf 7010501423015074758682) (lf 3020136461)) (node (lf 102816082665643) (lf 1008892084880998428) (lf 7969930297422576746566) (lf 102816082665643)) (node (lf 6375989319) (lf 1117015860944044116) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 891803990382395400) (lf 2040053) (lf 2040053))) (node (node (lf 7748434236364146507923) (lf 102258474123275) (lf 8191246169420499304480) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1008900880974135340) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 1103472078591655956) (lf 52232909905947) (lf 52232909905947)) (node (lf 3350935) (lf 6272568601973985820684) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875817996) (lf 1116994971498381370) (lf 7305703377987562766374) (lf 10478164982626875817996)) (node (lf 12953559227) (lf 1144050653250650164) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 1103509463061299236) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 7453376395475658784780) (lf 3522861) (lf 3522861))) (node (node (lf 12953329809) (lf 136347495612427) (lf 909834888680128560) (lf 12953329809)) (node (lf 13356277955) (lf 1144016568389910586) (lf 13356277955) (lf 13356277955)) (node (lf 8121032807) (lf 1044912086343319560) (lf 8121032807) (lf 8121032807)) (node (lf 3440987) (lf 8191327227616722354196) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 7010456384819777716246) (lf 548869)) (node (lf 1335331) (lf 1008926169741606923) (lf 7969885249331675054128) (lf 1335331)) (node (lf 14161600707) (lf 9150620990736868098106) (lf 14161600707) (lf 14161600707)) (node (lf 8121032777) (lf 792714901499052040) (lf 8121032777) (lf 8121032777))) (node (node (lf 6346382602072256233604) (lf 85765396856843) (lf 7010510430214329516058) (lf 6346382602072256233604)) (node (lf 12550758563) (lf 981870486714220572) (lf 8560262136579375169606) (lf 12550758563)) (node (lf 14966989007) (lf 1008926169741606998) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 1044926379994693640) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122309) (lf 4832264203) (lf 8560262115688654241824) (lf 46732801122309)) (node (lf 3959840787) (lf 9150566939844758159404) (lf 3959840787) (lf 3959840787)) (node (lf 104576584816600607743361050) (lf 107762072641556) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 6051225687487578062860) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638235) (lf 105558753935371) (lf 107764488912934) (lf 103914654638235)) (node (lf 12684992669) (lf 8043618185729653817398) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 107763280601126) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 7674755338759085572108) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3424615) (lf 7305658333195195957270) (lf 1597575)) (node (lf 15235113123) (lf 1144037459983581280) (lf 111063829250122) (lf 15235113123)) (node (lf 56630687899719) (lf 981890277923536960) (lf 56630687899719) (lf 56630687899719)) (node (lf 1648386740299874350) (lf 891795194289242120) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1302673) (lf 85767678558219) (lf 936849887898239002) (lf 1302673)) (node (lf 103915728511141) (lf 819749693805723692) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329751184) (lf 9371981940512506298464) (lf 123159329751184) (lf 123159329751184)) (node (lf 206716307161176) (lf 114361557975048) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805764245) (lf 136347495333899) (lf 882802294994108452) (lf 10805764245)) (node (lf 11437512784544503578662) (lf 102259413696564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810525) (lf 1103490770423824406) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 7010483400919983849484) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615939724) (lf 9328836680) (lf 972885282792341542) (lf 8117414157133615939724)) (node (lf 106115691405471) (lf 1144014369366540342) (lf 106115691405471) (lf 106115691405471)) (node (lf 1013431976714764448) (lf 134703329181744) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211583) (lf 6125039689778361270292) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 7305766419586253045782) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 85766739230748) (lf 999917876880851032) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 136347495596104) (lf 57730333810761) (lf 57730333810761)) (node (lf 15973810384) (lf 738678302235164680) (lf 15973810384) (lf 15973810384))) (node (node (lf 3288473613) (lf 94567328546860) (lf 8560262112390119358490) (lf 3288473613)) (node (lf 4228243495) (lf 837764093523214380) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 16443277320) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007229) (lf 130855037943816) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 981884783653765174) (lf 7453340379872779288612) (lf 1269787)) (node (lf 9076653869361651925142) (lf 5637734452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 1103496268250480666) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391773) (lf 7305658327697637818380) (lf 3391773) (lf 3391773))) (node (node (lf 12819112095) (lf 139646433034251) (lf 8560262118987189125158) (lf 12819112095)) (node (lf 9371810785588751548574) (lf 8486511180285328752694) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 23891607588) (lf 134703731998794) (lf 23891607588) (lf 23891607588)) (node (lf 3342663) (lf 7453232284685629177876) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 3359103) (lf 6125039693076896153626) (lf 221195)) (node (lf 7046832137) (lf 8486340029205837201436) (lf 972886384317235270) (lf 7046832137)) (node (lf 1495245659191197708) (lf 1144050653250650184) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 2023669) (lf 107763145670664) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 1008900883591462956) (lf 828755800662294560) (lf 1543675923)) (node (lf 35737416605713) (lf 1008900880974020652) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769429) (lf 1103475376589717516) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243140798) (lf 1071975465952673800) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 8043618172539944263818) (lf 102260219002891) (lf 8191327236412815376420) (lf 8043618172539944263818)) (node (lf 105016045559979) (lf 136347495612468) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025195679) (lf 1071944680499691552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 107764488699916) (lf 3162411) (lf 3162411))) (node (node (lf 106113677910173) (lf 139647305891924) (lf 855785096081817648) (lf 106113677910173)) (node (lf 106115557171361) (lf 1144016568389795898) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266394310) (lf 1103512764549021776) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424597) (lf 936856484565352468) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 6493974572352735019030) (lf 548875)) (node (lf 3422871587) (lf 1117012563684425818) (lf 8560199074089963962416) (lf 3422871587)) (node (lf 1614018) (lf 105558888218688) (lf 1614018) (lf 1614018)) (node (lf 16040878251) (lf 909808493555515400) (lf 16040878251) (lf 16040878251))) (node (node (lf 774704907278172292) (lf 837755301658050588) (lf 6494019610548032061466) (lf 774704907278172292)) (node (lf 26941055131661) (lf 981870486714236956) (lf 8560289168072744091736) (lf 26941055131661)) (node (lf 16040714443) (lf 1035951066443415638) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 909820588183601160) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312389) (lf 9328820276) (lf 882796797435887652) (lf 10537312389)) (node (lf 12550824083) (lf 9372062976718496792620) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 972858891627593748) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 828747003226963980) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 981890277923356683) (lf 972878685722574886) (lf 121506572230805)) (node (lf 69823350956091) (lf 864791189650931766) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600452128) (lf 1103496269055787046) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359031) (lf 8560262104693537964044) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3244399) (lf 8191102048734865047574) (lf 1335443)) (node (lf 368677) (lf 1144040758250029158) (lf 127556503666792) (lf 368677)) (node (lf 98531217821735768159698950) (lf 8265123235300205346880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958095) (lf 999881586956746760) (lf 1958095) (lf 1958095))) (node (node (lf 1433739) (lf 1008892087498440732) (lf 8191210137324945391642) (lf 1433739)) (node (lf 846773498580123812) (lf 94563637559340) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107619411) (lf 134701181263908) (lf 6107619411) (lf 6107619411)) (node (lf 136905775325369) (lf 130854232637448) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563942551) (lf 837769590141796363) (lf 7969786163542802956324) (lf 14563942551)) (node (lf 101717107957927) (lf 1008908577555300404) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 1103509462121775126) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 8191075021639542636556) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 123154362794056) (lf 7674737338654227218470) (lf 2214846491)) (node (lf 140200686117047) (lf 1035927976699134006) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859683) (lf 13154844795) (lf 1859683) (lf 1859683)) (node (lf 3326271) (lf 882793497827213332) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1105927) (lf 3473785) (lf 8560145016600784257046) (lf 1105927)) (node (lf 1035927981061849222) (lf 1008892084880834588) (lf 972885284402954302) (lf 1035927981061849222)) (node (lf 12101532535098593321030) (lf 126450683002952) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15570960560) (lf 107762877202440) (lf 15570960560) (lf 15570960560))) (node (node (lf 5435957257) (lf 837764098019508268) (lf 828752502127362080) (lf 5435957257)) (node (lf 11879702695) (lf 8486340038001930223660) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 134704133701640) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 999907975236206600) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897477251082) (lf 1035927978913873974) (lf 936856485639094308) (lf 85232590957989897477251082)) (node (lf 12953526455) (lf 126450682888244) (lf 12953526455) (lf 12953526455)) (node (lf 53332690001951) (lf 1103472079396962336) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522845) (lf 828755799320117260) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 9328836692) (lf 909828291207708714) (lf 14966579355)) (node (lf 1581121) (lf 864793387868880954) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 118760410144856) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244363) (lf 8560036929110215540756) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1269899) (lf 3473791) (lf 882793498229866522) (lf 1269899)) (node (lf 1400875) (lf 864776896133988380) (lf 1044946177378549834) (lf 1400875)) (node (lf 1695823) (lf 136347495612500) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 972867685371379720) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 1035922481624170540) (lf 107764488863776) (lf 10134659219)) (node (lf 11879702701) (lf 94563772039212) (lf 11879702701) (lf 11879702701)) (node (lf 16711950553) (lf 1103490769752735756) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 981886979388424203) (lf 828755801064947750) (lf 18143888236565)) (node (lf 105015911211163) (lf 1117012562409111604) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612319) (lf 101166076616740) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 7453340366678639755276) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454623) (lf 123154362794070) (lf 936849889374634032) (lf 123708011454623)) (node (lf 869299194305118368) (lf 1035930175722389562) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870068535266164902) (lf 693631310173929480) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359063) (lf 7674737328758622568468) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 6272631657866327261206) (lf 1106053)) (node (lf 11208532131) (lf 1035951068658057312) (lf 8191327243009885143088) (lf 11208532131)) (node (lf 13222035588) (lf 1116998268757803072) (lf 13222035588) (lf 13222035588)) (node (lf 15973761194) (lf 1044916484389896200) (lf 15973761194) (lf 15973761194))) (node (node (lf 647185) (lf 864776899690758172) (lf 7453250302382673575962) (lf 647185)) (node (lf 1351106279510458404) (lf 8265123215508996046876) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 1144050653250650198) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 891809487940616200) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856606773254) (lf 119852807651339) (lf 8560036937906308562980) (lf 10256632915856606773254)) (node (lf 1387137825643986964) (lf 100061195714612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 1103469879702585366) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 7453178237092054122508) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638229) (lf 1035933474257109003) (lf 7305766428382346068006) (lf 103914654638229)) (node (lf 69823350956079) (lf 9150449851752004452406) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025179345) (lf 1103512761730449446) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522871) (lf 7453160227091591118868) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3482023) (lf 882802294054584342) (lf 872488965)) (node (lf 11544076450) (lf 1144050653250650123) (lf 999907981276201030) (lf 11544076450)) (node (lf 126457663250566) (lf 9150593972437638709312) (lf 126457663250566) (lf 126457663250566)) (node (lf 17114718383) (lf 747682203089190920) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695879) (lf 1035913683047514123) (lf 1044942876025094170) (lf 1695879)) (node (lf 846773498580074636) (lf 1035922479140732972) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51133264076821) (lf 134700240912392) (lf 51133264076821) (lf 51133264076821)) (node (lf 1121531563521802424) (lf 972881979022753800) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139157) (lf 100064886849590) (lf 107764488896548) (lf 14564139157)) (node (lf 135802102669479) (lf 105557948629044) (lf 135802102669479) (lf 135802102669479)) (node (lf 761941) (lf 1103473178505953306) (lf 761941) (lf 761941)) (node (lf 3326231) (lf 882795696313630732) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 126452897726536) (lf 7674755353052736733222) (lf 2080595991)) (node (lf 105015911309471) (lf 1008906378532274230) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892579) (lf 134705745166440) (lf 1892579) (lf 1892579)) (node (lf 3440961) (lf 828752501322055700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3219847) (lf 8191246163922941165590) (lf 581639)) (node (lf 2617548809) (lf 819740899725983772) (lf 8191246185913173721150) (lf 2617548809)) (node (lf 1663051) (lf 1035947767908483144) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 972865486348091400) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 94567328710700) (lf 8191093047033168429088) (lf 10805715085)) (node (lf 12819226795) (lf 864785692227010604) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 134706147213320) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 999910174259494920) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120407194837147) (lf 1116992772475125814) (lf 7674737337554715590692) (lf 120407194837147)) (node (lf 136352328261814) (lf 119852807913524) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451415) (lf 1103486373048336416) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 7969759128750899150860) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 123154362794068) (lf 909834888277475370) (lf 1318945)) (node (lf 1441187619047604256) (lf 8486367067296275890234) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798918) (lf 134706147917934) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391821) (lf 7453277320681902964756) (lf 3391821) (lf 3391821)))) (node (node (node (lf 24740957921293) (lf 100064886702087) (lf 6272631660065350516762) (lf 24740957921293)) (node (lf 10994466657705893576714) (lf 85767544700956) (lf 999917877686157400) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 1117012562409111636) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 101166210138120) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 100064618266676) (lf 891820489096871968) (lf 10403111059)) (node (lf 11879686289) (lf 1116987273641623596) (lf 11879686289) (lf 11879686289)) (node (lf 52233044189211) (lf 1103464382010146836) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260675) (lf 882786900220477452) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 1035930175722176523) (lf 8191120071929467584550) (lf 18143888187405)) (node (lf 855787295844155546) (lf 1144037459110920244) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9371954918371161129118) (lf 1103496268921569316) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440941) (lf 936856484028481548) (lf 3440941) (lf 3440941))) (node (node (lf 106113677893777) (lf 126450683002891) (lf 7453340386469849055280) (lf 106113677893777)) (node (lf 1597507) (lf 1008908577555529786) (lf 1597507) (lf 1597507)) (node (lf 7047274569) (lf 107761534861320) (lf 7047274569) (lf 7047274569)) (node (lf 3227993) (lf 7674755343157132083220) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 882795696984719382) (lf 1597573)) (node (lf 11476983971) (lf 1117015860944044043) (lf 972881985465417790) (lf 11476983971)) (node (lf 47833655337027) (lf 1008911876090396736) (lf 47833655337027) (lf 47833655337027)) (node (lf 1957999) (lf 747680004065902600) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 85770967351324) (lf 7453277323980437848090) (lf 647199)) (node (lf 103915728511147) (lf 9150593952646429409308) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510223433) (lf 9150621008329054142554) (lf 6510223433) (lf 6510223433)) (node (lf 16577781943) (lf 104465953177608) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546515) (lf 123154631229492) (lf 7453250307880231714852) (lf 10671546515)) (node (lf 30239992635415) (lf 1035927976698888244) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253867162) (lf 1103478675795738646) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 8781343810401557757964) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 1144019866924613643) (lf 8560145025396877279270) (lf 121506572181645)) (node (lf 96114251527134608856825886) (lf 981884780365283382) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709890961569) (lf 1103496269324222506) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473723) (lf 828747003763834900) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3473779) (lf 891813891356016662) (lf 2483134469)) (node (lf 11544076420) (lf 9150359765465805717532) (lf 1044946176573243466) (lf 11544076420)) (node (lf 44535120453641) (lf 5772050504) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927441) (lf 855768595756695560) (lf 16040927441) (lf 16040927441))) (node (node (lf 7600842271574581133446) (lf 1116978478823964700) (lf 7674755346455666966554) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 819749695819005996) (lf 7449485359) (lf 7449485359)) (node (lf 1531274456545771540) (lf 134701314785288) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1007675) (lf 114362363281416) (lf 1007675) (lf 1007675))) (node (node (lf 972878685320429716) (lf 100064618528822) (lf 972878685588357156) (lf 972878685320429716)) (node (lf 105015642742935) (lf 1008911876090232884) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 1103486372645683226) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 8191093036038052151308) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 136347495497739) (lf 8781559997477323096102) (lf 6375596055)) (node (lf 140200551833775) (lf 8265123229802647207990) (lf 140200551833775) (lf 140200551833775)) (node (lf 23891607650) (lf 972881981371777086) (lf 23891607650) (lf 23891607650)) (node (lf 3162439) (lf 6272640663966070390804) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899086345) (lf 3441021) (lf 7969930271034297679894) (lf 4899086345)) (node (lf 7046750217) (lf 8486322014807327686684) (lf 8191327250706466537534) (lf 7046750217)) (node (lf 14698504387) (lf 1117015860944044104) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 765702099425329160) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 94567328825388) (lf 882796797167452192) (lf 14027071633)) (node (lf 16040583343) (lf 9150449846254446313516) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 1103469879031496716) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310257855) (lf 999913472794427400) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120409073901723) (lf 864793392365174842) (lf 8560199067492894195748) (lf 120409073901723)) (node (lf 11585104751532957909034) (lf 139646433132596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105785658228184424395685918) (lf 1103496268653133856) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309863) (lf 882802293383495692) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808796176) (lf 136348502523988) (lf 8781541985277836836906) (lf 10625612834976808796176)) (node (lf 106115691389105) (lf 981886979388538938) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777095) (lf 1103512763877933126) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539277) (lf 936849887495585812) (lf 3539277) (lf 3539277)))) (node (node (node (lf 80999653353768227677749252) (lf 126452897726475) (lf 882795697253154842) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 1035913683047874588) (lf 8191291226307494019142) (lf 11745468587)) (node (lf 7449731143) (lf 1144037459110920276) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 909818389160312840) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 102263909990452) (lf 7674755349754201849888) (lf 1220629)) (node (lf 3691421747) (lf 1035922479141011500) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 1103473178103300116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 882787999732121612) (lf 3449251) (lf 3449251))) (node (node (lf 10478164980977407000588) (lf 1144016568389681163) (lf 7453277330577507614758) (lf 10478164980977407000588)) (node (lf 12685107373) (lf 7084387493895012302902) (lf 12685107373) (lf 12685107373)) (node (lf 53332690051161) (lf 1103475378334548006) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211569) (lf 7674737324360576057356) (lf 3211569) (lf 3211569))) (node (node (lf 15100813457) (lf 136348770959446) (lf 972885283463430192) (lf 15100813457)) (node (lf 13624713411) (lf 8486484160886587736122) (lf 13624713411) (lf 13624713411)) (node (lf 7047274569) (lf 675621309442588680) (lf 7047274569) (lf 7047274569)) (node (lf 3473755) (lf 8560262109091584475156) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p36376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40a47a482bd06b603ac147942382a609e49dad3b50e7d5086190903904b638a23d6c8070f59507e8f6941d84b63a92a0dd18b064241023eac7b10fa91ce642a8738a833039c08b541780de073ca03541584624aaaa09c1c5017d50460198416a81f085c11d540d824203f2a05c4870c951c8639080a0a7b701549ed540981c2121405f540781c2501624380bea80707cc1fa540187a2077a3dfc7bf0e0d4ffe9a987c0a7fb016c2f18436a7f705b4044535d80e20b3405f47c385ee02fa38fc04d08251c6e050935d0231001e050871b0e3e215442287070f860184003842aa7f3016c16780bea7ef06e403380eb06424dfa9fac27b0022052a391c0a10e46201c4198628a7e74e0c3b553f181b60ada9f7c2a926411c9639280a0a7db014408c53eb8e3602829efd3df014120ee42e883b0cc94fa62be84a0a7cf211439893c687fb0ff420853e585ea0fc29f1c35b07394f863678628a7bf1c843d5c8310f554f7614582faa7b703ac0db806906b60c840a593c727b34d7c39e5351802a02849a886eea7af201c3b753d58372019c9ea47c78f621f1a9eac39d02964f4e3d688070e814db69b680a0a7a31c7405053cf85a6191a9e6c0d905f54f2e10b935aa7930144061807f00c24e0c38a53c781d6045a13ac35b04e94f1629484af0a8e140a9e1c06904e91d8e9cf82690ec6213a9e0c2e507b14efe1c783d2a77b06fc0de933506c24eee435879b90ba1e6a9dcc051019606c40ef8117276f4d7c3aa53b590621db29d9c1cd05b60f229d8c4d70b4d10c602e848507fa10c29d7c76f100e1c629d6c0d905520bea9d5c06d01b20aa49b953a990961eda9d3c2cf04954e9635293a38d86212442e885a8ec720dc3b147018e021faa9d0d2e90b194e7e34086a4a73b21ac3fdc85d0ff54e6e30f85e8a7331a1c352832704ba0f4a98ed35f0ed51e6698e87989097213442553978e4602823f2c85d0fc94e561808314a7270f4c993d3270f311b56345854d0da94e461808312a71f07341e6538d8bea4aaa9c5c30307320d829a4c0d72691219e434886726694e2624480bea6fb0c049be475d80aa1c843ae80a10c42091a9c3c27701424d443b4476790aa1d9a9c2c8450eb54e0e422870aa70305bc0ef537f80a602849ae811ca6fb0c4c9898360a6f721a43cc537986264ccc352537780da022a389c8570e254abe33286c3255e20e2382c7050da94dd638293348ebf19943af8816a6e70114043537190ae1da29b7c1fb07e94db638d88550e211bf63e380a10dfa1c929b5c71f01414da642287c2a6cf0fe4267842ea6cb01cc9b1c483017d4d869ae80a08df31be4050535f908a1cc29aec731108a1c7a37cc6f90e411e06050872305d61bee37d8780a69301b40ca93488e5b215439646ed80a61bb29adc2db00b60cc4125535990621cfa37cc6f90e66045a9abc06d01114d560db8116a6a7215c39d47bf90aa1efa9a8c8570e394d3e1f183c88deb1d440f0416780de059a378c0a705f51bb607580a10e361c7438f86ed0de21bd43a8873b0e6207840a6854702314d3639988310eb94d2e39688550e0d1ca642b87288ebf21a441c423f8df61d7a11bc237003a08fa0b5c06f01ee05aa9a4c043010d4d1e05380a907994d1602d82db042e09329a1d29f0d454d0602e83fd08694cfe369870590ce1c1442cc8590d854cf6037816aa5431a0495043c7892216921e2c3c701720f1299dc0bb07911e5e31986e48e071c0c3cb5313a6261e6299cc221044619ea99bc67d06aa1ada380c70110a14cd63409316a66721243c2c85d0f091bfe42586ff0f6e0f4a998c2e107a54cbe347842709a14cb634c867d06a61ada995c6990cfa0d4435b53018cfa4c02994d2c900694c9e38287b2a64b1634255880f26471f9c25d5321808a08e298fc68d0da94c7638287b307a94c6e3d9878f90d21e3a98cc7e510ba203298bc6bb0da91e1e3c383d50dfe1eda98ac867262721a43c15311862a4b2e36192cb0f0d4c3e17f930d848a0c9a41ec83d0cc94c2e3a487e7909a1f9a984c7f910d21d12983c6950dc94c163f1930390d21fe2980c6090d654bfe06e82faa5fb07ec2d652fb89a24be63f187ef90d21fba97bc84d0f0d4bd61f892f385f20bc405f52f1870a1b2a977c2d705114bb635192eb8b164ba6425884d101d4b9e3468395064d4b9626d92e3895612e2970c01b0062104210dc21b04320de296fc3a906e94af620292bca5ab4b5476e843d1d994b5696a8ee108823b2a96ec37f06f14b6e05380ab0ae54b6624881d30ae51e9642a87a4a5af0e0c36552d5888e10ec76852d380ba10c2968c8310e654b3e2e392cd8d86206c965c84d10bd4b2610d821d0cf54b1e02e848b08614b1634a85709ffb125405f4f999ffa3e642648ff2a58707242b946b98cfa1ae2960c67d0d2a1ada95fc0b904094af6039848b08c14aee2d086ca8aeb164c3654433890a01741fe84328ae315d405d8570a573121421852b78d860f4c42d885d0f694ad61c386caa5671404958c6c30ff24abe4348858a55b087c14452ab8d4a1704954c8491033217440c52a7852e4a963618779106e2182951c5290a054a8635286d3253f211c94ec86910cd4a6e34386a6a5331afc181838d06bd4a5e10f82d504a54a5629486bd0a8e12bc280529189be127c9485293848a09a2948c427089d) (ReplayFast.packedGroup 6 0x21a60db93bc8e3b0b0c38e427580d209d2432c47926cd218e35d937490c301949e4485d8d764a8242dc5f325a9215e0d8941890ab0174a04484d83624fb2422c6bf26f920f635f938a906f012411a48358d764c7a030c05100c1142635e85088a0b1af428245018d7a14020a5c067029509de0348276829b019c0a6415380ce054a03fc06500fd10ae02b842a885f015c217442d80ae10b20a7c067029d091e02a8246823b014c08e411980a6046208dc0530235045e029811684f701a413d445b80d6116a368c6bb0da10d7e35f835e8a0f1af428345038d7a140a419c6bd25450d9635f836486c71afc1b143618d7e0d82369c6bb0da51b6635d86d88daf1aec36b427980d209e20a8c06702a120c6426883c904f213441347f3909a1fca3e4c84d0f911e4e42687929037213440d482d90ba216a3ebc85d0fad1dd642e87748e8f21743a346f3908a1bca3fbc8450fed1cae422872a902721549f546eb90aa1baa3dec85510591eee3de87ba8f471ef43d1478d8f7a1e323bec7bd0ef91d963de87648e9f1ef43a7481190262042400c81310011fd640987f48fd7204c3f547dd90261f723e6c8130f991d36409874c905320dc41447db906e1f6a3e5c8370f95207641b881c8def21a437b482390d2208a3d8c7b1106920263d888088fc31ec43f04807900e20ca402c83110091d5e41887568ddf215c37746c390ca1b0a42fc8630d85216e42d86c290872184361484190be1b0a332c8430cc920fe4208664907320fc33246f79072199200ac6f700291bce37980148ddf1bbc00a46eb8dd600529e3c35b03720b0c1ce535581d6014c9aa5373835e4dca9e2c48527f94e9e02d93a6a76f1af49e246d58d761b52977c07125dd4ae602e92b888c301cc230408f80da023a125c05b0495094e02d8252849f016c127424d80b60932128c05b04a10a260388288a55b01c495646b38cfa1aca092c0590249021e0368086811b01b404646b58cfa1ad235bc67d0d6d0596037816482c701bc0b1416980de05a221ac05d086910de02e8436a6031a5c98052c7880a4b1a94bc05b252d0286050942ca6ff04b490e473f857a394c39f8df88edf383c0ba8df88eb701a47a48fc7051e03a40ba8279276a052a050c0a10eb6427c8bf91cb00ce06e41ad82c7041a09ec3b788070e8247b409690ed26e604a47eb537380ce03a40b7814a8eb71d6c990d43122e53f8e2dd80349df31e243bcc8370ef11d6e050875b1fc63be4796c25b1c853be67968ef90252507a7f1c2bd1cfe422c87080cd03720d6c1e88b7f1f8e04a48c54f2d857a0834074871d02de096c7294ef984b6383a5bfc16f0ff31c2c0ef475b81421d6c096941c8f530e0c157476981ae01b49fd871c8eb702840d1c12d231506860d186c903411cfe063828f02e21cc239dc73b02e205bc77c473b9e5a05d47d8473180d20d6c13d876f100e1c6438e800300fd1c7603481b906b62dfc0a5470b80d21d5c3a9883110ae1db439d93f4885306e419193b703bd0c8e0dc805506424f1a050c0a12859022603680d70111022e036828b01150c760998fe2814310a43ad917f22e639fc8459029057a01a41ad8051019a06e4075873306460c7439f8153029613cc29780a121c20f440b78fc70e1646ec38e876910ae1d4c3d381e3073e15f436685708e3b010c03482bd04f609e41038209051608d4889470b81d601a46c684fd0f5209ec10a92ae814314bc0b684f3019a014403482bd1b1a01d40eb80d726421dac3b4884510ae1c2c398871d26e602848dd846f023212bc96185010b32166c3fc91b9236e21a4224874500c200e40c05373819a014415e87a8a64301a4036827b04f20824145937322251ea63b58769108a215c398871d285e046239fc35b00d20af439f88310eda09ec13c820704120a2c99091128e6706e4028835b00d20af49e387330e6220c4422876d0f5209e417293e28f5b4f4c9bf811d0ab21cd43d683a0a7a7155c2aa93df07411d6ea10875a957b019c0b68195029603a47cb475ba7a60b1c02a806703721d6c1ad820d04f61dac3b4876f108a215c40387310e3a1e9c3a093e307422af49f393c720714f9e27986cd0372019c163805504b60ba41e893f6957b06e40338153284603ac81c475ba862472a214d42d0852506ca10917f22e639fc8458f49057a01a41ad80cd006e0a3c13c876f100e1c6403f817102ea43840998fc688535094a168abd00ce06e4214917f22e639fc8148f49057a0d6c028828f04f24f9c3b544298372019c02a82c728663a648e590391ec60d6c10680eb018600dc13d876b0ed2211442b86f30eb61c7400a824701420fdc21485c908de480c21cc05d087150ce16380550372019c279943106b6083413d876910ae1c743d393e30742096c17483d10d9a4fde71480a11ca64fdc2378ed7039215eaa18c25b1d1d50be2aa80a0a7ef0b1c2ac855727ed50b68cc91f7284f096c75a4abd957a509684593d39c86096c84f4abda84e019c0dc94250372019c1638abd239640e41ad820d01d6054c5bfd3b504f52af61638abd079e096c0dc80671d1e38a41ad93e301d64f4c0a94abda846096c7478df906b60a3c5bf8abd28570dfc1bb5423858e06e4033825b05ca3a3c714835b01d6508aa14c62d0dd1509ea13908b06424022a13c06703725084a12d17f22e6)) (q (ReplayFast.packedGroup 6 0x4f863ed846aa3fb3a3c10682bb23fa4ff402a82bb041a4f828fed1fd1bf14ff66fc8e29007a04a47074f7d9efa17447c453e181d6019c0688df9051e05c42a48276a3fb03440b8828f277902260048f2d00120224a184009a11600248b9408b811645fc74c8257225601148fe9381882600cc11d47278e4e1d4408481df24230c4c3c292038f6a0f4a375c0610e0e204c375846f08e211d41fb92032422177c21c5321a69a091a399d2d10029035624284a681174c8405080690572509402a820d01aa036c12a825b1cd6390c022808901a21ccc0cf808b270209da045c04501b6022a9c0ce43025238a4075804519960ab4043816d0a910ab615686ca833f036c0cf93568e670ae47218e0f02de03a40688e6b008a036c03493fc8e334dec42c40d5a84a083402a80a101aa02ac06080d704aa096c12e8e6b1c863b4c7298ed9008a06bc9c08e0f025238a40758045057201a49f0827704f60a2c1ac87330e314f869b893d108e211d47648edb0bbe10e4204861aa70306bc15c816f01d24ed41ac8719857201a438c827705164f8238cc76b0e324d7c18d8333022e38a298fc7b10c4d0356a12820d00aa0ae4034806d0142095412d8e6b1c863b4c0228089035e0354a10931f10264e5c76a875127ae04dc13b8e0f05ca4e02a13c67d0d955096004908aa847204c37a531f80da01a4a108589272e204c9eb875104ee0784145931ea84311bc239847108ea3b5c7648edb03aa01740ce53fd8a924ff29fdc11927b205322a4c1af0eda4dc49ac875727a205340f0846f09e615242be8ed703aa15ca38cc76d26e21d5c9e881df08e611d438c53ed88e63b6c3708ed6a5474fec1e147199dae3b6c1e786e107890226004825b0112394c12d820d25460ae4a10827727ae1c649f680c71bf150861478df88113096c729825b04aa332c0448e6aa83f009411a54198b9210e29dac14b276a09eaa04c04526ad4ff60458276a7f70b7c37153f78c4e3b6a9fac48508714fb66fc876f1c1e00f403f53e1846a087430d4b7f8dc20b7c1e54769a59a171210ac0d726ed067616f80be801302843b490e11cfe462c0688d8d05720e2c0ce8f4900120a3c0b88037025201fc814871127c24fda0cece7f04ce46f4130911301a2362c15c8045042a0a2c1728b7f1f8e023c0ce819f0d952dfe02881af00d205bc074803916fe077c13987510dd60fdc20a91a2842b462c889838b27da08547e3812920524fd49fbc13723714fd60d78d8d27c21d440f0857d0b1216148db91bb109b036c2aac487094d0d7606d84a6842b444c9f6918b00a206bc6c6806901d24fd48dc81310d6240a49fb93fb0e5a1ce43b3881326aa21349b9814d04ee1a4c2118555095e0d7410a84d10fea20fa9fdc1af0ea207842be84f0a7ef00e40d780610e0e1c3439687571b56077c1e78356a7eb03a402281af27ea1d9c13b820704754fd601c87070e4e1d44030810b09ca07829f6c04502da05bc7e3823b005e04429f0c72d27c24d529f5c0db26ad4f9e03f800504ed1d6e07581af0e2a1c4438b935f0e721d5c08b814b03be0c6c1ac83cf0785002615c80d11e920a3c0b8803f035e01a47e3875b01d200f403f87150e221c5c39587390ece1d5c0858109029a09dc0f084ad0a564e44004878310264f8e98185490a014f86075872d0ece213413c82770d26130c1ae8215064e1c0c33253df81b64dda9eac43f07fa46b29e9c043011d4f2624e81e0807f00fc10493bd80fe4ebc13b47698ed23d2414780c71cfe00dc8c5812d026604e48148fc7237206dc075817500fe218438a872b26be47de08584db023136ae18d833326aa40a2201c6c30f760f52200c403080219ea3b4cd8b1cfe0984889808981121cc60cc819b0d95022602280888ab305b49ab41a38f1e1e0a050c0a10636068c02a87690e6247dc84f91cb1b563d8c161835b0372019c106827b0ed61db49b8938526b21eac12383a10d124ef48768171018a053c9e885590c421b44435852d10594ef68fb820d0efe3f5c951c133283d1dfe0ba834a8e63068c39894308e7f217c408858a8e631cc40d182bb0ed2083495193710efe1cfc85690731e2e0f44062828f05d51cfe0d1820d0ed2096c398873f28594a8e13b92a3051e3c5a398c1a30e6250c29c5c0df094d4df623293758fba217a398c1a30ed2028418d8f2d041a0aec951876d0f56096c75a825b041a4f1c17282e91bf2507c398936782661dba951c27b04ee0d6c1478f6e8ed3068c050831b254647dc84f91cb05860d6c106827b0ed61db49af935923da1da487693731fae4d5409490388ed33a648e5820d23ee0b0c84f82572256011496a8fd701d21da2951c1a3254650c298fc16d010d4b56021819501114a8e0d180a12546509c10682bb0636096c7298e4307a20d6c9e3827b26e21e9a951d427041a0aec12a825b1cd6390c0228089032a1da40748e0e869703a438e4343868619cc1a541a381420c6c845919922e645fc1ad82c30372068c7a4875b051e09e43b687ab278e0f44870839d8266462a0d1d08b233206e48b982c306b645fc050831b1cfe03340d190e107a20e745bf87a71f8e4dc4021827b04f2004414593d50e6705b404741a3a1161ccc0d190288f5b07043d652a189024f825bfc1af16fd1bb60dd86ec8e630b0c39847058d761c123aec2c90eb9) (q (ReplayFast.packedGroup 6 0x37e41ce8ed306b605c4385827b03c24dc424d93d08113022472140ed8582083402a88570082039c397872926e20424116827681130014160820d00d201540448715073a1c5c6668eb51ca60d6c38e870b04f603b40f0876d26e214cc9ac93d110b24f8c0a747a58a52210238bc1711ca51c5610687171d6a1dfc9ed87148e2f01d4160820d1d6a1dbc1ad827b0ed64d7c19181271c511c5671481271c1d0226004800505820834034805501121c541ce8eb51bf20d6c036827b0ed64dc49af93d1064611bc7148059017e074c76b847309023b4c3218eda8e2b022400282c1041a01a402a8eb51bf20d6c0dc806d04f61dac9b8935f27a20c8c2378e2900b2504a1f4c1b9036e41221cec1b9035e43ca13cc16d010e394c021816f1c1d022600482d30c310016004908b22e639fc0028f49073a09e48708089058a46fc0d780c3006e363438a87070e121c3439c87130eae01fc0f082710a66052c0a788590c8603b498191b70b0e1402044c009211645cc73f80051e9209e487081af073a030c01b805100ce00fc889808901c246dc1f480610e0e1c344098757093607821f4c43f234646b41d0c04d07f902268b98009211639fc0028f4901120e74061827921c20fa4168803707420fa40d7839d05a2030c01b805100ce1c548df82fb05163cb403f80110e221c5c39c88130eae0534240847f03c213cc8dd91ad0afa075496c875b20510fa61ef918a84f3002484591731cfe00147a48089073a030c01b83e904f2027416291bf0e2a1c1c38487390e2601fc138814b01d6049c8144279801245cc0028f4904f202221f4d08b1cfe0e7406180371f8e03a413c809d058a46fc1f4871580c2190432191bd089646da13cd08b1cfe0e7406181c707c60374168803705f60a2c03f87150e224d7c3b3827906b20f0c6d5918a87d31c1c38487390e26052c138807e87431c2438993dd00fd0e760b8817521c20e747e340899cfe00147a480c3006e45cc845800923320b0c1ad81b9074200fca16870b22261c44383807f00c20a2c3d28fc707d246dc04480e121c21fe40f083cf0afa0bec0cbc0bd094d022673f917323320b0c0028f4901860e8401f9113006e422ca16870700c21c4403f828b0f4a3f1c1f491b7037201440338d8b0012037404481970f4e02f423782fb0e421eac96147a781ba1e9a1f4c04927aa468a044c00901ba422c8b980051e9239fc01b919907420b0c061803f222650b4388870700c201fc14587a51f8e06e41ad805100ce022417d83e925860ddc3d5888f11261c840f5846f017d1e963bf8207046a01348d143a1a11646640dc917306b60b0c73f80051e92030c01b805100ce362c004816d02e205d48708fc701ba1e9403091ed222602241d082fb05160a9c13c937127a211bc24c91b70f4f4aec25343a1a1163d24004817121c20fac8c5408981ba46640dc835b0586014405c82d3237e02249618205026604d409391b9283611241d091b70d9e166c8dd4089a33206e41ad82c300ce1e9c3d5935326e21c8413d8089002213cc0a951ed81860144104826504f646f49b893d1093247b23d2c17121c203740ba8fc7233206e41ad82c30186014403387070e721d9c3d2881304f609e4008828b02a613cc04482fb25870f3c1f593c7024e506a044c46f05a646fc23a8481236e46ec2cd92c2800b39fc845806722e6002406c808921c206bc065800527de501c88953ef85a201441048265231646f41ef943305f50016a1a917321164664002908b22e602248709199058650d473f80cb06b606bc38581e1285a1c1c00480d900ce4fbc0308fc7008650dc8959112a86f0144104826504f646f49b893d1093a47b2044cd8b0e6202229f7c0e927de1c72a1ac00901b239fc028908b00ce45cc0b693ab2226082413291bd011243840d780cb02de3f1c021808728670a2c3208645237e46dc162920d88ea4e1a044ce7f00124eac8898265237a462c8b9820901b201b4845806707d619148db80cf241a4664168812d05f640a4320828b027206dc07591bf23720b14044920f802e4d5a906d3ab22260824161835b04f61dac9c193ab222600ec030920f236e1124906543188ea204aa17c1d50785001600180050e3950b61ad82c30e721d9c9de801104f550960219356a83b0364a03c04522554fbe103820927de444a9dec35b0372052a907d20f0c8a46f2907c44d241b04e48dc520b879647f61848378a3db19148db51cb870e0ad21d3c3a7017d45fe16881d5280d44ae15493769d33075474c408980a609dc3b5937126be4f4408c846f098e022405f50ed8b6e186a3fcc1af0ff1427e31780be811307548dd4009811200248f6503981de04927fec7130ea510062008414868314dc361433b86820cec33d4f63892210e274cc2df1ff91bae2488436814301fc084872b0e29002600480892839022e24892d281130284045808922fe427c8e58f630582083437590ed02e2031401f912b1d323f5e7968da9851608da01fc291007d1bae8e5909f1ec63a6437581331fad1bae160820d02ea3cb414580e9006e030c1f0806700aa36a412f920f025a04e481c920d036e47dc37593b526d6482c1ac846f01be129c0fa838925751bae22486eaa3ef4e0c395935f23ee0182796c03701864ef2044c08b014200240448f2d04b647f29fec30106bd) (ReplayFast.packedGroup 6 0x5d4074803700ce1d543a9875127061cac9a9881300c20424085814b029a12649c8852b08ca1f743c5403f893200fa04fc0370e5e1c4c6d4807e8113000c747403f8c8a4782001c00500aa0024034820d0582022400182d1007e027c78b803704ae097c84090c3214a0f7c0ef90730c8a42fc1d080610e0e1d9c13d8359111e190480490c5036250c20efcf17006e037417d864505160e8413b93f300c1027e01f82d104ae420485283df275900fe16882c1041a00fc0d681af037606dc12b81df013e36cc89d90f1247a3da406e83e305f60a2c1538f2d0d9605b42ca8204813f00fc0d781bb013e06b416882c1041a0f7c11f87ab22020ccc44783cb06b21b34370827b220a4c7c3b8423f87be00fc0d781b704ae077c16880dd05f60a2c096820d05823c0c55e8f2d02ea3e5a0efc1df047d1086a0e915c83bf0f7c16893ad204204b4869403f8582083402a803f04ae097c24d8f69227648fc0ef80dd084243c20efc2d100d212749cb872127ae1d5c13b828b05f60f3c1f190f102e2077a24ec6450c8248ec23a924089370e2c170849d014e1cec24d870b006e05c439a80610e0e1c343b3875704f6077c0f086bf0a664ada39dc3df05a201a49cb936b27ae201c9af827b06b2223c1e183c906361b349aa862720b6190482e4735893a038424d870b02e23cb41458499046e4572385c0e101ba440c87f84750c82441224ec3df05a201a417d828b04ee1dac9b8938327a211bc24d80371e5a018424c8175093a05c487f8645220512760998fbb1a123fdc15387a689373e2432286411f0e11d47c5441da5960c5a1f4c05903a202fa01fc0d905a2095c01f83df280e44ea11fd41d227500fe06c82c1041a01a402a825f275a0bec8af828b0c8a190413b915d0e164582001c003215a00fc0d981bd20e6402409690a4807f02240018009000a0664856803f047d0e8685f843f21720e84859423fa0e6097c8618f17006e0b04106806900aa08fc03087070e1a1d9c409875704ee01f40f0849b07d108fe8528257210208fc160820d02524024190841d1b5209da20ec2c1041a01a402a876b26e24d7c9c293d10236091c23784230b9210dc85c423fa0e6429412f90c31e2e00dc160806900aa3e940bb823f201210740f08645217e162409890c0883b1d44409849907d100fe85690a504be430c78b8037058201a402a8133007e018438388130c8a190485f8475218900fe8528f17006e3e9401f823f8582083403480550642039c08b872f0e6a4b44377823f0e420fdc20e824708de506485c43e98c8a42fa1cec3e50d95066606c8257280e420201fc12d2011000e04480050012066406c80dd01c2000c7b790f302e208341608f2d051600fc11b914680070e74160820d00d201541ad827b0ed61db49b8938326be4d643ab93d106460fa49de800301d2018424e873b025243c49e4923a8e7740449e49058893b3ec49e48ff687d31cec6668f0302e240420ccc19903720e749bf83e8863b1124030870f0fc212820ccc089000a097c12b82c1041a01540048199093a451c92d921d1ede0c74879842182e23f5a18ec3eb063a00dc03480e902ea3cb414582fb0c82191405e925d24b211d49cb936b100e4e0c379862500c20fdc2108d8c893b0024002808904ae097c0cc82c1041a01a402a835b04f61dac3b6937127064d7c9ac875727a20c8c237877f1b56127466693bd0006018409490f103c2127c2be84a7247533360948ccd1ed112762378f03202200dc0b881e100c215f424e84a720b136ae39d93bd000603a40308fb103c2127c2be84a71fed1dfe00282c1041a0d6c13d876b26be0c8c004808904ae097c0cc877f024e2af609990408eff1dfc0968e7f1ed11dfe781877f1f2d06666d582c1041a01a402a835b04f61dac3b6937127064d7c9ac875727a20c8c55e81991f8e4ef400180e900c23fe4021912b21a6457c0f0849d0c8a45727fccfb11ff2078424e86451fed3f1e0b693ab21a605bca128fba83333f1c0b6819b03324ef407481951a121b2a7e3d3ab025a44ea55ec35b2042416c9d5816d157a4ef4808800303c2018424e864520b13b6e98d83d29cff1dfc7ee4daba80e451a6c6c5c9087249420cfc04326ed022600280090112067c7214d8b8c761b8a0cfc2c1041a067c05380d901ba03846fc8e531da605c40d78d8b1c523a94094888f1c1e0d6407493b49b1706bc16882c1041a01a402a80eb276a0d646c583c307920c6c9aa92d10e4211d49f64d8b87be3a920cfc2c1041a067c38ace2904f23a92385d37108ea4f4213cc129111e383c1ac827b0eda4d649b9812d1ca5067e75280eb05a20b04106806900aa0f7c0cf8df90a92394c0b882788a934d9c38b419f87be03ac16882c1041a01a402a87151ca6067c13cc5490e15067e1ef87151ca601b40db8ccb05820834034805504f205bc14582ab1c1e09dc021937127a25084769819f0d951c560db82d10582083403480550e2e05b46c5871527a11c2e38582fa9b17071c03682d108de483c05f46f58e5a1bd2666c17121e1223e0e882d107be0ccc1e147f98c5a18623d5c1af036e4042394c3c907960e048fe4717838e0f8c16882c1041a06dc07593b506b20f0c18d93550e5e1c5617d93710e170a2c13b4089800a0b04106806900aa002404480d901ba03847218eb51ca6)))) (q (q (ReplayFast.packedGroup 6 0x39ae0ae851e9b67187c32345058a9614124bbc7eb10ff214435347198d021a9a38bc5350e2d11a62348a191b66282c29e85650e32200c3d1806700d221fca14862d0a3e0e2c37183630cde25dc1b786168f870bbc3e14db38e321af429692b0911f0dfc365471988d228646d9871910ff19c4721471980ce01ac4ee849b0e32282a24dc52b09351c6644788b708d228646d98abd10fe018c28f81571ca61b8c33387189ca718dc31a80bf03d212942d4488f93ba01ac0328539111e125c4dc84670fb21f9c97289f692a318dc05f488f88d2286455e8db313ba14e403380650b5216940eb84d71ca605f444787490dce212c34e869512a24a6c5154e5388d228646d986671c8718b4371488f871611a450c8abd1b66277429c888f1416147c033806500d21b2c0be83690e8a25dc9bd83629c1f1a1435393a907a907a60fc81e9017d1c6634a8a2b0d3a19fc3378469143236cc55e862d28521b2c30b838b070a0e0416b871907861e740f4884b27621a9a6d9c06700d615142b28a0b13ee12bc2844dab820a05fa6c6c4dd0e75223e033806b111d2af6033806b0a4e14f455e4d3d80ce01ac29f8abd911e282a4cbc38b07a9248e9bd87448e3b19a430b46f38506185a234c4690a622772234c87f00ce01940348469157a282c37989971b1a25dc38e86cb0cd619f433689dd1456139c4918717116e057466e851f1a720dd469e8d490ade15b416b84071b5304dc0d249238e921d3c42588ed8d861944353471d80ca01a438e837f0e9623b449187791b3b08b414c4d8d8d7e019c03489231a132164180937b06c933369d186a2957b1af4033806b2562223e24d89dc905f0e044bb47bf85060dca38cc06700d20e041b1897688d3019c03580650e3222dc29f89dd1416126c3ff87db08d11c6637989970e2e1d2c3ed806b00ca11a6234849f13711bce379871912ee1eae1d4876e8f4f0bd432547198d7e1bcc03380690e320d8c3bfc38b0edf18b4372476d92461d9e18083648e774e8c35347358dbe0dd238bc06700ca1c52379c9f70d2a28ac270869d12a2199c033806b00ca01a43798997253621243a3879b0ff64a6494a897714161c7436585270a7e1c5a38ec3810e3a14d445b471d80ce01941c08717916e1c560ed817c8de727dc34a8a2b09c21a7433f86670ce6019c3798a0b276e15243fe46f392a227dc379897706fa4b7c365815d0a4e22dc4ee84ab0d4e21243f284bb0e23041449146f380ce01a418186f306c91c2e0eb83ee8de71e742a4c84b0d4d127624384a5017d126e256850688430b5c1b7938e880f01b406b80be8743011c9ab434b809208ea0dcc1b9036e0d2a0dcc1b9200e06fc85741b9837a06e40e0900a869706ec0dc904c8647072406f940484f700f402980c504f2215c396871084f305dc03f41df8b6e18520ccc541035503b63df8060813f47ec22191fe812f14f40b2801b26ad025603f8ffd03c1024e0de8321022d0246389937127cd02262de8fe2807f121c2bc40098d3a1b8a002c409080e19ea001c009000a000c01f8e8f0196030c8748f551b3a095c044911e807f000c0028009007e030c04881991e2d0246001803f0186033c002800901223e1c12f86451f110246001803f019e032c00280090122095c12f809726920aa4049915c8123000c01f80cf01960014004809104ae097c04a8097a83a434a04ac2d107c610849d680938c8a457a048c003007e032c002820d01260254004809121e63ec41ad80e9276a05b49d5825721a5024601f8005041a000c04980950012095c048921d1fba44ec1ad80e9275605b49da4091812203a404b941d228d025e106835b04f61dac9af83230e3a05b49d5812d20410246a0e8fba81131cc49d5403f9c86000c06080050012022401f80911bf203147298ea5025215247144091807e3a9416883df275a39ac0998e5301a63b4c12c81de807f083404a80c1007e1dbc6fc80c51ca61c5c38a403f812602540608e0f013e00fc75280c1012a024c048809f1ca6034c76980e9041a4ed41ac82d100aa0f7c13c93ad1c5239ac076804106360f0c1e280bb03aa1b3476b809726be1bcc08c83f7099e4b4c7644097812e0254417864327ed027e7528ccb038e0f8c07482d1041a04b4714871702da081409c8ed505f60a2c15582770d961dac2ca935f1dae131c08c4089813e001400180951d4a04a404441df8c8a3b6204fc005041a000c04a809f1d6a0d2c707409f807e3a940968089841a3ad4714835b06464c7413d403f9c1e05bc7294003800a00240018089007e027c8e7410b895a140204fc257223e027c7e880492702475a04fc3df05a2095c88f93ad1eaa00dc12f91e50c8a478484b817523ae013404f90350666042c1d0873d26a643a49c18753035e018424f81e0813f095c88f825f23ca0f7c16893ad1eaa19148f0909702ea027c0338055036e4d541218da903bd0e8616880dd038e0bec1e182a7047f086c11d410b825a223c874835926e500fe00191cf0006425c8ea81b9000a0b1c044806700aa002412b825f223e4794a0e8f55021600fc1918129206900fe01b92d10e1a1c8401f80608217447ca0e8f55212e06e416380551fa205d404f8323021640d20efc03710c201fc24c936c8217425c88f941d1eaa3f440ba812d21d2042c0f0864523c2162409891e28217) (ReplayFast.packedGroup 6 0xf9c11a88ff1e2208b40828f9506423eca23dc47b0e450f861aa89e323da405c1f0802b0516006411a8e4b015e00ac125828b00e24424744911904b6397a744c06f00e241dc057802b04960f7c8808ef49c9702bc015824b051601cc03680711e1a392c73991731e820994130917922da191423191749c9702bc036807104ae3a247108df307be44047458e4b064205c44464f0d80e201bc84282571c713bf603880730c313bc61cc885c87c30d544f1802b051601cc036801900e20f841ef861904721904778835b0c063dcc148914a9de30a2c0158019047201bc301822f210526e64dc86c287c33bc436480af015a0f841f88fad07990f86145806d003200ac1f08efd06b63d7411a8f349dfb0a2c00c802b1f513bc68f6835513c600640158ef107d63bf47ce8f0d047641e27cec0af0056092c038806f210a423c12d8e389dfb405c1008efc9d13095c12a8e889ebb0a441468f5c9dfb0f841f580af0056092c145806d003208d47ce91251dfa0d6c1178f34a24b1afc4a688fb0a6a08b4798d2cb27213bf6036807100fa3d0477e83211ea13bc68f6835513c6405c7784ef59dea3cc444650cb90921e149c84ef19de2462a7d4cf0d046a41e2778c06d00e201bc1f290cb1de248f4786c06d00de0a441468f0c9de30f6c1f28f9d23763ea477850cb87b60f947ce828b003200ac11a90791e6246ec7d4c35b1e213e761458019005608d4057824b00da01c44468889045a41e477a835b1e6b3cd414791249e4b01cc03785650a413bc60388f9d1de205c40ba8fa89de33e7403680711de205bc7924f3180da01c479881712195462e03980710d9619a430d511d8a8207ec0d35017870a01b403781f3235a06840d380ff0a4e14fc4879001a72a1e3435f86c2921f1afc48f890f2316246277ad11d202e0c848844a21895a12ea4ffc4bb095a251a4f1d1ed12fa255c800921d117e05245078ef50a4e14f451089e312520c0c08283150f161fac7c389fe9deb25f48f69001243a22fc0a48a0f12ae0c0c05780ad00e601b4037852113fe278c29c91bb1252041418a878b0fd63e1c51082010aca0f3451c83991de94876036806f243a149c29f89e3141e496492d80ff03e6068292dc4ad097d496635f8abca4a312ec920c315247f1e343f6523d9e160a4c847507980da01c40378f0720ee0a3c83c521d870a01b403791fd83e6069a800d00123fa24a41168844a00347f44ab80af005601bc90e824b200208b4494521d851600640158234a3fb4794479507580da01c415a5001a0ea0c8480051ed815a00a4092506780da01bc8338f9b02ee3c228f2c38323c701b400c80710056478611d82b4a3af210c40e85be9f3b01b4038806f1e1641a40bb8f9ca3ab28541cc8946a37f0ad48dec019005608ea836c6bf10593eb603980710ff13c46036806f1dea3c42793c68723793bd677a8fad02ea3c9a788cf1120d941ae036806f20d63c3c0bb8f9ea37b0ca4353870310a546ee01480190221218e2a2839910c546e60f983eea36f24f4273894ca35b01b4037854103ea069a380c7010975468e08288fea317139c2569161a64621028afcabd0971457636483f4a28f18b43254fa18d46212440c882d0cb21702788cfa102ee3c4277ac16f02e23bd2895c2d5043e093288fc2cf2209444e42c937b06bd089611282270cf5441610b824ca2074f7c1c39356a20303741f582faa1ff175421650f3818e03446f850f18b0a162476f50e981b20a849bb50e1839a0dbc0b150d38d121b4a862c1c7017d430e06e81c9017d4306249843684330b3414e8219051142fe0e382d107c60f0a433c867108d42e695486a4a167410405f806f06f142be34386a281db03b42155081a73a140a195c4610c390c96192865706550836106807f275e4f0a82ec1b701d6052a82dc2d10785416616882faa093204442f504180e20b5c05f503585b6092a0cdc5950336081238dc0530e3540a60db814b27b20462026c04d047540860e580f7024910162458404a02306c49b0811aa01707341b782d7078540261b792eea00f4bdc3db4ffd87460c241b94ff987324a6c94f93169fef0b441e64fdd9fba0fd27f1c38b0e153f768bf85ac9faf09148c24fd1903a3f1e2d885c09f0f12ac26c84ba9a7b208c40b4a2b895628aa518c54d0daa163440888709457136436a84bb14171f9c43649f789de15042d349dd85ae0f2a202c405087126e63a7817e916f19f495a44198d76210a207c40f003e10623b6c04d08311c4617f878d062511a67c38a2b13722774505867d0d9614dc4fb84ab09b634f425d846914621aec36187a30eda1c4445b4d3d88d228c435d8abd8fd6217a50cc1d70b4d282e2938d3d14322af429e85410ffa282c45b87e7095a1c4425f4d3d8a4e01ac03284e51f8e34f445b849f08ce1f643f3871109813f1e293806b00ca1ffc3ed849f08cd3e262a585290b193e1e7c388491f113e1e2348a310d763e1c4164fbb8d7620b27d8c7e5103216fc32f84b89f4b14dc235482f8aae14223b6c76d105d3e5e1c783629f170bfc1ca83289f1311a4518868113721a9c27189f69f0f14dc4ee4f2d8f3a4bdc9ca4f0385064b7276cc4dd12ee12ea76bc3810d953b5633686ca8edb019c034876c9da707ec1f74ec987160dd275ac53f1cd53a3e3a6885e9cff1f942a6880d0b15)) (q (ReplayFast.packedGroup 6 0x44d41e681b70d9a18cc23d91448203233c036801900e200ac8b78f43052208e4886407987c201e4080886308b1040603c8e4b0e6604041f088f3117e01b4037807d09f613d450744fb815e02b4036802d003214f47928417079a28e41cc8f6a89eb0524787441f871609ce34d879680f30f84080807911e600b400c802b082e08e4117913684e308bc2e3407980f209cc20f83850d7e27cc4e782710a6201b403784f5118e12b40eb89ed0a7e069a138c38507c202bc05684d70d6e1a5413844f58a6201b403788c710be075c3f581a101fe12ea20fc079115201e41f0806d005a006446f807d1e7509ce03c80b1014601b401680190a8a13d413988df13e622a420884a7083e269a27ac3e100f2235c399807300e201bc30c861b0006221435a85dd06061afc4f689f909f613d434885b1255d221634a89ed13e6152c502427380e601bc29f852080f301e41c283e1016202b413986950d6a22142b986e303e619041fa4885870a01b4037853f23f909ce1c283e1015e02b4138c3cd237101ee34b86b480f31ccc1f080b1015e02b4037807b0ae601e434a83cd04e242a4910839923aa0524461427184e228242a68a1484e3151c2ab8a2680f30f8405880ad00f615cc03780791146276413989d480f347b41f0807b110a1adc26b84ab00f209c445948d7815e232e015824a910b02c4056857300de23ac44288e504e705242a390a880f71ccc1f0807300de232c35a807b0a42148c2a284a911ae1ad435b80b1014601b40168019094e104413988a313b2268c20fc07d093e3dda139c6bf04e614c447d427389ae1a4c18186bf1366182450d932f0fe216c441d42718a721afc8af407b87c2232c35b84d70e661a4c18186bf0a4e236c4ec84ab1e6901e605880a300da018c016801900e200ac03792d3094e104403c889d00fa08e41178f3680f3127c85a905323b249947bb81b701d6014c1388273083e108c03d807926a1235e05880af005a00640158609082e092c477843911ae091421391a091b71ccc4658693060601cc03888db0cea186a47dcabd10ed236e03780730a4a151429383e10d6e1afc46d84d710be20442c5849f1345236e293867d005200ac25592af0b5e0c4433d48cb816202b4039806f0ce21a542bc852490ef12ac26c84b88e671afc1f0807300de1ccc4a68877128e24f4298885f0fd6250c4658f870a8a148429f888d020a23ea465c6bf0a62217c3f5806d00de136425588c703ae12ec07f81a1111a05bc83548c7a092163243bc94d1286151c27980b1015a15cc051802d003224dc2538411093e49ca431c07300e219bc30d47338202255c1f087331c9622340a48f0d11951cce1f0807300de251c29e85230ce2116627786b682031afc8f6807300de231c4ff890f10c622344a6893d0a7204044a3853d1e4a1484291894312b6151425486710cea1a1426e88db10b220b43fa929d1092134436886a30836173430f85f30bce254a080c93d0a7221dc35f806d00c601c403781490d8621643a79303093601f422c8f0b1df605fc0be82730206040439988569e7f08cc18b4f0d80da01bc03e8f0e93cf180c35248ad84020fd2431c8c713fe243c78686bf10c6276429c86c30f1a3bb448f4863918e27fc1f0890f115a3c34039806d00de3cfc03e853b1e1e05244ea8f250a42218c4f34f3f918e27fc1f0890f115a3c3429c86870d7e01cc036807100de186430d861f0cea148c03e8f0f0c5a21640a491d5142a4a743694f0d91461afc29b8f0c915b231c4ff890f1e7e14f429383030d0e1afc45683e100da0064015823900fa08bc79948ad80e601c445188ad095a186c2d792ae9e7f0f84459807d00da00b400c8f3b882e3d9a487ce4b121e253279ac07300e2186c2d7883f907e3c863f584b8944314dc39d49ff944227fa786c6c30f1a2224776c233272127fe4ff857d121e27fc34386bf114614c4776490f86061afc036806f070a07cc0d381a10a4e14fc07f9311121d27fe2be86bf00da01bc4468385236e24f4298885f0fd607cc0d381a10a7e03fc4ff4a21944224f451085350d7e20b4424929b09c2273a783c5730dd1288629a86bf09ce2884343873a9de7187c3694a2189ce14d441688490d4e1a144a148db8d7e217a463c3e11196236c51088850a721a1c35f806d005200640378eed11d6231c088810504023eac7cf81711de53bd629e8f249ddb139c39d4a218d0e392c4758a21095a3bd429f88e49443139c29889e38d4e212447fc7e509710f861aa89e307c223fc8f288cb14423bb277ac07300de12a4256852311c93bb6181868711b6221477684dd11bd3bb64638105062a1e3442986a69443232c34383851c9623ac46d853109ce1a9c42487e503e601b403781a7034214fc07f8a2111c925ce2e0896d903a1e2247fc3e123ca233a1f3c2ff06290f861aa89e323da02bc01583e11262092c1f38e4b12e623fc424896d12d1392e1c2806d00de44724b6c7e5070a14c4273882d00da01bc35e865b12e212ec29f80ff03510f9e343889307ce25cc29a896909ce180c1178fa091ff4a6c270896c87cf224c8dd896907ce392c47f89711d1314f436548ff9c960a2c00c802b0d9601f411a88ff045a01cc036806f1e0e3cec77684ff02de3cfc2ca8f209c970064015823b11fe08bc0828cfc87cf0a2c00c802b07b6) (q (ReplayFast.packedGroup 6 0x4ec29889a503ae4c92884c9a1020a2262847d0e500b204ec0f9807b00ba009c00b84151dd2423c4d050ed887e105491250e5804e005c85ac4151d4142a602e8e0b087e3f92841c5290e0922d630488b49dd310fc912494f8642253a490c5d1249523de34c83510d690e4602e83912512112c7674391887e10f47744247924201ec841824706a6017402d8017004a0e4447b843f2362095c11d915891ef016c00b80251d0608ec737930111ed0e4602d8017004a08ec1c8911504622412841c92100b6005c0128ee3238a095c11d916692434cb4490502b85fe4842490c92100f601740138017072210ec2248f9588263aea490c9d112413d76264901492eb017402d8e7d12734444130917c924301ec4d081d980ba016c21d84491cf901ee03d897506a6076449080b7014a129c02e805b00b23a048158939235d27464e889af09b627ba4e8c4d909ca2692490c3912602252426f88b491ef08c447b8245124107660ec807b13a13a6e12a82571d3528be4b6831293a30774359805b002e009411d89d11d06470488a864504c246024e8c017004a0774359823b145e095c4e88edc945f39bc8b1825b145d3b9e02e8ee70baa3b3276fc0b7016615e24e8c05b1d06005c012864513a128be00b80250c8a08ec89741dd816e02cc0ee49d19d36095411d8e6e83b301ec4e8805b238a4a2c0ec899504be096c4edd28f0c8a485a4e8c07b03b226544ba805d00b601644e8902f20ae110c1a98391926a4c041c849499292091450b49d180ba0764264927f00f6265402d805d2366097c12d92890c8a48224cac05d00b23b8c71784c91d9d07664ba80b5016626544e889db06aa0d4c1e581d9127d276e03d8975132a27444ed8351127e091498089f493b701644ca8a0112ea02d4059898b13b60d4c1e5893f072a41324edc98b12ea26544e8831f86a624fc488825b04ae0c8418f921093a3280405a80b300b60d541a9898b079624fc1ca919c932b01ec02d86950dc61acc4ca863f2385265603d8695132a1acc371825b0c821a5403d86b30dc618fc90a49958d2a01ec35986e30c7e3b7a4bac07b048e3aac03d824700b201749239237208624e622184c9134922d64fa8245127d091e05b80b30d6e077634a8578823b091c9a6811c83b3016471783211d7101ee03d86b103ba02dc0598579004e005c20a922c80f7135c03d83550d5e0d4c09b8139116a24e47ca81d89273017402d85b70bd922d62e48f5d03b101ee26b907900f622d449c894e916b077403d9079016602dc2bc84d7016a39ac45a83cb244225d44ca8691084e420a4cac9c5072a260a4bac995072a28ba45ac0b303ba02dc2bc8e6b20f2135c35a867f0d2e274491090832152109c5178a1713b60e6429889750b160df440683ef0fca07cc7c388b5020a2482854c0b303ba02dc2bc922109ae27144d089af073214c44b0858b06fa20341f787e503e63e1c847c899020a2412841c0b3016e15e402d8a0113de27d44e585310b16202c94e86d10baa17348e449d1816602dc2bc80b507160f34841908f084e28044e889eea11f28bc4e88a16a10727144e889ae9cd7017491b49d18cfe19c498b88711022162c29385310a5214d44e88e6b113d41ee1ca8579244141e634c86b4a0ef0e5441a906b87a641263dd88729d3b095474e50318a7e05740d2501780ba016c2228fcf84be46ba7d5c25d1cc13e861c593069f3b0ea41be83f09ed714fc36548ffa47e4e52212c25b04ae448a1c8c245136d07767b5869509ae017402d86b106aa0d4c09b81391f423e740ecc1d9142e276c4fa85310956162c47f880c83b3017402d80591f5626944f7887b139624fc4c589110bfe14c434882ff21ca40c48da8fcf0b1607740ec80e7084a203c38d879307220c9a7d5cffd135e26842988fab0b153ff602e805b0bfe109c8da4fab8956203440787850fe64cbc49a89051f530bfc11883129f433e7c7ca8f5d848a24e649a8949127e3d7449c4f9f80ba016c7cec6330bdd3e5650b89db129e2654490853105fe162c406880f102a1e143f987bb062609541e989f509561a4c19084d29ed73dac7b38027002e10547508257226d3dde02e8ea31ee7096c8f54f6b8d2a1ad402d918d1cee19148bd8f6704c244327b3c017004a08ea7aec53109564cbc2c587ef10153d0e05b80a5094d3cee05b80271e6b144c2304f338d8e4782792c37f06e93c3629f81aa9df7124c21c4a2b8b6e1872513c5b70bcd28561ff8460941f1a743724a098a2e4cf2502d3390495054e27f815293ff06dc075811c93e7014c0df9396881b103433d427784ee1dc43d88624939f03c499e495b83d2236a4a6c37d1ff9250e02c8201027924f642488190b7d24de984817c921f0df436548f38c661a6c37148eb8d061a8a472c661062d237e32a865724a1236e2a085a8919f1a741d786e6918718042df48bf838e4102459c6810d4522a632f85c4914714c4515419f833e0692442c5f70b6216fc23288798fba207a3cbc8430fb611b2399c5290a9614022eec22f05ca0a6a2c7c39507a913ee023808e89eb01cc03890ec88f720843b2826887c3479403c423990824bdc18941018a8a163a03cc3e100f2233c49891ed015e01b400c802b049604041218245047208bc7318f330186406c037907b00e644ec4bc8879126202bc05680630642) (ReplayFast.packedGroup 6 0x16c02e85eb00b2396c7168e831dce133c4fa4e5b898a11044f785851cb53b8602e8ea31d5211043228eac929f01747ca894f088610fc921494fa46a1124919485b80ba084442d894f08763b82878d267089a49aa76ec05d0d963f446638edd0c8a370c7efc445088649e276ecdc3087e110c93842118886084272bc0591cae3b747168587099e27ba771c54500ba01647288ecd21e2389c26389ee929f017442d8ee4842310fc222928c802708444a78ee3002645f421f844323c247647ef843f088647848e1844523fa1b2a8b6c64522d947f602d8025106e19148b491c784ae471a8f0cfd124ee164c9384fdf9fbe490a8ecc2111dc6004c8be844300b600948ec91810696095c89751d984223b8c009917d0886016c01291d90696098488a51d984b6004a8eac319239325b42e351c39fa237328becee3002601748be91bba37611247e89264a37701747e89266906f0a9c41b517d9dc601748be82110026016c8d880250696095c8ac517d8026113402e8027002e45f48dbc41124d545f60098211004a45f41a5911ca36b096c8d0517d8c8a017402d802522fa0d2c8d2c25722514476170825b12e9276e4ed928a80273b8c02e8013223a45be7e88ebaa23b43b421d8fd11d7d3ff6433939e9fbf04cc2d64f9580ba3a8c754843b1d4d004e4a78ee31ffa0174013801721da004c2208f949d2f0dfc0b140138b26004c7e88cc71bfe37da009c05b004e005c00984131cf5004e8768fd1002510be12a8e9680270174762863f00263aec2ea8ec68027166c322863f1d2a01d4032805d00b2013c15d90f31d7638947278ec7099206c423f871b1fbe004c21750ed9fa23b026ffc0a5002e37fa854c6950d653ff67e88ec29fd704cc2d34ee384223b8c09b90e49f93057418483749dc7253c108805d1dc6165c09b8fd11dd248a27dec05b234a095c8a74f738c8a4802771cfd1026e48b24a7d0ed129d3a7612b913c9c2348a450bd1870c8a423a4a7cf731d3a08444a7843f088a110c7de8a17236a44724a7cf731d3a02dc0598e111dc63ef450b8579129e017402d85b70c6617c27dec42713dd3dce7e482111f7a3f4402e805b026e3ba491490b5231219147b94fc984223ef402e81371d453ef67e8805d24ce384674e807b1c22287270ac32124a5384627189ee9c130d2c2f7c2570bdd076602e805b236207648d745efa2b211248ab421180ba009c00b82110bde42a47f74dffa2061b2a2f7ce9d042217bc02e8e0d00b63f14322825b1fa917be02e8e0d1fe602dc0598ff5089a3fc42cb807b143a17ec2f78a16842337fc1088f43087e3ef2108cdff087e08447048fd11fcd382602c85970b3604f2108cfd11fd5083e108820f0ded3806709843b1c2137fe70a80591bfe382474e8fc91c0204e4709843b099238442cd89ee9f93385402c8027002e075c09e90ed0b2e42a47084e9d816e02942be849f1f923a742538e109fbf1f149b492d126d6002c08c4e9d8afa3f7a743ce9d1d0d3f7e05b80a51f92129c24f807b1fbe3ff476e4fdf893e04dc7534fc99f9245bc09b8fdea2f316c42df516fa2f2110c8b78fc9093e46d602d80250696462e8c5825704c247043229180a31744548b1825b0c8a44ba8bcc07b1ffa45bc24f805d00b649f48d8864522eb096c903511d88864474947516f9f923f7c24f80b7014a01748b79175089a04dc253927ca2eb01ec7fe805d026e4a1a8b7c443088a3f247ef849f016e029409b84a7251944ee3c28318a23b02dc05985ef9f3e15e22f5c5ef0cde17aa7e4c49f1e863ef67e48f671f793f2602d82571f913f7e24f80b7014a44742538fdea23b44ec09a849f016e029488e807b1ff945b68b6844d088648e28b6d235088a492289dc05921da050a88ec4a7248543b603d84f0a16b4894222922ea11f096c8f4507b80ba016c8c4825f1eee191491c5071814a483a795d07b20e205d4795507b82ee05bc78a50798cc6195c268503185560bea7fec4eb09be27ea7cfc69b1f3d3b7e1c79334929f016c74180591c5a1a7436d869b0dbe3b9c4a78eb69c6721246f8c785062512f61189390848f091c6f881751c65091e0bb816f1bdd077611985c680f701ec12381dd0d6212f402e8027002e3b7c8768ea29dbf009c00b843f21692526358805d004e005c4f78609142e10542138ee91d4512f612384bd126a0774358805b004e005c30489b7082a09148c344bd80b2091c0ee86b10d56016c1a482fd06860e2c25e84d7130626bc48289a1134a44743c587b900b20c5484783d492431f9440685310b190e4698c84c083bb01ec818839112420d4c76f81dd093e27bc7cf8a1712923ff276fc07b20623b7c1c84921924201ea818c4bd016e02d40599031224a41e41e589c5126a41ec4c151258d2a1ad288ec53100b21fac4088f870b1a423e07f81d7027540c612384d706a626bc4d08935134a241429882ff095608c41898f210f153f460138017082939ae1c09030897b0d5403d84bd12431ad434b81dd072226dc735805b1242464225ec609211e091c09a80ff097a17cc26b911d134226944db8531223212ac25d88d30fd208bc7e8511da11e03fc25e849f00f544661c182f507e912f612384d7135e275c30489ef142e12ac99792f90979423e847807b004e005c88c90a9882a42a288cd08f048e135c02c89af1342))))) (q (q (q (ReplayFast.packedGroup 6 0x3844084844b00ba009c00b91b70026384408482a7055a25d410680e70362032c02e804f004e005c32084111b86493493686cb058e0c8423a85410df2127c43e420d80ba0164013801708224142084c2ad05c221fc15382791c22004c02e805b00b2013c91991af20aa039c084820d079e0f7c70a93b8841b017410c90bb00ba083480b9280841b016c02e91af1bb202cc01186410d964a0c29f82c9267a0d64106421980b2017482a905d06b20862156c2e110fe09e47088013019603fc02e805b00b2013c09d813d11020ab48d790552176042482e835904320f3c1ef842924a5086601c805900ba415402d91af019602d405980a504ae455c17d82a904320a2c7bf91db00fe4f6c3ad9252821306c407380cb00721cf439c872b26be095c084809310ae0bfc39342ad89ae21d470880130196013c225844f0afa13bc156889f114a22ec0da847309561a140f086a30eaa1d44423935f10261fbc26a8857048625d2440c8751c22004c065804f1102112c4ba88af089e15f415681b508e6508a4bac05d00b6239e7e891a0915f008c02e82c7058222bc8708e250c824772457c05d1fa24932440c0230166058c1ac805d00b646bc10682c70582494c87091da841b017402d91af019600e400b802504ae455c11a828b05520a747bf820d23b521fe009816d02ee01748388fd11ee90a9e009805d014a005c43f82a702da22049ab8f2a854f384415382790d9216b42d48545055a0e141c380b5014a396a440c05d004e005c72b84111ee921fe13c86c9054e16a42a285ad1c22004c07f80b3004e008c00b807502ee0ab41c081a1267a146476e841100ba118c93142ad89ae13bc44f88a5117612ac34284d10fea21fa153c2791c22004c01c82ad00ea05dc4738e97093e016c02e91af1dc6096c76682a724090ab613c8ee11102004c07f805d055a06847958f7f089f127c45742ad8d921b1c70882ad089e0e744ba4ee380ba016c8d7825722ad2206708805d00b6395c4408f471dc6096c7b04ee380b601747a386c90d8e02d4052839d05f6095c1538f389dc3004c07f8e5580b204ea440c01302ee395c4738e11007202cc02e80231d2e127c76e816306fe0dac4408e5523b53b7602d805d235e02d40528387070a096c17d92049d2f06c406580b5014a0254457828b070a396e17d8ecd089d239e009805d00b240fc82a8f01093e239a72bc0b3014a008c00b81911d2e021a473c0b500ba01640128177115e0e041c3828911ce40cc72ac28f0522395213cc2790362016402e81b520ae004c07f8f430b2e04f213cc0b7014a09e42534e558d921b1c02e8ecd1d9644a2712c2c90582477a4bac0b5014a40c2227d11d00ba25d213cce110026395c3aa82791c4a032c01c805d00b6016422790271b12039c8fb8dff2361113e07f805904ae113c09e8dff8b3a37fa227c05d002e009411d8d7284f3004c24b80ff00b209e40cc8e55027a135c27788a511761a1430386a3109e1f2c22742799c22004c06580390ea61c4c02e86c70d92396c13c828b20f63b2c766911d12eb46944ba4ecd802e507a765c0b5014a0e7417d4e5b80ba016c7a3825b04be3d843228f829caf15f47088013019602d405980a500ba008c0f081e302da05dc1e78e251e56058c72a837f06d23db41e882fb1ec13956059816d004601740098e251e56059429e817700ba33bc3654e2582da41c2709c6cd07950ab600b8025055a08d2708c05d22dd382e02c813c9c13190c2f5494f80ba3aec4fa8ec48027253c7e880131d41380602c8e2493eb10f475f40139fa2253c00981371c15253e4a78fd10026017491281371fc9253e0098fd1087e253c4fa8137129e10fc7e8805b1c2127d602d8fe71f86191412d8fd2929f11147e8801300ba42d409b8fec906f01640da81bf1c3508461c0816483b31e3418c40138422009c01180170026150420881d902223fa22f7c4272361160e34286a683b3008c00b811100ba3f942218e0a80273d0c009854500ba00944a788370b0604cc2f78ee31c1207622f7c5450b0604cc2f789d1098a272a2f7c05b004a395c21f91c10696095c8b14583826616aa108c0130a8a08444fa894f106e38042c185ef0b4a04cc72b45ef8b06151421d84c50b4a27bc09985ee8b0701742a280591d963b347138583098e16944f74e0180ba38040ec8e130892096c9024e1380ba45d40ec4e0180b6110c21f91c104b6484a4fac0131caa08444fa8e131e86110c72d8e0104b63f6272dc54500b63fac7e54e558026384c7a1854500ba016c72a8feb1f89395600982111c263d0c2a2805d1caa3fac7ea4e5584b627d2728c6a526660c52709c9f50422016c709918f1c2f096c8f84e1380ba016c2218f77231127d68728f43002638044fa4e0d88823aea700c5451fd527d67e88e0a916b27ec1a988b484230174108883713ea383470984410c8a385a4fac211106e27d422284430c8a3ffa4fac83700ba3fc422686451fe920de02e883713ea3fc42248fee93eb110c21f8ffa906f01747008e0c8423004c2a280251dba27d44a785a5106e04cc1088ee31cae131421d89ef0bdf161472a421180b617bc1088443087e462a2f7c05d0bde07624fac05d13ea45b42a280b7014a04cc2d384a693eb151402e80591dc204cc2d386450c8627d47668e271ca2131c2c289ee93eb) (ReplayFast.packedGroup 6 0x250e22289f492733f7c87841538376054a473c1f513ed22ee23f90fe833707240cd486581d640a204bc541012d20be257882e8a0b14a42824275858609d2430c05710c90cbe01b88608443088419742ab839e0aaa123c1cf048d033606690f2916b0e5441a48af83aa2dfa452c5311f0d227e06d910290af014c42b488186fa4b7a07dc1cf01f521fe16a92ac90fb019c034876690f7125443ac2d9017d216e35d86bd142520de07f83188f5b07ec46d475b86120d123acc6590d851d461d78a0e81db17e41178fc6801f0b3c1284007805e006c11d4001800e000400780ec865f0cbc12743eb87d6081239ec217049d1ce633b85ec8e5719e41a44727a696018238dd03902891c4e06d808c8df712540ea86e10aed1bd602481108b471a3c342868b1955157e21f82788ab3041445140fb81f6282226ac4490b121282233c68126861b42220c3cd07960df41bc44298bbe3bea211c0fb0a364cf2208c93904b6469215dc1b70dea4d52004c3c900120f0a155c48d0a3215da10cc22f046228ea0f1c5412569042614182ae814b07cc1c283ee810f011c04340958d0616c449e86a48127024c4eb84e11395024e27384dd13dd01fe2998466809f0bfc95740138026024c084805900b6013c221902d088a418c21f905f0c8a096c81d404f80b2016c7168e1f087611047158e310c8a388c7b382551c39004e049801302123d0c2084013812610a408480130846013c03f839700b23f44691407f888a165c2d1805b00b201fc04a81b520ca40bc322825b2079025602c805b012901fe22285a300b2016c03f8095a01a404c322825b201d01fe03f80a500b2005c8818fd11dfd01fe06586c7007216742be805900b605dc04a828b1d963b3403f825b04c2405203fc0591fa240da027c42300b2024c65b839703c60aac6f680590126108c08485a30b2e38bc41b847d1c3615f4009803d018a05dc0278e3100fe0a2c04a407f8126016402d8e1f1d9a096470e404f80b2016c70f804f0c8a388c15d93d10e26086403f8e1d05163b32211c109012610467e880591c0210fc829431f8a5612b425c42eb8da24a7c35340939fa2024a156c29f05f5091e28c816481270ab418f84290026042405b80a5048e024c253813905d6104407385970362016c73d8e951d860aec06884cf08fa1c6a208c0e7014a016c00b8cbb1c92393415d84111e86165c72c81bf08fa133c38d910321e5104605b80a5094e0e5e2ce86ca85d70bac05b80a5094e331c6ff42eb8556019c0358065196637bc6fc8f3b0d950aae033806500d202d40598023004a078c6f78df306d60a241c3816283c7029400b910281270ab475f8109055a0aac1238e9505760c7c21481391c9e03440d8801301ce029400b849f01260f3c1e88eb1082207840b6817726ae37da049c2bb01a206c4027802503c61d543ac839726be1bec034806701260bac7468e411d620a2c80444118362039c0278755072e4d7c034806710ae3a34720831b20150e5e3aa875126be204c2118118848f0424156801308520c7c123894f0c823b1c23f82ab0baa04e472781b101ce005c75f80d3072e01a40328e8d21d237da1cbc2c9016a02cc02786f90e4a0c6c19087b11d6218a41ef8e128557016c73d4247816e02942088645198e04e472780b7014a1b2c12384ef094d091e663839d1d9602cc011828b070e0aac1bf835702c60c6c123827b1176181c6fe42ad855a0c7c214813900b60e5c7e890de872f0ab41cb8109088a0c7c214813909aa3f4432290fa89ab3f44156831f085204e412d90ea8823167425342ad872e04242228013063e02dc05284d504b6129c06580e7004e005c2be85970ab210440d880e7055a4d7c3aa81e102ee3dec3228f5e8ab315f40d880cb014a005c7e88559055b0ab47b9927a89ab06c406583970212004c18f80e700b63d0c2cb84d50abe0ab47e891a88abf15f406580a5002e15669af87550ab2078226ac31f0b2e15f40d8801301ce042402d8fd11e8a46a40bb86f505590e5e084843f1fa23d9c7de431f82121354221843f0e4e004c07f8059027a004c07f872b1286166c0eb857d02121354221844501ce10a40278739037e11f426782ad063e21ec4c5873710121aa42ae855f10a61eec1ea83d9072a0e5c1c780cd0f591ce60848445087e110c02d91c504b6276a18fc0b50166016c0df847d099e0ab44fd898b0e6e0d4c404893f0abe1b341ca83cb063e466a395c0b7014a129c08484d5087e110c393cfd124e1135608490ed0876135402d8e8110b6132421488b5021243b4264872a89ab004c8768109099213547a181f50e4e2292395c4e913951c9e2648911020a272a26ac0ff1c1510a621490e4889f16dc2f84429821210fc02d8429231a095c7b3913c8853017402d8fd1142e42d2156c1bf099e0462084c05d0212384402d9189002e009412b823b227104267e8810884330a4c03f41098212086470842a789b6499a10cc21900ba04e404f805d00b646d213cd265089649aa10cc05d004e005c10c8139082643c210cc645027201748dd420d8cea185a084c10900ba3f4487b41098212384402e805b041a096c473420d80ba3f448fd41099dc2042424f8e110896112443f8013019601740278027002e08340d8821907be07843aa935f10ae0c6c208835724ce49ac27789488433)) (q (ReplayFast.packedGroup 6 0x4c5482f4e2b9c561c1279dc2331e760a629dac23303ba0a649d8c77d10414ebe16c9306a75b09142ec53aba60e12546f953a1891a15ca9c7c5f71f8d4e3618985f312e54e1618f93819eee171a9bfd3e10ffd4dce05d84a6a6db1a6c3724fa18c3e3e826d9c80d10d636ca9b3d3030a054d862728e7f25c94d4633991749b671a2c2a68db2a69b109c89c534b86a61ad24eec37913ba0dd29a4c02f006612d26d4c1391b514d0e1729076a66702ac2bc533185fe4c426c6c6851b19052e074814aa63314dc98c532da64612e2992c4e5093e12e423293238fb61fa20a5c14b26b20052975d2eb0d4d08560d2821503514c7e00e9410a63b18d42b953198a6614b463953058a66310a97cc8ed0f1a0c4c32e86570e754ba63438683175d4b7e63f84eb18914b6617283d2a1e343c45a88b7509ca2d72878d2d912ea43c296ccb4d09d22d62874c06f00424ab2780d0e916fe3c0496c518fa51e0dca874d2df21d2463a96fcc6b18fa138c621518f98be136c6484e17a31e385c75452d998de137c62352cd8d021a1c3418bcca58712342479070a5774aec5b8854716d14aee2a6854b16c14abe0e381a4a55b0dd41bb8071251d4aa6037807106ed4a3e186830f00694a3686a83d1225d4a2e1d483ee91db214c4765289817a15ca943c3a90dcd4a0e0fb83f0a0d741ac3695281845a0c4a93fc2ff0da637c44354f3b9e761dda93ec30907720dd293bc30907720dca8c6c6bd231949ce41687b507b1248626c8920a4db0e2c95b526385260c6292ed39f24b74aac42486611be1496632b8a2ea4a71d243a792f70d86197418a525192da3f1a0bdc53502f5492e2578500a4930e5436a48e5a5ee2392923c2330e21490606c864aa47b155c2a58c90a47348e464d852f153d48e62948535153548862968b6a949f4884527852f16d5488629485351499487633b8372a42b4e8435352138096104a715c8410cae38aa908d2c70bd5483e18483b506e5482e0ed858ea41314cc29d8a4e9d93051c7645207872a4ada902c2e5256d48060768af2a3fb14b463c51f78cfa0c2434c867aa3c34bdc82f51df8c8e477617085f30dff1bfc35251db86120dea8ecc39520553b9e2958ee69e433c8440f51c38d9215040b28378a38312b42558c8aa377064c15a51b7849617c26d9c6d11b66162a8dac78d231546c627284b8a35f206c3db51a583ea236a8c6c4ad22bd462e32b83129fdf05947f78376a31349042605011a022207a8bec6090d2e45d61aa86b4a2df1534368516d8a6e210a88ec15f077a147c33886e69ec3136c2558f60a207075c4cb50ff89ae42a287dc5b10d064e3287bc2ff0d221bda879c38b266143c62708b54a1db4f3c32750eb9ec20f9a874c4dd09d23132872c381284d42ee1198e339c664a6a85ac6bb0d85404e8098314a0f70b8495b50718d2a1b8a832c46b10f217126d9c4971b654036341900ca0c708cc82fc2ff0625415625584ba881b102c20641d983b21b0a829c37d284d414603e846aa07f038417d503d8702057428f866b0d951c4638886c2a0770df418483a306e940e60098934a06f14dc29d8533151140ce29d8a8ca06314ec5364a8589c22a12816c1db080540a640f88210f1a1fac813d013062d27de273871491d717d447548df8906169238ac8df13ed0f5e3a787bb03b60dfc96e8373028e0e2c38a83d700ea0b841595017820a217c7fd83150fd6404e33184bea0231fac2604e119f623842807c38b0dd13a5e2418e96910b127c442500d8bea1a927fdc78b0f1a1fac361865b097d3fe61dc8ff58d3a1b9a7a1c6091e8524862a6892111492af655e84c09fe30db433d48c78a9a231a7f7c16524153fb65d5839518f12a4626e8a909fd70c241db83729fd34b342e04e3385fe38ca7f3d30b11493f9634585570e093f7e05d83ca9fb3163497486a28a931a042a44fd58706509a7e9c01313893f2e00989bc9f8b004c4c1494f8d0a253a7e1c02f26793ef617f83169f2b198c1894f878d1a0e5436941e583ca02fa7bfc0df034d3dee3e1864a9eef1fac40f4f75a562126a7b9c69b0be13db61a380f7839603dc0b249f78d4e21243c287e513ed3d8691f84ba9c2b1aec70a4f5f83b606027a3cabd097d3d161db83469e871a5c2f34f3ba5ee0c6279cc78306253cae2a5854d18d13c0627084eb187d1cce25687329dbb041476e4eff8d2a362a773c4ad09364c1425c4ee38aae323a770cfb110913b760ed83e7200e0f6276cc6011ff93b3630194149d97007c11d4ec78cce1b2a74bc48f0c9538c62558e308e371c6c0a14e8185e60ada3b3c76726264e4272dc8670d4d396608288a49caf02d401a4e4f89ae1ada718c6851db138b6340868b16cd38ae97b83149c4b070c05f4e1ba5ee0f9a70ac82d10924e7a709c0532021119e2e884669c2321244594e0b80262412700c4e709b227ea6ffc8490d4537e60828df89bfb004c44c4df9898248fc18c4df7802626820bdc1db02f537ce34a86e69a1303c40884b7f89ca139c26c8c509477070c1024a17873220f4504d3bb0da527de25d8663062927d635f8d08937304144dc49ef8d761a0439d49dba7461aa24ebc6810d0e2c8a4bac4e509ce2d424a7c4e10e7525263468ff889ab033c26a42bb81960aea04ac5f5012921a606581e087d71aec43440dd81ba0faa2afc4970abd) (q (ReplayFast.packedGroup 6 0x1ec700871513f5410e8219190aa03187ca8054ffa9fe01eaa8dd04929351cd6339867102ba3ad41c08734aa3314fc0ae83811b51545e03d8fcaaa2b0b84212498b93160e5449f551382ba543e1c08374aa03115c30a4eeb935e5404a878eeaaa23016c02c91c506424182775c9af2a0237dca85867f0d4e14c442487e525c53b3e02e8ecf0baa3baaa87c4e12a15543608283e6aa17004c4d2550986020d82a83c303064d541625584d0aa07187c17544678baa119a821c0590642410a500c3851ed527a64d78a010a9a152c4f454ff802653faa80c9af00263f2c03d869529ff26942a689c4a9fb132488a4a35946a15344fd54fb8166008c48786cb070a058aa7cc1d7242b14c42739214a9ef016c02c86770cde0d22a7ace770baa3a8aa79cd3d0bb51c0638086a2a9e30c0c1c68326a9df0bd432449af802626baa76c37f0f7d287637982832439277e04989df09b22872a75c1d5115e243c1e645e58bca5212a27c53f289d04261bf81088337035c0cd54658a7e5192601c6bb180553a634c835308b14a8616592a08df3014c37c46ed80ce1bb2931c82d10821ed497b926307b10bb617982ed017d539e2968840a9af14f4a6b45b98b724b4aa72c6950dc60b7c6f9463d8d3618f437254e3894a5362a70d41104e5537e29b92e4a713037c9c449518c6a2542a6ec5691b15536e1f682d385a6430aa6cc3b3076202faa6bc5650b514a2e1be928aa9ab076c29a858c90cf219c45954d38a9620d2740c0831d01534630b887f0be1533e03780730a45533649c8ec0a6c314c49b054cb82420d22874c38d07a51ca61c0806f00e202b4057872921d148862999220a31b14ac8c654c9871e2c9a72bc0af1cad1c269a987088b471a042d154c7870a07ec0cc54c58a8a169a982c5372609530e24184a6a9831a7c2f6540da30a095c74f52ad806a056495651c7821a5032772d169238e3b9239fc54d0e7d52fe31894ab0c9552f631886169433151450c83d49837306c26e84e9181d52ee29b852d16ad52e618094b2a96f0e041d35499845a5262601c6bd0d7e300aa5ac62b0c2d4dd613793fca64b01bc0388378a39b0e3c96c51218a6e14cc63e4fc3893e14c499284650cb64dd27b2cfc305113d5e299853718fd3cf62bb82ab052307541ba428f851e47347b28291225d0a4e0eb81a0851f0a3c14682931ead0a3e79e828f224152ce1c78360a963028c05782faa95f0e34591546582b65192a56c5790a41529605e94a4a9570b341698616a9530b3414454a7848a30c29b9c0a726e51bc605c86f0a94b02ac17d5491839a4cf23d7c7af17c213a45f647af89ce5242313c24518f50e7e1cf86270f621ebaa51c0e70231528617a82b68817102c23047878f0e0c4aa4fc5370e2951360c986ca89fb1e6c41d84fd06c1168e2d1944ca93b0b6c1264f8b8d1a3e2aa4dc38f07a91ffe3ff87790529526696c90072721068e82f81a31f15525e0ab851ea92b2e6c5d084e71749524e1c78b80a64f08b43b351f1a5b24c9c1b14a11a3e244fc1308ea8884b28447318425221952462758bdaa91f308c1c78bf0a91b02a405383c8a91714cc41654898c3618c4144548795d62c2c2728af69d27074c0a14a1194223a4aa41d4830c9d521616e824ca907129c244864885d71a04175547d8a66127c2c84c6b9e5631aa511c38f262e4eec1b14a1184c2095473b4a01944628442a38a00a3e73ab48f9825b232551eea3e92dfa8f64b7aa40c123027951fe33c834494130e3c5048362970b0e3c1ca8b84a8fb319c64284e5195151ee27484e718c145ee1c7835e98d731ac2ab8c729d2745ec2128e928003015c000547997a20e645c754778df6074c1a154758f2621b207ac541284d03ce07980f50cf507c6185834483cb07c40f25461a8c245ec12f8e92a8e714dc4fa534b8d324d2aa38cee5065e3e3aa37c3530689432e865939ea62b4c547c3546da84e14fc230546b848a4b9aa34c6b12451516e24f945aa8cf020c0d354658966147aa31c38d2055518612e82671ced517e26e8a20a8bb2c4c1cc8b24a8b7139493843a78a821b2a1d2c3a5074d51662a092d6a8af0e1c04182f3056547f629b91fca8ab515427484dd15c5515657784e315c1306e60684e3183550e6256852b2871514e8e48312a4bb08cc92e54518026234aa27c15d0a4551363448c92a8972c341198b78a89307d42d648db8a8a236aa23c2d1079551161dc8272a8870e541e9542181fe5082a20c4ef0d6550fe2779300a87b159475a543b826e16b27cac78d1f2950e69b38858a7634ec414d5437a0921b4a840c68b0aae12bc84086d0a86b13bc99b54338a5a14dc63b543181da4ec42ee542d87020ef40aa8374a84b0eec31b86e49ca7150472986e2a84301d40d5541fa5e60fd2a0ec475058a1c82a0dc0ff2621496692c85c09b671f946d94e5b8d02396a2a4c6d50a9221b2a0cc4e109ce2bbaa0ac7750f69504e11992f8a82318cc479864922fe191aa03c26f052d501634b86090d694fde91f84bea71b4e3485453f387164fb29f7c147095e155c28153ed8d1612bc2ab9081262d4f9e6f993ab0ae543fe2f990fea7c708cc9ea51e1846647829eec38b279d4f6e0a381a4a7b31f3440f53d584622aea9e7c35523714f261728296a78f17cc9a553c38d2e18249a553bd8caa20ca9dcc8b5262b) (ReplayFast.packedGroup 6 0x8ec1188e651c6a0d6c72f4957803200ac4ab952f133a4ffc4be823b073208c4732552f872a3a7a9ffc07100de4ffaa15c07100de50aa9ffc37d06ed289e2f98a269d2301c40378e391c423a4443093ff02a513d627a952e944f1a6c3198a26aa6b02c4056857aaa6702bc056807100de0cc422055318be6218c35a552f815e0064015824d1cfa096411d8e68862300cc0188310aa5b307c29a8a6caa570dfc15082d106f2073405f523f8c0648faa91c28306fe042415a80d926ad50de1c79437293537c629a882c9bcb33546f88de4a8d30b7c30b4df1887e37726b5c12f068d347e6f886610b8525d633e897516a932b611d8be985020aca4fdcd290c8a347a4e8cd770c8a35aa25bd52117d212dc0fa89fb13a213a40828a7893a32fa425b81f513f651a4a9189d097d319f45f48b5492eb25d45b14c91845e2ae23dfc22f156912de25b87bf0cfa2fa65b384e9169112dea3484b7247e27ea25bc0ff0f7e12dca3486c50d8e06ac03a8be904623244967858919592fa607f87bf096e51a411886c70d8a06ac03a8be909ae1b142d68497192311b443c85c697d319f44e88c9095df198418947bf89ae03fc09e814528d254b45aa8ba90cda1b1c33e833318de54ac63890cb23462fa43df8aeeaa5b2d5433e8c6f28d21a1c35288490f0a548c82f552b866654a63168a0eaa4f05dc10c55258b5a3c02a91c23116a9548633e8f00aa3f08bc557551d84622d62a8bd3a3201954460fd85a6aa170a0c4a6475f8ebe16faa83c4491b95540e621810514f953fe2d891d693f719f44fd54bd8cd252f2a6dc67d188e2d44a5ac105150151fe36281ed03aa169a4fdcb670cfa31bc0828a94812719f405f809313f54ef625293bca8d319f4301860518a14f962078cc6a77b07fc2d653ad8b6e185a865c23121954eae34893aca72718b432391910c914d8e16e9223801e1922822d193208a0c84911528b87524eac6f9930706fa536c945534f81060ada990c53926214bee22b81dea50b08cc4e8525da8d249c292dcfb11bfd455e33d85f12672496a736ce6d0886455a92dc2db24b30ce41254a0585b60cc4502523f8462274290fc6390ea10b4e24a82d2a43718e48384e118a6e18047085183892a12340ef4291839e0a4288bc2452a0d3a1e88b8e871ce1445e88b825b04ae44c288bd11704c2460a713c05100a6015c7135217842e0d2a8d9d11704b639c28d1c68124b9244648883af141e0fcc0fe8950a32341c48bf9306a30b14f42a08164a1fb1b241594aa984622aa287ad2e309564bea871c39906060d7a07cc28306ee0dcc33b80f9048e186a83ec5b7296941be02193dea0c318ac0ef505780e20b649c4504f8d8e1b140d25049a43617448c250438ce251fa5cacc3b17ae0e645ca502f8d220914a78501d890a10da7f9d299071a4e4a7e6c54b253a4c0c9de86d09f5f53643734fa7a092163a7cdc53910593ca67948d3302ee3372794c17502de337a789cf1302ea05bc7944f139e2605dc8374eef9f363bba4b4d1a312d13e8e7d181711f5d3e6e7cd81711f4d3e66118822f154d232e46580be9f1b00ec030433784a2093419b933887ff0ffc2094f0b870a069a775c225051128562468a149d9f13cc0b24eb7844a4bba1eec3dd0d953a168438e3f04ae41f201bc03700c10d8618183609c0301a40338f0a946b40948278259203927de1c380f485ab29741228a9c843f087c16a824a93d3120423a858a93bf14f42b2851e85bb0b7412848df8ac6237c28e419d8c5e06724e8c9d10ca649624e8d25b0d4915262708548932b1234230498b8b6e17a249fce970c5e1852488c1eb075a0fca393c38327c9068e34681a28e13070c03780df26c51bde0e181628ba7071c9a74553a672093a2a8c14d0e120182215c47707f210aa113c289044e1852266d0f30c95119e316864885d718b430b42c78a7e509a0c1d395247e2292000ce0b1dd600040c1950b135e004c16389c509ae004c2a682eb0c3e119a163c4cd0002060ca8582c709ae02dc0598579135e04dc09c8fd30a9a540c009805b00b215341758553205e438c74285511f99154e02e80590baa3b3c87e90571fe61546065885700721c9a266ceeb0002060ca8584d7135e160c423929d00261a1405b80b30af2017402c82ff1fa61aec2a686d505d6187c23384cd0642175482b44cd80ba016c02c91b3205e174c26686f688cf017402d844f136d0b1e26b89af0b06211c94e8013016e02cc2bc8467058e2712233c4d7135e004c4e28583108e4a74009805b00b21b541c5834312690b1e02d854d20861b52121c5b70de5083ea7f89ae8003000405b80b30af226bc02e805b00b23f4c35d81830d02090c38c8847253a542c2a686d5250a47148308f992a220b1c266846701ce06f408b820f264104663e292d10231090e0498183935e3f4ca85854d2a2d00067e980b7016615e44d7805b0046005c012811102da00042a6899500f6277c8e2801304b6095c90b9167046a0a2c154832f1f1900060118017022226bc07f80b7016615e47758911139627a470085530aa227dc51a89d1266e02d4059805d00b6060c1a98133002624fc1e5898b21ea49548cd8eb70486032c00041838a7e02d4059805b00b2050c0c1851f0cf20d241e5898b243d27de29889f69c0326bc2988e0093d326bc29889e91c03)))) (q (q (ReplayFast.packedGroup 6 0x16b4a7592c50af2073c291861106f6232e45c88930f6a21ac3688ba7183243a45f348b98d761afc5f34893a60a20b22cec6d10b3a224c439459d970241dc5e7427989de061c323862b0c3e151426b889d260a167413c868911331b447dd886a8b3b4c146248c6518a612ac2d884b90fd220742fc85be8803282c18f427998ba313c6328c450a6212ac6d984b884430d4c1a14187881e191c31586eb030e250c93a820f887e3b120c3c187041e3b420c3c187081e3aea0c3c64721da18ac13c844b030e3f3a107c40f04f1061e0c3931f04a5061e33e86990d6a0934110801d080102de009859d0c8e18ac0c3820f016e02cc02e805b113a26dc44c94271fa214f42bd88b8913322744e2859d0c9e061c10784ef0d920b8433e86b30d721a641ce893520ee260a2cec187041e016444e859d0b36165c35986b90d32004c4e289350d76268429b8355027a260c48280ff072a38aa2cec0131132083c0c3805d00b63f442ce9301136e22e693d91a90ba249a244cc20f113a061c00b867d284e227c44c88b911ce37f245cc05b1172223c469807d1f2237ec12f8f4a917327144c180b50166016c1e48961071e3ae48ce825f24c122664e280b5016619f447b837d25ae0e1449a8961079a234c44c839900fa3dc20c3c89d030e1acc26b80131bee27144d284ab0d761d1e29b915e830f151444e8187002627144d285571351061e34c8671041e227433e853d284e147ca7d8013138a24d44c1839509de19f429e94fb130602cc01185a703ae061c6fe83d502c614ec3da89a1111e382c3a3880528a1083e107889da1523eb4316939320e2191c2a2859700f5225e1c5907a91271eec9df488d820a404a444c68528bd21862a684d0900b01f408281808fa7041499047d18d7a1afc4b8473980da01c48e540038c06000a37ec5370a5a27522f6cfa71169158605880ad00e601bca56447785861be2220c06d0052006403781110266069a209c37d2649000e038907d000602c4016843884cf01cc0388a2a846b01f423641b98a6a40b208cd0ab0ba2421a010c5f3088a09e2001c003023200840a9c699278d0086a9884410be6097c133826502a642a40dc80af015a0f0c01080b10146232c036806f026e04e40d08235112e224c4469463111108d6036806f0e723c448338eef06b625a20dcc1530be642a412f9531004202b405880a3015e232c220806d00e201bc09b8139034206e496e84770bda15820dcc0af0146006401581b882a7008405680b1014602bc4658441003200ac1e58153285606e617d82350f89054e0a99535015a02c4039806f0372104a0a9c07300de054c29281b98cea053a0a9c441004202b405880a3015e232c12f87d1079601cc038806f02a642148b9917109fe25c44c8838d128d054e2208021015a02c405180af1196097c3e891ed00de0f2c0dc805100e601b40318153211642247849003210e11e422280c3099e0b0c37e842a82a747b422080af015a0f2c12f80210162028c465807302a64664812919709fe133c4f647d1815e02b41e5807100de45dc8ce8153211911062f988f707c202b405785f311ee01c403793ff07524d4422047c584be099c132910a8f83076c939473980da01c403790851e8205c40ba90db02663efa2f6d0671dde05bc0ba8f228ac322e42ff889c89eb02bc0568079078511de3398738882715e429e852280ef01c40378476800701c40378003082601dc23bc3b923b501de00180770bf202bc00c8071005601bc2f98a2d12f223dc4cc824d0476249411893911c6a397c72e878506b609749014413800601dc05780ad0be6104c2fc8a2d146625e447b83c913320e3c05780190056093411d8e7904b23992209c00300ee17e400c802b00e201bc18492dd047a253405780a3124a23bc119824d05f606be7d58e5c800701dc27a8fad082617440018efc81230e6438240039466254c34680af0056094c02b80ad00e601b4031807100de187c0a780030cee11dc2208a3906f626644bc83951f0e50dc6fa8e3f1d1621cc0b881af018a0b043dd93d125b20242209c0af0056094c056807100de39cc71b814f0cee110473c8a3906f6054e1ad895f12620e544c0414f80e601c430d4077815e02b4038806f144e01dc0a786730d3e11020a7c5b700ee02bc01585f30bda49642f985ed00ee289ca9986b5023318144e040c78b6e530203bca2709ea015c039806d00c601c4037895712fa47b44ce81190372031c70c8ded1c4238bc71484ff08fa0fe422d82c309fe0d6c3e987d10faa4f5c9ac872502a6053c03b801104e904664ce8119082601c40168019082a3a32209c02d003201bc1ad84151c810466a9a80b1015a15e434b8073005a0064038806f0be614f435984150a46165c33c894306f62592063c5f312fa47b44ce80c7005a00642098ec2818f01cc0168019018e105475e40c78b9201b403788610f824d4c08c80c71bde0d6c0758152823321843e2880525a2133c23e81bd00e201bc71c80eb09fe27fc74883990ac1031e2e4886126d211f40de805700c601bc161811926d6031c0648e3b1c8a235c704499d805a006420a8eb0823306dc07584cf023221824bec697278d255e4ab806f00e2476c4be801900562674494495792ae0d5c51cd3ff07c1255e5138a3912520064038802b00de255c8ed897d133b) (q (ReplayFast.packedGroup 6 0xcdc6f58ddd0baa365220bc2f50cfa0d5c321864500e219a433386c705de04e4096841710aa179c3fb81411a5e37a46ee84c9096d105e32186450d8a19a433386c70cd607240e181c70a3e25c43fb8615257a179a1d0cce91b6e0cbc0b6803884bf01c4678832f02da05dc0ba8d5f1a8e43840e18165147636d40ddc6c50cce19b433e866b06ae04e4096834d11be4fe20cac59d0c8a227c33e859d0c16009c21f8195087e118c2078dc7258e370a0caccef0bc6095c671402789aa065401384d5053a06ec38e864119ea41f488f825f19c506ee01384d5053a218c011866905161c7c197816d0dea341430b8641007237520cac29d0cfa167483e860a804f0aa401383fd1ae1047e02181108073180ca6d4027855235cc17b811f0bca15dc4658d71087e0aa4036804707fe35d420b83a1004e05b40c2819505a634d467e8d7b01d200e427f81bb0aa10ffe02383fe8aef0aa415086690aed179615482a10cd2033c2bbcd770c86185a08fc5770b3a190426a8669023d15de011828b0aee17943148d5919d60cbc0b681770dea3412314c29d10c61c7a2f2cd4f1ae23384197816d02ee33f402581108aef0aa426ac40f1ae1050633e89830c06318a08fc29d0c2d039636382f70f864d7403691be804719f417b82f505c2006c0038981004603bc07880e506ae04cc09b810d0636047c6bc8d191a6a353c9aa80cb25a21c340a089d10b3a00dc9ab8ce0828311249708576823f4b844c082f50cfa03941ab831b0046043409980f101de006c17b8141023e3504691935504ca4b446ea870d0c8a541c7c641418196030c9ab8cde82430b8432089fb1a6211d426a411f81ca008c09b89ec81fb34bc9aa8d4c81cb4b846d640239302001c072866d0cfa19ac17a8023035a047c07e81c302760d5c18d814119fa34646a78039022e032c09092d10c8a1c342ce806082830bbc01780230cda19ac08f80fd039a199c17a867d1302070c09d8357069a09342e4831b039e039409086450c8616740a087071f1a032c0dfc2651ac505060d6872d0f7a045c6988d21254234b2090c0230cda19ac08f80fd0cfa070c0e789ff0d8a02762d484f0805317942f18646804727fc4c08007005e0bbc011812102622662011c0070062006c01184151ae1008e072898113fe0bbc01180290f86282c50a846f028200c400d802f0cfa00ec5138415013a1674030870f0fc24fa4278409d8cfa19043058d23013a1c1c7c68257087e36142f18dc2813b19f430585f308de1cb43de82571bae02742f18d84813b17243348667236e0c6c08b809d037e06f43148867145628ce21f8dc2945719f41188b50944f27fc01180290f86282c018801b082a372a50ac0cf0196357c09c8db4941719f425184f093ff05044f6c031003610546e649d5837a095c6de83311b21050626b8981004600a417b82ef0282270405f866d0cd6047c07e81c30279270633e84a31e01050626b8007004600a436295210afa16b42d290c3092211bc0a0812d133a33f4685803b0639267601c84b7063a37642648d28863b033c18e414189ae001c0178141024226661258d6d1323095c6c0498b896e25f633e823112fa13642708b5c92fb08c433e897d2a39260e4c185cf0ba2377a4c1cd970b9a3622498c67d1261260600d8031082e331a4bec4dd16e925e623181771ab925c6333866d02460d322cec59d12d3103c4afcdd51b86111466347f7a256447c15a459d8fee167444fc40f1b951fde3348643113e1fdc4abc431198d1fde24292d310c60a744ab840f0fed255e2078dd4928f121409192d3005a2152498c3571985232e334889f8542185a431c033003e3cca3fbc2651ae11d4e2078cea87fb011c1fe459d881e37542258cc68aef033c7c68d7089db18ac4c543e587ca450c8c982571d590f961f2825f04b2398a1f2d10d04ca39da19bcc4514fe04145a742ada5ba07341b942918b424e2a147c1ed0b4d0466a3091f2816f227433e8119016e15d40c34263839e143c0b340cd8aee158405f40b7823202dc359889d0b2e061a05bc119090e151405b889d0d4219cc337867f0d2e1a64431818704f21bac2be859b0b2e127435c81ad03a607540e7856704c6185c30d837b0c3e190c50a8461006600c400f8253113e04f41aa811102da27dc11e80cd299a0a3c57485f928e10336156833711960a44477859d1f0e28d4066886d10e61e4c3dd83d503c21d543a987f726a63a14276905d099253c412d8eb2855b24e47068e8684c7046444e81870b2e1ae43378279094a098c1f282ac91df0e54a4948d797662fcc1c68c248f8b2ff45de838d1859098e34c8697252e098c34c8697046e4a5c0d74263854606be0d78e8704c6099412c8e74835f3a1c3e281ae85230a4463248cb85222e8a19bcc15052317e47434279a95618c43244187890e4dcc2bc411984f21ae41aa867d11ae1b2c293864f21da191c31582790d721acc33883370d3219fc33981870dd618bc30f82e10a8a227445788cb0a7a03d42bd81cf052223bc2ce8c65174e2f9c5418c5b071a052408c90b091df30646078bcf14d630440a490809197235c13c86b30d3219fc33981870c8e18bc30f864f05c2151444e85790522232a46bc0b70c8e18bc876864f04f21acc43190c30d721a6433f86730ce2061c30f82e10a8a227433e86c907ca) (ReplayFast.packedGroup 6 0x1860988cc28097009c0eb867d19a23c0402c86c50b5a169c25181d301c900de0258037004e199c33682f5051624c465b8cc919660d240d880c504f632d409b8cd10992046c39b87c70fc2018466786450c86167445d8cd680c311c42c4843b0941012e01b81d7004e1b14333866d0d8e19f417782f50516012c1ab834d196e32cc13d8cb5088204dc668952519a2017433486670c8a190c42a917f19aa17a466b947f19a6173c2638585191d00de01b82a9004e32f412c8cd4806f0aa4013804b006e32f2025c0270cce19b417a8349126100de01b82a10c82032c322802703ae1b1465b8cc1199e012c03480d308ea04dc709812719a1012e65b8cc1199e32d40d8806901a611d401dc0e70df100de3208cd7004f008c33e82f5004e00dc150803906ae0c6c01d83310666012c04986450c82095c03040cb85820b246d24061819601446bf8d1b00c2363c6cb806903624b44a0e40938096032c01c82f50cfa0d5c01d833306620c6c01b8027004616747c687070e5a095c030cd1b10ae4d5467f8d370316047a025c03905ea19f41ab803b0662024c01382571aa100ee0498027007606fc04980390cfa0bd402581310076345c09b8cfb01ce355c0de80cf06ae0c6c32286411abe28546b28475032900ee06780690072012c0988037004e00ec02882e10196037469081b3058603f432089fb1a6211d49b5938300c210fc69183fd1a4d03f601c804b0262037401382651a5d03760658027019e082401c804b026e0a2c0d880dd1a060b0c0a0806900a219143208d0b241a344a06ec1b10196009c067820900d219b433382f50cfa00e41ab804b02620d3402d831b006e01b401d80510046039c42b872f25a21bbc38683f700c2167430586450c8209242f18035008e28cc6dd8de71bb211fc0ca40cf8cda199c17a867d00720d5c0258131069a04dc049831b006e0a84013803b1a3a34046aa885701964b4438680610b3a182c32285e31b3e10fc6cd404b81260bd433e803906ae0c6c01b82a1004e008c06780dd027a047c0b6818b009634e468e8da11aaa0aec13285891b4619146cf404b806e19f417a80390126009c1ab80cf01ba04f4011811f03160c6c145820901fa032c02540fd9aae345c0618d32809700dc33e82f50072024c0138357019e037409e8023023e062c0b6831b0096348469f8dbd057609942c48dc10c8a36ea025c027041200dc33e82f50072024c09e8023023e062c1ab831b0516012c6958d490187030c9aa404b804e082401b8093027a008c08f818b00760a2c0258d1504ea1dac3b893830fc20184090859c809706cc01b867d05ea00e4049813d0046047c0c5816d06ae0c6c01386c5009621a43aa826526be03f408d8645024f16b44be404b8366009c10482f50cfa00e41ab831b00760a2c2be858912fa046c39792d126e21c3413a80610096351a06ec129066a049a067c09305ea19f401c8357004e1b1407f813d2902016419a80e5019e262c4e085ac819f095c6c8409385ea19f401c8357063600dc150806d004e008c36286670cda0bdc1458133027204b4049857d03da07d406e8135069a4fe423784a30b4a12444ce8d2b13aa36f46f180e7019e36840cac06908ed04d62be83310076099412b8d951b2219143208d8f1b2e11d418e40dd8cda1b1c6808cf701ba33e437b813506e50376104831b26aa1cbc9b882750329024e01c867d05ea04b409c813306ae0c6c01b82a1004e0bdc14580931a1a340467b897d041203740b6818519f221941ad81959a0604d6198812784ae33fa06ec0dd147606b40e38cf90236340c061c72f26e209d2049c0390cfa0bd4096813906ae0c6c01b82a1004e0bdc145898b1b4234ac10480e713aa045c39793710126037451d81c71a9209d46de409385423684334866d05de0a2c0c292dd1a9209d46de82eb0ba5012e322859c806f009c01d822b00461b1c17b82f5056a065401b8497019e0184383872d009633a433e835701860c6c66c8093027204c466f885719b5024e0618cd90d8a33cc25b897d0b5a07d433e8357063604b40498cdb26aa3372061c67d06ae0c6c3628137025204cc6798cdb0b5a04d466f404b80720bd417b819505160cbc0b68037019e009c01d80610e0e1cb424b86c704560ad402880230d8a19f41ab831b0186049c0888137025204cc02585ad1ab23734691813592fa06c408d4127881e3412061c16d00ca05dc0ba80c312f23ca412390e11ac2355c23981c10c22204c1658d648187024c2078d40812701c487081c3147606ec0b24039881e36b201bc1950d8e009c11582b500460bdc17782f5051600e404981350222005c025812701860cbc01b870704be438419b8645074205c40df43a184ca353219bcd5f02e2351a12fcdcb0186014432180651b72375c6ac81b3059605c44098d410902505c6e8413582da0cbc093ccf10c8a099467a409380e204d40998127066e071c12f816d03ea0cbc6788cf312fa2704049425f8222005c025825e866f199c3368347043e264212fc1c7208208142518dca8073009c01c8d0b0c8a05061328d1080730654363802704560ad401186c50cfa0bdc17a828b04be19141d083570636105c0d58141024600e46b18cf504f634ba0a0c6430c8a0654363802704560ad403886690cce0bbc42a85e70fee19a433385e70282))) (q (ReplayFast.packedGroup 6 0x29c24cec99d0e31337e70d874881cb12040724cdb82de526a0b4c1690a4533661cc86d499af0e6441a419581be0652669c53123613346345916e841f10f410740f986fe03e2667c3852505333630190ca99970e147404cbf997e09ca664c5391b5532de3348cb683a30cfc0e8484d8b2621323d4c2f50f51168e36685a28e5300b439441cb80ca38020b5c1cb02d513f635f84fc998b123479e4cc187024ab24dcc539137132fe7cf9410997b14f48e1472980321ca265dc383294132e62b7911c910b14cc44248758a7e40f2249c6150c36124c43a42bb8a320aea395c04926511c8e338872a838307043678722813b32e404e844308763afa65cd26724ca112475d4cb78cde19dc2bb4cb585b609424e0c5b10bea13744e04cb39eee4b8a656c53309ce496a461c841199a206c32988c29933206429988c30cb220b260ccee10d5130269ec929097fb1e4c19345ed8a9a17b25f9c6050d26109c2d882450bb5145e33c8671250e145c4404b958d22445a048c54d01212bbe30285be94770d5488c4a3585ea1d0ca5049c193824b8a49ecccd0d46196449e46ef870a1bba2f6c1db0bd928ce07691af278128aea748124944f15041c28fdd055128562a092fc941703fc9ed49ff8a6e3ec24fdc5412a2127b62d893aa832b12240ca49d58c8a0fd24e8c5f729fd27067bb85be933b4ea4a4d45d78b6217dc2eb499989d238424c8c56520e10a861c182a0931708741a5456d817e15b431d80fc930715b46c5498180fa14ec952829a92fb18e40ef45758aea213415b497987020b1a4bac069270d25c6188800484530a1c114495786020c5a4a3c34706920b6c0944931848a17e48cf48ff85b6094a387c70f0dcd237e98d832691970ea4387928691771a44193426b8ec209aa434c23110ad219e35f83031075219641393aa90af210c361881d0f1a215a431c2331032347a42bcaef0b8121562d7865310273bcc30b47f7871e27bc38c8e5b10a616043dd949a8fc321cc98b47c789c2160a3dec1d30af11dc626c81be8ed70e3c36a4755a5e6062a3a1ccad046d1cde044861a8643443489a8321203519962d8868f0cc91cbe18094528e5b178416e471d8bea1a0c9bc470f87de0fb416986e482d3058c0b481cf0a391c3600292d28e0f035c04646f98a7237e2377c34f237118a631687508bcf4a8c37341d183a20b6c1e145e5871a0e6460c45d3890611822aec5850ab917360d38043034906a602480450351167642086590b7d162602193ea8aef001421a4551970a2e4226ac567005112861188973063111de34d86950c1511ce30494e088df11bc2398e4d04ae4372239c26104aa3922237d0cd1c8e096c864446386de03ea220d3b10b8110b635f873a882f15c4204c1d504e50ad6141837f05690fde55980ed16d90e8609183091e890d6e3158242869b0bd432743458c62427a19bc65925550cd61c381a4842308441b9432f8a7229ea162cc890a9a3262161c37d07dd0aee0e793a0855b19c433c834685530e1476942a185ea0fb213dd4dd277a02fa13bc539020a23fc2604275852a3be4189426588be185212fc329098e20d2124c0eb27f508263f281c2840f180c7fe41e1872a4b620e1c4dd037f12ac29b84b8837b0a0c30d41bb8d7a50e20d6c6770cde0d120cac2df2189049e068812683170e141f8414186de4384804933d0a7e032a09ac3570d6204f2099c40f1ded04a699c824c824f0afc9b541218812185208ec4870b2e15ca08dc7430faa116a07ec6e30cde1852073c7370f8e10b2006c1d10249002e005800d02390396162827681bb201c31240cf9e5a5422065c387010606aa062c0bf12a2502c6c5409d9d8210fc93840938b0e439a030cb9518120e345e6404b972a0e541c78b88806f0dfc15640298a7e525a013c3d12245008e0138023197600dc0998139025a32d46688cb7096e13242638cc919a601740144037804e330a014c1c909220392011c02705ea008c18d89308047075c01382f5051600dc02d809300c224c46678cb701a606c4011813b196a0cc413d80e710ae3314659872f05420aa49b88cc1197a08240ca827508de11cc65c80e5039e334a011c2f5004e018465b8093199e24c4025803700b6008c333866d0d8e0bdc1778137068e027401487f7049a0314019846f087100a61248028813b199c336806105ea009c498804b026e0d1c65b8093199e00dc02d802305ee332423880c5006e009c6598093199e012c02d81d7013a0754072848d08c6332a062c1b101a601b4150811f031633040b68cb900d203ac9aa86f926be0b143aa8cd703c23a642c38cd2813b1b1433e809c80c3012c0138060812700dc01386690cce0bbc17a86450c86024c06285e704a20cd466140c5928e24c2049c02712ae19142ce8643009600dc02d80270cd2199c33686c705de179c88f87f722560934128806d040e024c1a3917f19aa335c65b8cc919a617342678c4e812704dc65b8cc91c4e32f46608cb5008201a407388570e5e1bbc1fc8cc707fe332a025c0930095030e31586468097075c0258142812700dc0eb802700461b1433e82f506ae0cd41988cb719a204f46629217197a030c04985ad12fa08c44ba40c385160a8408f8cc1031608240618cb88127191432186690cce1b1c3fb85e70cd24b1c30a4037804e32fc01380370096) (q (ReplayFast.packedGroup 6 0x185422e8029179e2f744b2856f04110a4e00086bf117200a45e786bd17be2f7431689650ede260c37183b304134bcc10485f308cd082635e86bf17be22e436086510a8a15945f084e11fb100a635f8029164d046e2b285a682272f7426e8bda80531afc5ed820917ca1974014878506260c540828a65045a1af435f8bdf0a7e19f414986ca80531afc2278be1117208245f286c10f6a203401484d7022615142c584970c5a133498341138d7e22e41048d0d17c900a641286bf089e2f6c5f088b904122f9434a83cf0d7a2f7c32c86b70d660d4c2f98b8117ba1364014811320e2486c30f93ab17c5044e40687f10d82196c32886bf0d7a151407d851529aa1344269858b1a963784238905d07f2046a014c6bf17ba136445c86950d6e0d4c40687f10d7a2f7c360865b0ca2160c687810514ca00a42a2858d09a6075c089813c80531a5401485e68b071afc32e80ff062a1e2c3f588a517b9113e35f8209089e2f92104c5830d7e1b0432d865104121ebc4f142098d7e1af45ef88b90ca2159429e8961020a29940fa85a709ae2f7410486a692c31afc3608e3117b9160e35f8bda889f000435e86bf17be14f445c856512ca1a544c884ef0f950a4e1c08387158d060e0ac8d5482cf0e2c1b7829307a901ee35e92b280b30dbc0b340178b6e1a5c33e921b0dc2077c53792c722ad000600b858306aa0002009ce7b0baa3aea000c0170b06016422789af00f6151400080131be60ea47058df7134a25840c180ff221207cc09d47018ca2196c38049bd895645824dbc38526dd160e2c18fca91a715144fd458391a6004c6fb89a50b0608261048848926b0f6c36549059f82381c12b8fb4889f13bc00b80590402050a063c5f922f102ce12b902280bb0e047e4405b89e61182012c387055d005e059801706a63f2c009802500b626dc8068849103235dc705405b80ba016c06340258166005c1a9805d00b6182c34f862b089d005e7058231002624d448289bd002e016c7b381af05c2382c7e291d9113a271200bce0b0026005c01289a5047602cc358801300ba016c02c8609136e08c4122911129fa4052681c6bd29cd0cd619a904c99e70bfc68149cb8d8619642e249a989561aec8af49a18a72379a482ccf30167241472a80ff01663f2c02c8e0b1bee050c26b949e920b016402d890506860e2c0eb8fc501663f2c00989a511a6383a482c1d701663f2c0098fc5126a234c705929b10a61eec71983d904560b846fc48d391a613a427189ca91a7269426e89a081673f14059805900b61c8ca7b91f700260d0c1c5867d120a2584a7489af00f626946fb8547030652644d4910911a614fc95a40b59bda44e2059cfc5016a02cc6f58df5079640e43048dfd072a3f4a6fec01300b63f5c4db4dfb8d2e1ada6fcc05b084937d696084ef00f615146864deb816a02cc89283cb1f8a449402e805b002624d44e283951bd61ad434b9049136d37be89c910d1bdb17548a24deb80b601648224de789ba4b8a6f1c2611d05377e19a904a9bbb07dca334dd9850e0de26e3ced51e05370633d83711dd5232e1be83a92552232a6ded4d90e1d36ee2fc860518c5083e10792748abf185430d82d91dd5083e2af820f1da11d6e895875a9b73448c358912e9b673fec18a865d0cc63d1a229c5b10c0a114a6d6c5f9252536ae34e8da587721dba57ed41915fa13745794da389ce2aba6d0d2c720c11efe11887be9aeb01bc7124b6ba57635d45b54d9f8d8a1692538c06500d63c5a537c515091a102a2bdc37f06e5131e29b8796866b0cd426784c724a90cd692b84c924bd08160fa85410669045e372857a81cf039c08b40a1838e081201ec03d0141039e26480e694db109c26d92548f971b9c2d381950b49170e34c83531c9e170c9e18a728b871a641a98a6f0d6e29ac34784270c0a29b42d887e908a720743e588290b86114c12b85da94db29b42778a7114d64b945374d9b837a123c3794d97808a08ea6c8c1ff01c5363e252864a9b1300243744d858d761afc6054d818b7a0a0430b4d7f86fe35ee14182b29af314e408281d8842308441bd487b80e221ea6bbc5b1046234626bacb770aae2d8a6b9c3a91acb0df41b94d61a5364a7c7c34d5f8d761c426aec22f27a9355e29d853714ed355608681a09aa30b5ca344d4f8a6e40ca6a6cb6909ba2d7a30ec5bb08be18726a4c4950c95351e33c94ce841b083428f41758cea1852050c0e902ea0282169c6e505a61b9a0b5c16b034134fe0d081ab0a7e52420b5cf0d02d534de7fd83149a6701a40328f5282f705ec29a8e8e88830b9411784409a6314dc80885be9a5f131426390469a5b08c4695c4bd1a5317e49284d27a30615ca690c387151a0dfc5348a53152a2a04a6f87ed1a3b1e3425e4d1b8bee45e268cc5f90b85345e344854b262d237e46f83d49a2b08c49c64d138d7a1afc5964d0d8c5a41c2685c3e726262af23ccc38d0f322af2681c6871ca133fe4778be6918718044614cfb871e33ea67ec48f08c10f1e3648485078d33ee1ea93a9273d33e613793ac822300c400f811099ef09bc83e4cf38d420d5a678c2ad05b61c8a677c1d729892c461ca838f162133aea578b3499d34dec32b94b2957b0e341b045919f36203424f84e5157a16440bb879699c7076ca4d4ce1a53a434a4a3c677128d29c6a9685390a62) (ReplayFast.packedGroup 6 0x146c830861b18ca0dac4e0942718cd067608080290d82197435d950f1e4a2d4c0ce8a828087040435d86bd18b600a4364853f15060824289804305830a0c90e81bc8413040435d86bd18b614fc54186c900521b0432e837716a60a0c0cec10515da3fec79f40f982021aec6248cb1005206741048a8301f2010e576807d19da023c02185fd1a0d082601486bb02021af462d838102ba25e4a5b805d1b8e319ca3d8b53174e42ec576419d8d7604040148cb10d7a316c75a851d1506115c35d810100521b0432c888f15da2d4c03e823320c9030608086bb1892103c35e8c5b0052030433c8c5305823c0c576819d0d9214f429f837918c22a0c137877100fa1fa43bc8d9d16a5067601486bb0d7a040462d82c10cea32c40ce85150c360d9c365419d8cf2040435d8c49196206741048a82858319d428d836f0c3508266e986bb02021af462d8c530cf200a4360865b0a423c0c22b92c715da371403e84c5265a11aa0cec6bb020200a435e8c5b0d8205744bc94b71e06319ca3d8b5328262bb2060c1010d76312435e8c5b0cb20304104853d18c2067405b85f30b7e207c3f5877118a5082608086bb04122a0c35e8c5b00521b0432c82c106fe0da45768b530a4601f4119845720c90b062078cb10d950306104840f02021aec65886bd18b600a42c186c90a7a3184060845f0a260674160801d067e19dc3098378867f32c401491f7067e41f434b8ff0867f1aec0808ba718ca23fc26842c18002040435d8a83139200a49478f0315da023c03e8cec833b040435d947b0bcd03060008dd30d76040435e8c5b138e27244e1802920c214946e4816102be0dbc23c87370c32366400f819d1df603046e283f908b61f3c3ea93690856133c2a78d250e4a003419f82c11b0d160e35d81010d7a316c2c180288413103c08086bb189232c435e8c5b005225e4a5b8eb518ce51ec630854504122d4a2fec10516a5138626e8c5284131aec35e810118b600a4328820901fe041454194f91cd5082636087148203138434a80290cba1964a12810109ae1dbc98083b904a234543804101800200a42708695284a0404104865d0c5a3eb444e89790ede0cac23985f307160ee420782510e0217f43e58c0d14ee076c11887868f9719643e588b9820a34c23e5ca7f09a229522fec5fd18851c062078b4f09a22c52306c3811ed517f63608a7d1742540c7fd950c89c3138478084e10bcf13c42078dce8b07147c1b486ca89c30404270856d8a7a159433a866f0a3a183419544e1820200a429e85650c5a1ba4175832b06ce3b1a044c0010111133600085651dea1f2c1954471a96a311a121c63904850cae2b286e2842316fc7bb81be82cf11742b641018d7a18b41088c550412304436084cd0f6e203c23882e10c96125c0b3838b07a20404a144167899a1edc35e862d042231541048c1107aa076c53d8c4102ce4c1c2788b7f1b7d059e00086bd0052310431684cd0f6e11c4170864b092e0cac2f9821118aa082460886c10ca20eec1de84e118b2139c38092eb01fe151437180fd0cde4d9430b80db02cd138600086bd00520ee45cf83bb135a11cc1288c57081e13461228d86899b000419585f30d7a18b44d680290cba194442587930d4a3164983847307160ee462b930d173d11c635e862d042231541048c1100520f4c1ec838b03b61dbca148a7b0ce619bc227950e86571af4316821118aa082460886c10ca2119c323889d05c2125c62c8c4b09c223b497587bb0a8a403c1e942118c5a11c433786730052133405c80bd07760a1419580310421133600084cd0d7a26b426886e90ad602fc238869b005219bc3798ae518ae1a745cf8667296e0bac6c78a7b252e0364122807d19c9134600084cd0d7a00a4238820918221a5462c89ad0ca20e2c1de80bf094a191c8ee864a899b00a4238866f0de6082405582fb127d11c6014942529ba000435e847118b2082460889ad00521974328862d0ede11cc1c583b9077a315c5cf80bf048a363c19382e11db511c600086bd041230444d680290ca218b43b786e307160ef405f849d23be363a1cfc5bb1329082601483a90ede0004104839f0ad215ac01483a927fe0df43398d73050a02fc10192f4873f0824014839f0ce619bc36d8881089f0aec30a439f8f5600a2149c00125e618b41f8938b0c95082601483a9285100a600088b90d7e00a45e786bd17be0a4c5f085650412075ca6b839f0dd20ecc1d8853d0dc619c428e84a526c90e7e31688b8852722e435f8029179e1af45ef896517ba0a4c5f284e1089e1a6c5f185fd0d7e22e44b286bd17be00a45e7829317ca2f74270844f0d362f8c3148b8104121b0432e86510cb21aec351884f108e2144414878f102209149d58327059627a40d9839e889f000431686c10ca2260c3b786e307661514979864b08ce125c2f992ec8527000435f8029179e22e43148b810c5a259434a889d08e64c1c1498be3076209141288d930d62360a149c4d7266d082600086bd0d7e2f7c45c8029179e08245f2869513062594314862d08e61dbc5c0907117c60ec4a6c824504a20be46a983230c95082600088b90d7e00a45e786bd17be2594314862d052619bc34d82eb0c2a2f8c94b845d258e0824a1494d905f2192c6c7938b1ab6359c2ea8d528413000435e86bf17be22e431682930cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fc8bc8661062a2d3a0b7c00104a214e40828909162a2d3c5a580bf048a45e40ff90df102e05bc9b343db802e059c1ed8a79095613bca7493010f9629521edc67d296d059e0b383db15022d4429c847118a2005c25584bf0fda1e341f38dab17490f6e0b380290a6e210497b87e707b622340e18b4887b7070c53c429384121b8a0b3c017070246b40fa81010a6e0a4c8e085410052059c8af80ff09ae06642d68075092e131a149c001002e0e048d681010a6e15040fa802907b652dc3368667285a5094a6e827b017e135c38a80ff0196363414943db96962d2426e918c82cf00a47a34101800215042b287351972394a073c2331af1005e08081670e02005c5a3840b1a5a311200bc1670e02039c00b80010d921a544c18fad109902961aa83f4802f029407381670e02133447f86950cfa0404314889d0d961dbc00b85f307b64b0426b883f0b6210ac53c88b9169120fe5a7827714fd10ae2558101005216c4347842b060220fa215c167020200a42158b14909b0d546de80a703fa507a380c701014a059c0738c0d14ee1a54014832b0ede310c1c581b88e03000408080a501ce059c34a80291f5a0cac3b7847307161c044268c0f037229e2426c8ff09b212ac014915e899b1a5429e84ef0999029607381670202029429f8001134622dc5708473168e1a0c62240a582ce039c29f88b70d2a260c4268355014a23ec1d7807891f700041c2835503e602941d9941e909b0004073810102ce0cac29f884d0a6222dc0148fad08e623ec420881b0fce03b44d248fb8a6200a447d8ae2909b00044d984730e0331345a684ab0e010a4e57194131691059e07381670526253c6ab884d11db23b425189c0929f0a4c4b0894e85270a4c623494fa60a21366218c470052253c61f429380520cac61f9305129e310a0b3c9af0a6e259420780e70c5a3eb40b389c11e0213c414989c5109a2bac540807d1ef12716389924101192136014884d108217cc2fa87e7197e2692149c0011f5a18b41c187a729de4dcc9c584a701b60a4ca0f8cbb279611dc305897d0b6e270e96385f0938300047d685652852538c47649af81ce25944d6c001070a14fc3168fad0d96199c33489830ede1b8c30a94d90a320be40fb904f1bba3c2c837864a92c30e1429f89610d9525964b288398a6e3c04014884122be1f9c32a873b1071059e00080bd015602ec0b349a598ba1dc462749918c5a50a437186710cde1a7428f900b05d5259619580e692c3000477a85650cd6199c26a8e528adb070c607432b8c5a1594195856d285219c434e82eb2016277a47fc5390a6229f2476c20129ad213601489da9073317c3b88c50820304045ed80290a6e20e42f990a909ae457c2558bdc907314dc0148869164d04060738be517b620e45ed853717ca1594479810090732f843d786030fab14dc65686530caa3c842df47cf93fe37fa3e5c029148e29fc3afc2310b620bfc87b8f388e030c040148c5d189a12f43c686648d0712f42fec96d01d9179e27794488b070ebc377457588ae41822a7d0610c1514962db94d0865f14ac1974501871a5262268d2c729a1102e30483552249039e073840b00021a5433e862d1f5a1dbc83883b30762082423c8fd507060bd46c087a7098a150c1918575109a0d2c0038d3e898b0004a6e849d1ef511e616b822706ce3ada205c0e7081631042968bdb0c5a41c4104826f0d2a1dbc1c5847906022d1a23cc0292225102e20580e688b703640d3442b8b620c0c348883f21fe1d7a205c6950c5a074444e876f20e217cc1c581d5041209bc16b83c30856116c40b840b26f64ff45a5445ba2f2171c1188b4e88572f7c5f191790817207c3f5831f07f3135c1cfc353258108263fc839f05d5074600088f304e60754319869b0b6e418483e9183257a0d9c23090411ee653448ab801f05ee503c36393f10c95044e23383f90c8d039e08980e703a21a6c31988f304e61d441d880eb8b6e41848c192bd01d611820e8c1d11882316462b85371382312a0e8c1d1041212bc61f433f8c16119a104c62917360c0c6238c450bea16c4974862d005220e440e8fc70c1653bc1178ae083a318a401484ad03a2318c5d285b106061a446dd875e83a318a43168603095a14b401481d117460c0c343875f195a16bc62e861508ae313c0e184dd0fd21f8c77387db26060524232924b041229fa0e8c0290b621a0c4e0875f06062e72075c033236d039e01480e71882316429b88410fce070c62540e78a5a044c01480e7188e1b0c3d180eb188a23cc830827320fa151422b838b04de01ec331835e81d700a4a8b40e78c5a14b420784ad067e172434d85b711e64184139907d0a8a265422b92bd06ce075416b850100623dcc8ab933d07861ff40e88dd71a46370c6a0831b0fce11fc07581b701ce0c7a19fc62d0a5a00a419f85f30c8e125c07e845726f903f6000862d0c8e119c7d680fd0c2a45fc337876e867f14b40148841231a206c8bc833e87f3000434e8a0f22fe1b8a089cbe517be044c5ed436b8be632fa089c11323190da626e8bdc86cf19c42058a6f1b150cfe63184dd189d082624b85450f5906761c183f482032f8c4e08bdc81f349ec93784ff216d03061bf8dc6808719dc18488af0c2d00a608086bb18921af462d80290d82103c060804301f219d433c8c53033a) (ReplayFast.packedGroup 6 0xe0c36586690cce19ac5a8830307321a34014950d0f061e3494e878f26f60c9c41e8241028e147c62885450956199436c8c630c3e077a216c3030d1a00a40a484ad107a1e743d08831100216c4216849a8553059c5f282a918be2d446238531005229f2216c57518c50aa61978167002e10b46338be505522d440fd8541070a2e941cc8549134a051c78585cd034a4f7ca1d454983f61c9c0f1866b09aa0f3416b94bc885b059c6238be516a231642168167002e319c5f2832f16a207ec2a08385174a0e6407f81a5028e269439394910842001c3d4442d8a5612b49fb9394865f059c1978c5f002e319c5f28ba50a661a340488c50865f059c5f28ba506062d441978a8100521f4c623432f82ce311c60b8be5174a14dc5a8830300522164388931126f61c3407f8abd028e081215cc40319de1c120b3c6ed0a920ae41978167085a355c18183990d0e2524836879110d6097c61f494989ba25243c2950d1691252642488ff8c064e7a216cbdb0a72180c70a432f8dda152415c899d13460cbc21688ff0a6a310a216c68708590cbe38c88490f36438c137883d028e211c34383991292151494e832f0a7a147c254885510cd0cbe014832f1059268e15c85490dda267438c88490f0a2f6ca868b26933b1c644248a77005223be29b882c8ddb152415c801717ce005c6248303150600a43e98b5289c3138462442a9870a15040fd89b7055244647fb81d5039a1eb478585cd27bd0ae6477899d14420ae43d78ccd21e10ae6477899d14420ae438c8847253a1bb466c8369999a2d2215cc2b911de2674510868717c22e744d1838b06d1268e39389a2973b2f845ed81d7242a15345ee4a21802e51ec5a982311c652676477801700522e9c5cd949517421c6429893a291df0ae42a4899d11de0e6451084d70c06234a510c687144233345a34a218c061f3a477c1fb002e23bc1c58727158e180c8d18b2691df2f6c510860311dd28860fd8541070a1c6472d88490a8a1f5c3f287ad092e14dc23694210981267600b8be70c062d4c2b6c2310e5d152600b8ba718962e021b4c54917b90ae65ce80170bca32b41b4856d0572304c2a48c0e85730ae46218549187d0ae60b682b909ce1bb66668b4c8adb0da400b85e5173a32b43768c0d18361a1c35388490fca15b2376c54102da07d415c84d70b4e151410342b986064a6c4a48d61133a3c9c424885309021e6c3dd90e329664efc15c86ec86d32e745ed83690d0e00a45104cad802e31246568c52973b2e6c5ce8cad80522222630c54b21051bb606886ec98ab087c9084c4d83f6062a625cccd162927ee0fa81a4939314dc70a49c383f6392c4e489fa91df135c3d78be711a7234c7fe432f865e23bc53b416782ce29da477c5390a5e31022f2c8ef171a23bc2f28bce91df33fc1c688ef174d077e4e181de98230acc9648d9688f318b423c876e97c71a54316876f20e207543168fad0ede082416b84c4889f18b43b794290ce619bc227837497bf08bc87d44d18c5a1a6c2db84d120c12e7e305842b08cd1c7617f871c96ff074419f4ae58d3a233c1a789830ade10ac4884a7d9a3a1b0a53dc2730c150a3e2b5828e882f23cc20b8d2694cb18b43234937926e141a23cc4790411289e532853517c10f8e05492be85a70f8c16944f5875e13d44a746e78ad61b9a4d2cbe50e1a21124d1cb81158e42ec593470d93462d42188c3110e19268e1198aea92b7256c0f480bf01b60662080c1cd255d005e080801707524ffc4d183db86aa277a0b7c3a927fe062c667816f03ce1cd445f86e482df0ea49ff818b199e079c45f816f1e0e19bc49f416f875205bc94341679502137453c410182ce040426b89a3215217cc1ed8b47046200a4982885687b70f6c4d1c167188e48fc5a3410182ce2d1c4d1810100524c1442092f7103608c4063905f188a4f0c5cd49a382020f6e33e8017296e059c53b83db002d23ae06c808c87b730344d1889d06560f6c23985f315c231142d8889380fa1102080c167002e311c4758849020200a44494101802e059c62388eb109621244d18029105a340c6ab8101188123ae94d88eb17365114622487b845e03b417288210eca36b21edc62d05060824838416782ce4c141ed80291082206c3f380c7134a182444e4001800221ea4f4c0011ae9278e0008dbc91970004465472b80021caa169c00105a5124e000849293bf00049454195800206524e4c001144d1c3e000870e8e6f000439b495b8002256a239c00108e51d56000875484f7000413d434580020d124e0c00126c9031600080c493670004a9540cd80020332488c001122126be0008fae92cb00048c849618002415a4a8c001231d0bb600082ec929f0004a6c48fb80024e22384c0010e1122fe00089509173000466041e5800207921d2c001074922360008e52909b0004a0f483f80024a3a41cc001117d1f2e000935c8f8700048204715800242ca380c0010f85101e000840683d300040f4449d80021272191c00106451336000917e898f0004a0b442b80024bca05fc001017d00d60008034852718b41418292881718b437982830cee19bc3fc92dd05761b8a1edc167107105be98e86e482cf059c27790a90be64c04a7483db002e1a54a6e9425081e34342a285650ad605bc25584ad189505be29c816f097e1fa43f6881d0f1a)) (q (ReplayFast.packedGroup 6 0xdfc1dc875b24ed39d6537861486cf0d9c30a4d49817a4cea4a3c385069e500a2bcc675128d03de4a6903b225603da0cfc1fb0a820e140cf40f781ee0d0a203c1c9080d00fe2bc803f1a9122b61a788ac9ce7117430a470f875e1a743874e6fa0da2ca2732c3a906fa113a6e3c1ef1b8d397e99190509cb715442f284270095395629d846a9ca7073c05f41ed83da07fc1a24e518a764142727c4e9063d393629e851e9c9317cc62a4e47a81a44d2722c64904f240fc0614e41927e02fa71fc0831efd38ee49c863f013938e61e089b69c1f023c046801b1c1d38163168e050ff138de3058648885f10442178e7c83bf18b434d85b703bd1b7e14b941525b116b636f86e109890a4e14185ad052530166028bf109b22fea71ac82d0f2240ba718c691048a17e4a7980ec8c7b0ec431e4e2f81520bbc16b8ce49c570954193497d8d3618e44be8e0525ad38a61178fe8996332c45dd868f179532c634886931925278e38783b3130632c44f14e27849e087c11182ea9c4b049409e4e218d7a1afc5664e1b953e2a3426c8a949c2318e49d688f326da09fc7084e198a762a82705c62d1c161dba709caf700fa2a32700c0fd08f238042d6c66f05d5162696a85890b5938462b583c29c1f029c0b14e0d8c2e18642dd84609c1750bc37146db8db6265430a4e098a762742703c3450c2d09966f180710112099401a4e058a1a1b8a701c6531fd117662d885d89c0318b42338647295200cc2e944798c5a11e43714dff8a6e2fb26fec6bb0d7a328a6fcc4d5017d37de1b983cb06e607341bc4deda182407432347c5880a37e401987c4878f0f1c21b471b9d261c6a49ec65112792ff605e8fde970b210c8af881d11511f162dd8df68aa315443e246d38d1a1b4c5fe886c8aa315441cc8b8517a50b161628dec9b5b36b463b852f1519235e46b9479071e0e545c14df988723bec20280bd044d37dea4486148c7718ec37442c5858a32842a38c949bdb0b146534de1881e37826eec0a7079936fe01994a8888f37b46ee844d088e3afa49cd4cd127238346df41339e263e8c0994df59c0609547024ded9bba3b14224927498ab18ac8308c5520f9149631585249bd718ac0ef4195832a44626f3d345223e0fb26f1c6170c3201cc0444de180420aa26eed27924e2112c7604dd3a74e40d41f84dcf9b9e3a6c737825b225d373e8c08de3222937267379163087e45626e3c203117d3716207809c832b47940ca420fa27210fc89e40ef81de0fba010c021041d36fe49c8ec4813f135c221809f04c245326cccd99245136f637590c120e136ee41187e29b5b14e42958a9a9b333ba47504d97a7024b926c9c76104d9358629d8d60883b4f04172822d0839336ea5c8cdb2729363629d852d14b5362e5d9853914c532e629b8cb894bb29742978bbe8b3b1a94424884b1032167208dc53d0235361e32f84be9b0713743e74d7589d21f3a39cc7390e024d3c05f4d7395f22c0e26e8b029acf359c27484e316a9359e5a484dd168d35862968a4c822b0e4c08a8328885b10b45234d5b803604926aac2451681354e12d91e69a9708c41178aaa97cf2f9c5bb4911869e24420b3c6a102cd13d61d484f48fab139c3ea4a718706377219bc6031b75026e32883368017026c0054059839a01622f3c5410bcd0b061bf82c09367019c538425f8d16097a1ebc53507ad05060e68140813301b44d9400b8132002a402c53b10092bf635f8f3095232bf4a434951a5522542542ca9109ce2a12270c4e109c613a46384715877a0eec38a41e7814e079a4eec53716b5050e0ae89dc81df050c077800c9a831e348314d3f8a7614dc52441458402051269bc0db19c903be0a280ef0285133626686e294fb0e0c53e87a880c31c0414e80368097012c03042c5858a152c7714d319906139c6534d278a6614dc5ac4d258a6e2eca68ec5330a6e2eb20fbc0a9014e02ac0fb83cd0ea9343e29d8d0e9a2b14dc81841c189020702687c53314b9218625588609a0f0bfc0828d3699ff076c9e04cef8a663172676c2f502dd339653e82ae999f0e941f840d781ae0aca4a1c9432905330629d8a46950714ec541494381b60aca010c02112863aea65fc6810da532e62968baa86d70dfc01b82af056619b40f194088007000c1b54cb183fa2132656c0b92511312e77d8f630dc530fe0228049035518de1df8637141d304e2a092f087d3129425183e897cf2cbc1c78b3e95232a445444b9d83b651f253ed409056529de2a38ca6832b53bc1a6819505411b9e34e83c10dcd044e31681129293252402e42ad855a04a20f3c1e7070a14fc0ab819e947b079c1f74227844e186251ac4a7271603841f9419f833e3c2a078c16901e2148a28ec6750a3928860539332943b0e0c51a49b7877e02fa2f5c2cb057e47e21dac3b5076e02fa2dcc4cd0c8d12462f585e9092216e24d2c2af1b2e0aca4d1c4a3017d26760ea80be9293440c73547d3919e12543a8471186120e8c7b6903a85870e8c161470d8616532a376d391200e4efa36cc56308ba1472332c3b900b9156635d933e8a930eb405f447186fe2872216c535169910760bc829a865f14ec51e42a982ce2e945f2832f05522a0420e8c5f16a2005c6338399188e1564628441d97ca005c6338a81060600a4623853916a211c4216870d083910b62168c590a7a) (q (ReplayFast.packedGroup 6 0x153434586bb118e3f8c3824cd5846208bc5594ccf89be2ac2156c6990cfa0ab41a14cbb8d76231a604c14916dd1f4e3e98573119d28f61c283ad14792e7e2998ca4970b14dca7f4b7f9812346a161c309074635ac161473f8d761cfa2ebc4270d1e4b8c87a87e90a8a20a42eb86e296070c24a764ac984663fa2562c4e50d12109c2a690f4954f2e1432c865b1e42171253ec49f26c129ee299853715e5297618483b929d9282e34e8da508f1239635d823311c9268e07089a28baf187c2eb40c5a23207f406243a78a6e2d1a10ac66d074d056e29b8c1e821b006c0ad810d042925463009284821f043c01a48e5908223947f446d98e560cfe0198eca853b4e54505950883ef254445c416f873a1a840fb89ed05ea0cfc0b789ad16fd07de1ce838513da478c17a86a100de1b6414e81f70c16520a0fbc1f7143b0a0ca2b46d9800e0e148f182f50a8207ec0f18c3f0cd619a411d8a1d127e00cc6c08281010618c439b86d908c129069428ac893db08dc03749db9e9a17547c149d784664a9a4dbc2831bed25461438950934308cc710456394ba14d42948a5a8a3b3f1c6708816853b41f4830862b046e0a0c13f829d1d2e1e9c9c593730e4e077c1e64229861a08a21b3c67506cd097e94e878f04bd0266084809900463a2204cc0992a4619dc00f81bc82cb1b9c34e88bf0dc6283c2b489b681330ad4a918f0329da042404c801b039a05948c28d9b0ac6117428e44c58d3a1b9c3168fad0989253ea7690f302111bfe17086fe927b01f42ee44c58c6e1314371439d873a180c2ce4243848638420efd07d043e077a49bc26f22f516762ce86530ca2475a469c53b1a0d230e33a851e898f13ac26347ad903a106236dcab101da2d922c8c0b905ae381a2b2c6bf1fd1131e49e88c2880f16c471843af8bf227b2114c5bd04510ae635d82b881d718ac075428f8a6e1642048c68b012109ee147827a86d7029c1b541c18a5e24da06ac2cb0381031617a8a7c80870db4021409981b20262037c06f075e0354350840705ea4794665818b07660ec445f80c529de1a6c305440780de18b4203806f075e03543508171135a131c1d481d10c15131e4d6838503161b94a14844f0cde1b6c6df8208880f01bc1d780d51c9615041c286a1067e1eb4365856509a2199c1d994dd173d0ebe2f9817181fa119c31682f505e20be432389c107661b94a1486730cce131c2b788811c0103560b8806f197603541d788cf0fa618dc203872681ab01bc0b887a9197618b4350833f043e1e9ca7780db01aa182c2db8f72867f479419f86350c66371c393894f094a182c1a6433fa3ca0bd43d394ef1b1e128c4a78a7a82e301bc314923f02e201bc9048e65067e08bc04d433f954e1a1c4d041718d4201bc46989d70d0e3e642b284d1067e0f7c0b849d791a60e744d0456589a21dbca1486670aca182c70049a1a74a026c35f822f1551234e350806f0f5b18b47d683a928524db42b4856b173d01be91f806e8db3392c2a086d91bf106f60de8d9b08c101be03787558c062d7c29b8d4d1831159e1a782c289c302a46ee83f080df180c037856705ea138465d80751a4e4e7c42487d703160e2c42e861f0c96125c23644e18f520bd41c184e1189a0e2c16b83ad1ffa1ce42a284a30f59159e2b382f5070622b469f82f502124e7c4248e6f1332059a38ec2f5128d1a8e1c182f5115913862a081fb07061ea43939119071610846d488d28137026c70193a480df1384037871d0d464f8c30192850c061cbc2b08ad28e3b1a8c9f18603250a2be4520810523a91a8e3018b5f157609c440f87eb03862da22b3d39f10921aec35144e18ace180c8d184e08acf1c74301939f109208bc2b3471d8c0610aa2b0c3a30ddd01be0378e490ac11a8e904882c83bb25b40ee45618ac21c7435182708e3b2b1457c868716061f3a351c81d109e1a9494289d68acf20642e34561a73e212440c827109c348fc215ce150a6e2aba1ced23f1a7d05c6305914280df180c03792cd02e242e42e387bf045e08c46d141e79fc63e220c5c1f3031505c603781710d4210ac0f3839c88574b343518849103208644ed86bd0cb23b341fb439d83e6062c65a860b035d079e29f856103cd086691f8d2683cf0be40f38a0108560d143348e7282e3180c81b92cd02e242e470a8d311aba3f1a0bbc2310e3905c681b8e8680df1a84037860b066e4d8c6098d7d1b2a095c66a406f8d4201bc0b88337134105c691f8d6080df01bc350833702e21a84305833703ce0e148d6820102ee08642b186eb0b2e2134a8c8de084330e1429e8201235a079c350860b0b52129425180bf0eaa10ac16f864882ef0e1429e8de90d9501be35083370c1635cc0378171a8aa13848d18d6680df1a843058337040205c403786eb0ac6159c2cb8de10a7a05dc6a3841282ef08040bb842b1b2101be100853d0b52128c03780b904a206bc1f28137073a35f467a8d632a4e3442037c06f08564d8c0d7406f80de01cc290417786fa10ac6674171a20e45a47c7821902ee05c47ff90c71a123b9400e824e9ae723ac389864e93433a1c7428849273e35cc6a68271103e20843f5878d20c6298c5d989a117793a1e96686a310923a1640c91790b8e38549f18b7a9d0714dc740c4e9183139f61c0927683ff02fc0ff813c9cef4b6c000475b8d3a) (ReplayFast.packedGroup 6 0x2bf411592b727fa0b841378024851f14dc6404149851e052471b428f8c5a09f61478caa829309f4603810b18720b84011814919564efc3da878503c62de438893948293008c177827d180e042c61c8a2d03c62de455083170e021b9c2b58bcb0dd21b8c0e686711c9a327c0a487111a150c5e05d85691b1109f61bf827d0946192c17080230d963a242938c9f0d7a042c18b8c3884fb0dfc0858c3904fa0b8401186cb1d12149c64f86bd062f49b4238427d86fe3204516864b1b1e125c29b828f19562de428a87e90fda1f6c3c6846d00ea0acc15b827d045602fc82f86e717950a3e35d8c810a6e21043f38514821728b418b8733180e0bd43ec810b0f4e0a3c6528d8f09460e92147c733180e1f64631884d15420ea465586bb051e3202085c3170e66301c3ec861f16f2042c5e583a919561a341c582f507060a0c157822b24fd244617a8383069a53bc24483a501b635ea426c733180e1f6418b8a2d0c160d34a778489108b28741d247d9862e1c9c17a81eb03fa1f643258a2d06891f6618b872703e607ac3ec8733180e18fc23847d9862e0bd41c1834d29de258406b473399022de429b83348e13340c2f2d2f71f510d7e346839918c10c5ea25810b17962de417f835f154214ec6408711062e40a43c585c50b071fac6c3435f96f22c340858bcb23c22c341af810b17961f646498c810a6e12ac2c18a15092e11b483180750f16531c3f580ff097d160e6498c8102162f2c58684d7037e35043f644018a961ccca80889886bf2c345bc8b9f02162f2ca2590630f121e3440e89ca833f1004a69410b81ee301c1af8b790602160c65581f3069e0e1451686ef147a0fd41c583ab05ea213417c8b0d045a4a044228783028e4c0c1a28d7d044e32040cf9121193e115c652854b02150d7e07b8c071c321afc965835f161a03dc6038eed16f10d7e07b8c0716f20c04516838305ea0d3c48888ad018a0a846558ca504de0e2c1af87a310e61b54649433584622bf216fc6bb240d07b66e28016816716942a0839d0b5602cc8de81ec838b29840828bb0816716ac05981c5125207b20e2c5a50a8202cc096840f0c0a08c46b1914f22a2182c21d84490bbe39a2096cb5100522a0462382311af102ce2d286c90b5602cc876864f0d721c2488040b3929a08743208d9f0b56169426493010a7a071416f85e5025a02ca0e2c5ab0b4a25343648335038917966e386991ad50cd600b820129d2179495481ec816702cc6e741c58c8216ac2649301066a0714515802f290a16ac096c12d08490cd619a8dde929b13246e24709a0ea07b22b3c487133915862798570882728fc55c40f781ee2534142903b06fa0e8c20986110ac20be44f485668ac3192c38483f081ef158420983a308ba03da209c3a30dde0df44a68287061241846ca83a308260d3c0d64413929a0c241428413207618543178c4f02be303c05f4c4f874603de1a780f6981f07f42b34bdd84623242491c92319912d260ea87c295c7120415f81b505ce508a53cc6c3236a4e924d3c55704390b0e34c835105864caa193c68d064e51d441a476baa361daa10ec21d16911eb6316930686d30e645ca421d846208745ee83691a56313a39bc789103a346210ec21d247e314210ec369189e17e433e821d181e00a439b8ae3111e149c434473786d2313c2fc85b1005228cc220886902f2149c8728a78843b005c6298369189e17e410e8c5102de468ca858ae2843b0df400b8c5306d2313c4d394270a4e086c57187ad01d9086e1be828305ea1ea46bf89a5000e0cfc022821d04361cdc6cd8f34837b0cfc0de4e1d8c06468a1b4c62b06d2386e2db9061258e3d0a1b4cc51002e314c3018e1b15c61a046c083690c1653bc6078b49199a2f74238828306fe1bfe1c586ff13490da670d8ae306b60da45ee4e1b8c064a145a44dc99b9239b4224843b1cd138467309129088644ba66dc7bb0f1a1e8c66d4e0398ce305c1c78be49c030dfc1418fee9aa7354c74f4df9a9922cda542ca851c3537de3048c549bd33a9475584ff1c79026e301809a932318ac3054939888e4fd449c44cd8c5a3eb407e846714ca03842418de913220bac33784cd0edd26463e5856f132214fc1ce4de981fa2994241846701c218b42e98e0d00660b343e58289077a0e741c0844e926f198449b88549bc321cc3b544d58c820f92188c31125a5050e26a81429b5317e42d885da9a5f02a405383c28993177c860442fa6924b22059c0b31a5e36a412a842f0992387a6d4ce6909923872697c41104c2096c7ae41c9838e07246f94c4b800a312a059cda9099240640598e22866b34bc19a46df85ca1b7a6eec09f1d29259632189649b8f003c396864a9b7f4b6c2aa41978152065a6d4c42f22510b7665a82dd260d369637590c10dc52176301885c9b470e2c150498195022bac1728980828305040d04d95a25652741b940d781ae33926c8c537188d15ce29c8e5f29bd14566318c9329be3202249c5150ae5122e24584929afb11741134d6b849a4d240944d63881e454a6b0c28329da0f5c1c58d4790e61b52388cc81020a2a8207bc0f70d3e1c4251fcaf7020a28fa276c69f20fa21fc2764ad38d761afc5694d31846208bc5564d118462547a684c387058d341e6bb8f7725c91dc62df8f770ee1197e8af865f23ad1c3e1c1870e99c3)))) (q (q (ReplayFast.packedGroup 6 0xf32476c0c916ea23b40b7800291db0324476800281932d34064891d16e51c3e1508cb5029103268be8002807b0d44387400392862dcc48f8117014a00f42398003129a2dd201ec0cf12862dcc1ad88af0d7e418422b907d04de2cfc1458b7717ce210c361885f0fb61e8c3f5846508d60d8c8bd80c90cc600f425f495b86fe26da4a1cb4d123b2d8c41b80a492370f04380420f841e398a067c91b0f7e2d342f980ce9237045c48e8b73169a17dc2d8891b16ea22745bb86bb0f7e3fa248ec91b16ea2474494c62b0b6e1824722491d92362dd44948351123924a648d940516e9247648d8df716e9246e48d894316e5246e55a891b123a24a458e839d02de1a1c0b68b3f12b62ddc35d8395022e1c1416f933f15c6100a4adc1df12532ad43df8929243e09cc59f838b19ee1b7a494c7bf0c062ad43508b77273e21243ba907d125209bc9e48b3e929b43c460c48ed925223b45b949438f7e43ea494cb750c06487c5bb939f1092029487889fe91db02545ba40cf96c6045c6cb80a48197032c53880ff028e033a463c105014922ee11882e510c6364a457cbe1165e181411885c7103e1fac5fb80a5022e4b9244cc605046247247d4489387060bd44a1834c90f31e147d4485d93b63e4a195c8ed06552136a458848906f14dc97288059eee346a3fac62b1c351f6607b816e88db127c23688791a351dfe1d78d3d22f11cfe66d86c28e672ae457b84131b651c560828db28e2331644d38c66893b15ac31b849c8df7071459046ed8a5a2bf22d0c68920d516562d085950166192a36cd4a5127d02d612b80b48cf32f746b644d38d8e19b41bc4475987a32a40ed8aa48597057429f888f24fa1cd43368023130621d4a898715115e38fc32540d38d16153425584d90d76231c4de873f10be226438281b301a61fd423a82cb0076134a32cce0d17fa11c231dc2450291189ea5286f10f95183604282b28b373abc12d91f48a2b53d475740a596b2026e04d859b2696029204dc59b0c1231ec28a80a501362bcc52e8d2d17d914562cd8c430c1231ec08b8c7f0d762742052c09b15e6166c5d6860d070618ec3138b5904620bd405282af043e145231dc60d22fa166a306c59b1bee2eb430687910f0a3ea45ac460d983e2eb45ac809b15e631ec8178bed06fe0bfc306946b071631fc0a594ec8c1b31ec31388ba814b166c052859b01362bcc30682c306a22fb41f6838b16b207cc9c8878326f64ff4062c26f018918365d686270e7a14542cd4153871e217204dc117045e054c04d8c7c82a7054c60f828b16b218345d688f7058618245f68c7b1dda25b4900460d988618145ac822f0636418c3c4881d1bee3f1c63d451586aa05220a9c153175a14545f6838d022e1afc90245158a2a166e63e923f16b114562cd8153175a045c28a459b8cfa1aec35e865918fe31cc44e85f30c1a224c5444515a48e2d620a9c59b02a614545f68dab18fe1aec5ac85c5845a045c42b459b98fa180c28a8bed022e38546d58c7e8a2b0a2c4ec851505ca2d641809281045a1e24376881d18fe11cc9008c7a8a2b31f413e8b58818314fc0604503872a41aa23dcfc710421e34189865d10ad10ce2249127086644b21fdc22f15610e4e2a0839c851f166c2aa42478a32091c018899484930344a0041b7836e092210cc5f91851082e8de86d88293103c8c3411ba35e03b208bc20b022e046c1168d268237349c08b821902920b9498c9037051e347434c839302361bb4a4c877f1ead0e4e1c0830902ba01741bc838b04de1b7a147c117043205241729319206e418ca31902b0f12046c1c5877907020574a03837684330864147437388f603b2147c527206e0e14a13912084fb180c9424117822e082e10c912081830574060415b8d3251ba0a4c53302b5046e2998dfe822f29ec81b810b8a4e22da000c7c30002045a020c11b029209f465280411542320429c811b021630e43998c0716f21c4452e8bcb2a1a3b743c582e10e9a35fc03a8f5e8237010470c804115422c346408b790e22039c0858c3900822a8435d86bd0cb619746558c9f24a60c543c587eb0976135c10581d703b6046c652420b8082201455041a58df6331430c4041834a32ac35d804116f20cdc5cf8868834b2de40208733180e0e0422783b9179606943068c9f0526340c8f08b0c834b2de43998c0700820e0422783b917960bfc1dd862d194a32042988a2d0cce19a436286e305d61bcc30a848d046e0dbca2581e5195e506c0d2414b8cee113c1b682ea80832de428a85c5193e14b40208cab0a2a171464f86bd021630e43998c0707020e2c1ca8bcb06120dcc361878d0e66301c141944b0626013e3308768808314542e28c9f0e66301c1c08c93095e0a3c020927d1ff2051c2a285030ffa1f9c64092e518c5010628a85c5193e0a3c1c58c93095e1af40858c390e66301c1c0816d145211a45168bcb19620e4c17f804f06e650b41429311008203fc2a2863b12b5013e3998c0707020852020c2ff0d7a013c3618859262201ec1fd878d26060c4c281820b0082052a2e2c38b0e66301c0858c392a26017433c8bcb287a0e5465545158a2a327c1478733180e042c61c8149161a08cc2e286bb065632aa2e2c4030d86075c3c688371cd5145614786bd0d8621043c6881b0292512c18986610b890c5e35f86c30f46) (ReplayFast.packedGroup 6 0xddc30886e48ae7249c033806513c204147f38cc882ff018c33e869502fe28044438573118a00f447c857f0f4e23f22bfc53500ce0194034830306ca1e843a6817d03ae28ea2b9c67d1402221c0358913121a15cc483417f82fe15fc3e385350e151fde2f094848e171f1c3fb872d00ce01944b3810519924c2c38547f78d2a1e9a3e3c6950e5a22443d3c35511951cb643e83010f3a4bdc940417f8d2a19f40318a0102fe1e9c441417f8a6a019c03287c702fe1cb43a447c78d2a018c08288d90f4f0d541c189e28e5b1f9c97b80ef09ae018c1f383150cc612ec49d803d11b11c2e34a83551196258c4b3870b12d51c6e0338065143e03242bf88b10a7602940828cc913e226c43a487e70e1515fe33e8a00899b263c4cf832b1325131e26380a5022e06fc04a857f099a2b9a2bfc6011d01133662e835b02cd131e26386030fa9131e2668601098d13360df816715c202541ad8c44898f045c26341c38d0a070c26e897684fb1fdc2bf8ede837f09f408b84cd25be504c13e84cd25be23b45b48b5f0f8e21243f281be899b045c3508e1d21e227ba13ec6db051609f42f984cc84fb09f438d86a91092326400b471b84fa1c3e27580168db718a40b7427d84fa23b22a4d34707e50eae1d585488bdf304415740d785ea035c88c44b998122cca250c22b0ed10a0601985bd0502185c67e861a816b02d428a442d8b6217e4714442985b2192a1d2c6bb248d087e1d28374801f087c00782ae87f722fc98341dd83ba418a14bc5b70bbe4af430a41fd84620fea077c35501dd051621493f50f4d03be9958dfb03fa05140778b19052e0e141f6c3ed0c750a5e0fe86b9028a03bc2d8932b1632245496085f30d6e19bc6fd84a1046e2ac41fd86db102e2084411877d2756187c30b826f252e545414b40ef8e1e1aec35c814503fa17cc35b866f1bf64b0499584b901de03242a6872d046e1c6c2d8842d09be17bc1228a431f3214d47f4442d885a38a455645efa38a445437585ef1a611cb61c191e309411c3e0a281fd1bf64b049958b531646109c12284070e1e2aea38dc72d252e185a250c383054244644a681c71c5e0f320a2c1fd0b62051435c85f309411c2e26d90548dab469c73d8443234107f625c811703fa05146fd86b925824cac36a828b046e1c2c5e68d5d05fe35bc988470b8be6239236ac4b903fa05146fd92c126561c2c4a98bb9179a2f1c56182310daa25345c446d592ae1e0c94e8da30da91c2e25c81fd028a1adc33f866f1bf64b04118913b1f7a21ac3c1937b0e16286c6538b091faa086c457839927fa09bc409470b83fa08c40a28fbd0f161fac89d886b1bf64b0438588a5190607f41188145227621ac7de878b0fd61c2c4528dfb0daa0e2c1508af48e1712e40fe86b70ce637ec9608c9515fe3f543858835058a14fc63688d315251c2e1c5839929da2fe22c6cc95179a320c5518c65095614e426d90ea83fb37ec5ad8dfb16ca05146fd92c126562c7c5bd81fd14a214e425c80c90a9a136445288a30fca0e2c1cc880d166216341be870a89734cac100871b04021ae42d385ab0c8a45720fec145070a270c06493dd1145051625c86b71bf605145ad8925134e1ae42f9866f169e28a4528853925ca1fa440e8271156e0e0c88c82a105ea38bc0e381fd1c8128a66fd814509722d3c5ad92c116f6269c4e18a7d0191051625c8dfb2582051407789d4828b051451480a50d761ae42f989d0945305144d384b91bf604140778a7f14fa231a4eacaa3020a320a463c8c71539269e25c8dfb18da37ec25c8b65020a03bc54944b99bf61ae499584b90e5a1dc694b824f003a00bc6f144b98c7612e21f6ccb5001e0fb20a2c0ff028903be995838503e603ba25cc6b70cfe37ec995877116322c7c58a8427162e2a2425584db0a7212e4229c4530fd11dc69958771173637ec5d78ba901fe269c0a280a48ee31ae49958105081e1dc410e8a59070a270c1188a2903e62754a2d4771820a1ae455085f31bf64cac3b88ba314be08c44e18a7d14511dc60828ab514aa270c2d8877117412ad626d922a954337ec960932b177a2f345d3883717652a266fd932b1632290c58f89c30192269c58a41cf8d3a0dfc93e83b924ee3fe40e78e770dc924164828df504c2096c7d94a7b8bbe022c8384a719d3a3a9a530c2551ccd28fe6de8d98947b0bfc9dc839520ee095419341af884a1ac40d74a2994522e842fb87f5178d28b668785c710421e3418986610cba1da2514cba1022e02946cb8bb6943b4e444574a15870e46ea4ffc5b1159127a632b89e68e6f16c47d482310e6d0dce2fc82e5045e0dca08dc11b25b1167e118823722b516562cf859493b70cfc21a4583820a0c6611883190942160c3c549d9a56e2bf436182e104561e8c9ba82ae891323dc24449d18a6621a24e5c8190462347a2ebc4db0bad26de115873887230414272853507222e72124c1b3049118361c3860c934f17dc5bf44bf8a6e12fa2bcc66f0af10c2e18591c68b2302bc2c8414f829e381a11ac53b046926761958be2851f037c14745ad8ad616b22bcc6690af11ce61c38738932b0e5476c41158d2604524b6c63f1b7e1b8a4b0c38f126d253610d905292870c344d2491f850619b4a5e895a923b136410e491184aa4b9a244d4ef069a12248f2819726e64e2c393862d1222)) (q (ReplayFast.packedGroup 6 0x1b6437892ff28da108c0c682250d321aac3568125027d072e0e5861103960a9403380650c260b3478e835d08410b360e582a510fe0f1c1ed82cd207d0f6e324806700ca10a41ae8f0508c63c6c2c283da88c7019c03286b11e1d0d76241835c88530a9433e806700ca24a43988469080a3c2478f85d51e290f1e0e58613054a019c03283c71e32108632594bf27990f6e00482a508410f1e0e58613054a0024210806700ca161c32594bf279a4bfc78241cb80ce01a484d83c707b6426400482a50cfa072c21043db8906383430b853f1185072e0e5806700d20f6a210c06700ca01a44c98a25115e23a47cb879f0ef2367406743db8b0e1cc483443c780ce01a484d848f0c3e072c00482a50cfa019c034873120d20eb42c3835d21310eb60338069132628944578a090d1224a423440099a1a1a54004876e85770d4c848400980120a9415d83ad0dc201a4033909d0c2e019c03485b70b7a11a420290950baa527484243ada5861a5433e8611260e07542498eb68577002434a82a50cfa0aec3089071260e118c75b42bb8012064415d8df329ca07341ba83c280130a9433e800901f61eb4152806700d601a484b82d70c5a089a0c8c67d01f70644a2640098d2a19f4035806500d23d544d980091be64c1c07d860f0abd002634a806500d601a47aa89b30cfa3adc16b81cd08c618b4004437580ca01a41a98f4e854b3424152811700ce01a4165836f12de27d448b436f80ce01ac178c6bd1ee90b2e033806912ce27d448642a5854a0e1c1658292854b0e1c16382a5022e01ac032846b0fb61062152c85b022e019c0358a131eea279214ac87d1255087e4ae887d120107ee2ab89f081eb1e8c6a3408f93ee0234277808f1202241c4628065260211a42d885f70881023e277808f01e907c668d8468811f0194034838129d2239c2a281f10e5a259c4b1896b09b6023c34b86b30be64ed20f8c06700d601a446888d911ba2334464887d0d261e84511880111ea126c19588e283cf23240b0c68d1445047e4ae892f268625fa047c38112c625ac033806508d20f1c2138f81032242f2046c08d011e035e27780ee811f023c06b88f08203126c9848cc881af0194034892713c2035c3bd8d9c811f023c45e808d00ca01a41c189e101ae1e840d6897b0506040474484d319ce249c0b0811f020a3402080c8bd00ce01ac0328a0d0936200c3a780ca81af023c45e806700ca1d34065ccc9124d023e06b808d28b219a4493808f071615040fd838500c60bd449f884512f605fc06580ff0b22040405f41c79b3a47843bb40d791e202340478541070a08bc03380690d96249c11b8d690ece34d41b7897a811f249c04681fb0e4e023c4bd808d189a0b840fd838500c6019c035806500d223c4116829504ea1dcc33182fd26060dd46b2951302aa0b3450689a311b61422047c87d0f3a4bdc0478eed11e1023e04681fb0e4d0236046808f01ae27f4047808d01ae01ac0338a0d13c2126c3fe87e70a5221da0d6c87d124d01fe991807e82ff3cb443e40d780c60d5406b891713d626ac4e9817f13be25bc43e879d0fce537a0bfc9d3135627ac53e8a1281af03bc26b806700d605fc06b8ee71399035e031835501de026c40187a310fa035c4ef837d0ff6203408b84d700ce06b44f281e727d906b62a384af00c60d54077809b10061e8c43e80d713be0df43a787fd0fe6045c26b806700ca3324a028469265e226c4e393f3279d05fe04d87fd0fce244c483890d095e334a06bc09b0ffa1f9c4b38963095a334a04dc06700d6126c94a89cc811f0234033806b143e281c4f884af011e032408b850720a6200c45787a310f9023e4f884af00c6019c03585270a0e032440187a310fa22bc1ed8a25019227c4293806700d620bc3fe87e713624b9404d408d80ce01940bf821f0cfa023406489f11362026c50088b119924c2ca6f408d811a19f404790531402035c46088a714fa226a06bc53f1141023e1be80ef09ae14d404780d713ca0d5467089cc81af14d407784d700ce01940828cc90e921f9c260408f925624344898a7d120d023633e8a0101ae023c47b81c7280a1ad404684690f8a19bc13c8251035a1174234806700ca01a415281f11e123d042108611146a191a0e3c8f70cfa2804077806700ca01a43578c5526c611a43e28d73035a0a940f88f091e82146c0e342a588d206b403280691eb6184442e41f180ca173c2e88f850c2234ca0d6c06b00ca3df47a4408f81ae19f407786b10d5628040338065011e02340d681c71e1e12cc33a84210a361bdc30a864107e5071e77582f1032e10a20d6c06500d23d3a046c70711d61524046408f9402019c0328069011e3d3c7079090811f280443f808f01720eb48218eea811f21fc0338065011e07c40d6904302c63bac7878713297d023e03380651d6e4bbc259801d02c6023c78740d78cfa2804077838305ea1224358860922320a8406b81c7225610940338065000e0a940b18f0e843f15cc45e857f02ba14fc1c2806300ce01ac0328069121e21d43368d391a863374246821f0c22036406d864a8aff249c035806512f621f43cf87db022e11aa2b9c92702fe28dc35d89e10a2f019c03289b882ff019c032871b02fe249c28b897b10fa1e843a689ad117a33244f0451786fa0ea428b89fd0ae622f40ae944f0e6a) (q (ReplayFast.packedGroup 6 0x3ec51241ad8e2e1d2497b950d13c9064602e8191011a267c03f80fb144a1c5c3a489e50fce04144528a0281f704fc02e897f06fe03ec0054191827e002c33e832b032222bc4a5837f0359064603f813f011a06444ae89670e2e04143a487e7114a25aa0c8c07f001619f4046837f111e0644499893b0e2e04143a487e7114a25020d6c88f032349f42878ff880ff002402e88c1065622c403580651142229c44d94df093e01fa09fc05d00121afc09f88c10656221c43e87a302c3045c361413f827e019c0328191065623b40b080a483230174033806513ca06443d0874d03273324495419180ba0a5209fc05d027e002c03380690e2e1d149bd887d06c60e2c486892b031b1c5c3a788151be6151448984d929a904fe004808d00ce019409f889482c3248c43e40cb80d601948b687db1ca90176065808d130e002444a86bb00ce019402e40cb81961aec0b085351d1e1c5a0c2c2831e0653b4289838b1de618620b0c1610012032c035835b08d2221444d416180120614065415780120dfc0ab8161030b224404788a70f4637820b0c06700d21c5c3a2874f26f620547cb896b0a9a535426c896682af0024046806700ca055c44a40cb801619f4004808d00ce01940658895132614f4447815792ba04fe480887d0f421d3408fccc9130d032e35d800b0012032c1bf80fb116214ec086c06b00ca4f8442140fb8a7a509a065c6bb00160024065889112c61fd470484688197019c0348f970f3a4bdc25e879d1036002c3fa81f1120d023e004808d00ce01a44488f97112901764dc89008017002445e808d1336002c50f87170e961f6c03580651ca9002e4f0800b141a0cac51b86bb001222f428b89268017002445e806700ca023c401874f01962782004c06700d6002407d87732606002c02e8a0c80170024005832b146e03ec35d877922da278207dc00901f623c4046899b00ca177207dc10d018200240358065141a03ec296937e821b00244bd800913fa00240d6879d0fce2784a6f89be81f70024047c06700d601764fe84af0a5a141a005c009143e002c50685290d7a4ac403393b713f9002e004800b11e20174060897a80bb0024493808f143d002e00489270012287c02e8a0d011a266c005895500ce01ac03280690e5a25ec6d58a370a0a0b9411687fe80bb00240338069124e0174993897a80bb0024046899b0016255450f866500ba28dc1c585330d764812005c009124e002450f800b11e20024047897b011a266c0608a0d01260a4c51b408f80ce01a429989f480170234004899b001614044bd400b8012287c2998009001628348f08d0280170a2c1c0806300ce01ac034853f02ba491c6a28d3b08ba1844142828703ca04342e6826480130234035808f023e002450389d31f8626aa004c009054a019c03586bd001614a409f80fb1eea24ea09fc6bd00ce01ac7ba890c81f70a94004800b0a521af407d924711b103ee005852906dd002e033806b11d2252c064800b0149024e1ca806700d614149ce94d28013047c004867d0d320c24049813f01f610340ab40fb80d6019407d83531ed103ee00480fb0702063207dc06700d603ec09f867d00120c2434c840d023e024c0abc613096a47da09fc00901260a94033806b00ca006c0ac813f0cea0d4c8528f0f0c224f7c210413f82b20c2a049c009054a047c1a9830907020de473e86990cfa01ac0328069239e3d3c2068cc5030a474c09f911b0ba6024c474822d019104fe03480651e9e01149ef8093144a07ec503411f92f20022005c49b23c21ff2004c00900160d4c033806b00ca3da40c890a481f70d4c852400980160024033806b00ca0f1408f80fb12fe24bc1ca813e81f70024005811f078a19f4033806b00ca055c4ac838d215a03ec7b741578012002c08f83c500ce01ac032838f027f42b40c88f6e823f019c4ae899f132624cc41e87a310e633644c6400b80ce04fc2a281570016047c4ae8933107a4eec66b411f8016055c09f854500ce01a408f88fd02c223e208fc2a5027e15140ab800b03260024396811e8327019c03481e71199002e004813f0a8a0a940c9800b0449064e15288d112ba019c034828880170a94005887f001204fc24681930f6a072c96c419380ca1dd42ee4157854a002c43f8009027e12344cf88f512fe055c0c981cb87161ef4110419380ce01a48f8415792fe23d44cf806712b20e341b0879b0f6a4b62005c009054a064c152806700d2002c468828912b9002e004813f0556019c034800b02ae0f1449783952125055e03380690575002e2a2806700d2288c1c786890d1a1a2c84983c503aa0f2416d9091210a0ccc0059004827f01a409f8157039601940c88f58859b0d4c8e94289a64e2402112c06700d2234446688f514461a2c46e4157827e055c83e84688127024c8e8419391ea25fc0338069264e24aa0abc5c9027e072c00482a5080a055c1d68193140606446998427138d064e03380690a9a1a244b58a09131906360c9942682af04fc0e580090b9210140c8806500d234cc2ea8f4102ae4ecc7a8415786ea1b3c4cf897f071a256209fc1cb027e120c30982a50c2219f40ab864926e6108c0cb938b05123d946e0802f058e1a64355818d1c49055e24194a901c200cc3e581570ba504fe30981cb054a184433e94bf0c8e192c144802f0066) (ReplayFast.packedGroup 6 0x501451f4101aa1a04147b040fb802e01aa065ceff09ea37ca04dcc9b0f8230ca049c81d1aed023e12184c680d701ac63c407f884e1a3c03f8c79022e114c972408d848a17fc43c823104d501fe03f8ca309c6323203fc4d700fe2f14646930119422fcc412887916e101fea748c9d09be3232035cb7100fe47f4035407f96e248fc651406b98b622645e293c31942341c6464069890e394a033c68d142d0196299846c80c73fac907894f000e380202ed4ed05060e2c1eb87e08017294c03e8ab88013002c004805d1092279c3428603250a244a005c00900ba21244f3868511ba002402e88490016279c342806700d2018c52e896b0126244a031c00900ba212403f400b80ba2124004806b00c61a1c3528607138e0024005805d1092018c34386a50c0e403423485b700ca21ac3da8f8703c2187c37988d480c701ac02e884900c62562035c00900ba212480681df08d1019602e88490f6a1e44004800b00ca01ac4bf892f11fa0bfc8069399083e11a2035c05d10921e44004800b00d201ac34394f11fe60974352406b92b223e443e87a30d7e002426386c3065632e2032c05d1092018a02ec06500d60024046805d14ba01fe47f808f13cd017604d822b00ca0234084807f00120e74060805d0526002c17080cb0c3e24ec28189e4813701ac004809b00fe1e1407d890d20be24ea07dc06500d61e140048a5d11fe279c8c5892a8137026c4f340658eea040403280fa820301fc46c822d121903ee0358785001223144f4831281371e6c3c2806700d2195c1b2831311f9023e3428a02811b023491f8008811b1e6c005806700d223f47cb8abd06c624ac47c838b2a5101960328069053101ae423929d10961f5c3cd877500160024032806900d6023c1ce84c71276026c94c8f870d9a259c30f80cb011a2362065c00b079e0a0c23880c1027d023e3eb806b10960024301808f121a279404d9285022e0b2c52e88d8811f002430187d700d6214c3dd879b0016019c03280691f2e259c0478e150a762284060894911b203fc79d890c811f212c047409b93ca0cac047cd0313a5018e47f800880bb002434386851281002e031800b0012019c034805d11fe023c49582310ece1f644bf409384621d9a047c6290015017602e800a80c7002c0318848811b08bc14c40638f36018c03f896710fa243203fc7d700d701ac0328fa480c71f64004405d82de0022005c00900ce01ac03f857d1202018c499800b11a201744c384cd18363b9a02ec6cd00fe018c480805d112a15040338069256a247c4c3947312b9018e480807f00ba22542a0800900c6180c046899f234623fc4688849070e4ad43cd82150cd2008c10f893f1afe53b404183b4811b240403f806700d236ac262895d264e234203fc07f0462240203fc99300ba2254004806700d2131c0df88d112021d9c4ae83091b560304a76899f131e0e2c2a5820680bb00240b6839c8017019403481c680130024065808d001224043a58779011a017400488d100ca01a46ce400980ba01fc462800900ba01fc00588e90e2e1d243f388d91cb22372005c07f00ba002ca7484ef11924c0439b846880ff019403f943108d101fe02e800b011a24a2004c05d0016002403280691106221c03f888b011e08b413a865d29d2045c4eb408f8012023444a805d05ca220a03fc009110e023444a805d11060bfc032806905ca08b413a405d811e0174004808d00ce01ac032807f122e240444388ed121a12b40ed81c080ff024c047807f00ba023408081cf0136041407d817f12dd0406049808f00ba0234080809b93a602944c3809b26121c5a080c06700ca332407d8749128a4bdca8640fb80ce01ac03281008127023c08b805d0012019c03588ab05e22282047c05d0012023c04988ab0a562282049c52f0a72274a047c06700d6023c3a4874525ee4c0c049800b00ba0024455891713a604141f394e91289023e02e800900ce0194065808f1156245c66489d281970024046806700ca225408f8900811f002c004806700d653a404788871142222c24d85e50ff9023e033806b011e024e24d8507095e2732047c00b29d21ff497b808f121a3ea449d408f90061e8c03f805d00ce01940348cc911f24a6414988fc80ff0174004806700d6019403f8a131182279424d88030e9e064a03fc07f00ba216c047805d0196274a047c07f00ba216c297810c80ff002403f88b101f62004049808e81f7017400480fb1155023e004888b011a225402e87a110e2023c7c382830c3e196209fcbfd1c1903ee033806b105e229a049d4e9001501fe02e800b00120234033806b00d215f403f8895118222ac0ab85050a96024c401888b0f46023c184828329da0694166407f811a0174033806b00ca01fc509899f03b607042578a0280ff017442d807f0e2e14d43a7805d10b61b0a03fc53500ba0234033806b131e4ac4282405d80ba01fc495807f00160024046832b110e2404064871703b61d3448687b9132e063203fc08d00ce019403f819101f6261c664810519bd03ee03f81ad001603ec0c8813f0cfa0234033806b0e2e076c3a4874d25ee1ee482f950d07b20f5411582e1071637cc4b3837f111e0adc287850d033641ca0d6c0fb0656064403f806700ca06b43c5874d199202920d6c32b2a1a029207dc19100fe0174046899f035a))))) (q (q (q (ReplayFast.packedGroup 6 0x27420fdc22516ca07dca748c8f043e2a4c1c3835304621a6433e86cd058e0b142b89141245a10bc02641f784ca131c0208c8f044a07ec5498387058e322463681f7095a1f9c669821c83f7099464781fb042a30a2132c265192a0cac6448b650e122ee2132cbb903f630a435d8b6504860d046364243872a0bfc3dd878d0e060f4c488905e844b2d94124821d048653a4112424396ca2bfc1218249046e092c5dc8fa903261e3408b8758849708cc1a98d6f0b8909265b2923f008107ee0fd82438c0a08720fdc24301de13bc647824303f632545b286bb13a1090e5b28231008205bc0b288490f0a4e4407b8bf883f7035c10e867d16ca27e40fd822591322ee210fcc6d0afa045c38a421596ca08741c88c6c841f418c80393c083ef1af43d241df93aa16320c2c3530e1905de1c081f6811f08cc42b408d82ee023c61085f9011e30842d8808d022e06145c784c71846077c61286bb1fd1077e0478c211672083c6064185811a045c0478c21030a2b540768821103a1e3459c8eed08322f446d58c24830b023c61081df184617e433e85b1011a029459c85c1102e208494e878d27222f441848dab1606223c612838b0d12345c0c28c1c83bf023c87d8c20811b02340bbc231167102360468c2302ee2e3c0b288491032023c61085f51f8d05de0468c23011e30840bb8b38811b303404781df29d230845c78245167208c434885f9051616c44c2820f011a21e4612805f0ec21e444128269261e4eac15f839b0c4206420efcad51672077c611808f184203b4410878d20c653a45c741df95aa023c5ef8c20811f087c59c8c23042a26240ef8ad5011e3094666835b17a1023e13988f30b5a0efc04741df843e308c60686011672468c4318c25109205940ef421fa87e085659c821504e6087c1dc8bd10fea308c0b2884904431e1425e421f898e1fd461142158fea308c10a835b037e2b5210acbd1184a2ce46668c22841f16c42ff869110f21e44412930f1f424eaa103cd551625080e0d982bd04921d5c0e041fb8c6e1a7457288cf0ea20d3c6b594770fa507c60b288490c0620b470a86bd00d507b656b8a5d17a505960b2860313ce1a149cf923f16d105960f68dab02c907b630186a90d423c020b2c6a1098a3eb40b284d1094a182c53241e7869a23eca7741d3958e079c0e98ad083cf08dc5548353278644dc5658acf26824d320e9c60315961a146c141cf94822ca201dca790ca219749bc4009801200ea069c00901a5072e004942281ab002406a41278012049a0e4c00913e500560048014838f002439241c180121c820d6c00927a106960049396833700243ae419180121e0209fc02911de2f6a08fc5b71bd504762ea91ea821b2bb44e48ae081eb395c126400f8e7a003a065c0f527f9009e08f8027046e043466a80ca821b1a5433e8273280a0b4409f8a0506624d2412540cb804e1b34065811f2962259407d8605023a36f41078965021a1ac46e4410d821a167a08ec02705c21b3407d891916da25942fb8fc710421d949498b1b06a636f410740278196047c36680fb004e04742fb819b167a2acc11b8cd507ee2084172876522620644136419b834a047c3668cd5023a03ec2fb819b1f8e20843c68237004e032c6de9063172606b45da41a587f206920d6c2e5084e44a20d2c6cd01f6009c08f889d19aa04740cd8dbd046e032c6dc81ad034a45620d6c11f0d9a227411b8cd51b7203ec013811d033636f406586b12272069621382e5184d066e366889d023a047c07d869503360e7c3588459022e2bc42eb8afa83371b3444e811f19aa08dc08e85b101f617dc01382dd158221e431d8691011a091441286b10bb6110c88a411d804e04745b640278c12009a08ec11d0196047c36680fb18622c14119823711760b948988191a2461ac46dc84331c210476366860501f5009e34a86b3004e23cc319811d0c99009e0c88026832708cc4b9905e832310244794027823e335411b81c90172032c0c881931be6074c89a90cf055a009c16e83211725064e05c86950325064605c80cb0d2a06440c9c3c1077a382a0c8c6cd01f6181408f8cd5046e072406593071b7a0644358863f1b91064686c913122b6452c1e88c31084e309a065c11f0d9a03ec34a80ef046e33548be8605019602b405380bb03920ecc4d793070dd606441f986b106a24d8c8d99130832319044b2915b021b459421f8e708197047c0cd87d30322064c1aa80cb090e04320c8c19105f23e7434a811f0cfa11e20cdc6952869064e27a8a3907f50646077811f0322080c2cc80ca83231a548be811f046e1f4c16e835511960f841698424831b1ac46cc417f8d2a07242b585ab0d62510209fc69511e618cc3048490823f04fc0e48a3b027e1a5408f413f9f5a11cc6de817f031a18d409f8646831b11cc6de817f0e02193c09fc1ed0d6204fa0bfc6cd01f60036006937309de15ac09ad0a90c7e41c2006c40f0cfa00340cb81570146038406f80db08e640749f38dbf20e218fc71d9125269604dc1aa83c3111e150c87e900b0341003634a867d29ba13bc22c943503c61294a7490a90c8a18fc98390710f860a3c2c9800d056216249ab8d5b0269003600386f5001a04f20abc4a70aaa3bfa09fd2c1224a043431f930720e2075408e411f81721dbc14983c11c15043636680fb081e) (ReplayFast.packedGroup 6 0x2d2a08dc22b0bf216c404280291fd1041e184805c81d30214014842d155a024e04280290125021604280e9002e149c00a9427070e2a0a074c017020e02145768b53063603a2083c085020e005c5d34107810a005c39b8b52810b041c0428aad0a4e005433e92b5198104364368255104e1762085c5b107320c0c34482450bf20da419387910f2a219c41484cb0bb5041e39b8085002a041c0868d2d1702042ca748a268217042c00a410d958e0c046988a2f1aed041e0428527002a19f4447942707020cba042c0850a4e00542d885f901d2041c8299427166e0e04519844102f2291a083c08501d2041c1e78df90235041e00a85270cfa2cdc3658385198103a600a80ed10421e342fc828b1dda08dc0748b810d32041c5e794350495041e07688210f1a4a0417e8107002903a600a80ed10421e3494082fd0efa1eec2939053284e0e04074853b14d6041e08d8373071609040ad40e9971a107452a40858a4e0054076873710f6205c3c78369166e414c5934083810602145818309076a3c0c6cd81590111005600b801501d205bc15484c7073a059c335866d123e0434096810715c104b601488890439041e0148b9b168e041c620410d8702050a074c0150052059442580e91aae2102074c01501d205944258029022e2102074c0e902ca211c94e88490c06005c014854103ea04340f183870cd2008c4568151025a23bc624412d827e1e6c3c28819005206f409688ef011906f659b8df9037724dc2df4151821203040de412d871e0a72086c017021903a60b288490c06005c4318b53074e3852073c5390e29018e42285b71b3500560748151002a0e8c377812c802b2d44014806315d600540738a80802b005c00a8711188e070c2a080e907022d440318aeb0466005462c80290a5606ec0ec814701fe27ea031c1c3002e319c5a8801518b200a462384ad0a56018c0f1874710be36cc40080ff096e4fbc1024063802a03a4623801702a2305c0148a811f361ed41bf83090506018a0e1c151182e03a4184801518b2317c0e18a8103d2005c1ad8c670b46152c02e41e995d6305c0e18b51005208b44c041c3802a316462f852902a22d44074830900520e040e18aeb1b56319c2a5823310be08e440086630cae20cc7648c608387317c5a880e900520d6c19b89d082a32d440a88c46834f086c4874151802a31640a88ba501d200a4256875f06b601020a8caeb174a005462c802916a2041e296924681d30aa45a8801518b203a462f852903d103a608380171c06305c6338be516a203a4575801518b200a429686c3062e336c540410781d21a8c57540e997ca2d4400a8c5904661bb200acb5103862bac27981f902da14fc119821106b20e040ae8d910076069c01488410fce1b0c3c689bb188e103c3b4902720fe16d42d980e9020e05449ac80148423070c575823317ca364457e41f99502070c575802901cf039c62341c396a2070c6c881e9866a2f920e1c35b008200a40608a810a76024e049884282cf059c26394b7073906a6000839c834f06a411e403b861a3762000c03b0002131a0c6c0c1052500ee04a80010c5a1b8c2a2876f0716059442987bb10a2204408b86db0076029404683d305c2451c24b870f0b1500ee01d80950c5a1b8c2a28dab1f5a09240b288511022000408b86a1031a22bc273858b092e08548c1860a8077025431686e30a8a36ac3b783c11f5a18dc0b28851102221243f286030002045c113848d017e00ec41685190d7e194432d88af039e1ebc7ec84bb0b16075c07f8497034203648a3418d8d7e05944248077822e20b201dc1651092180c01d4001873a02540008165109201dc31b86e7012a53742a083870e72078c8f1802303d202fc61f80830e850006a6e854106561b6c316876f0dc638342b5900b000207e46978d8f0702116a03bc32b031a1bf403b87d11059063631b86e7012a53741ce8541065622340f480bf093a36ac8a38a0b01b21b1c0d3403b905a00ec4d08d12807720b401d8d12812b084404a869b031a070c0fb418d831a084413380950cfe359c3e742678bf6005a108c18d012a1a5434d804116ce20dc5a8418d842202540c6832b0d361b3413384e909ba03ec0fb86bd0a56545a133c211031a199c13381e30739099e34e818d065608441338211012a063433f8667073a52dc29b832b0466388439d4267a5f238cc65c42118d2a1a6c1088041012a20dc00b42118d2a1a6c020869d0e6e2eea04ac6950d3a1a6c04a804116ba1cdc5d840958cfe08443538849031a0cac34d8667073a150495a80170c02025443194bb0b39025604a8af484230634333839d0a824ad4a2a801712a2359a0c6c69d098e06320d5c66f0ce6099a0c6c18d0d2a08445ae869516ce1a6c02085b10355099ea7686dd0de5084610886950d361cdc02042118d2a1a6c02085b1031a1a745d88bbb035717e4108418d8d2a3c02010c18d004105c60b8869b0c72099c16988f30c7a06aa0b8c1710c161a543d5862d0ea24c1c83883e1076242fc0d5c323228d069e0d389cf035508963df822484d717cc32442658c9e34dc15941df83be2dea124c6490dca16e43714225943a23b210fc56f1fe90856507891b0c9507ee27584e518ed079e8f2834d26e6079a0fbc24903ee2d9411294e906a6323c0fd8c950eb644945fc85f30d7e)) (q (ReplayFast.packedGroup 6 0x1745b784ef004e4c040358b6d0d7617e45c28b5680bb000c02e8605073a2a6c6d6858318ed017602e807129d213bc013930100d61aec0478bc1153214ec042408f804e01ac35d807129d21cdc2fc8d8d10d101761ce807100ba2cf461994e909de2e4c9808737186101fe04785b1146605e42204075802a223a038c07500e2009c04d8b1b00d601fc4768a4d0bda2d8204dc07500e2009c0358a4f11da4f0c5ab8b6d16c22b14001407180fe01d4013806b0d7601c49e1934b022e17cc001808f01361a2c0618a8718d6029457881db020e1dac5f540c380ea009c0358583152e2b1454c409b98d2160c547407180ea009c03586bb00e21e340b0407180e23ea452d407180ea009c03f8071020a026c7d485628137009c03586bb013602145df409b804e01ac35d8fed037101c603586bb00fe0f9c5df856303b605ec36181470e9e3d7c0dc90012622498c1c5807080ff017403a87f51862009c03586bb185e2cf403cc5f913a101d602e8075073a30ca03ac075073a326a03ac39d00ea300403c8b0700fe102c035407f953601fc5e185ed191501fe1848d61191501e61ce92391536017403c82e5013501e65b782330d7619746fe80fb0626105c3c48041103a4e3a03ac075073a08c49c887850f6a0c0454d81db19c61e1c035838b071a1dbc34e8bc280bb01741ce80c280bb01741a880c5000601e403f88ec80f3031408b800300ba23dc2f980ef09ae0b0c1a880c9004e01ac6018571280a023c03c8c691e5631d45788231084e450491b833f028901e602e82c301de135c001802700d60314064811711ee17cc1a8858300f1032654b80a504ee22ba062d4e900b9030e061805d0d46017431480c300ba2dbc0648c01193601ac1a782a10716322c06280ca8193030ca85805c818701746278c0101860104583868316dd030e02e80f70d3e13b414b8524812f187c67c4093a16a03ea041c8a9097d01761ce808300ba2f0c043c8990005020e02e8075873a2dba02ec0ef09de000c1aa807500ba01fe5b08b57022e50145b68027158a01fa02ec11706aa000c0418bab004e01ac35d940518ea17dc4ff8af107060172041c075004e01ac08b8355000603bc26b807904621be203cca8f158a501454c4075822e000c0648a97177e02940808c8680e30bf45c38f251581015636192b723ae4b3c38186611c55011e00a86ca80734e7c42987bb0ec6510ca53402981a218943d88807038e072402a8324802f10ec0014015802a005c6d086ea802f4f94001840f0052005433e80710b2e13c200ad3e50006005400b840f005337342218dc2802f005400193e50052199c2078017278a047c80e4017808e373200ac40f005200e403a93e50cfa13c403c84a3002a369c13080171ae101e609c8d59036a00546d3800300a2257c6e1863f08fa375c093935f0262348c26781372946341203ac40f1ba101c66e18dcb087e331a037c5df0c1501b621f800280530054325862b002a193c33e860a80471124001401981be20e200bc33f25a500569f2806d002e19a433380150c8a4ae480e84850066008c32185e9059e4e9c81f89ed00510056011867d000601c4207844709e208dc00c80751ae22f741ce806f002901c603692c70cfa153a037c6c50d8e07d4a1d819880db01b42078dc280db01b4001843f113d01b632289690005011e2268dd4803300643a9867d0c82182c44f80d9000619a433386c70cfa10fc224806d1b8617c46ed8087008e0b3c27881f5082a4f340198db107be1bbc6e9406d81b219f41fe8dcd26ee2714278801f0116469200cc003003233d46f283fd1ba9006633e85f301860cda00bc6c70cda4c94036801900e200ac79994b100f20d3c00c8071005601b479994b1237a01bc00b40298d8e0d3c00b82f305da0eac0f583ee802f19f411b8678802b36dc6da844b1985000e00a802901ae024c0018029002a005ca748ba2802f000c60a8c45002e020c4da80290afa03a453f8105012e0872074c083002e00a400a88e70a8a28f204bc39505fe12ac18a87830f161e1412f87eb0f6a12ec1ea8539012d005e0018093002e3192041c00301262d3a014c02901064f0c00a402981d2000c62e8c4518ae247425680290e8d03a600b801501060d4c00180e9022a046c6328c5d169e311460a810503b6248410e411ba80a005208ac015280a020c00a88f70be6000c0148c5d13a22d3a074c117000600540749405169d03a604180150d32000c33e8029280a1ad453f85f31ed6023c1c38ae8812f0e543c887b510d64b9c08a83d3116a3e1c16480d10ab6072a041c08301271fd400a4083802e000c6328ba3010630545a78003005233bc042c2430d85020e0018ba3002e000c6228117169e00a4041901714fd020e0018c5d18ca005433e8a0118ae0e1462280ef09ae4f3c1c5819e80bb17241f640038006005c0498b528007046c00180e90b92024c59b801501de0bd43d4912b035d000e1e7868901d2021410e8083012601742a6812d00061b241bf8df90571020e10e85f9010a00a44348015079e01742a684ef000501761e7868901d2021409f8b1500ba37e4382405d9212005433e888f16060c2415a8109076e3c0c04180d9012e291c02e88ec827f0f3c0748017063609141ca810b064e2c9c17e810905de256a096c0150cfa15342ab80031d12) (q (ReplayFast.packedGroup 6 0x1f340bf819e8347182c1a9824e833f103c8a6417f892e000c20d901d086211448a986450bc605fc8934193832e09320bfc25b221d05660ac8e66826b2aec5918b4510f62dea045d22d244e13fc850402d89de103c854802d011618fc983408b81161a549808da48117022c09a802c8117000c01690a9258219140cf808b0d2a164c13d8003005a42a4322819f05b6027a0acd14d08864542059ce67051a3a32045c02b26b6027a016d4e921524b0434a817f0166179c04e856901160564264802d00624c1c0c98a2b077607fa0cfc99d046d027604e8002833702fc3e193ae813f1b546e78ddd013e2982059c0b320e1064e6de811114f505e60bc87f503ee2cec0c9819b04621cdc6bb8b91104220743c68419272207b4616419382f21fd4145819b03ee064c5c88b3b1a9603b4410881d0f1a10649c88c2d1b562f4a0c9c1f70b6208640c98b3a833714dc0464179833621240bc8b3a833730ac0ccc165007105e640c81791aee07da0bcc17902f7181400141798f0a08c49c88bd310c60d6c56b416f8656000200ac0150bdd059e00a897082c3005495a415b802a312a0acc015062104a600a812882a30054505414d802a082a0a2c0151401050e00a897c827f005423c412d802a15da093c0151d11047e00a8f6a8237005449a4115802a304a083c01503c5040600a833a81f7005439540f3802a0f72074c01522ad036600a8eb681a3005477540cb802a154a064c01501e5031600a8396800b00540024097802a4b5a049c015259101ae00a867a807300e4001860102de01ac07f80270126031404b4093898e15f41ce816d0c024e7c4238853253a1eec4cc8093288633cc4ca83951f0e0afc557890b07aa120417381b5039503160d480030c021a1c35288490f0a0f9c5af8d4d0f9d01ae013860100d6025e04986011d05024e0d48b171766468c55f406b898e0e740fa81a90c021a1c3528849108e214c40c878f0f7616fc2e38661012601ac0008e6b11ae38ac1e940938c0235d2042d3bf051a45ea035c6010a5a167202ecd03000100e6001816f011a13a426380390656017430087ce80bb1a043438b988073000c300816f000206a404684e91c9e1fac42888b3215e2e62013c015073a078c263400f802a3b5a000c001010a003c02e8003004e125c2f3849f185d009e0078085011a0054042800f184e0004013806b00722e4c001805d26c230bca1f84ef296e239c6188bd5078a1bac1cc8a6c810b000402e838503e60d541fa840f05ea08dc66a913680a73664001403980a6000c01c8d1b103e1faca5d8b5725ca2d8201cc00100720b0c0428beb000200e41618053000620dc5fa4085800200e447b85f30ad9014e000803911ee17cc1a882c3280a2db42b68bfe8073003c01c8c31167a000c00094e906a630bc0138231184e01ac2b8854d084e48dc4ed914080734f0c000402591da045c8d8400f801e00040128b1b29d200540128001004e01ac35d805d0fea2db42fc803915664ad429394fe80730004012802700d61aec910842c801f00e418d805d070e014c2e4800f0bf20914000802700d60e541e78085078a2ff41418e0d0c3e1dfa042c40f2329014e00080250fea2db201cc02515660004013806b004a01749a1854511ce2daa012c001004e01ac012807700720094000802700d601740b68cd500224c548ec93b9034603442c081b509020afc02981ca807302142938038810b0004013806b004a01de35d80848073000445b805c804b0004013806b0d760094a74934b0be6045c43440258002009c03582311972030a008c2ff072a1e1a000c05d002201ac000809280230054049801100ba131c0f194b7004a2b346668ab2804b024c0628011004a01dc58d8b3d0c060b941178097007101de91f8092804b005404980c5002201742638541296e2e1c5ea8b2d2176418c26b80708023024c0b288530f76211c94e884f105221243cd860306361a04062805d02da009403b80c915b223845668cfb277e054c76f81b5057e034424080cb035a25d49a9801104260534a5940c98126059442486bb1c3a52ec4164077802a0174049816510921aeca5b8076804b00540498603018a01740f1802501b20232012c0250126059442486bb019223bc5f540c9850201741c380930c061a0414186ff16050096049816510a61eec423929d109e20a4424879b0f0a180c18d868100ba05b40748cfb277e054c76f80d1036a0b8415f8481019609bc012822b27220322074c01500ba024c30180c5011a078c06cc7d5185d032e1c7917b06c619841838305029a1d049ac88070336070431280570bb503260498165108e4a74424879b1032180c0628b3d071e06ea062c0c5012605bc38e805c818b27b4049409b802a069a04bd39f10921e6c778809721c5024e5b782310136024c64d943318ee07ec5534093802a024c0f1805c81871aec027409ba86603ec5b7809b1abe2f0a04dcb6f286603ec57e8c010d76024c02e838728660a0c14080f71606269444b8c32812750cc5b78b070466024c5e18afd180236ac6fe804f809e08e2049cb6f160e08cca19905f0f1a024c5b78b070466417c3c487db103a026c64d9433093e346c23285750081026e583809b18022dbc119943315f9026e02e808f802a52da038c3950f061e1494e87b5143222d202ec071073a) (ReplayFast.packedGroup 6 0x1ba4339806906f6220431340bf817e50943378278817f119c07e80e11381025e0628097017e1a5403380ea81a317e43bf40c5817e103c00180c10d2a03bc04b806722ea1ac44b68a3e8043008404e4097817e1a544c1862d1f5a390c3b7856f018a0bac30a819b05ae14345378d2f012e0342062c0bf0d2a390c2b7876f113a3eb44c18675018a066c06c8d2f05ee05c407786b10339031605f86951c8615bc3b780671c0a03cc8a380c502ae025c69740f381e6416a062c0bf046e1a54702876f018a019c8a381571a5e046c21240eb9c1632b472140e986020bfc0d440c58182389a05fc0c10082031410e800f017e08c40f181e903d61afc71a40c58182010469480c1008216c403380c511da07a429985f90ac903167d4939103510306319869b04e623cc83085b714de4b1c07440bf80ce045a04ac40f224e443c12d8e6680cf0cac016809529ba18b403383670ede383400783a901b1019e05f809500cd02fe316832b02a2025472186e5027e08241dd836d050e03ac129815b008208dc10e83571bdd019e1958293098a382ca6e806680b3016420580590716003c06086bb017e08c40d240c180b20a0c83e8041022e17e4a7f40bf8d76197410c81a503761e1c0608220813f08e40d24063814a02340dc815280b30a0c02c806306fe01d4157809b000e32f204dc37f1285018e02c828306d501661bf81270002003c02c80bb076e07340ea835700c601be207808a80c70dfc093808f08c20cfc04c405980c60dfc0478e2f00b1018e1bf83bd00c6478c3804063812a537202cc00f06fe049c0478e01000e0262007c00f05ea01643938595012d016617a80630c96264402c4063801e041c1c191e505ea128c2528ce505ae20e41f48383001e041c02c8127018a182c09e90610222174a02cc383001e049c00081070006479417a834d29de099425184a5081e0b6405f81ef07e201645a486110c5601042fb80f8801f0e0c17a809b03e6062c037800f1126520c06d8ccb17d2001c1a58140801f026c037819726e60bd44a3818b001e4794305806303a20f32037c2f5081e01ba04dc2f5081e026c037c4f100dd026e0cb93730706011c2a191e505ea026c0ca860b0286418474b89c10522027c0ce419587060bd40ca948303ce119c04fc34f09c101be325864f00de0272007c00f013d002e007800a8487003c7094241801e1bea11ec00f097108ee0078732845b003c2094221801e11d20e2c00f038901060078040843b003c5ee421b801e301210cc00f1bf9084e0078d848423003c6a7420d801e3482105c00f291d0816007923c8407003c63741ff801e2eea0fdc00f17f507e60078b6683eb003c5ec41f1801e30da0f6c00f153d07ae0078b4283d3003c59941e3801e2c820e9c00f16b9073e0078b968397003c5d841c9801e2bda0e1c00f161507060078ade837f003c58741bd801e2f220ddc00f187906de0078c0a8367003c64b41b1801e32a20d7c00f190906b60078ad08353003c5c541a7801e2fc20d2c00f16f9068e0078a74833f003c5344199801e2a920c8c00f160105fe0078ab882e7003c5294165801e2a520a9c00f151905162fb8002819f5194000406784fe18c4706405d9272000a013ce39043e02fa007c00f004e0174007839d070e047a01cc1450001003e4f681a900ce06fc0b9800f15a600e4a4588ae8073019c0df800f15a6054c01c8165108e4a740b98221037e2aec067827d1059019e01c860302e6003c0bf806710c608840e981ce82ff0cac34e813e82e721240cc4153801e131c0df8adb02ca2b4c42640678eaa019c04689990005019e35d800f02a61ed43db87bb105a212c1a081651652019c58b41538072180c215800f0c06059470a8849108e14dc40c929d039e242c76f93bf02a633ec24082e705c606d40d28003100e346c312405d82ca212c02e400f873a003c1c9853f0002131c08b81a909e607c2033c3950d0e0c0c0b981910f2653c419483eb02fe019c41e879905921e8c3cd88730f6a4cd49df8481005105fe34381910f2653c442586a502e6149c0a381a30002067c2a2851f0ce219d40bf419f833e53c20d1c4f7033f097483b4191872a1e74436819106c24cd427b800082e70e540b98001033e1e74436836109ee4cd20cfc17300020c0c34386c110961e4c35294f10b96173c41884f900cd05ce18183950d0e1b04279819110961e4c38c86a529e20ca42e585cf106250dc03384c302e606da0c8c3950a4e1e74436836121c64cd465f814704de151430f820c82ff0c0c1ca868710961e4c38c86a5273253c42f987b30482097412f8503273607da0b6c4db000504e6049823a813f05b404f4131893e000a06ece6b000103561c28046813f348408f405f8702023c22740518d62027a004c2310012103c73340098462000c30285c7033e208406a80510eca09a46b1824100be191431f913322460b2423f8137027204c4482846f203206c444c800880a308c400186051ac6096c06a82310006067c02f8051081e44dc88786b10c1617242f0813902624554868901f057e11fc0d880dd03490356001819f0886017c02882310c0a171c40f87cd02fe1f7424b815922d219146e7912f227e4c7c3fb935b22d617ac8a4847f0346172406a9167051e435494681b3040608d40c8419f800608c430285c7103e)))) (q (q (ReplayFast.packedGroup 6 0x6bc0a381c900021af40479061022e029422b854b03a608cc3618f9500f50006035800d00ce00d403980a3015a02bc0588729000204540664035811e019c006803b006a02fc00080c1092a05d201dc381050a0de41bb867728d100d60338069070200ec0f285cd117220fc01a8379019e28845a4406980d2025c0604147801a041c0ab838102aa051c296800f00b2054435d84711606010c30f814d1f9a21620a8c15102af01ac1c0815580b20a0c1bb415183620e0435e852905060164a76847106ee0bf4317863102aa26dc04f4143828648ea000c06b00ce00020a6c1b103e201dc0de4103817602ac058848a81fb069408281988167045406b857d001e0874116823702f6053420791510b8e44dc40f8821069e1f743be878d0482417c0b981d30016040c11a829b053203f418e826f0165053626b80d7001e08dc08a822d043a08442079137029a0d3c120414d83ba171c0e98cb303f1052e19f805a8287491427f90a6828308c401e821c827f120c02d413d840a06c42a381b28253074c0e592470391049e20880f91b9d047e2a680db29a903b608981eb008603b408f849702fe08440b9800b0e2608d43ef874f030205f407f8147081e0804099411f822607ac02180ed001605fc0b981d3042208042d585a909ae019418f87e90fda1f6c3a78e5102fa13fc79784fb21f103b6021817f02e6075c08f85a90b56019426b81d3063e1fa440e87db1ca2115c83080ed0081047e021800b0236084424b879682371aec35e816f0349044e021817f042205cc00681a50d76043e361877d1279000e22a8002820310f400140fd8932000a07cc443000503ce225800281e3111400140eb889a000a06dc4df00050366272800281a713cc25a40018a420002060c523000102fe22e80008133057c000409788be000204ac513000101f6288800080d70574000406989620002033c53f0001019629e800080bf170c0d140518a62034a01fc00d007d010e006803d807a187c021805908e1010e02f88ed0a66069400781eb03d2017c4768051071e010c382405f83d2069435d800f020e084442c937b03d620b44358961034a1aec0838211108620745778002807b003c0f581a500be00f44768065020e07a41c786bb042205cc42c8559047a33a2032c1a50d760dfc1ad8075011e010429380990b62128202fc05f007a23b202fc051001e07ac0d28127020e0dfc10881e9071e156201ec53300a2003c0f581a50d76522c01e40519c5a069201ec03d0ab1010e2a681f8807b21ac1c5838f1f0e07a458181e2804f109c0014025918e23b2010c0030aa2396c15388d6801b00340128dab0086000c06087c5004e103c0104027801a18b401286371b56089c034804301821f1434a8e431f5a08dc001802700ce1914191835d027e03e422f851902520684212921300a100360218003004e03041c382c7081e00346de8020804b010c34a8097284a009c1c080c105ba00941e78067046e18b47d6805f1c86052c114897906ce01ac10485bb201600f48a393cd25fe060c08781a0807b010c34a806900ce25b2012c0690be6009401e81eb00ca01f40e08dab03ba073a03ec027031a0196012803d0182010403485f303ea1afc5c2808c807b019c7328629012d0096013806700ca0e1c8f1802519da00f404b402580ca009c1c3811f0526009c032806900060e1c08f8001011a12b445b85270be60304033807d16822014012407d80fa4b940bc407d8fd21fb440e878d097a45e45eb406580ca36ac314807d00ce025411285fd15b5025603286371b5618a403e862d044e115c442800280fb01946d580690be603046a58b410e5e2f5a032c069046e000c0608067012e39946a5840f1b7a02fa021c0690182182a013c003012a009c03e80690be6030403380d911da010c5228aab00ca2d02021c00300ce01a42f98027012a01f404b80d911da127c90484770c5a1dbc721838b0a8a010c07c806b0b5e16fc40f882110221eec2c592d9199d03661188899145902fe89b86b102b101f604a809700ce3992032c07d00c9025601386370d3a18b46d586291c86089c1c480470a1a04fa013c0c101d6009c02380bf203a18b406c8e4301d6009c02380bf01f2019c3b78dbf1b56036c04a80f101e6184c19c806a81f319d473a40f381d636ac06c8e43012a009c02380db054602fc03480670ede36fc32280f10c2601ac1968424812b009c02380d90ede03ac05f8e43090e019c9c5862d012a1854537806b02020cb409d4095804e011c06d82a301d602fc03380d91c8636fc31b8dab018219d4309816902524b84034864500ce061478084f1012a469c12b8ec081b703ac0138047017e3eb4034806701b2390c3b78dbf0c6e159c06d8487271619146d5862d0be6030417582b10ff2187411591050e3e091c4c5813301f2182a05fc0d91c863eb43169147042a0a7c24687f8804f03ac6d580d91c86098c36486371f5a18b403485f30182019c0798983017e009c28582152716036c80e840f056e08ac882860b000e053409980f981f2299c3978a5081f3103c1a98149211e1452079c0670a8503ae033840b012d036634e81ab012d01a603480971f5a044a062c21d0ed1009e34e89830c6e009a05fc2f70d3a260c71c821f0e0101a65328067081602fc1de80a7017202b423386430492) (q (ReplayFast.packedGroup 6 0x2afc03c85271a5a01d45c1407b8bf21aec03f403f800200fca7480a4807f016c000807701b602340ed857d00f61a641a9800d27864d2c35b85f301065354406880f102a1e143f987bb07aa0f641c582e1010a0c241d08347025e2c0c01f8d11046e435a042c05b01b602340428b5f0ed62ca2042c231097a0c4c5f7802720f1020e006854d16be320c118847a80f70004a74811680ef14ec03b40798d7621a203bc05b000201e4052802d011a2d54638807b00ee2ea203dd4e9000101e603c800d18e101e600087f50d762d5403c81f680b700041aa805a80d7009ca82405b809e016c11b876d07060bd47508de723d2096c0a4405b80b608c420791368037006c0b1813280d31a2434581f680c710e4029405b8002103c06b88ed06aa003402d8b5516be04c42a69229030e48b202dc40f00b50166345805880b700041aa8daf01ae045c07784d702f6197a02cc54d00d501460bd8270809f50140004043808603cc0808eba80873b14036926a808310d4029403d8d1a0bfc1ca801104b2237a01dc251049e02e401781248073091402d4035a49e3ac407c924c803f1824000400fa6020002005c25b0239000601c800b0076000401a801f069e03a40068213022e003c42092f7043a0c4a01cc01f006a00e41a781e28073002c01d800103d223b400f800d034a0d7c01c403b803e00d401e834f0016045c00f800f001a00ec021804103a6023c0e54043816202540fc4041914a13643f689bd0f1a1aec32e81a5250206fa01dc00b003e003c00681b1038600ec0de403d803e003c01a800d045a020c1a7824100771aec0058117003e003c923812903f212ac034400b8016045400f400b8422007c0078035046e0874059840f1f724f4c09b8f371cce4544121800b01d60c6201ac01f001e08dc006803b034a00d447681d3022e00f40f4805103f100f600f8035007623b400681a5022e0df48788ce103f100ee01d801f001e087201dc03d003e003c6b78035022e21040ec92f7007608b483180f7038900f601a8117003e00341c2800115fa06dc45781fb0436338201dc11715fa00ea01ac00d0282007c0598fb7022a04449099136803f00340608035003e0104000800d007a05fc0d281170d7620b43da91cd03d10106476811702e6076c051401f818200d4020801f022e1afc42c937b20da1ed4180800d15fa010c0d780850391010e08b8afd0d7e217c3f5885926f641b43da8301001a010c97184d9152202140d84043836602140c84041818200d408b800d00820004109804f034d010601a80c1001a010408b804301ce06640b28a851351010e0d780a502a6025c1014041803e030401a8117001a08ec02081af014a02bc0a940418636039c0cc805903d9007e0608035022e0104021800d003e084c027c82d10d606dc05f88ae8087030401a8117001a007c10983010086013c0a0809e809f0e3c18b40438082010c0604041801a007c1098035018206bc0d3820b0122018a01ac0c1001a00d40d781d30d7601040e4801f034e024410880ac8083003401a81af0d76074c0608233009e084400081a70416526201ac0c1001a00d40d280c503d20e3c08d800d007a069429b80410a8a01ea062c00d007a05fc08d80010422043c0b94035801a00d43c680cd018a1aec1a040cd8d7e0d0201ac4bd001a03140668035000205840d686bb046614dc02740cd8d760844073804f033e08cc00f823a818b06dc0738001033103060468537001a06ec35d86c30f1a03040fa84bd03d5030600681bb03d6007c0e086bb000208cc108804e812300340d7838f062e041c08b40518122014205fc1fb24920142057c6bb1be202ba058c6bb036502be3da8cfe815b1cfc0a940438422010c800800d003e084c0218211010604141c7820d13b102660338160812f17b40e54095a66207fa040c1431bd201b491b90a309fe48c202dc1f70aae29da02cc05102c9011e0328074803f01640a3837f05060b0423883770c5e007c023814b0131011e238862f28560d1438080811afd007e317828306fe0abc15a82f7008e02549ab801f00b50206141857b061e0dfc1bb82c1014e02047678097107d023e0e483a5035d020e07e81ae80e7008c751406b804e43d2020c03d034a14dc08d88410fce210c40e806b01da023c02085590c3e023c0f485410236210c40e885926f64a7406a81eb256e2584170826b0b7d010601e81a50ca61a2434685bf008201cc0f1407b9086207442c929d106a1c140f186530d1216fc02080738be613b2035c06b03d602cc10e808280d7044c1c7808f03d101a60e9853721e2457a01dc19f020a069a01ac54100ce0034035803503e203648c6403580ce1504034800d00d6000401a803b0436463201dc38f007500d629386bd0d861eec364803507a606dc0d282e513b206fa035c0690002019c0d3808d035e0e3c01ac5270e0a168c35e852710b24a743828655006901a60068541027a019a01dc1af28f6463201ac52700f61b5c30f92fa8003051c00086bd001a023c08b806b006a00ec06286bd0cc201cc35e885f100201a2051c1a511da07e48788cba80e70694119809e8077023c035803b11d901ae01a814702fe051c00086bd0a56087402740698b5e194c200403b800214ac35e8233009d00d60a381c900021af40478035022e10b40204035801a) (ReplayFast.packedGroup 6 0x1b3430f84a90cc60914a35832711be1e443ca8793036a20a43db8da907a6015c26582e9038e202448a8ab1002a02dc59580cb233613f42ae401588e21bcc1bf8283002e03f433a86770cde018400a4017821211c43798283021619dc01b4001819e0002007c0a30001002e2078002800b1364002400781aa0002001c001013a028c02180a0800300340078047009e103c003800b0006000432291371d4209848f4400b8006001c064800b00324d040969137067a052412b8ea08017002c00b84370033103c0294017800602f408881068017000c0648309025a0d241a38053263e5272003c0030eda0cfc003843500a6005c069800b281e410c00c823700ea0dfc03e823e80170cfc00b867500061db421a8053000218fc11b86f3002e19d4001833f0eda10d4029800b0246006c8218d51017d006e00e819300a5005e0018237067e003c06480010eda10d40298645027201146bf800b025e04ac09180170036017c011801981d604442534017808a08dc1c3860d050605aa005c003067e03248de80010c8a001c11b8579001604ec06f801701ce024c09c80250686044400c860d00b50096126912b0c1a03d200bc00319e24414391400b800615e406480fb010a1c8a001c04f0006003c01d812f0256011c005802b005a009406e806702c208dc00b8424805b103c7ed402b809e000c007803b02924084097812b008e002c0068561005606840128fe100720162015c02d0056014a016c35d00dd00ae1ff8080801710d421b803101760492002ce7f25c5000e027805d000600b40028237067e058438f802f0016014c77d864a80170464033871f237a003402e819726e64fd409f863f0162002c01588b9009204ec1478189011500be033871f05ee0104a618555011606240c7813a800b103c02e8003005a10941f28645001e0334320814900a600bc0768161086a019c375840502ce001489b82571bd20dc450a402f880a048421c402d84a2093c05e819700664c7c0314017801a135405b80168007017408b804f005e0164006802d00ee000c39b8a8a805b003c26b802d05fe4622016c00f09ae23b4036806909821f8c3f6929d0fde1eec035802d149501ae00784d72492153403580ae80db2dec5b482450d22009c4528dbb1b51016608b808302f60c644768b19148602940ed800d124201b2017c04f00ba03fc0388025829200940bd922f0eda0f92012c117001e135c2f9800d004a020c017807311da2c6402c8b2280e704144e582d514b2298c3f880270d162182017cb1f020a297a012c24503ee00940ef854d005e02bc2f68a50805f28f4017407180ba094407a813a80db020c5918d8b06310176023800e802f052472380b50095002e0a48d53009605242cd800b0a29003e036800f002e01c480e840f00b901b6007806d01b2191400b807080db027c0648e170e7a2842032c5450aae01942d34023a43247a41e890ee802f008c00b934100e648d2011d22b00463a8200bc01700da3aa202ed22501f23a8201ac07919d602b2015c033005600740bb402f811a0414060402180420a1c00e802b005e022402e8035015600cc0078439023e186c053863f013a0ffc07140a7805e00ac00e8089050e185a02ec0ab0066003c21c80e1023900d60078033263e0172010c0210192035404f4021814e003400780a9016602ac0198439263e008401a41299d2a47ec07c91fe823f00cc05592d301be047698f809c81e3000c54540a19d7e49d4078926480b7016c050402180b60082000d34b0001046e02d8134822b1fd4000411380b6081a088c05b1a91043e6fb80008217016ca234107855a0002080c05b12b503f602d8bfc81ef016c82c40f580b60f8a079c5e70001017e02d805e81df4974000404b80b6012a076c05b294903ae02d948c81d3016c68a40e7a3ee000206dc8e70001036635c800081af016c48140d586a60002067c6ad00010336355800081931a6400040c580b630d2060c05b14e5023602d808c817f016c1e440b780b60f12059c05b078502c602d83ca815f016c5a040ad80b62d12052c05b1625028e3588000813f1adc000409b80b62aaa04bc05b15b9025602d8c3a8123016c592408f80b62f5a042c001042e012439e80f50d320322041c00314ad01fe02d817880f717e45c2407980b62c44a2e407780062922038c0710eda48a2038c00100b644f403c8ea700ee13bc3df8a7103fa09840a491ef059e0bec0068a2100e2357203cd13d00f247bc1308ea680f30004a0282ef14e205241268033263e010203bc001260201dc921923301f23a9a03bd341245101c62a69244808f13bc000403f816e0002016c05b02f2482c58c400380ee00fc001802d00b60294366808d03b6045c2f680db023e28c440588150716235c94e87bb19a2187c02d808d03b64f042388abe805b003402d808d000602940ed803f17662d7c17f820f15f23ea411887850f0e1ed41c588d707b253b414182e10135000e000803f005a000c5d98b5f287e1cdc6414003807e000c58b805b0006023403b8395007a2d6c43d810b155e2ca40238d3f1fc900f6a1f8000800701dc03c805b0002023451e855700ca151417f83950d1613bc2d280710b4e125c82f81d70b1e237c01e87b70f66095c3c987c904be3e2c267800280f3000402d808d007e50fc5d785f900f6))) (q (ReplayFast.packedGroup 5 0x3a401e808d0002000c38a80c08023125c0794005800a04c40008010800b00040028011822a0312002c00d022e04540468001012a00140fb4009881e023400080030be6007c07782310012160c9c2823701320302005c16d00fd0006008808d002a17e40058017002a00040018689046217e46bb8013102e4a74368854501b5005e0038082802b000c008800d0e6e001c5d94013822e11ea008c007001a00440098003046217e4692847a80271aec03d40118e6e000a005c001048a0e547c386d310da19844324003801a04540018b7b018e003408a800316f6001c591800b125a004440b878f104640bc1d78b350c3e0052005c00d00060454003811a8007001c008817b022a0034001800b0026149c03a80350032434c2d0851d0d120432009c0110d7605ec08a8013072a1a3402a4013963e1aeca7f400b8006002c08a89dd0a6e034458b400b8d7605ec08a94ff00164b3a008c00d015a004408a80ae802300042fc80070efe0292007c23100224c52001c10f0026000c34680010d76005c1ca80110032216416f8705001e100a00cc52702c203c429c8a50802f0a2c00086cd0d7602bc7d482310f121e0c3c6881d253a4dec361852702f601d42e0804b011e16d441a80e521c5004e0008003002602bc04b8fa90f122074028401380020e540088ab703c208bc36f87b50f6609bc40c929d10aa05ec2e04011872a00047d48231147a1e0c00891d9001f12043c781b5057e00a2005c22f156d000e000810f0d762c7c0bd88690a6e2eba000c019000e000400985c9001e002c3b680170006096c32281288017187c2e48007003200040098771001e049c322800a802f1cf48d080f9234d004e2e480228003172401180130456001c00086cd04623e642e4861f1b02005c12780b7006a0072009c01b000e08dc2e4873d0c3e360402680128037001c00c800f0b92006c94b824f04a2088c01080b9029d008e21b8cb70205007675985d51cf1006e72e85d51cd10066003817b0c3e1724911840f0b9237b493585d52355000600087370c3e051406b831b0d12172436681130032026c6c08015049e02dc03c8091233e2e540078795233620a46d480f91cf10066203802700fd000643d83950c3e0004324864705c203841e987b70f26006418d85c926c603dc49840198c920c6c2e48d8105de093c1ca831b0d9a09142fc946b233e0bf408080b6800316c400080190606091400785f3072a1cdc18d86890d9a187c00d80270bb620ac41487bb10de0f5445a924903ae0194476401b922a2ac400a8b2a80331a2435d883b0f2251aa000c5b10002003c1ca87370636188431186890b92) (q (ReplayFast.packedGroup 1 0x3c5d74009801a000c00080070012021c5e64009800608c429b80c3000500160028013011a14dc0058011001200fc06d400b80160232008c0110027) (ReplayFast.packedGroup 0 0x4540018005000200240068c83000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36376 : (runProg 6 (evenMask 217) (s36376,get4 s36376 0) p36376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h34 h38 h50 h64 h68 h76 h84 h90 h100 h102 h106 h107 h114 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36376 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7174,(R u1 Z4 1)⟩,⟨(R u76 Z803 76),(R Z4618 u107 107),(R Z7709 u34 34),(R u76 Z803 76)⟩,⟨(R u65 Z1694 65),Z5564,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u50 Z2680 50),(R Z6733 u68 68),(R u50 Z2680 50),(R u50 Z2680 50)⟩⟩,⟨⟨Z285,Z4054,Z7314,Z285⟩,⟨(R u117 Z1056 117),(R Z5000 u100 100),Z7825,(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),(R Z5781 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R Z6813 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z447,(R Z4263 u90 90),Z7476,Z447⟩,⟨(R u57 Z1242 57),(R Z5283 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2316,Z6122,Z2316,Z2316⟩,⟨Z3337,Z6910,Z3337,Z3337⟩⟩,⟨⟨(R Z678 u30 30),Z4420,Z7584,(R Z678 u30 30)⟩,⟨(R u126 Z1536 126),(R Z5419 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2458,(R Z6410 u28 28),Z2458,Z2458⟩,⟨Z3550,Z7018,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3783,Z7209,(R u65 Z24 65)⟩,⟨(R u65 Z851 65),Z4668,(R Z7738 u28 28),(R u65 Z851 65)⟩,⟨Z1768,(R Z5612 u106 106),Z1768,Z1768⟩,⟨Z2842,(R Z6752 u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z317 7),(R Z4083 u106 106),(R (R Z7354 u28 28) u34 34),(R u7 Z317 7)⟩,⟨Z1105,Z5049,Z1105,Z1105⟩,⟨(R Z2055 u56 56),Z5831,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,(R (R (R Z6840 u28 28) u34 34) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z522 76),(R Z4294 u90 90),Z7508,(R u76 Z522 76)⟩,⟨Z1358,(R Z5325 u90 90),Z1358,Z1358⟩,⟨(R Z2345 u125 125),Z6198,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,Z6932,Z3386,Z3386⟩⟩,⟨⟨Z699,(R (R Z4474 u100 100) u106 106),(R Z7605 u34 34),Z699⟩,⟨Z1579,(R Z5447 u100 100),Z1579,Z1579⟩,⟨Z2495,Z6478,Z2495,Z2495⟩,⟨Z3595,Z7059,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R Z7251 u28 28),(R u1 Z43 1)⟩,⟨Z917,Z4936,(R Z7758 u28 28),Z917⟩,⟨Z1826,(R (R Z5664 u100 100) u106 106),Z1826,Z1826⟩,⟨(R u120 Z2911 120),(R (R Z6771 u34 34) u68 68),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z334,Z4119,Z7384,Z334⟩,⟨(R u7 Z1141 7),Z5214,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z5982 u68 68),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R u62 Z3182 62),(R (R Z6859 u34 34) u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4335 u107 107),(R Z7528 u28 28),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1386,(R Z5347 u90 90),Z1386,Z1386⟩,⟨(R u126 Z2390 126),(R Z6262 u34 34),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,Z6959,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),(R Z4508 u100 100),Z7623,(R u7 Z725 7)⟩,⟨Z1598,Z5483,Z1598,Z1598⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),Z6594,(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩,⟨Z3644,Z7096,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3877,Z7287,(R Z163 u12 12)⟩,⟨(R u20 Z982 20),Z4964,Z7794,(R u20 Z982 20)⟩,⟨(R Z1919 u102 102),(R Z5692 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2946 57),(R Z6795 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4221,Z7417,(R u71 Z370 71)⟩,⟨Z1182,(R (R Z5248 u100 100) u106 106),Z1182,Z1182⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨Z3257,(R Z6876 u68 68),Z3257,Z3257⟩⟩,⟨⟨Z644,(R Z4374 u100 100),Z7556,Z644⟩,⟨(R Z1470 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2427,Z6338,Z2427,Z2427⟩,⟨Z3509,Z6985,Z3509,Z3509⟩⟩,⟨⟨(R Z780 u12 12),(R Z4583 u106 106),Z7673,(R Z780 u12 12)⟩,⟨Z1638,(R Z5525 u100 100),Z1638,Z1638⟩,⟨Z2646,Z6659,Z2646,Z2646⟩,⟨Z3696,(R Z7134 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3757,Z7182,(R u1 Z10 1)⟩,⟨(R u1 Z817 1),Z4624,Z7715,(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z5580,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2697 120),(R (R Z6738 u28 28) u68 68),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4060 u90 90),Z7325,(R Z295 u102 102)⟩,⟨Z1070,(R Z5014 u106 106),Z7830,Z1070⟩,⟨(R u71 Z2013 71),(R Z5791 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),(R Z6818 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4268 u90 90) u100 100),Z7489,(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),Z5293,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2321,Z6146,Z2321,Z2321⟩,⟨Z3352,Z6919,Z3352,Z3352⟩⟩,⟨⟨Z682,(R Z4432 u106 106),(R Z7590 u28 28),Z682⟩,⟨(R Z1547 u90 90),Z5426,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2472,Z6422,Z2472,Z2472⟩,⟨Z3568,Z7025,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z7221,(R u65 Z28 65)⟩,⟨Z859,Z4701,(R (R Z7743 u28 28) u34 34),Z859⟩,⟨Z1777,(R Z5620 u107 107),Z1777,Z1777⟩,⟨(R Z2850 u56 56),(R Z6758 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4088 u107 107),(R Z7359 u28 28),(R u71 Z321 71)⟩,⟨Z1114,(R Z5194 u90 90),Z1114,Z1114⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6844 u28 28) u68 68),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4308 u90 90),Z7515,(R u76 Z575 76)⟩,⟨(R Z1364 u28 28),(R (R Z5330 u90 90) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2351 62),Z6214,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,(R Z6938 u34 34),Z3413,Z3413⟩⟩,⟨⟨Z703,(R Z4482 u100 100),(R Z7609 u34 34),Z703⟩,⟨Z1583,(R (R Z5464 u106 106) u107 107),Z1583,Z1583⟩,⟨(R Z2504 u128 128),Z6510,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3609,Z7070,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,Z7259,(R u65 Z69 65)⟩,⟨Z958,(R (R Z4942 u90 90) u106 106),(R Z7764 u28 28),Z958⟩,⟨Z1836,(R (R Z5671 u100 100) u106 106),Z1836,Z1836⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6780 u68 68),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4195,Z7398,(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5225 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R Z6002 u68 68),Z2198,Z2198⟩,⟨(R u126 Z3209 126),(R Z6863 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z609,Z4342,Z7535,Z609⟩,⟨Z1391,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1391,Z1391⟩,⟨Z2403,Z6278,Z2403,Z2403⟩,⟨Z3454,Z6965,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),(R Z4512 u100 100),Z7630,(R u71 Z740 71)⟩,⟨Z1603,Z5492,Z1603,Z1603⟩,⟨Z2613,(R Z6607 u34 34),Z2613,Z2613⟩,⟨Z3654,Z7102,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,Z7295,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z4977,(R Z7800 u34 34),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R u38 Z1948 38) u54 54),(R (R Z5753 u106 106) u107 107),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u121 Z2951 121),(R Z6799 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4227,Z7428,(R u1 Z392 1)⟩,⟨(R u20 Z1199 20),(R Z5253 u100 100),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2256,(R Z6062 u28 28),Z2256,Z2256⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6881 u68 68),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z650,(R Z4384 u106 106),Z7562,Z650⟩,⟨Z1476,(R (R Z5389 u90 90) u107 107),Z1476,Z1476⟩,⟨Z2435,Z6354,Z2435,Z2435⟩,⟨Z3519,(R Z6995 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z788,(R Z4590 u107 107),(R (R Z7689 u28 28) u34 34),Z788⟩,⟨Z1646,(R (R Z5542 u106 106) u107 107),Z1646,Z1646⟩,⟨Z2661,Z6694,Z2661,Z2661⟩,⟨Z3712,(R Z7148 u34 34),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,Z7196,(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z4646,Z7722,(R u1 Z827 1)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5590 u100 100),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u117 Z2761 117),(R Z6743 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z302 7),Z4067,(R Z7333 u28 28),(R u7 Z302 7)⟩,⟨Z1082,(R Z5022 u107 107),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5800 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R Z6826 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4278 u90 90) u107 107),Z7494,(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1282 u90 90),(R Z5313 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2328,Z6162,Z2328,Z2328⟩,⟨Z3372,Z6923,Z3372,Z3372⟩⟩,⟨⟨Z686,Z4440,(R Z7594 u28 28),Z686⟩,⟨Z1558,(R Z5434 u107 107),Z1558,Z1558⟩,⟨(R Z2480 u64 64),Z6434,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3574,Z7034,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z7225,(R u65 Z32 65)⟩,⟨(R u50 (R u20 Z879 20) 50),Z4707,(R Z7748 u28 28),(R u50 (R u20 Z879 20) 50)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5627,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6762 u68 68),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4095,Z7368,(R u71 Z326 71)⟩,⟨(R Z1125 u118 118),(R (R Z5199 u90 90) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2126 121),(R Z5923 u34 34),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,(R (R Z6848 u34 34) u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z582 76),Z4316,Z7520,(R u76 Z582 76)⟩,⟨Z1372,(R Z5335 u90 90),Z1372,Z1372⟩,⟨(R u62 Z2360 62),Z6230,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,Z6947,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R Z4487 u100 100),Z7614,(R u7 Z710 7)⟩,⟨Z1588,(R Z5471 u106 106),Z1588,Z1588⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z6542 u28 28),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3613,Z7076,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R Z7265 u34 34),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R Z4947 u90 90),Z7776,(R Z968 u84 84)⟩,⟨(R Z1841 u34 34),(R (R Z5678 u100 100) u107 107),(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u57 Z2938 57),(R Z6786 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4203,(R Z7403 u34 34),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z5233,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,(R Z6014 u68 68),Z2210,Z2210⟩,⟨(R Z3232 u64 64),(R Z6867 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z624,Z4351,(R Z7542 u34 34),Z624⟩,⟨Z1427,(R (R Z5361 u90 90) u100 100),Z1427,Z1427⟩,⟨Z2409,Z6298,Z2409,Z2409⟩,⟨Z3469,Z6973,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),(R Z4558 u106 106),(R Z7647 u28 28),(R u71 Z748 71)⟩,⟨Z1614,(R Z5511 u106 106),Z1614,Z1614⟩,⟨Z2623,(R Z6618 u34 34),Z2623,Z2623⟩,⟨Z3666,Z7112,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,Z7300,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,Z4984,(R Z7808 u34 34),Z1025⟩,⟨(R u7 Z1984 7),(R (R Z5760 u106 106) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z6804 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4247,(R Z7447 u28 28),(R u65 Z418 65)⟩,⟨(R u120 Z1217 120),(R Z5269 u106 106),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z6082,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3320,Z6889,Z3320,Z3320⟩⟩,⟨⟨Z654,Z4392,Z7569,Z654⟩,⟨Z1490,(R Z5396 u90 90),Z1490,Z1490⟩,⟨(R Z2448 u107 107),(R Z6370 u34 34),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3525,Z7006,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z795 76),(R Z4595 u107 107),(R Z7693 u28 28),(R u76 Z795 76)⟩,⟨(R Z1656 u128 128),(R Z5549 u106 106),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2665,(R Z6716 u68 68),Z2665,Z2665⟩,⟨Z3718,Z7154,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z7204,(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z4655,(R (R Z7733 u28 28) u34 34),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R Z5597 u100 100),(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6748 u68 68),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4074 u100 100),Z7338,(R u7 Z308 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5031,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u38 Z2031 38),Z5818,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u121 Z3048 121),(R Z6833 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4284 u90 90),Z7501,(R Z515 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5318 u90 90) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6178,Z2336,Z2336⟩,⟨Z3378,Z6927,Z3378,Z3378⟩⟩,⟨⟨Z692,Z4452,Z7599,Z692⟩,⟨Z1566,Z5442,Z1566,Z1566⟩,⟨Z2487,(R Z6463 u34 34),Z2487,Z2487⟩,⟨Z3589,Z7050,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,Z7242,(R u1 Z37 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z4732,(R Z7752 u28 28),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1817 u107 107),Z5645,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2862 117),(R Z6767 u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4104,Z7377,(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5206 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u34 34) u58 58),(R Z5966 u68 68),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R Z3123 u128 128),(R Z6853 u68 68),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4330 u106 106),(R Z7524 u28 28),(R u76 Z591 76)⟩,⟨Z1378,(R (R Z5342 u90 90) u106 106),Z1378,Z1378⟩,⟨(R u62 Z2367 62),Z6246,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,Z6952,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),(R Z4495 u100 100),Z7619,(R u7 Z719 7)⟩,⟨Z1592,(R Z5476 u107 107),Z1592,Z1592⟩,⟨(R u121 Z2547 121),(R Z6570 u34 34),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,(R Z7087 u34 34),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,Z7278,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z974 20),(R Z4957 u107 107),Z7782,(R u20 Z974 20)⟩,⟨(R u38 Z1876 38),(R Z5685 u100 100),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u57 Z2942 57),(R Z6790 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4215 u106 106),Z7409,(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5239,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,Z6030,Z2243,Z2243⟩,⟨Z3237,(R Z6872 u68 68),Z3237,Z3237⟩⟩,⟨⟨Z631,Z4367,Z7548,Z631⟩,⟨Z1447,(R (R Z5375 u90 90) u106 106),Z1447,Z1447⟩,⟨Z2415,(R Z6318 u34 34),Z2415,Z2415⟩,⟨Z3473,Z6979,Z3473,Z3473⟩⟩,⟨⟨Z768,(R Z4564 u106 106),(R Z7662 u34 34),Z768⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2635,Z6634,Z2635,Z2635⟩,⟨Z3674,Z7124,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u38 Z263 38),Z3918,Z7309,(R u38 Z263 38)⟩,⟨(R Z1047 u53 53),(R (R Z4993 u100 100) u107 107),(R Z7813 u34 34),(R Z1047 u53 53)⟩,⟨(R u7 Z1992 7),(R Z5767 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z6809 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4255 u90 90),(R Z7465 u34 34),(R u65 Z430 65)⟩,⟨(R u120 Z1228 120),(R Z5276 u106 106),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2302,Z6106,Z2302,Z2302⟩,⟨Z3324,Z6895,Z3324,Z3324⟩⟩,⟨⟨Z667,Z4404,Z7576,Z667⟩,⟨(R Z1498 u125 125),(R Z5410 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2452 u107 107),Z6386,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3531,(R Z7012 u34 34),Z3531,Z3531⟩⟩,⟨⟨Z799,(R Z4604 u107 107),Z7701,Z799⟩,⟨(R u1 Z1672 1),(R Z5554 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u50 (R u20 Z2670 20) 50),(R Z6725 u68 68),(R u50 (R u20 Z2670 20) 50),(R u50 (R u20 Z2670 20) 50)⟩,⟨Z3733,Z7161,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z7175,(R u1 Z5 1)⟩,⟨Z804,(R Z4619 u107 107),Z7712,Z804⟩,⟨(R u65 Z1695 65),Z5565,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u50 (R u20 Z2681 20) 50),(R Z6734 u68 68),(R u50 (R u20 Z2681 20) 50),(R u50 (R u20 Z2681 20) 50)⟩⟩,⟨⟨Z287,Z4055,Z7318,Z287⟩,⟨(R u117 Z1058 117),(R Z5001 u100 100),Z7826,(R u117 Z1058 117)⟩,⟨(R u71 Z2007 71),(R Z5782 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z6814 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z458,(R Z4264 u90 90),Z7477,Z458⟩,⟨(R u57 Z1248 57),(R Z5284 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,Z6134,Z2318,Z2318⟩,⟨Z3339,Z6911,Z3339,Z3339⟩⟩,⟨⟨Z679,(R Z4422 u100 100),Z7586,Z679⟩,⟨(R u126 Z1541 126),(R Z5421 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2459,(R Z6411 u28 28),Z2459,Z2459⟩,⟨Z3563,Z7020,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,Z7216,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z4670,(R Z7739 u28 28),(R u65 Z853 65)⟩,⟨Z1770,(R Z5615 u106 106),Z1770,Z1770⟩,⟨Z2843,(R Z6753 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z318 71),(R Z4084 u106 106),(R Z7355 u28 28),(R u71 Z318 71)⟩,⟨Z1107,Z5050,Z1107,Z1107⟩,⟨(R u120 Z2064 120),Z5837,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6841 u28 28) u68 68),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4295 u90 90),(R Z7512 u28 28),(R u76 Z525 76)⟩,⟨Z1360,(R Z5326 u90 90),Z1360,Z1360⟩,⟨(R Z2346 u125 125),(R Z6202 u34 34),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,Z6933,Z3388,Z3388⟩⟩,⟨⟨Z700,(R (R Z4476 u100 100) u106 106),(R Z7606 u34 34),Z700⟩,⟨Z1580,(R Z5449 u100 100),Z1580,Z1580⟩,⟨Z2498,Z6486,Z2498,Z2498⟩,⟨Z3596,(R Z7060 u34 34),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R Z7254 u28 28),(R u65 Z66 65)⟩,⟨(R u20 Z922 20),(R Z4937 u90 90),(R Z7759 u28 28),(R u20 Z922 20)⟩,⟨Z1827,(R (R Z5665 u100 100) u106 106),Z1827,Z1827⟩,⟨(R u120 Z2914 120),(R Z6773 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4120,Z7386,(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5217,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2193,(R (R Z5990 u28 28) u68 68),Z2193,Z2193⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R Z6860 u34 34) u68 68),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4336 u107 107),(R Z7529 u28 28),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1388,(R Z5350 u90 90),Z1388,Z1388⟩,⟨(R (R Z2396 u102 102) u106 106),Z6270,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3449,(R Z6961 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z733 71),(R Z4509 u100 100),Z7624,(R u71 Z733 71)⟩,⟨Z1600,Z5486,Z1600,Z1600⟩,⟨(R (R u50 (R Z2584 u34 34) 50) u58 58),(R Z6602 u34 34),(R (R u50 (R Z2584 u34 34) 50) u58 58),(R (R u50 (R Z2584 u34 34) 50) u58 58)⟩,⟨Z3645,(R Z7099 u34 34),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3878,Z7288,Z194⟩,⟨(R u20 Z983 20),Z4965,(R Z7797 u34 34),(R u20 Z983 20)⟩,⟨(R u38 Z1928 38),(R Z5700 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2947 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z386 u68 68),Z4223,Z7420,(R Z386 u68 68)⟩,⟨Z1184,(R (R Z5249 u100 100) u107 107),Z1184,Z1184⟩,⟨Z2250,Z6050,Z2250,Z2250⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6878 u68 68),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z646,(R Z4375 u100 100),Z7557,Z646⟩,⟨(R Z1471 u30 30),(R (R Z5383 u90 90) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2429,Z6342,Z2429,Z2429⟩,⟨Z3512,Z6986,Z3512,Z3512⟩⟩,⟨⟨(R Z783 u12 12),(R Z4584 u106 106),Z7674,(R Z783 u12 12)⟩,⟨Z1640,(R Z5527 u100 100),Z1640,Z1640⟩,⟨Z2649,Z6674,Z2649,Z2649⟩,⟨Z3707,Z7139,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,Z7185,(R u1 Z12 1)⟩,⟨(R u1 Z821 1),Z4631,Z7718,(R u1 Z821 1)⟩,⟨(R u65 Z1703 65),Z5586,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R Z6740 u34 34) u68 68),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R Z296 u102 102),Z4063,Z7326,(R Z296 u102 102)⟩,⟨Z1076,(R Z5016 u106 106),Z7843,Z1076⟩,⟨(R u71 Z2016 71),(R Z5794 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3030 57),(R Z6820 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4273 u90 90) u106 106),Z7490,(R Z462 u12 12)⟩,⟨(R u121 Z1277 121),Z5296,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2322,Z6150,Z2322,Z2322⟩,⟨Z3353,Z6920,Z3353,Z3353⟩⟩,⟨⟨Z683,(R Z4434 u107 107),(R Z7591 u28 28),Z683⟩,⟨Z1553,Z5429,Z1553,Z1553⟩,⟨(R Z2475 u64 64),Z6426,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3569,Z7026,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3792,Z7222,(R u65 Z29 65)⟩,⟨Z864,Z4703,(R (R Z7744 u28 28) u34 34),Z864⟩,⟨Z1787,(R Z5623 u107 107),Z1787,Z1787⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6759 u68 68),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4091,Z7363,(R u71 Z322 71)⟩,⟨Z1116,(R Z5195 u90 90),Z1116,Z1116⟩,⟨(R u57 Z2086 57),Z5868,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3105,(R (R Z6845 u28 28) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z576 76),(R Z4311 u90 90),Z7516,(R u76 Z576 76)⟩,⟨(R Z1366 u28 28),(R (R Z5331 u90 90) u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2354 62),Z6218,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,Z6939,Z3415,Z3415⟩⟩,⟨⟨Z704,(R Z4483 u100 100),(R Z7610 u34 34),Z704⟩,⟨Z1584,(R Z5465 u106 106),Z1584,Z1584⟩,⟨(R Z2505 u128 128),Z6511,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3610,(R Z7072 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,Z7261,(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R (R Z4943 u90 90) u107 107),(R Z7766 u28 28),(R Z964 u84 84)⟩,⟨Z1837,(R (R Z5672 u100 100) u107 107),Z1837,Z1837⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z6781 u68 68),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4196,Z7399,(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5226 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2200,(R Z6006 u68 68),Z2200,Z2200⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6864 u68 68),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z620,Z4343,Z7537,Z620⟩,⟨Z1392,(R (R Z5355 u90 90) u100 100),Z1392,Z1392⟩,⟨Z2404,Z6279,Z2404,Z2404⟩,⟨Z3455,Z6968,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4554 u106 106) u107 107),Z7637,(R u71 Z742 71)⟩,⟨Z1604,Z5501,Z1604,Z1604⟩,⟨Z2617,(R Z6610 u34 34),Z2617,Z2617⟩,⟨Z3656,Z7103,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R Z7297 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4979 u100 100),(R Z7801 u34 34),(R (R u20 Z994 20) u28 28)⟩,⟨(R (R u38 (R Z1949 u34 34) 38) u54 54),(R (R Z5754 u106 106) u107 107),(R (R u38 (R Z1949 u34 34) 38) u54 54),(R (R u38 (R Z1949 u34 34) 38) u54 54)⟩,⟨(R u121 Z2952 121),(R Z6800 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4228,(R Z7436 u34 34),(R u1 Z398 1)⟩,⟨(R Z1206 u56 56),(R Z5256 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2259,(R Z6070 u34 34),Z2259,Z2259⟩,⟨Z3317,(R Z6882 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z651,(R Z4387 u107 107),Z7563,Z651⟩,⟨Z1481,(R Z5390 u90 90),Z1481,Z1481⟩,⟨Z2437,Z6358,Z2437,Z2437⟩,⟨Z3521,(R Z7001 u34 34),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z790 76),(R Z4591 u107 107),(R Z7690 u28 28),(R u76 Z790 76)⟩,⟨Z1649,(R Z5543 u106 106),Z1649,Z1649⟩,⟨Z2662,Z6710,Z2662,Z2662⟩,⟨Z3713,(R Z7149 u34 34),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,Z7200,(R u1 Z16 1)⟩,⟨(R u1 Z828 1),Z4647,Z7723,(R u1 Z828 1)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5591 u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u117 Z2764 117),(R Z6744 u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4068,Z7334,(R u7 Z304 7)⟩,⟨Z1088,(R Z5024 u107 107),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z5809 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),(R (R Z6829 u28 28) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,(R (R Z4279 u90 90) u107 107),Z7495,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5314 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2330,Z6166,Z2330,Z2330⟩,⟨Z3373,(R Z6924 u34 34),Z3373,Z3373⟩⟩,⟨⟨Z687,Z4443,(R Z7595 u28 28),Z687⟩,⟨Z1559,Z5435,Z1559,Z1559⟩,⟨Z2482,Z6435,Z2482,Z2482⟩,⟨Z3575,Z7036,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,Z7231,(R u65 Z33 65)⟩,⟨(R u50 Z882 50),Z4708,(R Z7749 u28 28),(R u50 Z882 50)⟩,⟨(R Z1814 u100 100),Z5630,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 Z2856 120),(R Z6764 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4096,(R Z7371 u34 34),(R u71 Z327 71)⟩,⟨(R Z1126 u118 118),(R Z5200 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2128 121),(R Z5954 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3118 u128 128),(R Z6849 u68 68),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z584 76),Z4319,Z7521,(R u76 Z584 76)⟩,⟨Z1373,(R Z5338 u90 90),Z1373,Z1373⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6234,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3427,(R Z6949 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),(R Z4488 u100 100),Z7615,(R u7 Z713 7)⟩,⟨Z1589,(R Z5472 u106 106),Z1589,Z1589⟩,⟨(R u57 (R u50 Z2515 50) 57),(R Z6546 u28 28),(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,⟨Z3614,Z7082,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R Z7267 u34 34),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z4950 u90 90),Z7777,Z969⟩,⟨(R Z1842 u34 34),(R (R Z5679 u100 100) u107 107),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u57 Z2939 57),(R Z6787 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4206 u100 100),Z7405,(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),Z5234,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,(R Z6018 u68 68),Z2212,Z2212⟩,⟨(R Z3233 u64 64),(R Z6869 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z625,Z4352,(R Z7544 u34 34),Z625⟩,⟨(R u76 Z1430 76),(R (R Z5362 u90 90) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2411,Z6299,Z2411,Z2411⟩,⟨Z3470,Z6975,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),(R Z4559 u106 106),(R Z7649 u28 28),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5512 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2625,(R Z6619 u34 34),Z2625,Z2625⟩,⟨Z3668,(R Z7120 u34 34),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,Z7301,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1028,Z4986,(R Z7809 u34 34),Z1028⟩,⟨(R u7 Z1986 7),(R Z5761 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z6806 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4248,Z7455,(R u65 Z421 65)⟩,⟨Z1222,(R Z5270 u106 106),Z1222,Z1222⟩,⟨Z2295,Z6086,Z2295,Z2295⟩,⟨Z3321,(R Z6891 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z656,Z4396,Z7572,Z656⟩,⟨(R Z1495 u125 125),(R Z5398 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2449 u107 107),Z6374,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3527,Z7007,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z796 76),(R Z4596 u107 107),(R Z7695 u28 28),(R u76 Z796 76)⟩,⟨(R Z1657 u128 128),(R Z5550 u106 106),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2666,(R Z6719 u68 68),Z2666,Z2666⟩,⟨Z3719,Z7155,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7205 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4656,(R Z7734 u28 28),(R u65 Z845 65)⟩,⟨Z1765,(R (R Z5608 u106 106) u107 107),Z1765,Z1765⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6749 u68 68),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4075 u100 100),Z7340,(R u7 Z309 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5034,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u38 Z2032 38),Z5821,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u121 Z3055 121),(R Z6835 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4285 u90 90),(R Z7502 u28 28),(R Z518 u12 12)⟩,⟨Z1341,(R Z5319 u90 90),Z1341,Z1341⟩,⟨Z2339,Z6182,Z2339,Z2339⟩,⟨Z3382,Z6928,Z3382,Z3382⟩⟩,⟨⟨Z693,Z4463,Z7601,Z693⟩,⟨Z1572,(R (R Z5444 u100 100) u106 106),Z1572,Z1572⟩,⟨Z2489,Z6466,Z2489,Z2489⟩,⟨Z3591,Z7055,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,Z7244,(R u1 Z38 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4921 u90 90),(R Z7754 u28 28),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1823,Z5646,Z1823,Z1823⟩,⟨(R u117 Z2865 117),(R Z6768 u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4114,Z7378,(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z5207 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u58 58),(R Z5970 u68 68),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6856 u34 34) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4331 u106 106),(R Z7525 u28 28),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1379,(R (R Z5343 u90 90) u107 107),Z1379,Z1379⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6247,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R Z4505 u100 100),Z7620,(R u7 Z720 7)⟩,⟨Z1594,(R Z5479 u107 107),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6582,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3619,Z7089,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,Z7281,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z976 20),Z4958,Z7785,(R u20 Z976 20)⟩,⟨(R Z1897 u53 53),(R Z5686 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2943 57),(R Z6791 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4216 u106 106),Z7411,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5240,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,Z6034,Z2244,Z2244⟩,⟨Z3254,(R Z6873 u68 68),Z3254,Z3254⟩⟩,⟨⟨Z632,Z4368,Z7550,Z632⟩,⟨Z1461,(R (R Z5377 u90 90) u106 106),Z1461,Z1461⟩,⟨Z2418,Z6323,Z2418,Z2418⟩,⟨Z3501,Z6980,Z3501,Z3501⟩⟩,⟨⟨Z774,(R Z4570 u106 106),Z7668,Z774⟩,⟨Z1633,(R (R Z5522 u100 100) u106 106),Z1633,Z1633⟩,⟨Z2637,Z6638,Z2637,Z2637⟩,⟨Z3675,(R (R Z7129 u28 28) u34 34),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u38 Z266 38),(R Z3939 u107 107),(R Z7310 u28 28),(R u38 Z266 38)⟩,⟨(R Z1049 u53 53),(R Z4994 u100 100),(R Z7815 u34 34),(R Z1049 u53 53)⟩,⟨(R u7 Z1993 7),(R Z5769 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6810 u34 34) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4256 u90 90),(R Z7466 u34 34),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R Z5277 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2306,Z6110,Z2306,Z2306⟩,⟨Z3326,Z6901,Z3326,Z3326⟩⟩,⟨⟨(R Z675 u30 30),Z4415,(R Z7578 u28 28),(R Z675 u30 30)⟩,⟨(R Z1499 u125 125),(R Z5411 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2453 u107 107),Z6390,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3533,(R Z7014 u34 34),Z3533,Z3533⟩⟩,⟨⟨Z800,(R Z4614 u107 107),(R Z7705 u34 34),Z800⟩,⟨(R u1 Z1678 1),(R Z5557 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2674,(R Z6728 u68 68),Z2674,Z2674⟩,⟨Z3735,Z7163,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,Z7176,(R u1 Z6 1)⟩,⟨Z808,(R Z4620 u107 107),Z7713,Z808⟩,⟨(R u65 Z1698 65),Z5570,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u50 (R u20 Z2682 20) 50),(R Z6735 u68 68),(R u50 (R u20 Z2682 20) 50),(R u50 (R u20 Z2682 20) 50)⟩⟩,⟨⟨Z290,Z4056,Z7320,Z290⟩,⟨(R u117 Z1064 117),(R (R Z5012 u106 106) u107 107),Z7827,(R u117 Z1064 117)⟩,⟨(R u71 Z2010 71),(R Z5788 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),(R Z6815 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z459,(R (R Z4266 u90 90) u100 100),Z7478,Z459⟩,⟨(R u57 Z1253 57),Z5287,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2319,(R Z6138 u34 34),Z2319,Z2319⟩,⟨Z3341,Z6917,Z3341,Z3341⟩⟩,⟨⟨Z680,(R Z4429 u106 106),(R Z7588 u28 28),Z680⟩,⟨(R u126 Z1542 126),(R Z5422 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2461,(R Z6418 u34 34),Z2461,Z2461⟩,⟨Z3564,Z7021,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,Z7218,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4671,(R (R Z7741 u28 28) u34 34),(R u65 Z854 65)⟩,⟨Z1771,(R Z5616 u106 106),Z1771,Z1771⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z6756 u34 34) u68 68),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4086 u107 107),(R Z7356 u28 28),(R u71 Z319 71)⟩,⟨Z1108,Z5056,Z1108,Z1108⟩,⟨(R u120 Z2076 120),Z5845,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6842 u28 28) u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4296 u90 90),Z7513,(R Z545 u107 107)⟩,⟨(R Z1362 u28 28),(R Z5327 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2347 u125 125),(R Z6203 u34 34),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,Z6934,Z3390,Z3390⟩⟩,⟨⟨Z701,(R (R Z4478 u100 100) u107 107),(R Z7607 u34 34),Z701⟩,⟨Z1581,(R Z5452 u100 100),Z1581,Z1581⟩,⟨(R Z2501 u128 128),Z6490,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3606,Z7062,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R Z7255 u28 28),(R u65 Z67 65)⟩,⟨(R u20 Z926 20),(R Z4939 u90 90),(R Z7760 u28 28),(R u20 Z926 20)⟩,⟨Z1828,(R (R Z5667 u100 100) u106 106),Z1828,Z1828⟩,⟨(R u120 Z2923 120),(R Z6774 u68 68),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4191 u90 90),Z7387,(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5221,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R Z5994 u68 68),Z2194,Z2194⟩,⟨(R u126 Z3205 126),(R (R Z6861 u34 34) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4339,(R Z7530 u28 28),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1389,(R Z5351 u90 90),Z1389,Z1389⟩,⟨Z2401,Z6271,Z2401,Z2401⟩,⟨Z3451,(R Z6963 u34 34),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z736 71),(R Z4510 u100 100),Z7627,(R u71 Z736 71)⟩,⟨Z1601,Z5487,Z1601,Z1601⟩,⟨(R (R (R u50 (R Z2585 u34 34) 50) u54 54) u58 58),(R Z6603 u34 34),(R (R (R u50 (R Z2585 u34 34) 50) u54 54) u58 58),(R (R (R u50 (R Z2585 u34 34) 50) u54 54) u58 58)⟩,⟨Z3647,Z7100,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3879,Z7290,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z986 20),(R Z4967 u100 100),(R Z7798 u34 34),(R u20 Z986 20)⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u54 54),(R Z5701 u100 100),(R (R u38 (R Z1945 u34 34) 38) u54 54),(R (R u38 (R Z1945 u34 34) 38) u54 54)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6797 u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z387,Z4224,Z7421,Z387⟩,⟨(R u20 Z1193 20),(R Z5250 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2253,Z6051,Z2253,Z2253⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6879 u68 68),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z647,(R Z4376 u100 100),Z7559,Z647⟩,⟨(R Z1472 u30 30),(R (R Z5385 u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2430,Z6346,Z2430,Z2430⟩,⟨Z3515,Z6988,Z3515,Z3515⟩⟩,⟨⟨(R u76 Z785 76),(R Z4587 u106 106),Z7676,(R u76 Z785 76)⟩,⟨Z1643,(R Z5530 u100 100),Z1643,Z1643⟩,⟨Z2658,Z6682,Z2658,Z2658⟩,⟨Z3708,(R Z7145 u34 34),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,Z7189,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4643,Z7719,(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R (R Z5588 u100 100) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2757 117),(R Z6741 u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z297 u102 102),Z4064,Z7329,(R Z297 u102 102)⟩,⟨Z1077,(R Z5019 u106 106),Z7844,Z1077⟩,⟨(R u71 Z2018 71),(R Z5795 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),(R (R Z6821 u34 34) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4275 u90 90) u106 106),(R Z7491 u28 28),(R u76 Z467 76)⟩,⟨(R u121 Z1279 121),Z5305,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,Z6154,Z2323,Z2323⟩,⟨Z3355,Z6921,Z3355,Z3355⟩⟩,⟨⟨Z684,(R Z4435 u107 107),(R Z7592 u28 28),Z684⟩,⟨Z1554,(R Z5431 u100 100),Z1554,Z1554⟩,⟨(R Z2477 u64 64),Z6427,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3570,Z7031,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,Z7223,(R u65 Z30 65)⟩,⟨(R u20 Z875 20),Z4704,(R (R Z7745 u28 28) u34 34),(R u20 Z875 20)⟩,⟨Z1790,(R Z5624 u107 107),Z1790,Z1790⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6760 u68 68),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4092,Z7364,(R u71 Z324 71)⟩,⟨Z1119,(R (R Z5196 u90 90) u100 100),Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z5895,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3106,(R (R Z6846 u28 28) u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z578 76),(R Z4312 u90 90),Z7517,(R u76 Z578 76)⟩,⟨Z1368,(R Z5332 u90 90),Z1368,Z1368⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6222,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3422,Z6940,Z3422,Z3422⟩⟩,⟨⟨Z705,(R Z4484 u100 100),Z7612,Z705⟩,⟨Z1585,(R Z5466 u106 106),Z1585,Z1585⟩,⟨(R Z2506 u128 128),(R (R Z6538 u28 28) u34 34),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3611,Z7073,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,Z7262,(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R Z4944 u90 90),(R Z7769 u34 34),(R Z966 u84 84)⟩,⟨Z1838,(R (R Z5673 u100 100) u107 107),Z1838,Z1838⟩,⟨(R (R u120 Z2929 120) u128 128),(R Z6782 u68 68),(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4199,Z7400,(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z5227,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,(R Z6007 u68 68),Z2204,Z2204⟩,⟨Z3211,(R Z6865 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z621,Z4344,(R Z7539 u34 34),Z621⟩,⟨Z1393,(R (R Z5356 u90 90) u100 100),Z1393,Z1393⟩,⟨Z2407,Z6286,Z2407,Z2407⟩,⟨Z3456,Z6969,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4555 u106 106) u107 107),Z7639,(R u71 Z745 71)⟩,⟨Z1605,Z5502,Z1605,Z1605⟩,⟨Z2619,(R Z6614 u34 34),Z2619,Z2619⟩,⟨Z3658,Z7104,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,Z7298,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4981 u106 106),(R Z7802 u34 34),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u54 54),(R (R Z5756 u106 106) u107 107),(R (R u38 (R Z1950 u34 34) 38) u54 54),(R (R u38 (R Z1950 u34 34) 38) u54 54)⟩,⟨(R u121 Z2953 121),(R Z6801 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4235,Z7438,(R u1 Z405 1)⟩,⟨Z1210,(R Z5257 u100 100),Z1210,Z1210⟩,⟨(R Z2267 u12 12),(R Z6071 u34 34),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨Z652,(R Z4388 u107 107),Z7567,Z652⟩,⟨Z1484,(R Z5392 u90 90),Z1484,Z1484⟩,⟨Z2441,(R Z6362 u28 28),Z2441,Z2441⟩,⟨Z3522,Z7002,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z791 76),(R Z4592 u107 107),(R Z7691 u28 28),(R u76 Z791 76)⟩,⟨(R Z1654 u128 128),(R Z5544 u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2663,(R Z6714 u68 68),Z2663,Z2663⟩,⟨Z3715,(R Z7150 u34 34),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,Z7202,(R u1 Z18 1)⟩,⟨(R u1 Z830 1),Z4648,Z7724,(R u1 Z830 1)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5593 u100 100),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6745 u68 68),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4071,Z7336,(R u7 Z305 7)⟩,⟨(R Z1097 u30 30),(R Z5027 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5810 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3045 121),(R (R Z6831 u34 34) u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z512,(R (R Z4280 u90 90) u107 107),Z7497,Z512⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5315 u90 90) u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6170,Z2332,Z2332⟩,⟨Z3375,Z6925,Z3375,Z3375⟩⟩,⟨⟨Z689,Z4450,(R Z7597 u34 34),Z689⟩,⟨Z1560,Z5438,Z1560,Z1560⟩,⟨Z2484,Z6442,Z2484,Z2484⟩,⟨Z3577,Z7039,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,Z7232,(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4730,(R Z7750 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5633,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 Z2859 120),(R Z6765 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4102,(R Z7372 u34 34),(R u71 Z328 71)⟩,⟨(R Z1127 u118 118),(R Z5201 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5958 u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R Z3119 u128 128),(R Z6850 u68 68),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4322 u100 100),(R Z7522 u28 28),(R u76 Z585 76)⟩,⟨Z1375,(R Z5339 u90 90),Z1375,Z1375⟩,⟨(R u62 Z2364 62),Z6238,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3428,Z6950,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),(R Z4493 u100 100),Z7616,(R u7 Z714 7)⟩,⟨Z1590,(R Z5473 u107 107),Z1590,Z1590⟩,⟨(R u57 (R u50 Z2516 50) 57),(R Z6550 u28 28),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,⟨Z3615,Z7084,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,Z7273,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z971 20),(R Z4954 u100 100),Z7778,(R u20 Z971 20)⟩,⟨Z1843,(R Z5680 u100 100),Z1843,Z1843⟩,⟨(R u57 Z2940 57),(R Z6788 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4207 u100 100),Z7407,(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5237 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,(R Z6022 u68 68),Z2213,Z2213⟩,⟨(R Z3234 u64 64),(R Z6870 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z628,Z4363,(R Z7545 u34 34),Z628⟩,⟨(R u76 Z1439 76),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2412,Z6302,Z2412,Z2412⟩,⟨Z3471,Z6976,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),(R Z4560 u106 106),Z7654,(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5513,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z6622 u34 34),Z2632,Z2632⟩,⟨Z3670,Z7121,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z247,Z3899,Z7307,Z247⟩,⟨Z1044,Z4989,(R Z7810 u34 34),Z1044⟩,⟨(R u7 Z1987 7),(R Z5763 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z6807 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4251,Z7457,(R u65 Z422 65)⟩,⟨(R u120 Z1223 120),(R Z5272 u106 106),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2297,Z6094,Z2297,Z2297⟩,⟨Z3322,Z6892,Z3322,Z3322⟩⟩,⟨⟨Z657,Z4402,Z7573,Z657⟩,⟨(R Z1496 u125 125),(R Z5401 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2450 u107 107),Z6378,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3528,(R Z7009 u34 34),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z797 76),(R Z4602 u107 107),(R Z7696 u28 28),(R u76 Z797 76)⟩,⟨(R Z1658 u128 128),(R Z5551 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u50 Z2668 50),(R Z6722 u68 68),(R u50 Z2668 50),(R u50 Z2668 50)⟩,⟨Z3722,Z7156,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7206,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4666,(R Z7735 u28 28),(R u65 Z847 65)⟩,⟨Z1766,(R Z5609 u106 106),Z1766,Z1766⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6750 u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4076 u100 100),Z7342,(R u7 Z314 7)⟩,⟨Z1103,Z5037,Z1103,Z1103⟩,⟨Z2035,Z5822,Z2035,Z2035⟩,⟨(R u121 Z3057 121),(R Z6837 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z519,(R Z4287 u90 90),Z7503,Z519⟩,⟨Z1353,(R Z5320 u90 90),Z1353,Z1353⟩,⟨(R Z2342 u125 125),Z6186,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,Z6929,Z3384,Z3384⟩⟩,⟨⟨Z695,Z4464,Z7602,Z695⟩,⟨Z1574,(R (R Z5445 u100 100) u107 107),Z1574,Z1574⟩,⟨Z2491,Z6470,Z2491,Z2491⟩,⟨Z3593,Z7056,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,Z7245,(R u1 Z40 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4925 u100 100),(R Z7756 u28 28),(R (R Z915 u90 90) u114 114)⟩,⟨Z1824,Z5652,Z1824,Z1824⟩,⟨Z2869,(R (R Z6769 u28 28) u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z332 71),Z4115,Z7379,(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5209,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2160 u34 34) u58 58),(R Z5974 u68 68),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6857 u34 34) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4332 u106 106),(R Z7526 u28 28),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1381,(R Z5344 u90 90),Z1381,Z1381⟩,⟨(R u126 Z2377 126),(R Z6254 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,Z6955,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R Z4506 u100 100),Z7621,(R u7 Z722 7)⟩,⟨Z1595,(R Z5480 u107 107),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6586,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,Z7090,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,Z7282,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z977 20),Z4959,Z7786,(R u20 Z977 20)⟩,⟨(R u117 Z1911 117),(R Z5688 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2944 57),(R Z6793 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4219 u107 107),Z7412,(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5242,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,Z6038,Z2245,Z2245⟩,⟨Z3255,(R Z6874 u68 68),Z3255,Z3255⟩⟩,⟨⟨Z635,Z4371,Z7552,Z635⟩,⟨Z1464,(R (R Z5380 u90 90) u106 106),Z1464,Z1464⟩,⟨Z2423,Z6326,Z2423,Z2423⟩,⟨Z3503,Z6983,Z3503,Z3503⟩⟩,⟨⟨Z778,(R Z4571 u106 106),Z7671,Z778⟩,⟨Z1634,(R (R Z5523 u100 100) u107 107),Z1634,Z1634⟩,⟨Z2640,Z6646,Z2640,Z2640⟩,⟨Z3677,(R Z7131 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z3947,Z7311,(R u38 Z267 38)⟩,⟨Z1051,(R Z4995 u100 100),Z7823,Z1051⟩,⟨(R u7 Z1995 7),(R Z5772 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6811 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z436,(R Z4259 u90 90),Z7471,Z436⟩,⟨Z1235,(R Z5278 u107 107),Z1235,Z1235⟩,⟨Z2308,Z6114,Z2308,Z2308⟩,⟨Z3328,Z6905,Z3328,Z3328⟩⟩,⟨⟨(R Z676 u30 30),Z4416,Z7581,(R Z676 u30 30)⟩,⟨(R u126 Z1530 126),(R Z5417 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,Z6394,Z2454,Z2454⟩,⟨Z3534,Z7016,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z801 76),(R Z4615 u107 107),(R Z7706 u34 34),(R u76 Z801 76)⟩,⟨(R u65 Z1689 65),(R Z5558 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2675 20),(R Z6729 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3737,Z7167,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7179,(R u1 Z7 1)⟩,⟨Z811,Z4623,Z7714,Z811⟩,⟨(R u65 Z1700 65),Z5579,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u20 Z2686 20),(R Z6737 u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z294,(R Z4059 u90 90),Z7323,Z294⟩,⟨(R u117 Z1067 117),(R Z5013 u106 106),Z7828,(R u117 Z1067 117)⟩,⟨(R u71 Z2012 71),(R Z5789 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z6816 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z460,(R (R Z4267 u90 90) u100 100),Z7484,Z460⟩,⟨(R u57 Z1254 57),Z5290,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2320,(R Z6139 u34 34),Z2320,Z2320⟩,⟨Z3351,Z6918,Z3351,Z3351⟩⟩,⟨⟨Z681,(R Z4431 u106 106),(R (R Z7589 u28 28) u34 34),Z681⟩,⟨(R u126 Z1546 126),Z5423,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,(R Z6419 u34 34),Z2463,Z2463⟩,⟨Z3566,Z7022,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,Z7220,(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4672,(R (R Z7742 u28 28) u34 34),(R u65 Z856 65)⟩,⟨Z1773,(R Z5617 u107 107),Z1773,Z1773⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6757 u68 68),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4087 u107 107),(R Z7357 u28 28),(R u71 Z320 71)⟩,⟨Z1113,(R Z5193 u90 90),Z1113,Z1113⟩,⟨(R (R Z2078 u100 100) u102 102),Z5846,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6843 u28 28) u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4307 u90 90),(R Z7514 u34 34),(R u76 Z573 76)⟩,⟨(R Z1363 u28 28),(R (R Z5328 u90 90) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2348,Z6206,Z2348,Z2348⟩,⟨Z3412,Z6937,Z3412,Z3412⟩⟩,⟨⟨Z702,(R (R Z4480 u100 100) u107 107),(R Z7608 u34 34),Z702⟩,⟨Z1582,(R Z5453 u100 100),Z1582,Z1582⟩,⟨(R Z2503 u128 128),(R Z6502 u34 34),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3608,Z7069,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z7258,(R u65 Z68 65)⟩,⟨Z943,(R (R Z4940 u90 90) u100 100),(R Z7763 u28 28),Z943⟩,⟨Z1835,(R (R Z5670 u100 100) u106 106),Z1835,Z1835⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),(R Z6779 u68 68),(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4192 u90 90),Z7393,(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5223 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R (R Z5998 u34 34) u68 68),Z2196,Z2196⟩,⟨(R u126 Z3206 126),(R (R Z6862 u34 34) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,Z4340,Z7533,Z599⟩,⟨Z1390,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1390,Z1390⟩,⟨Z2402,Z6274,Z2402,Z2402⟩,⟨Z3452,Z6964,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z739 71),(R Z4511 u100 100),Z7628,(R u71 Z739 71)⟩,⟨Z1602,Z5489,Z1602,Z1602⟩,⟨(R (R (R u50 (R Z2586 u34 34) 50) u54 54) u58 58),(R Z6606 u34 34),(R (R (R u50 (R Z2586 u34 34) 50) u54 54) u58 58),(R (R (R u50 (R Z2586 u34 34) 50) u54 54) u58 58)⟩,⟨Z3651,Z7101,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,Z7294,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z989 20),Z4974,(R Z7799 u34 34),(R u20 Z989 20)⟩,⟨(R u38 (R Z1946 u34 34) 38),(R Z5707 u100 100),(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R u121 Z2949 121),(R (R Z6798 u34 34) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4226,(R Z7424 u28 28),(R u1 Z389 1)⟩,⟨Z1196,(R Z5251 u100 100),Z1196,Z1196⟩,⟨Z2254,Z6054,Z2254,Z2254⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6880 u68 68),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z649,(R Z4383 u106 106),Z7561,Z649⟩,⟨Z1475,(R (R Z5388 u90 90) u107 107),Z1475,Z1475⟩,⟨Z2431,Z6347,Z2431,Z2431⟩,⟨Z3517,(R (R Z6993 u28 28) u34 34),Z3517,Z3517⟩⟩,⟨⟨Z787,(R Z4588 u106 106),(R Z7688 u28 28),Z787⟩,⟨Z1644,(R Z5531 u100 100),Z1644,Z1644⟩,⟨Z2660,Z6686,Z2660,Z2660⟩,⟨Z3710,(R Z7147 u34 34),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,Z7191,(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z4644,Z7721,(R u1 Z825 1)⟩,⟨(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R Z5589 u100 100) u107 107),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114)⟩,⟨(R u117 Z2758 117),(R Z6742 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z298 u102 102),Z4066,Z7332,(R Z298 u102 102)⟩,⟨Z1079,(R Z5021 u107 107),Z7849,Z1079⟩,⟨(R u71 Z2019 71),(R Z5797 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),(R Z6823 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4276 u90 90) u106 106),(R Z7493 u34 34),(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),Z5312,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,Z6155,Z2325,Z2325⟩,⟨Z3359,(R Z6922 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z685,Z4439,(R Z7593 u28 28),Z685⟩,⟨Z1557,(R Z5433 u106 106),Z1557,Z1557⟩,⟨(R Z2478 u64 64),Z6430,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3572,Z7032,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,Z7224,(R u65 Z31 65)⟩,⟨(R u50 (R u20 Z877 20) 50),Z4706,(R (R Z7746 u28 28) u34 34),(R u50 (R u20 Z877 20) 50)⟩,⟨Z1791,Z5625,Z1791,Z1791⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6761 u68 68),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4094,Z7367,(R u71 Z325 71)⟩,⟨(R Z1124 u118 118),(R (R Z5198 u90 90) u106 106),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2095 57),Z5899,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3107,(R (R Z6847 u28 28) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z579 76),Z4315,Z7518,(R u76 Z579 76)⟩,⟨Z1369,(R Z5333 u90 90),Z1369,Z1369⟩,⟨(R u62 Z2358 62),Z6226,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3424,Z6943,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),(R Z4486 u100 100),Z7613,(R u7 Z707 7)⟩,⟨Z1586,(R Z5468 u106 106),Z1586,Z1586⟩,⟨Z2507,(R (R Z6539 u28 28) u34 34),Z2507,Z2507⟩,⟨Z3612,(R Z7074 u34 34),Z3612,Z3612⟩⟩⟩,⟨⟨⟨Z88,Z3862,Z7263,Z88⟩,⟨(R Z967 u84 84),(R Z4945 u90 90),(R Z7772 u34 34),(R Z967 u84 84)⟩,⟨(R Z1839 u34 34),(R (R Z5675 u100 100) u107 107),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R Z6785 u34 34) u68 68),(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4200,(R Z7401 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z5230,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z6010 u68 68),Z2207,Z2207⟩,⟨Z3231,(R Z6866 u68 68),Z3231,Z3231⟩⟩,⟨⟨Z623,Z4350,(R Z7541 u34 34),Z623⟩,⟨(R u76 Z1426 76),(R (R Z5358 u90 90) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2408,Z6294,Z2408,Z2408⟩,⟨Z3458,(R Z6972 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4556 u106 106) u107 107),(R Z7646 u28 28),(R u71 Z746 71)⟩,⟨Z1606,(R Z5509 u100 100),Z1606,Z1606⟩,⟨Z2620,(R Z6615 u34 34),Z2620,Z2620⟩,⟨Z3665,Z7105,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3884,(R Z7299 u34 34),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R Z4982 u107 107),(R Z7806 u34 34),Z1023⟩,⟨Z1977,(R (R Z5759 u106 106) u107 107),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z6802 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4236,(R (R Z7445 u28 28) u34 34),(R u65 Z415 65)⟩,⟨(R u120 Z1212 120),(R (R Z5268 u106 106) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u76 Z2287 76),Z6074,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨Z653,Z4391,(R Z7568 u28 28),Z653⟩,⟨Z1487,(R Z5395 u90 90),Z1487,Z1487⟩,⟨Z2443,(R Z6363 u28 28),Z2443,Z2443⟩,⟨Z3524,Z7003,Z3524,Z3524⟩⟩,⟨⟨Z794,(R Z4594 u107 107),(R Z7692 u28 28),Z794⟩,⟨(R Z1655 u128 128),(R Z5546 u106 106),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2664,(R Z6715 u68 68),Z2664,Z2664⟩,⟨Z3716,Z7153,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,Z7203,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z4654,Z7727,(R u65 Z840 65)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5596 u100 100),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6746 u68 68),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4072,Z7337,(R u7 Z306 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5029,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,(R Z5816 u107 107),Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R Z6832 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4283 u90 90),Z7499,(R Z514 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5317 u90 90) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,Z6174,Z2334,Z2334⟩,⟨Z3376,Z6926,Z3376,Z3376⟩⟩,⟨⟨Z690,Z4451,Z7598,Z690⟩,⟨Z1562,Z5441,Z1562,Z1562⟩,⟨Z2485,Z6446,Z2485,Z2485⟩,⟨Z3579,Z7047,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7240 u34 34),(R u1 Z36 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4731,(R Z7751 u28 28),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5636,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u120 Z2860 120),(R Z6766 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4103,(R Z7375 u34 34),(R u71 Z329 71)⟩,⟨(R Z1128 u118 118),(R Z5203 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2149,(R Z5962 u68 68),Z2149,Z2149⟩,⟨(R Z3120 u128 128),(R Z6852 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4324 u100 100),(R (R Z7523 u28 28) u34 34),(R u76 Z588 76)⟩,⟨Z1376,(R (R Z5340 u90 90) u100 100),Z1376,Z1376⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6242,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3430,(R Z6951 u34 34),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),(R Z4494 u100 100),Z7618,(R u7 Z716 7)⟩,⟨Z1591,(R Z5474 u107 107),Z1591,Z1591⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6562 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3616,(R Z7085 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,Z7275,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z973 20),(R Z4956 u106 106),Z7779,(R u20 Z973 20)⟩,⟨Z1871,(R Z5682 u100 100),Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z6789 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4208 u100 100),Z7408,(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5238 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,(R Z6026 u68 68),Z2242,Z2242⟩,⟨(R Z3235 u64 64),(R Z6871 u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z629,Z4364,Z7547,Z629⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5374 u90 90) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2413,Z6314,Z2413,Z2413⟩,⟨Z3472,Z6978,Z3472,Z3472⟩⟩,⟨⟨Z758,(R Z4562 u106 106),(R Z7661 u34 34),Z758⟩,⟨(R (R Z1630 u30 30) u64 64),Z5516,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2634,(R Z6626 u34 34),Z2634,Z2634⟩,⟨Z3672,Z7122,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z261,Z3914,Z7308,Z261⟩,⟨(R Z1046 u53 53),(R (R Z4992 u100 100) u106 106),(R Z7812 u34 34),(R Z1046 u53 53)⟩,⟨(R u7 Z1990 7),(R Z5766 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4254 u90 90),(R Z7461 u34 34),(R u65 Z424 65)⟩,⟨(R u120 Z1224 120),(R Z5275 u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2299,Z6102,Z2299,Z2299⟩,⟨Z3323,(R Z6893 u34 34),Z3323,Z3323⟩⟩,⟨⟨Z663,Z4403,Z7575,Z663⟩,⟨(R Z1497 u125 125),(R Z5402 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2451,Z6382,Z2451,Z2451⟩,⟨Z3530,(R Z7011 u34 34),Z3530,Z3530⟩⟩,⟨⟨Z798,(R Z4603 u107 107),Z7699,Z798⟩,⟨Z1659,(R Z5552 u107 107),Z1659,Z1659⟩,⟨(R u50 Z2669 50),(R (R Z6723 u34 34) u68 68),(R u50 Z2669 50),(R u50 Z2669 50)⟩,⟨Z3727,Z7158,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R Z7207 u34 34),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4667,(R Z7737 u28 28),(R u65 Z849 65)⟩,⟨Z1767,(R Z5610 u106 106),Z1767,Z1767⟩,⟨Z2825,(R Z6751 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),(R Z4082 u106 106),Z7347,(R u7 Z315 7)⟩,⟨Z1104,Z5040,Z1104,Z1104⟩,⟨(R u38 Z2041 38),Z5830,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z3059 121),(R (R Z6839 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4288 u90 90),Z7506,(R u76 Z520 76)⟩,⟨Z1355,(R Z5322 u90 90),Z1355,Z1355⟩,⟨(R Z2344 u125 125),Z6190,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,Z6931,Z3385,Z3385⟩⟩,⟨⟨Z696,Z4467,Z7603,Z696⟩,⟨Z1577,(R Z5446 u100 100),Z1577,Z1577⟩,⟨Z2493,Z6474,Z2493,Z2493⟩,⟨Z3594,(R Z7058 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3839,(R Z7250 u28 28),(R u1 Z41 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4935,(R Z7757 u28 28),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1825,(R (R (R Z5663 u100 100) u106 106) u107 107),Z1825,Z1825⟩,⟨(R u120 Z2910 120),(R Z6770 u68 68),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4116,Z7383,(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z5212 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u34 34) u58 58),(R Z5978 u68 68),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6858 u34 34) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4334 u107 107),(R Z7527 u28 28),(R u76 Z595 76)⟩,⟨Z1384,(R Z5345 u90 90),Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z6258,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,Z6956,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),(R Z4507 u100 100),Z7622,(R u7 Z723 7)⟩,⟨Z1597,Z5481,Z1597,Z1597⟩,⟨(R (R (R u50 (R Z2581 u34 34) 50) u54 54) u58 58),Z6587,(R (R (R u50 (R Z2581 u34 34) 50) u54 54) u58 58),(R (R (R u50 (R Z2581 u34 34) 50) u54 54) u58 58)⟩,⟨Z3642,Z7095,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3876,Z7283,(R u20 Z160 20)⟩,⟨(R u20 Z980 20),Z4961,Z7791,(R u20 Z980 20)⟩,⟨(R u117 Z1914 117),(R Z5691 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2945 57),(R Z6794 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4220 u107 107),(R Z7415 u34 34),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z5245,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,Z6042,Z2247,Z2247⟩,⟨Z3256,(R Z6875 u68 68),Z3256,Z3256⟩⟩,⟨⟨Z641,Z4372,Z7555,Z641⟩,⟨(R Z1469 u30 30),(R (R Z5381 u90 90) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2426,Z6330,Z2426,Z2426⟩,⟨Z3505,(R Z6984 u34 34),Z3505,Z3505⟩⟩,⟨⟨(R Z779 u12 12),(R Z4582 u106 106),Z7672,(R Z779 u12 12)⟩,⟨Z1637,(R Z5524 u100 100),Z1637,Z1637⟩,⟨Z2645,Z6650,Z2645,Z2645⟩,⟨Z3679,(R Z7132 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z268,Z3955,(R Z7312 u34 34),Z268⟩,⟨(R u117 Z1053 117),(R Z4997 u100 100),Z7824,(R u117 Z1053 117)⟩,⟨(R u7 Z1996 7),(R Z5773 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z6812 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4260 u90 90),Z7474,Z440⟩,⟨(R u57 Z1239 57),(R Z5280 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z6118,Z2310,Z2310⟩,⟨Z3333,(R Z6909 u34 34),Z3333,Z3333⟩⟩,⟨⟨(R Z677 u30 30),Z4419,Z7582,(R Z677 u30 30)⟩,⟨(R u126 Z1535 126),Z5418,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2455,Z6402,Z2455,Z2455⟩,⟨Z3546,Z7017,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z802 76),(R Z4616 u107 107),(R Z7708 u34 34),(R u76 Z802 76)⟩,⟨(R u65 Z1692 65),Z5561,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2676 20),(R Z6731 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3738,Z7168,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36376 ok36376)
