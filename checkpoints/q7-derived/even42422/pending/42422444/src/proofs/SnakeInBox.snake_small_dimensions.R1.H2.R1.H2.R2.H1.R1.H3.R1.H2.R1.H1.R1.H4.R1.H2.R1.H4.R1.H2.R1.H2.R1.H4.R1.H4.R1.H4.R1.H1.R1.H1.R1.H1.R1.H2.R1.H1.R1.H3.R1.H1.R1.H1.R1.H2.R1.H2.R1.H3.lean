import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s39266 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 114361557975062) (lf 90117)) (node (lf 15436406946) (lf 8412535038512355262492) (lf 15436406946) (lf 15436406946)) (node (lf 59928551710733) (lf 954868679756480570) (lf 59928551710733) (lf 59928551710733)) (node (lf 974931) (lf 138001460477974) (lf 974931) (lf 974931))) (node (node (lf 95118293082253) (lf 864791188308672523) (lf 7453340380972290916390) (lf 95118293082253)) (node (lf 4228243499) (lf 139648446742556) (lf 4228243499) (lf 4228243499)) (node (lf 51132995624981) (lf 9150593972437638709312) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826975096895) (lf 1103492971191943216) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5704425477) (lf 17046683659) (lf 5704425477) (lf 5704425477)) (node (lf 12684992669) (lf 1117012562409111592) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701855) (lf 1117004865827848268) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326235) (lf 1044925280483049480) (lf 3326235) (lf 3326235))) (node (node (lf 4228112407) (lf 954875276826345496) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 9371954890327439704108) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257831) (lf 137998104625160) (lf 15638257831) (lf 15638257831)) (node (lf 3391821) (lf 828759097855049740) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335435) (lf 116557561364504) (lf 7453250302382673575962) (lf 1335435)) (node (lf 10920940892388331913224) (lf 7527136358968959959068) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 121509793800333) (lf 1117004865827602490) (lf 121509793800333) (lf 121509793800333)) (node (lf 2040053) (lf 1130517866014703642) (lf 2040053) (lf 2040053))) (node (node (lf 253963) (lf 1138746) (lf 7453367404769078444074) (lf 253963)) (node (lf 12886352016) (lf 900819985864507432) (lf 12886352016) (lf 12886352016)) (node (lf 2040033) (lf 112163608428616) (lf 2040033) (lf 2040033)) (node (lf 1157564758855778496) (lf 1130511271360757822) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 13745439023113) (lf 1116978477548142616) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117047) (lf 136347495776296) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181475939) (lf 9371972926716181774420) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 107764488110088) (lf 3457321) (lf 3457321))) (node (node (lf 10625756948515482959888) (lf 14630469656) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 8412670172896167501956) (lf 1026920777309962294) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136904835916005) (lf 138001863180296) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440987) (lf 909808493555531796) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 10470121500) (lf 8560036937906308562980) (lf 10000375941)) (node (lf 59926672416811) (lf 112160655638556) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712335) (lf 1144037459110920250) (lf 1712335) (lf 1712335)) (node (lf 17249018041) (lf 1044925281758674980) (lf 17249018041) (lf 17249018041))) (node (node (lf 1140957193) (lf 1008918476045942860) (lf 104465953439806) (lf 1140957193)) (node (lf 1499191) (lf 7114014760) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 9371972920119112007752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 1103509466014089296) (lf 3383707) (lf 3383707))) (node (node (lf 711654513434574986) (lf 100059450884120) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115557171377) (lf 1008900880973905964) (lf 106115557171377) (lf 106115557171377)) (node (lf 55531981545509) (lf 1035947768177016922) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424565) (lf 5682263784414951669772) (lf 3424565) (lf 3424565))) (node (node (lf 15235080355) (lf 139646433312792) (lf 15235080355) (lf 15235080355)) (node (lf 1712329) (lf 8043699250522946633782) (lf 1712329) (lf 1712329)) (node (lf 58830516477995) (lf 1130496974353940492) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 828755799856988180) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605869320014209030) (lf 139646432772107) (lf 7453340379872779288612) (lf 79791760605869320014209030)) (node (lf 97318390243469) (lf 9371927859933582409756) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 8265060184905422045248) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056413) (lf 1130500274902138922) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 14630871130) (lf 7674755366246876266558) (lf 1812111379)) (node (lf 136902151184567) (lf 981896874993221672) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820749) (lf 981896876067078220) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 738671705165299720) (lf 3260687) (lf 3260687))) (node (node (lf 103914386137229) (lf 139646432919576) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 8412634126500250615852) (lf 1663171) (lf 1663171)) (node (lf 128108474179749) (lf 136354475212896) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244351) (lf 936825693675896844) (lf 3244351) (lf 3244351))) (node (node (lf 125355399856260) (lf 774704901707366428) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 1008906379203444790) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 134702523645972) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 7674755343157132083220) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548871) (lf 3539327) (lf 104459913379862) (lf 548871)) (node (lf 26940786663461) (lf 9371765730346996776988) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947084) (lf 12885426234) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007667) (lf 16845094934) (lf 1007667) (lf 1007667))) (node (node (lf 112710479093893) (lf 981884783653765174) (lf 8560199068592405823526) (lf 112710479093893)) (node (lf 7449600047) (lf 864785690750451752) (lf 7449600047) (lf 7449600047)) (node (lf 1531274456545771540) (lf 9371972915721065496640) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 14093884496544902398014) (lf 138000521216048) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85771907383428) (lf 819740897712504856) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956091) (lf 15033172008) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424664121374) (lf 8265123246295321624660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 909818389160312840) (lf 3211553) (lf 3211553))) (node (node (lf 12751986842) (lf 13690830872) (lf 12751986842) (lf 12751986842)) (node (lf 125908377215173) (lf 9371972904725949218860) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071984270166999206) (lf 134701180551176) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211601) (lf 882806691430170636) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597603) (lf 1138712) (lf 909828290133966874) (lf 1597603)) (node (lf 58827831894059) (lf 864776897476165660) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707800064226900869260) (lf 116555346772026) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147495) (lf 1130494776941264932) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 1008911876090232839) (lf 8560226092389193351210) (lf 385055)) (node (lf 483379) (lf 1026920777309929512) (lf 483379) (lf 483379)) (node (lf 136354475966664) (lf 8265096218100487585864) (lf 136354475966664) (lf 136354475966664)) (node (lf 3219847) (lf 138001460740158) (lf 3219847) (lf 3219847))) (node (node (lf 32437539397651) (lf 116553870016536) (lf 32437539397651) (lf 32437539397651)) (node (lf 139650863194294) (lf 1144050653250650152) (lf 139650863194294) (lf 139650863194294)) (node (lf 6913024035) (lf 1144030862041235540) (lf 6913024035) (lf 6913024035)) (node (lf 3244331) (lf 127555697704968) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 123152416636952) (lf 2617548835) (lf 2617548835)) (node (lf 1892547) (lf 1144014369366425654) (lf 1892547) (lf 1892547)) (node (lf 1117020816129425608) (lf 138002668584968) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162463) (lf 7453178241490100633620) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221666949) (lf 94567328481320) (lf 7674611236765148987428) (lf 13221666949)) (node (lf 26941055082509) (lf 8265096193911231774748) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958095) (lf 15435874362) (lf 1958095) (lf 1958095)) (node (lf 1040507) (lf 1130500274633703462) (lf 1040507) (lf 1040507))) (node (node (lf 139273) (lf 13691347020) (lf 1044942878038360132) (lf 139273)) (node (lf 11437512784544503578662) (lf 900825483422728232) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 137453719216330) (lf 136352864600136) (lf 137453719216330) (lf 137453719216330)) (node (lf 3260681) (lf 138004682096734) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 1026920777309929496) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 1144008871808286764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13134568226422340206660) (lf 1144034160576118874) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3359031) (lf 6493920523659648335884) (lf 3359031) (lf 3359031))) (node (node (lf 2751766563) (lf 774704900767809564) (lf 2751766563) (lf 2751766563)) (node (lf 128107132035269) (lf 9150503894947532996662) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288167125515646877738) (lf 1130507969470382092) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359083) (lf 8560081965106489327636) (lf 3359083) (lf 3359083)))) (node (node (node (lf 352267) (lf 918828891312324652) (lf 828755801064947750) (lf 352267)) (node (lf 130303739076749) (lf 9150593952646429409308) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 8265096213702441074752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105565) (lf 909820591472197674) (lf 2105565) (lf 2105565))) (node (node (lf 5570256915) (lf 15033524320) (lf 8560226109981379395658) (lf 5570256915)) (node (lf 16644513974) (lf 1117004865827602472) (lf 16644513974) (lf 16644513974)) (node (lf 15101305051) (lf 8412724216084984234060) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 855765297221763080) (lf 3227925) (lf 3227925))) (node (node (lf 990895282651873428) (lf 105560230330392) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734143692867) (lf 9371864818334892130348) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003074083391570215076) (lf 1144039658134257764) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375425) (lf 7453178237092054122508) (lf 3375425) (lf 3375425))) (node (node (lf 30239321546787) (lf 8264916049926136627228) (lf 30239321546787) (lf 30239321546787)) (node (lf 8043708269824413548682) (lf 1026920777712959542) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291535) (lf 1130517865612050452) (lf 69826438291535) (lf 69826438291535)) (node (lf 3473785) (lf 855768595756695574) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 2684551179) (lf 936859778536783894) (lf 548883)) (node (lf 57727649128487) (lf 954848888547131420) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 109958276907066) (lf 114912724082829) (lf 114912724082829)) (node (lf 13651140118577370775602) (lf 1130493676758532122) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 7526974222789667537028) (lf 12214951990) (lf 828759099868315690) (lf 7526974222789667537028)) (node (lf 91880723694654925561987088) (lf 1008900880973791272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832804037) (lf 1144019866924957760) (lf 14832804037) (lf 14832804037)) (node (lf 140754603163838) (lf 111063023444042) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 954848892909928580) (lf 918820090991050776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705591) (lf 125351439925288) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338129) (lf 9150566961834990714964) (lf 6510338129) (lf 6510338129)) (node (lf 3326241) (lf 792726996127137800) (lf 3326241) (lf 3326241))) (node (node (lf 1946361873) (lf 1026937269984591896) (lf 1946361873) (lf 1946361873)) (node (lf 117111747289221) (lf 1116987273641803820) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498665) (lf 134701583253512) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375445) (lf 7453340366678639755276) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409359877) (lf 864776899690758172) (lf 855768597904474138) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 8265042150715703230492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1008926169741606970) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 134702523777060) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187979) (lf 1116998268757737479) (lf 7453340386469849055280) (lf 1187979)) (node (lf 3959840787) (lf 1116992771199516712) (lf 3959840787) (lf 3959840787)) (node (lf 51133398278219) (lf 8265123239698251857992) (lf 51133398278219) (lf 51133398278219)) (node (lf 3285391) (lf 1103509465208782916) (lf 3285391) (lf 3285391))) (node (node (lf 50031738707987) (lf 327704) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 8412535047308448284716) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 8412724223781565628506) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 936856480001851400) (lf 3457325) (lf 3457325))) (node (node (lf 3422904355) (lf 125351439925272) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874309) (lf 8412580088802280210486) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 134706147213320) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342687) (lf 828752501322055700) (lf 3342687) (lf 3342687)))) (node (node (node (lf 319495) (lf 116557561364520) (lf 8560081973902582349860) (lf 319495)) (node (lf 11068532859376786292772) (lf 116558702215196) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750412361) (lf 16643981370) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089211) (lf 1103492970520854566) (lf 2089211) (lf 2089211))) (node (node (lf 663569) (lf 1008922874092453972) (lf 1044946176573243466) (lf 663569)) (node (lf 101717107957927) (lf 1008911876090232872) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 8412670172889455689804) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 738667307118723080) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1144014369366392856) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 105564659515436) (lf 1597507) (lf 1597507)) (node (lf 13134568226422339960868) (lf 125359358771296) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3359035) (lf 7453151215494289850380) (lf 3359035) (lf 3359035))) (node (node (lf 6778363941) (lf 954848888546983964) (lf 6778363941) (lf 6778363941)) (node (lf 50033081294923) (lf 116560447045686) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742765) (lf 1103509461450686476) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 936849887495585812) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1400971) (lf 1008900880973791243) (lf 8560081975002093977638) (lf 1400971)) (node (lf 8707709976289488486540) (lf 9150611967044938924060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322158224) (lf 9371900858127027437632) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007229) (lf 1103509463463952426) (lf 2007229) (lf 2007229))) (node (node (lf 97866870849683) (lf 126453166194790) (lf 97866870849683) (lf 97866870849683)) (node (lf 34638576050203) (lf 1026937269984591912) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 9371954907919625748556) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 12348211208) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 918844280247222296) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 116559775957036) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365607) (lf 136354877866086) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 828752500785184780) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 94568469331996) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 9371981917422762115126) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773452495) (lf 1130534358286712852) (lf 140203773452495) (lf 140203773452495)) (node (lf 3219847) (lf 909817289648668694) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 100064886702104) (lf 7453223280784909303834) (lf 1204357)) (node (lf 57727112224777) (lf 85769020981276) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 1008918473160097850) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056419) (lf 138001058578458) (lf 2056419) (lf 2056419))) (node (node (lf 139275) (lf 119856096297018) (lf 936849888971980842) (lf 139275)) (node (lf 106114751766673) (lf 11543085096) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843413) (lf 7822338331533634011208) (lf 1843413) (lf 1843413)) (node (lf 17249067201) (lf 16845832286) (lf 17249067201) (lf 17249067201))) (node (node (lf 10256524826167014998022) (lf 1026906483658555416) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 96111964126363120197550110) (lf 126450951569448) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17248821457) (lf 9371954912317672259668) (lf 17248821457) (lf 17248821457)) (node (lf 3227943) (lf 909823886718533640) (lf 3227943) (lf 3227943))) (node (node (lf 4362280977) (lf 1117009263874179096) (lf 4362280977) (lf 4362280977)) (node (lf 7822338331541218279556) (lf 864791188308705334) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738633) (lf 16443179016) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 8781559983183671934988) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 981870490002604060) (lf 8781559990880253329434) (lf 2483134469)) (node (lf 11476942986) (lf 8043699236229295472668) (lf 11476942986) (lf 11476942986)) (node (lf 6375989323) (lf 1026943867054456890) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 1130514568150859812) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695883) (lf 1008916277022687304) (lf 8781695110963702595632) (lf 1695883)) (node (lf 20669939748) (lf 119852807700520) (lf 20669939748) (lf 20669939748)) (node (lf 52232909905947) (lf 9371954905720602493000) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 1103509465611436106) (lf 3416479) (lf 3416479))) (node (node (lf 85232590957989897410068490) (lf 1026915279751708696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421873) (lf 9371765739143089799212) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 9150593986731289870426) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 1044946171204288520) (lf 3260721) (lf 3260721))) (node (node (lf 12013838499) (lf 15435874328) (lf 12013838499) (lf 12013838499)) (node (lf 12101532530700077006856) (lf 8412616117599299239990) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 59930565173291) (lf 137998104707084) (lf 59930565173291) (lf 59930565173291)) (node (lf 3228003) (lf 6494001592850987663380) (lf 3228003) (lf 3228003)))) (node (node (node (lf 79790579942186610048679940) (lf 327687) (lf 909828290805055524) (lf 79790579942186610048679940)) (node (lf 103915728511147) (lf 8412697168098940895260) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396576851988690042896) (lf 109964048269376) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 893021) (lf 137999850127398) (lf 893021) (lf 893021))) (node (node (lf 14027202705) (lf 1144030862041055239) (lf 1071971072872398928) (lf 14027202705)) (node (lf 104465954169010) (lf 954873077803057192) (lf 104465954169010) (lf 104465954169010)) (node (lf 6241869853) (lf 9371900864724097204300) (lf 6241869853) (lf 6241869853)) (node (lf 3326221) (lf 882782497342062600) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 125351036928024) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644392003) (lf 9371846803936382615596) (lf 6644392003) (lf 6644392003)) (node (lf 130307497681093) (lf 126458870415456) (lf 130307497681093) (lf 130307497681093)) (node (lf 3506491) (lf 8781316788803793485836) (lf 3506491) (lf 3506491))) (node (node (lf 125905692565637) (lf 85769020833820) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 981884781439172662) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 1130488178797658132) (lf 15906676941) (lf 15906676941)) (node (lf 3391859) (lf 7453340371076686266388) (lf 3391859) (lf 3391859)))) (node (node (node (lf 80999653353768227677749252) (lf 11543863340) (lf 936849888703545382) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 10469851164) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 8412724209487914467392) (lf 6107586627) (lf 6107586627)) (node (lf 9445858999802391134396) (lf 138001058758704) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1946361877) (lf 136348770959466) (lf 1946361877) (lf 1946361877)) (node (lf 11585104751532957843482) (lf 1144030862041055272) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832803997) (lf 9371972922318135263308) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 765702099425329160) (lf 3195163) (lf 3195163))) (node (node (lf 778271) (lf 109958276907032) (lf 778271) (lf 778271)) (node (lf 97926090784102505085681668) (lf 119858310889516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257891) (lf 1144050653250650218) (lf 15638257891) (lf 15638257891)) (node (lf 3195211) (lf 828755799320117260) (lf 3195211) (lf 3195211))) (node (node (lf 88859811120685952419553286) (lf 7527091322972686172188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928820162635) (lf 136351656640566) (lf 59928820162635) (lf 59928820162635)) (node (lf 139654017630414) (lf 138000118136854) (lf 139654017630414) (lf 139654017630414)) (node (lf 3441021) (lf 909823886718533654) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 127555697704982) (lf 155653)) (node (lf 126456052375714) (lf 819740901202378780) (lf 126456052375714) (lf 126456052375714)) (node (lf 51132727140421) (lf 981890277923356730) (lf 51132727140421) (lf 51132727140421)) (node (lf 974899) (lf 134703730999318) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 900819990360948790) (lf 7453367402570055188518) (lf 112710479126669)) (node (lf 7449468971) (lf 9372062967922403770396) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 9371954901322555981888) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438225983) (lf 1130514568956166192) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83418980732527781374738436) (lf 17046790270) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105565801250972) (lf 1144034160575987752) (lf 105565801250972) (lf 105565801250972)) (node (lf 69825364451407) (lf 1144026463994724428) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490077) (lf 1071946878649925640) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 1026932871938015256) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 1026915280154820652) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911075) (lf 137998641561608) (lf 16040911075) (lf 16040911075)) (node (lf 3457357) (lf 7453277316283856453644) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597579) (lf 119852807421963) (lf 7674611231267590848538) (lf 1597579)) (node (lf 1400875) (lf 7822284264148849655836) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 981901273039798330) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 137999044821018) (lf 2007269) (lf 2007269))) (node (node (lf 385035) (lf 136348770959418) (lf 7674755355251759988778) (lf 385035)) (node (lf 105564995944592) (lf 918834384642424872) (lf 105564995944592) (lf 105564995944592)) (node (lf 2040009) (lf 9150503904843137646664) (lf 2040009) (lf 2040009)) (node (lf 3162371) (lf 1103492972131467326) (lf 3162371) (lf 3162371))) (node (node (lf 1677910025) (lf 1144000075715018776) (lf 1677910025) (lf 1677910025)) (node (lf 140200686117023) (lf 139646433312808) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778806339) (lf 126458065109076) (lf 6778806339) (lf 6778806339)) (node (lf 3522857) (lf 111063023042568) (lf 3522857) (lf 3522857))) (node (node (lf 10625756967207314882576) (lf 1117012562409111576) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1695945) (lf 100062672142390) (lf 1695945) (lf 1695945)) (node (lf 128108608659657) (lf 134703730999304) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490139) (lf 6125012668180596998164) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 1144000076588236828) (lf 8781397866791225835556) (lf 11074117765)) (node (lf 24741897609229) (lf 9150503880653881835548) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 125351439925306) (lf 16040730831) (lf 16040730831)) (node (lf 16712016057) (lf 1130534359360454692) (lf 16712016057) (lf 16712016057))) (node (node (lf 139277) (lf 112159515033676) (lf 909834889216999492) (lf 139277)) (node (lf 34638307680295) (lf 475176) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357895706) (lf 126457259802696) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 1130534362313244752) (lf 3178761) (lf 3178761))) (node (node (lf 981871590655615114) (lf 864791188308672536) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 141300197695665) (lf 94565114003500) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930430971973) (lf 126458467762266) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473717) (lf 6051198665889813790732) (lf 3473717) (lf 3473717))) (node (node (lf 12013887651) (lf 16643981336) (lf 12013887651) (lf 12013887651)) (node (lf 15638077641) (lf 8265060179407863906358) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133265261609034) (lf 1103478675124649996) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506533) (lf 7453250299084138692628) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1138699) (lf 819749699509993516) (lf 936838888755429412) (lf 1138699)) (node (lf 130304007577765) (lf 8412724189696705167388) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556937) (lf 112163071557696) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056381) (lf 138001058709546) (lf 2056381) (lf 2056381))) (node (node (lf 5570207763) (lf 1144034160575987723) (lf 909831584642318398) (lf 5570207763)) (node (lf 12886417590) (lf 1008918473160097832) (lf 12886417590) (lf 12886417590)) (node (lf 6241820701) (lf 119860458373196) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 747678904554258440) (lf 3293455) (lf 3293455))) (node (node (lf 121506572181645) (lf 954868679756480536) (lf 121506572181645) (lf 121506572181645)) (node (lf 1859779) (lf 918828889097732140) (lf 1859779) (lf 1859779)) (node (lf 9003074085041039229124) (lf 139653010145376) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277119) (lf 6272586616372495335436) (lf 3277119) (lf 3277119))) (node (node (lf 1026915284114751620) (lf 7527046286976412385308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 123157516910646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 138001058529300) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408249) (lf 8560226080294565445652) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155659) (lf 85763786211335) (lf 909834881834975254) (lf 155659)) (node (lf 22542605918217) (lf 864776894657544220) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 1116998268757737530) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811091) (lf 134705744510998) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 1008906381418037302) (lf 8781559997477323096102) (lf 112711552835717)) (node (lf 1450033) (lf 918828887084204072) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 126456722931776) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141304358887615) (lf 1103509463866605616) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 954848892909928580) (lf 85765799510040) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356211759) (lf 1117015860944044072) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357382577569822) (lf 8412697198885266473044) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244321) (lf 936839987327189000) (lf 3244321) (lf 3244321))) (node (node (lf 2080612377) (lf 1117004865827602456) (lf 2080612377) (lf 2080612377)) (node (lf 117111478853765) (lf 126455380754476) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 137999715434504) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 909828289194442764) (lf 3244369) (lf 3244369)))) (node (node (node (lf 873787397950750852) (lf 774704907143184412) (lf 936849887898239002) (lf 873787397950750852)) (node (lf 90067113590792198824411146) (lf 105563585773596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 14227767354) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147447) (lf 1130496975964553252) (lf 8121147447) (lf 8121147447))) (node (node (lf 647199) (lf 1008911878976176192) (lf 909828291610361904) (lf 647199)) (node (lf 417827) (lf 1035927976698888232) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 8412670170690432434248) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 1103509464806129726) (lf 3227907) (lf 3227907))) (node (node (lf 50029725442067) (lf 123151745089560) (lf 50029725442067) (lf 50029725442067)) (node (lf 139650863194270) (lf 819749694074175532) (lf 139650863194270) (lf 139650863194270)) (node (lf 106993846205060452603936802) (lf 136353669906516) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3260715) (lf 130854232637448) (lf 3260715) (lf 3260715))) (node (node (lf 2885984291) (lf 15033171992) (lf 2885984291) (lf 2885984291)) (node (lf 1892559) (lf 7379562420672666271798) (lf 1892559) (lf 1892559)) (node (lf 136355080093924) (lf 16845094920) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211615) (lf 7674539170375017906196) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221798021) (lf 100059182333963) (lf 8560054952304818077732) (lf 13221798021)) (node (lf 59926672416805) (lf 8412670146501176623132) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 868410) (lf 1712209) (lf 1712209)) (node (lf 1007723) (lf 134702523793446) (lf 1007723) (lf 1007723))) (node (node (lf 3288473609) (lf 1144026463994478603) (lf 1071964475802632260) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 918839882200645672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 137453719216282) (lf 139651399532616) (lf 137453719216282) (lf 137453719216282)) (node (lf 3293449) (lf 1103512766159634536) (lf 3293449) (lf 3293449))) (node (node (lf 1946378261) (lf 100062672109592) (lf 1946378261) (lf 1946378261)) (node (lf 1153027620231151792) (lf 8043645201829859950636) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13134568226422340206628) (lf 136354072559706) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3408183) (lf 828743704692031500) (lf 3408183) (lf 3408183))) (node (node (lf 6778298403) (lf 819740897712603164) (lf 6778298403) (lf 6778298403)) (node (lf 15638012101) (lf 8043735279319965663286) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 1130514566540247052) (lf 1941613) (lf 1941613)) (node (lf 3391851) (lf 855785094202769428) (lf 3391851) (lf 3391851)))) (node (node (node (lf 614411) (lf 954857688331354156) (lf 7453250308979743342630) (lf 614411)) (node (lf 6936768500368374268044) (lf 9371954881531346681884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8265082710607389065360) (lf 8412670166292385923136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105533) (lf 1130514568553513002) (lf 2105533) (lf 2105533))) (node (node (lf 10403094675) (lf 125353654567012) (lf 1044949469739335760) (lf 10403094675)) (node (lf 136352328261814) (lf 1144026463994478632) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853205) (lf 8486511192379956658252) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 909808493555515400) (lf 3162391) (lf 3162391))) (node (node (lf 990895282651873420) (lf 12885426200) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55530236715075) (lf 8043735273822407524396) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003074085041038983332) (lf 136354743648356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408193) (lf 7674539165976971395084) (lf 3408193) (lf 3408193))) (node (node (lf 30239724216359) (lf 8412490002516081475612) (lf 30239724216359) (lf 30239724216359)) (node (lf 927853687049044106) (lf 125356540198966) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503516619794991923246) (lf 137998642167828) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506553) (lf 909811792090447894) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 9328459800) (lf 111056983244822) (lf 548899)) (node (lf 57727112241161) (lf 981870486714007580) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 13422362682) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056437) (lf 1130494776270176282) (lf 2056437) (lf 2056437))) (node (node (lf 7527046280383705464964) (lf 1116992772475125814) (lf 7453277332776530870314) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 1026915279751708712) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832803989) (lf 136352327729216) (lf 14832803989) (lf 14832803989)) (node (lf 140204511707326) (lf 138002266783818) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 116558702747780) (lf 954848888546885656) (lf 116558702747780) (lf 116558702747780)) (node (lf 69823216705583) (lf 15301640232) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321745) (lf 8412724220483030745172) (lf 6510321745) (lf 6510321745)) (node (lf 3178789) (lf 101166478606344) (lf 3178789) (lf 3178789))) (node (node (lf 4362313753) (lf 1035944469373550616) (lf 4362313753) (lf 4362313753)) (node (lf 125907840311429) (lf 1144008871808679980) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755017) (lf 138000118136840) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391829) (lf 7453367388276404027404) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 954848888546885639) (lf 7453367395972985421850) (lf 2483101701)) (node (lf 94569476931722) (lf 109961632350236) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465227) (lf 119853881704506) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 138001058660388) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 1144019866924613643) (lf 7453367408067613327408) (lf 1302673)) (node (lf 12282388643) (lf 1144014369366392872) (lf 12282388643) (lf 12282388643)) (node (lf 51133398278171) (lf 8412697192288196706376) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293443) (lf 1130534361507938372) (lf 3293443) (lf 3293443))) (node (node (lf 85231410240267290920763402) (lf 139646432772120) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592305) (lf 819749697295401004) (lf 4362592305) (lf 4362592305)) (node (lf 15504007363) (lf 8486511200076538052698) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 1044942872669356040) (lf 3178801) (lf 3178801))) (node (node (lf 6644129827) (lf 15301640216) (lf 6644129827) (lf 6644129827)) (node (lf 44535120437257) (lf 105565330604086) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080077512) (lf 138004682096648) (lf 136355080077512) (lf 136355080077512)) (node (lf 3440993) (lf 7231862348601457147924) (lf 3440993) (lf 3440993)))) (node (node (node (lf 22541666230281) (lf 119856096297000) (lf 8781442902787499622436) (lf 22541666230281)) (node (lf 11068532857727317475340) (lf 9150539909450900865052) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 17046683706) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056411) (lf 909818392448942118) (lf 2056411) (lf 2056411))) (node (node (lf 5436219409) (lf 116557561544788) (lf 1071967774337515594) (lf 5436219409)) (node (lf 105015777091751) (lf 1026926274868150312) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321755) (lf 954875278302806092) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 765688905285599240) (lf 3244301) (lf 3244301))) (node (node (lf 51129237069845) (lf 105557411708952) (lf 51129237069845) (lf 51129237069845)) (node (lf 5033730115) (lf 9371810775139363586092) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132963) (lf 9150612004428334268512) (lf 130307766132963) (lf 130307766132963)) (node (lf 3391803) (lf 7674512144379207122956) (lf 3391803) (lf 3391803))) (node (node (lf 6778298373) (lf 981870486713860124) (lf 6778298373) (lf 6778298373)) (node (lf 50032947060803) (lf 9371900852629469298742) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693645) (lf 1044912087619141644) (lf 7315693645) (lf 7315693645)) (node (lf 3342703) (lf 101165002637332) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1663115) (lf 1008900883859898412) (lf 855785095410728998) (lf 1663115)) (node (lf 8707709974640019669132) (lf 9371972895929856196636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229187940496) (lf 8265123235300205346880) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941725) (lf 1130531061228175402) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 15436177510) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 116555346772008) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 1026932872340865100) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 111055640641544) (lf 3293463) (lf 3293463))) (node (node (lf 253979) (lf 954873077803057176) (lf 253979) (lf 253979)) (node (lf 55531042054213) (lf 9371900847131911159852) (lf 55531042054213) (lf 55531042054213)) (node (lf 65428391780391) (lf 139653412798566) (lf 65428391780391) (lf 65428391780391)) (node (lf 3195205) (lf 8560027917512914272268) (lf 3195205) (lf 3195205))) (node (node (lf 88858040197222780681601030) (lf 9371720694350722990108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 12214681654) (lf 1679437) (lf 1679437)) (node (lf 17047609574) (lf 137999044263958) (lf 17047609574) (lf 17047609574)) (node (lf 3375485) (lf 101166210138134) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 3892510731) (lf 828753601236353050) (lf 1335429)) (node (lf 57727649128457) (lf 10469457948) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724033677) (lf 1026932871938015290) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 1130507970409906202) (lf 2056371) (lf 2056371))) (node (node (lf 253969) (lf 123154631229498) (lf 1044936280029069354) (lf 253969)) (node (lf 105564995944592) (lf 1116987273641295912) (lf 105564995944592) (lf 105564995944592)) (node (lf 1745097) (lf 8043699260418551283784) (lf 1745097) (lf 1745097)) (node (lf 17249018081) (lf 134705745166440) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256632915856673923078) (lf 1035913683047514136) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 96114251527134608856825886) (lf 15435874344) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140752589652176) (lf 1026937270387376212) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260711) (lf 1044931877552914440) (lf 3260711) (lf 3260711))) (node (node (lf 6510092313) (lf 1144030862041055256) (lf 6510092313) (lf 6510092313)) (node (lf 8412634141899923931268) (lf 900819985864540214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738601) (lf 16845832200) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539285) (lf 8560226075896518934540) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 1008892087766876188) (lf 6494001601647080685604) (lf 4630618117)) (node (lf 1417261) (lf 8265060165114212745244) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 123152416636986) (lf 7449731147) (lf 7449731147)) (node (lf 25233924200) (lf 1130517866685792292) (lf 25233924200) (lf 25233924200))) (node (node (lf 1695903) (lf 13422911560) (lf 882809992917844030) (lf 1695903)) (node (lf 20669939732) (lf 123151745237032) (lf 20669939732) (lf 20669939732)) (node (lf 52232909840411) (lf 8486529204579442917448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 1130531063375659082) (lf 3449251) (lf 3449251))) (node (node (lf 120407194837147) (lf 11543085080) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 864785690750566444) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930430972003) (lf 9371954915616207143002) (lf 59930430972003) (lf 59930430972003)) (node (lf 3309873) (lf 1044949469739221000) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 1144040757645852696) (lf 15235063971) (lf 15235063971)) (node (lf 14027399365) (lf 900819988146356278) (lf 14027399365) (lf 14027399365)) (node (lf 59930564976683) (lf 1130488178260787212) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375461) (lf 828753600833699860) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760533807327459983364) (lf 327691) (lf 936849888569327652) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 981870487788011548) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 9371846814931498893376) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 208915397443676) (lf 1103509463195516966) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 114361021636748) (lf 1144030862041055243) (lf 127555697705054) (lf 114361021636748)) (node (lf 101167352135846) (lf 1026930672914726952) (lf 101167352135846) (lf 101167352135846)) (node (lf 6510321749) (lf 8265123241897275113548) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 909804095508938760) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186389) (lf 7114014744) (lf 103914386186389) (lf 103914386186389)) (node (lf 1614019) (lf 7822338316140471222316) (lf 1614019) (lf 1614019)) (node (lf 125909316706469) (lf 15033253984) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 765688905285681164) (lf 3522875) (lf 3522875))) (node (node (lf 94569074278532) (lf 10469310492) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 119858981978166) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 1130494775867523092) (lf 15906676909) (lf 15906676909)) (node (lf 3506547) (lf 8560145015501272629268) (lf 3506547) (lf 3506547)))) (node (node (node (lf 81000833945388945089052676) (lf 1116987274916986924) (lf 101166210596902) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 1116978477548781596) (lf 4228259887) (lf 4228259887)) (node (lf 12470404363979179180050) (lf 8486511185782886891584) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2089087) (lf 1130507971886301232) (lf 2089087) (lf 2089087))) (node (node (lf 46731190542357) (lf 139646433312779) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104749883086422042) (lf 1008926169741606952) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832738461) (lf 126457528238156) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 792723697592205320) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 13422362648) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 9150566939844758159404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 139654620758136) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244363) (lf 7010528436916257636364) (lf 3244363) (lf 3244363))) (node (node (lf 88859811120685952352403462) (lf 7822239228152575868956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 139650191573046) (lf 44535388921869) (lf 44535388921869)) (node (lf 139654017630414) (lf 138000520839190) (lf 139654017630414) (lf 139654017630414)) (node (lf 3473789) (lf 104465953177622) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 130854232637462) (lf 286725)) (node (lf 15436529831) (lf 100066027552796) (lf 15436529831) (lf 15436529831)) (node (lf 59928820162629) (lf 1008911876090232890) (lf 59928820162629) (lf 59928820162629)) (node (lf 1007715) (lf 138002265882646) (lf 1007715) (lf 1007715))) (node (node (lf 112711552868493) (lf 918834388870463542) (lf 7674755353052736733222) (lf 112711552868493)) (node (lf 4228243495) (lf 819749693805658152) (lf 4228243495) (lf 4228243495)) (node (lf 51132995510293) (lf 125357211287616) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093884496544902529118) (lf 1103496269726875696) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 117108525670547) (lf 85764591550488) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 1026943867054456872) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 136353133035596) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522845) (lf 792724797103849480) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 1035940071326973976) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 125355869110316) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 16844505096) (lf 15504007335) (lf 15504007335)) (node (lf 3490125) (lf 8560081960708442816524) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335443) (lf 119856096296984) (lf 765696605356900378) (lf 1335443)) (node (lf 32438747504683) (lf 8043645193033766928412) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132676) (lf 1008922871206674490) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007253) (lf 1130534358689366042) (lf 2007253) (lf 2007253))) (node (node (lf 647179) (lf 139646432919563) (lf 909820589526040618) (lf 647179)) (node (lf 1466419) (lf 954863182198259752) (lf 1466419) (lf 1466419)) (node (lf 15101239497) (lf 9371864833728054919240) (lf 15101239497) (lf 15101239497)) (node (lf 3187075) (lf 1130514569895690302) (lf 3187075) (lf 3187075))) (node (node (lf 1677893641) (lf 94560953106456) (lf 1677893641) (lf 1677893641)) (node (lf 140200551833759) (lf 16643981352) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 9371981933915436531796) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 114361557975048) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207314849808) (lf 1144034160575987736) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 15503843529) (lf 12214288438) (lf 15503843529) (lf 15503843529)) (node (lf 136904835915977) (lf 138002265882632) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539291) (lf 6272586620770541846548) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221601413) (lf 94560953106439) (lf 828755800930730020) (lf 13221601413)) (node (lf 59926403964965) (lf 9371864809538799108124) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695947) (lf 15301640250) (lf 1695947) (lf 1695947)) (node (lf 1153058410180968632) (lf 1130496976098770982) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3288473613) (lf 13690830855) (lf 936856486981271620) (lf 3288473613)) (node (lf 34638307581975) (lf 136347495383080) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 13422641224) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 134705744511070) (lf 3211529) (lf 3211529))) (node (node (lf 981870491076804746) (lf 954863182198259736) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 869299194305118384) (lf 11543199788) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139018789) (lf 9371981937213971415130) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 6124985642184786214924) (lf 3506485) (lf 3506485))) (node (node (lf 15235113123) (lf 17046683672) (lf 15235113123) (lf 15235113123)) (node (lf 1908937) (lf 8412634131997808754742) (lf 1908937) (lf 1908937)) (node (lf 109412288176133265261609002) (lf 1130500272888872972) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539301) (lf 8560054943508725055508) (lf 3539301) (lf 3539301)))) (node (node (node (lf 106507) (lf 864785690750451723) (lf 8560226089090658467876) (lf 106507)) (node (lf 130304007577741) (lf 1008892085552283676) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724066449) (lf 9150503900445091135552) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105589) (lf 1130507971483648042) (lf 2105589) (lf 2105589))) (node (node (lf 1812127763) (lf 1144034161448697946) (lf 8560199081786545356862) (lf 1812127763)) (node (lf 136352328261814) (lf 1026932871938015272) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241755165) (lf 9150566957436944203852) (lf 6241755165) (lf 6241755165)) (node (lf 3326223) (lf 792714901499052040) (lf 3326223) (lf 3326223))) (node (node (lf 846763051944411276) (lf 981890277923356696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 112161729380396) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229092) (lf 126459138850916) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309887) (lf 828747003226963980) (lf 3309887) (lf 3309887))) (node (node (lf 125355869642884) (lf 7822194192156302082076) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416455883) (lf 9371954895824997842998) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833871) (lf 1130507970007253012) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424633) (lf 765696601867108374) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286731) (lf 85763786211339) (lf 936856480001851414) (lf 286731)) (node (lf 57727112241189) (lf 900805692213379100) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 1144019866924613690) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 138004279394326) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 1026920779927552054) (lf 8560226090190170095654) (lf 112711552966797)) (node (lf 35737416622121) (lf 954857684640038952) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200348022960848916) (lf 12885770304) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140754603163886) (lf 1130534360165761072) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 116558702747794) (lf 864776894657298456) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823350956087) (lf 1144037459110920232) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 981901274113589332) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 1044926379994693640) (lf 3277089) (lf 3277089))) (node (node (lf 4362330137) (lf 981901273039798296) (lf 4362330137) (lf 4362330137)) (node (lf 125907571875973) (lf 9150620983040286703660) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 134701314785288) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 936849886958714892) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 819740903416971292) (lf 1044936278955327514) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 9150449837458353291292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 1117009263874179130) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800679) (lf 1103478676735262756) (lf 8523800679) (lf 8523800679))) (node (node (lf 647215) (lf 12885426187) (lf 936849889374634032) (lf 647215)) (node (lf 417811) (lf 100062672109608) (lf 417811) (lf 417811)) (node (lf 52233044189259) (lf 116561655005256) (lf 52233044189259) (lf 52233044189259)) (node (lf 3252619) (lf 1130531062570352702) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 125351036780568) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019871287656606) (lf 7527091331768779194412) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15504023779) (lf 139652204838996) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 909831583300042760) (lf 3309867) (lf 3309867))) (node (node (lf 3422855203) (lf 1117015860944044056) (lf 3422855203) (lf 3422855203)) (node (lf 126457663258818) (lf 7822284278442500816950) (lf 126457663258818) (lf 126457663258818)) (node (lf 128108541542600) (lf 134705744510984) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277151) (lf 6125057704176870785044) (lf 3277151) (lf 3277151)))) (node (node (node (lf 73735) (lf 9328607272) (lf 828759099465662500) (lf 73735)) (node (lf 59926672416781) (lf 8486457122796149047324) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 136347495776314) (lf 44535523156041) (lf 44535523156041)) (node (lf 1007707) (lf 138001058676774) (lf 1007707) (lf 1007707))) (node (node (lf 5435957257) (lf 981901273039798283) (lf 936859785516154954) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 954868679756480552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1126020867820175514) (lf 8043735291414593568844) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3326217) (lf 1130534363923857512) (lf 3326217) (lf 3326217))) (node (node (lf 1946378253) (lf 12214255640) (lf 1946378253) (lf 1946378253)) (node (lf 1153027620231119024) (lf 8412580083304722071596) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13134550210374361710628) (lf 139652607492186) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424567) (lf 7010429357724455305228) (lf 3424567) (lf 3424567))) (node (node (lf 3020234789) (lf 864776894657396764) (lf 3020234789) (lf 3020234789)) (node (lf 15638077641) (lf 8412670160794827784246) (lf 15638077641) (lf 15638077641)) (node (lf 7315742821) (lf 1130517865075179532) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 882806691967041556) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155211) (lf 981879282806915079) (lf 828759099599880230) (lf 1155211)) (node (lf 8707709976289488486564) (lf 1026906484061798428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 116561118134336) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007277) (lf 1130517867088445482) (lf 2007277) (lf 2007277))) (node (node (lf 12013707411) (lf 15301640203) (lf 8781695128555888640080) (lf 12013707411)) (node (lf 16644571321) (lf 981901273039798312) (lf 16644571321) (lf 16644571321)) (node (lf 14832853197) (lf 1008918473831350348) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 1044916484389896200) (lf 3211543) (lf 3211543))) (node (node (lf 8117414155484147122316) (lf 1116998268757737496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042021443) (lf 8412670155297269645356) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 139653278580836) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 693631314737446924) (lf 3440961) (lf 3440961))) (node (node (lf 56628003282983) (lf 8486276978811053899804) (lf 56628003282983) (lf 56628003282983)) (node (lf 981897982156300426) (lf 9371972910223507357750) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503584176538449985582) (lf 1103509461987557396) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3539321) (lf 84668703784982) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94560952975371) (lf 1044946171204288534) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1008892084880883740) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1144024264971190330) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1130496975293464602) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980976582794) (lf 105557411708939) (lf 8560081977201117233194) (lf 7527046286980976582794)) (node (lf 11215908654132681342992) (lf 1035922479140667432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295802005) (lf 139650862661696) (lf 14295802005) (lf 14295802005)) (node (lf 17249067257) (lf 114361558327376) (lf 17249067257) (lf 17249067257))) (node (node (lf 30238650343447) (lf 981870486713761816) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823216672815) (lf 1117018059967332392) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457348688) (lf 123159530176596) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162407) (lf 909820588183601160) (lf 3162407) (lf 3162407))) (node (node (lf 6509797401) (lf 116555346771992) (lf 6509797401) (lf 6509797401)) (node (lf 125908377182341) (lf 136350985551916) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500754985) (lf 134701985955848) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424597) (lf 7674755338759085572108) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 954848888546885643) (lf 7674755346455666966554) (lf 4630585349)) (node (lf 11544125578) (lf 9371846795140289593372) (lf 11544125578) (lf 11544125578)) (node (lf 6376005711) (lf 14630469690) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 1130507971080994852) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695889) (lf 954873081494143048) (lf 7674755358550294872112) (lf 1695889)) (node (lf 12282388627) (lf 112155286781992) (lf 12282388627) (lf 12282388627)) (node (lf 51133398212635) (lf 119860189937736) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 1130517869235929162) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 864785690750451736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 100067101294636) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 1008926170412744794) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 936859778536783880) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 1117018059967332376) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 9150449851752004452406) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030211084363) (lf 1103463281961631756) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490145) (lf 7453223277486374420500) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40134926016521) (lf 126453166161960) (lf 855785095276511268) (lf 40134926016521)) (node (lf 11068532859376786243596) (lf 9371900838335818137628) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750363153) (lf 1144050653250650170) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007725) (lf 1130514568285077542) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 14227767307) (lf 114361558089808) (lf 11879456909)) (node (lf 105015642841255) (lf 12885426216) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869909) (lf 116561923440716) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 792710503452475400) (lf 3260685) (lf 3260685))) (node (node (lf 1946329101) (lf 116553870163992) (lf 1946329101) (lf 1946329101)) (node (lf 5570601027) (lf 109962706092076) (lf 5570601027) (lf 5570601027)) (node (lf 128108474425541) (lf 9371972933313251541088) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440955) (lf 666609716973174796) (lf 3440955) (lf 3440955))) (node (node (lf 88255274378863047984037892) (lf 1008892084880736284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829040083011) (lf 8265123229802647207990) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315693613) (lf 1130534357749841932) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 1044936278552674324) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 94567328989228) (lf 882806693175001126) (lf 1155085)) (node (lf 8707709976289488437388) (lf 126454307012636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 119859653066816) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 1130534359763107882) (lf 1941693) (lf 1941693))) (node (node (lf 1946329107) (lf 868363) (lf 1946329107) (lf 1946329107)) (node (lf 11585104751532957909034) (lf 14227767336) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304989) (lf 125358016593996) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 909811792090447880) (lf 3326231) (lf 3326231))) (node (node (lf 253975) (lf 1008916274136809496) (lf 253975) (lf 253975)) (node (lf 55531042086981) (lf 8265123224305089069100) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012188368994) (lf 16643981418) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3227973) (lf 828753600296828940) (lf 3227973) (lf 3227973))) (node (node (lf 88859811084653856798556166) (lf 819740897981153308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 1116992771199942710) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040902862) (lf 137999715434518) (lf 16040902862) (lf 16040902862)) (node (lf 3391869) (lf 909818389160312854) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 9328607256) (lf 7453232287984164061210) (lf 1597573)) (node (lf 10920940892388331929636) (lf 1116978477548388380) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 121510062301325) (lf 112157300195386) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 1103492969715548186) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 9329000506) (lf 1071957877793341482) (lf 385041)) (node (lf 12886352044) (lf 1144008871808172072) (lf 12886352044) (lf 12886352044)) (node (lf 2040021) (lf 8265060189303468556360) (lf 2040021) (lf 2040021)) (node (lf 17249018049) (lf 127555697860712) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256632915856606773254) (lf 85769020735512) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251527134608588390430) (lf 1144040757645852712) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859683) (lf 125358553464916) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 1071953475719790600) (lf 3309863) (lf 3309863))) (node (node (lf 6510092305) (lf 1008926169741606936) (lf 6510092305) (lf 6510092305)) (node (lf 8412670170696942895236) (lf 954863182198292534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139051561) (lf 138001460477960) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359067) (lf 693635708220522516) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 85771235967004) (lf 828753601907441700) (lf 4630683653)) (node (lf 26941055131685) (lf 8412634117704157593628) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 15033172026) (lf 7449862223) (lf 7449862223)) (node (lf 17249018089) (lf 137999715909668) (lf 17249018089) (lf 17249018089))) (node (node (lf 113260302041226) (lf 954875280517398604) (lf 909831590682116158) (lf 113260302041226)) (node (lf 169328146415636) (lf 125351036928040) (lf 169328146415636) (lf 169328146415636)) (node (lf 50033349713947) (lf 125357748158536) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 1130534361910591562) (lf 3514795) (lf 3514795))) (node (node (lf 120407060603027) (lf 1116987273641295896) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744825) (lf 918828887084318764) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139264581) (lf 1026940568922259546) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375413) (lf 1071984262045827080) (lf 3375413) (lf 3375413))) (node (node (lf 11476983971) (lf 868376) (lf 11476983971) (lf 11476983971)) (node (lf 1646789) (lf 109963377180726) (lf 1646789) (lf 1646789)) (node (lf 61030076801067) (lf 1130493675819008012) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391845) (lf 7453232284685629177876) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760605864921497911300) (lf 1138728) (lf 101166076379172) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 119857237147676) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 7822338327135587500096) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105595) (lf 1130531060959739942) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 1008926172627337306) (lf 1071984267011932264) (lf 1204243)) (node (lf 104465954168998) (lf 13422362664) (lf 104465954168998) (lf 104465954168998)) (node (lf 6510321741) (lf 8412697194487219961932) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 936825693675814920) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186381) (lf 475160) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624713411) (lf 8043699245025388494892) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 1117015860944126048) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162431) (lf 882782497342144524) (lf 3162431) (lf 3162431))) (node (node (lf 125355869642914) (lf 1116978477548240924) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 9371927874227233570870) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 1130496974890811412) (lf 15906480301) (lf 15906480301)) (node (lf 3539315) (lf 7453367392674450538516) (lf 3539315) (lf 3539315)))) (node (node (node (lf 81000834017446539126980612) (lf 1144008871808172043) (lf 1044936279760633894) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1144000075715657756) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1008911876761583680) (lf 1744981) (lf 1744981)) (node (lf 69826975227999) (lf 1103489672657010736) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5704458261) (lf 16643981323) (lf 5704458261) (lf 5704458261)) (node (lf 12953559213) (lf 119853881704488) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034767) (lf 9371981929517390020684) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 101166075904008) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 1117002666804314136) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943860034904068) (lf 8412724198492798189612) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040927463) (lf 134705744666728) (lf 16040927463) (lf 16040927463)) (node (lf 3260747) (lf 7453250294686092181516) (lf 3260747) (lf 3260747))) (node (node (lf 127005875298467) (lf 8043600157037493141532) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928551710789) (lf 9372062982216054931510) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007735) (lf 16443179030) (lf 1007735) (lf 1007735)) (node (lf 3506557) (lf 107764488110102) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 909831583300042774) (lf 548869)) (node (lf 126456052375714) (lf 9150404801462079504412) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388872717) (lf 1026926274868150330) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007699) (lf 138002668584982) (lf 1007699) (lf 1007699))) (node (node (lf 95118293049477) (lf 954863185889493046) (lf 909818390502785062) (lf 95118293049477)) (node (lf 7449468967) (lf 94561892663336) (lf 7449468967) (lf 7449468967)) (node (lf 1531274456545771588) (lf 9150611986836148224064) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 14093884496544902529086) (lf 1130517867491098672) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117108525670533) (lf 774704900767711256) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244535) (lf 123152416636968) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 139651667968076) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178785) (lf 101166210138120) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 112157300195352) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 9150611975841031946284) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 137999044263944) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 855785093665898508) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 7113736203) (lf 7453277323980437848090) (lf 1597587)) (node (lf 58827831877675) (lf 8265006121918684200988) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 1026937269984591930) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523817079) (lf 1103473179177041956) (lf 8523817079) (lf 8523817079))) (node (node (lf 253959) (lf 139647305891898) (lf 8560199070791429079082) (lf 253959)) (node (lf 450611) (lf 981884780365135912) (lf 450611) (lf 450611)) (node (lf 16711950537) (lf 8043735289215570313288) (lf 16711950537) (lf 16711950537)) (node (lf 3195139) (lf 1130517868430622782) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 105557411561496) (lf 1269787) (lf 1269787)) (node (lf 105565935550622) (lf 17046683688) (lf 105565935550622) (lf 105565935550622)) (node (lf 6913024067) (lf 14227947604) (lf 6913024067) (lf 6913024067)) (node (lf 3195179) (lf 12348801032) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 1026943867054456856) (lf 1335331) (lf 1335331)) (node (lf 1892553) (lf 1116992771199549494) (lf 1892553) (lf 1892553)) (node (lf 136904835899593) (lf 134704133701640) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342685) (lf 828747003763834900) (lf 3342685) (lf 3342685)))) (node (node (node (lf 11074183301) (lf 94560953106443) (lf 7453250307880231714852) (lf 11074183301)) (node (lf 59926403964941) (lf 8043735265026314502172) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714443) (lf 1144039658134208570) (lf 16040714443) (lf 16040714443)) (node (lf 2056315) (lf 1103478676869480486) (lf 2056315) (lf 2056315))) (node (node (lf 5435957261) (lf 13690830859) (lf 107764488323140) (lf 5435957261)) (node (lf 65425170161687) (lf 139646432919592) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584825607806998102042) (lf 1144024264971468872) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227913) (lf 138004279394398) (lf 3227913) (lf 3227913))) (node (node (lf 981871590588432522) (lf 1008906378532012056) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9445602264933595545776) (lf 1116987273641410604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 59930162274341) (lf 14630600794) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522869) (lf 6272559594774731063308) (lf 3522869) (lf 3522869))) (node (node (lf 1351717) (lf 1144050653250650136) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 112162400469046) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133265261412394) (lf 138001058463756) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457383) (lf 7453277320681902964756) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 900814492802809900) (lf 8781695104366632828964) (lf 221195)) (node (lf 103915460010125) (lf 123155772080156) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 8043735284817523802176) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105581) (lf 1103492970789290026) (lf 2105581) (lf 2105581))) (node (node (lf 5570224147) (lf 15033171979) (lf 8560226106682844512324) (lf 5570224147)) (node (lf 136352328261814) (lf 13690830888) (lf 136352328261814) (lf 136352328261814)) (node (lf 105180088500219139439820828) (lf 9371927886321861476428) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3195157) (lf 101165002031112) (lf 3195157) (lf 3195157))) (node (node (lf 990878240020267148) (lf 1026926274868150296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 9150503889449974857772) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 15301689444) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 7010456379322219577356) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 8043555121041219354652) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 8486529194683838267446) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 1130514567077117972) (lf 69826438324303) (lf 69826438324303)) (node (lf 3449251) (lf 101165404733462) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 85771235328024) (lf 1044942872669356054) (lf 286739)) (node (lf 26940786663433) (lf 918820090991296540) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323595) (lf 1008916274136809530) (lf 130306155323595) (lf 130306155323595)) (node (lf 679987) (lf 138004682096662) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 100064887128118) (lf 8781695105466144456742) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 981879282806915112) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531274456545656852) (lf 1116998268758081600) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1153061709118554302) (lf 138001461477438) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 116558232961156) (lf 900805692213133336) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576148527) (lf 1035953265466703912) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338141) (lf 119860995244116) (lf 6510338141) (lf 6510338141)) (node (lf 3293473) (lf 1071947978161569800) (lf 3293473) (lf 3293473))) (node (node (lf 6510092319) (lf 1008922871206674456) (lf 6510092319) (lf 6510092319)) (node (lf 125908377247941) (lf 11543593004) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 137999849668616) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277139) (lf 1044936278015803404) (lf 3277139) (lf 3277139)))) (node (node (node (lf 872488965) (lf 85771235573788) (lf 7453340374375221149722) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 9371810766343270563868) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898083468) (lf 1144030862041055290) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800631) (lf 1130500274499485732) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590002182) (lf 12886040640) (lf 1044936280431722544) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 12214255656) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189211) (lf 9150539933640156676168) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260675) (lf 1130534361105285182) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 7113867288) (lf 50031738740763) (lf 50031738740763)) (node (lf 139650796011678) (lf 8264961094718503436332) (lf 139650796011678) (lf 139650796011678)) (node (lf 15369789635) (lf 9372062998708729348180) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 909834881834975240) (lf 3391789) (lf 3391789))) (node (node (lf 2886000675) (lf 1144037459110920216) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 8265006136212335362102) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 138004279394312) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 105557411561483) (lf 7453277329477995986980) (lf 188423)) (node (lf 59926403915789) (lf 954848890023739420) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 139646433312826) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007675) (lf 1130507971215212582) (lf 1007675) (lf 1007675))) (node (node (lf 401425) (lf 981901276328181844) (lf 111063023206474) (lf 401425)) (node (lf 105015777091763) (lf 981890277923356712) (lf 105015777091763) (lf 105015777091763)) (node (lf 137453651968154) (lf 8265096220299510841420) (lf 137453651968154) (lf 137453651968154)) (node (lf 3178765) (lf 666609712007053320) (lf 3178765) (lf 3178765))) (node (node (lf 6241361947) (lf 1116992771199516696) (lf 6241361947) (lf 6241361947)) (node (lf 1153027620096901296) (lf 864785693569187884) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13134568224772871192612) (lf 1026943867457142880) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522871) (lf 7231790286609372577804) (lf 3522871) (lf 3522871))) (node (node (lf 6778331173) (lf 918820090991149084) (lf 6778331173) (lf 6778331173)) (node (lf 1663051) (lf 954863183674900534) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 137998105296908) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 909828289731313684) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1269899) (lf 981879286095626284) (lf 7453277330577507614758) (lf 1269899)) (node (lf 8707655931444491223180) (lf 125354795368476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322190992) (lf 9150539929242110165056) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007261) (lf 138000118562858) (lf 2007261) (lf 2007261))) (node (node (lf 12013756563) (lf 15301959780) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 1008922871206674472) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853149) (lf 123158993305676) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 84664140349448) (lf 3227927) (lf 3227927))) (node (node (lf 990895282651824268) (lf 1144019866924613656) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 46734412161093) (lf 954857686116761644) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 15435907174) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 8781343810401557757964) (lf 3522881) (lf 3522881))) (node (node (lf 56628540153895) (lf 774704904928591900) (lf 56628540153895) (lf 56628540153895)) (node (lf 981896882577490058) (lf 126456051843126) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13503584176538181550126) (lf 1130531059751780372) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3187075) (lf 101166075904022) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 94567328481304) (lf 1044949469739221014) (lf 1138821)) (node (lf 57727649128485) (lf 1026906483658801180) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510062301381) (lf 981896874993221690) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 1130500273828397082) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980775231620) (lf 119852807700491) (lf 909828291207708714) (lf 7527046286980775231620)) (node (lf 11215908654132681310224) (lf 94565113888808) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098999269653250196) (lf 9372062987713613070400) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249067233) (lf 138002669437008) (lf 17249067233) (lf 17249067233))) (node (node (lf 84022336846697872777953286) (lf 1008892084880637976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216672799) (lf 1144039658134208552) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305041) (lf 9150593983432754987092) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 101166881308680) (lf 3211559) (lf 3211559))) (node (node (lf 6510092317) (lf 14227767320) (lf 6510092317) (lf 6510092317)) (node (lf 8412670172896167502018) (lf 139649520484396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273269289) (lf 138000520839176) (lf 57731273269289) (lf 57731273269289)) (node (lf 3473749) (lf 909804096851623948) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409392645) (lf 954848892238331932) (lf 8560199061995336056858) (lf 1409392645)) (node (lf 94569476931722) (lf 7822338307344378200092) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 1144034160575987770) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 909817292937314340) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302667) (lf 981894679258415176) (lf 8560199074089963962416) (lf 1302667)) (node (lf 100067571941522) (lf 116553870164008) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232909905995) (lf 123158724870216) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326211) (lf 138002266046538) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897477251082) (lf 954857684640038936) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691421881) (lf 9150404810258172526636) (lf 106115691421881) (lf 106115691421881)) (node (lf 1035953273856082082) (lf 123159932829786) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244337) (lf 111056983244808) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 1144039658134208536) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 8265042165009354391606) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030211084331) (lf 1130484879725854732) (lf 61030211084331) (lf 61030211084331)) (node (lf 3514795) (lf 8560027921910960783380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 9329000488) (lf 882806693040783396) (lf 40134926082057)) (node (lf 97318390292645) (lf 8265123215508996046876) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 8265042170506912530496) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007709) (lf 1130517866820010022) (lf 1007709) (lf 1007709))) (node (node (lf 14026940557) (lf 14228217940) (lf 1044949475108126800) (lf 14026940557)) (node (lf 855785096552530086) (lf 918844280247222312) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6241869901) (lf 9150539935839179931724) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 101164465094664) (lf 3293453) (lf 3293453))) (node (node (lf 10478164980977407000588) (lf 123151745237016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5570650179) (lf 9150485875051465343020) (lf 5570650179) (lf 5570650179)) (node (lf 128108474425509) (lf 1035951066711900256) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473723) (lf 8559955859918876213260) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565667) (lf 1026906483658653724) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 8412697182392592056374) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 137998641578004) (lf 7315497005) (lf 7315497005)) (node (lf 3359091) (lf 1071957876316946452) (lf 3359091) (lf 3359091)))) (node (node (node (lf 42334217805837) (lf 11543085067) (lf 909828290939273254) (lf 42334217805837)) (node (lf 3288719403) (lf 9371981903129110954012) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 9150566950839874437184) (lf 5704933443) (lf 5704933443)) (node (lf 1810621) (lf 134702523875376) (lf 1810621) (lf 1810621))) (node (node (lf 5704425491) (lf 1138794) (lf 5704425491) (lf 5704425491)) (node (lf 11585104751532957909018) (lf 1117009263874179112) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832804045) (lf 9150611993433217990732) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 747687700647411720) (lf 3162395) (lf 3162395))) (node (node (lf 516127) (lf 1026930672914726936) (lf 516127) (lf 516127)) (node (lf 55531042021381) (lf 981879283881033772) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798886) (lf 17046683754) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490121) (lf 7453232280287582666764) (lf 3490121) (lf 3490121))) (node (node (lf 88859811120682653817520134) (lf 7084369465202851627036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140427) (lf 1144014369366818870) (lf 51132727140427) (lf 51132727140427)) (node (lf 17047609550) (lf 137999849668630) (lf 17047609550) (lf 17047609550)) (node (lf 3416479) (lf 909820588183601174) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 105557411430407) (lf 828755800259641370) (lf 1204363)) (node (lf 10920940892388331929608) (lf 1144000075715264540) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 130306155323533) (lf 13690830906) (lf 130306155323533) (lf 130306155323533)) (node (lf 137455329886386) (lf 1130514567479771162) (lf 137455329886386) (lf 137455329886386))) (node (node (lf 647185) (lf 475147) (lf 7453340383171314171946) (lf 647185)) (node (lf 11879678096) (lf 100059450884136) (lf 11879678096) (lf 11879678096)) (node (lf 1843401) (lf 8412634141893413404744) (lf 1843401) (lf 1843401)) (node (lf 17248821441) (lf 138004682702958) (lf 17248821441) (lf 17248821441))) (node (node (lf 1677910037) (lf 10469212184) (lf 1677910037) (lf 1677910037)) (node (lf 106115691372703) (lf 868392) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 9150611997831264501844) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 104465953177608) (lf 3326247) (lf 3326247))) (node (node (lf 10625612833327407104016) (lf 119853881704472) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 8412670172895966150788) (lf 1008906378532044854) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500509225) (lf 134703328296968) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391835) (lf 101165002047508) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 10469212171) (lf 7453232293481722200100) (lf 4630814725)) (node (lf 26941055131661) (lf 918820093004709916) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 1117015860944044090) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185273) (lf 1103509463061299236) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187857) (lf 981896878281670732) (lf 936853188446388286) (lf 1187857)) (node (lf 20669825044) (lf 126450682773544) (lf 20669825044) (lf 20669825044)) (node (lf 104576584825608357357961290) (lf 9150611991234194735176) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 138002668699728) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 1144008871808172056) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197744817) (lf 981879282807029804) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162520133) (lf 125358956118106) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391797) (lf 666609712141336588) (lf 3391797) (lf 3391797))) (node (node (lf 12013854883) (lf 136347495776280) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 9371846809433940754486) (lf 15638012101) (lf 15638012101)) (node (lf 61030076604459) (lf 1130494775330652172) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 8560036929110215540756) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605869319544422404) (lf 136348770959400) (lf 1044936279626416164) (lf 79791760605869319544422404)) (node (lf 103915728511141) (lf 9150566931048665137180) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858317001) (lf 8043699256020504772672) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056429) (lf 1130534359494672422) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 119856096428122) (lf 7453367415764194721854) (lf 1543675923)) (node (lf 104465887019174) (lf 954875276826345512) (lf 104465887019174) (lf 104465887019174)) (node (lf 6510321693) (lf 8486484170782192386124) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 693635708220506120) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230797) (lf 136347495383064) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 8265060173910305767468) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132901) (lf 1144037459111002208) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211583) (lf 909804095509020684) (lf 3211583) (lf 3211583))) (node (node (lf 1026915284114751620) (lf 6715389547731715719196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 8412724203990356328502) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307430383788) (lf 1130500273425743892) (lf 130307430383788) (lf 130307430383788)) (node (lf 3252619) (lf 7674728321559367811092) (lf 3252619) (lf 3252619)))) (node (node (node (lf 81000834017453136398098442) (lf 100064886734902) (lf 1071957877524906022) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 136349911810076) (lf 3154468903) (lf 3154468903)) (node (lf 51132995625029) (lf 123158187999296) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975227967) (lf 1130511270421233712) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5704491029) (lf 16644137080) (lf 5704491029) (lf 5704491029)) (node (lf 12953559197) (lf 14630469672) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701915) (lf 13691076684) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 909817289648668680) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 1144024264971190296) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 123156845821996) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777063) (lf 134699569741832) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342667) (lf 8560054939110678544396) (lf 3342667) (lf 3342667))) (node (node (lf 12215181474) (lf 8264961085922410414108) (lf 12215181474) (lf 12215181474)) (node (lf 42336231399437) (lf 900825483422728250) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 16845832214) (lf 974947) (lf 974947)) (node (lf 3539325) (lf 111063023042582) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p39266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4c0948014a2fb45f438a51cb8efa0fbc1308e8d22ca45c472f5165836a45940ff51c982f6045a8e3c6a50dd604628cfc77d07de0984746820f04ba39d40d782770582467c70751c38fde1c5239cc77d07de0984746825d1cea198c32e865106560d3c39c8db28efb1df405b91c68efb375406180650cc619848e18e750efa471c0c38ec91c1e38940b5814d2392048c6d951c981ca013c8ba91890ca246cc057827f1cbe07fc16081170dd61bb435286a90e0e1be40d08135026613fc1148a7ca38f0fbc8e08651238d1df61f791c10ca21df48e3d19706551df66ea83ef004a4684712814d238639d4331865f04e606d472f827f00a200a4061918900ca194c05d83f11d92383c75e917501ca12ec3be51c58fe21be28e1cdd507de4704061918900ca08ec329865104ae08e47218025005200e48d08e25029a01e436786a50dee470c19580bb07e23b247078ebd01ca12ec09a51c387de465c8e0c6630cbe46fe13891bd84ea46ee03891baa3730fbc331865f0ca202c4059832b053246e41388275237706dc11c51b987de02cc328832b05323a34198916b016a02c411d86630cba194c04280d707da3b0c1a78db31d7a4624169804d00d6397c13c820f22fd1df609a80af0df21ac63f886dc801304d437c86fd0d521ac436e877d015e00241ee43ef87de3a7a8dbc6fd0f9e1df28dac707034146ce072804f234946c6328832b017a0cc421891af833e02bc8c08706a35b194c8d5c06f028545e68bc814d00da37521f7c65107de3a3419d832b233b02cc14d43efa32a39d41f7823d1c8608fc6ea804300da09dc32991891b661ce40a4808f016645ac0a182c105a638947078e5f01ca06bc8ce4739809a033c8c4827700d21ce40c38ec91c1e38948ba8123235303948d3c0af234b1b7c8d1c6ad0dde046239cc2770ca20cbc19582d30662383c72f81230e7146860c391688e73083c0679189033e1c343588739052d467e02881f30e2a1a9436180cb23124674091800300b146760288123041e045c0f9919b8de21f3c38d5199822e01648c7c6eb22fb1fbc3614b3f8e1221163f886e687df45f474f833b1d1a2cfc42283ef0ca2077472182091cbe0b4c197517da31e2cfe8be865310de21b48c491951cea02cc0c38ec91c1e38940728b3f22e5465e19d8e9ea32b01c411a5193829a20aa8c8c41107d9463e328832aa31b1ad438e517d8ca645f2422c653151e21148bec1871d92389425d9172908b1944422832a8f971fdc3e548459d3e0cc454b8a87109208d473a8229108a211c8c4833b22fa3a328c5c0d5053d079638e80af0d6a1b8a0eec1dd003607928c4c1751c1d029e05480a7230f06bc0f951858522460e057873323031fbc36d517f8ca6034c14887330d4a1b6c057843322e545f606782910e661a9436d80af22f745d47644b3f9c4a45e48ba80670cc6198432984bb16ee2cfc11489e7026a05ac0b486f90dfa010404986a90d620fcc36e877d07ba02bc1a980d11d66106c76151798292052c0a68df11baa45de020808ea2eb194c21c9173a26a3af28b8c20f1b650fbe1f786510652383c6d98123124a3a7c19d8e8d041e085472f916f971a390a8b5c651172302cc1974b8d836a07fa1f7cdb307de197c32e86190c262e342b285631d9a191402582d31c1e397c0ed8213004a24940908df1092a043a5c6c3ef0c863a7a5abc1b504010fbe1f78b950b16191c18290fd16ad2dee1a7832a96af19445cb43ef8cbe1864309856316ae2dec3298b5510f22e3c5bc838706fe0fbc5b24b7b9d9a167c54c4b578c32184c32f85631d9a2dec5ab8a9b0b2e2e348b2858896f721ec3298b7b17220e1c1bf916aa2db007401481da8fe71fcc32d516b96ce0fbe1f783d71d7945a6329916780de051a87ec62721f945961698e9e8e9f02ec19546bf8d7e1d3a360c2f70ea21d4c36086b90e7a1f843a582b90c6e08341645151a2a21d428b1c1bf0382187a8a1c2ff09f6450a8b0c4890f3218e435ec6bd0fd5457e041842ea2bb18a42c98634a2b7189c8a9514da29a1d428acc7e30e7f1fdc39f46bb8fca1aec3b68334a2af06ec01547698d821da28aac62f0d111d264018748a2a71924344515190061cf288ec2bb0e83196c88e8740a29f0a9c0f782c88f2b1f9c3ca468f8ca21a3a3cec8030f39453640187e0a2971aec3a682caa29313d40b551478fce1d028a2c025004e14da8a1c08302d5450617f86788f6713dc2ec838f084911ce28a87e50fce1eca234c469016a11ca89fc6950c8944f6317830d059144ee00c8027073144e60768108a26f0d8488b513580e611141b083f0a267042401281e0a2630a4c897c715225b1fbc399475d8fde1d72895c6510d3244a617e8678a24f1f3c3785125875a448e2bc861ea24302e4015511f8cb61efc88ec7e70ff106ee0dc81bb0c3d1ea63f787a8a23713cc21751198ca2313a88bc073088a0fa288acda5097636aa889c441077644461ad83aca21f196c19a87f50fee1daa886c4fb060219e2885c4fb0cf1442625f865b0f3a441e40187f2846706f411951058c6e152c881c7e30f7b1fdc3de510189e619e2263c64d0a06131c21d8684a1ff193426b83d7098943be2c390eea1fb18dc34390fb8fc243e64018800a1ef167c31d50f58c5618e2879c5d1163d43c632782af060e0bd2877c1bd040d) (ReplayFast.packedGroup 6 0x8d411c823b2382097401281a7245246848b280671b0d1a96067820f0d4a01c411c802500524684356923500ce20440918df28d5b194c218843b087a0fc475b46a5841e194435686a50876483c70281231266179c49752398ca648de89a8e6a8d5b01a440881231bf11a9610780cf00a209f432880af0db61b7c35286ad0d861c649198df902460164499892f000a178c0fa523380a209f405786df0d5a1c6436d86a50e6648ca91ac071046a08e411d81a722c948ce328918705820ca4918c331052d48be3ef8718a45b37e46ee8d932457048408b52298412083c6c552278e1648963ef86c6a447194c89a8da4a41301441079208a44300248f392231bee05d491051e780c6019c0348e131c8a061c8f352238196363a910c0091bee013c094921b04fa02bc36f86ad0dde48840918d8ea443484c90fc04f02314876091819ea437194c21d9219a26a39528ebc04f23ad484e06e80e52425485e15c915105ed48564018750a4274684709521181760cba907c6532269483615c920ba2b218da73cc7271cf20a4a904c03100b1481e3f886d0a40b460c14952038582461a883c6110cb6441c3eb52018086023a8ffc06900a206bc8f691fd845a1c5c8fdc7f10e4d47768ee8718a3f301448f651319caa36948f680cb226147de0b9814d015e01ec8fac6db0fde1b3a8c8c43f232147ce36f80aea3e31cec14951ef834e08e28f6c1af03e946460368653232147ae1138c48a3d3198c32e86510c360b6c1a78328a3cf45a48edc02504712dee329843b0e9744d47414009801247048ca81290e962dec7314e9f8dde045a5bdc12900121d2c331865d0ca201a45bd834f06520cac1608171030e3a7a8e5cb1f044e2b0a8b5c0590006045a73cc7f10e692dee09480090e9639e2436c073087e02f23a5d1c1232a198c33086530ca20b4c194832f03fe0cc405b80bb02e2061c01481a7036a05ac1f8886d0e96385c6e28e2f1cc23a24741814d0976090c4f3474b809e2dec3a5916b047a08fc6de474b809e38e48e5874a96f7198c330816b0ca637047158e151cd639bc124814d0976279a436c0b7232a21b46fc4009801206d435c81290cc619743288b7b02e2061c1a783290582476a8f2d1df015d47668ec80aea3c71f7c37751e18ca2325464685e31915476e036919f23b639e28efc6ef23bb1f7c36f51dba39e3a7e6ff8d9b009e09f40658e191d3e048c07291d98dc2449c08b4b7b8cc619743288b7aa3af02bc36f91d58d5a1bbc08e51d3815e1b8c14a873b8d6a1cea8e8d1d11c46060c6f951d182f605fc70451cf80ce01a470a4abf81a6032c6d447398086076a004c6630cba19440048738955b385c0bd8dfa87df1fbc3754009801201b48cf812902e2061c1f780690506473c55681ff05a62afa8e7ce2f1bea384471e80cf087a46a40918d8a955b04a4036919f00120fbc141806902e22ab46fd8e89087a46dc6cb51a9809e46a28dbc04f00660324091918180b202bc8c086c2955b04a4036919f00120fbc0b8823d0d72033c1418069155a1ccc35286db1d3f37fc74c804f087a02ba556c28305251ae616981fe87df07fc1698e628013198c32f806d233e09b409486530036009401491a10d723a7c05980bb02e2024c04783f107e605241f780252342069c0348283155a013c00491cb1c2e3a2474180e5087a12ec2df83e1236e04d28e6c7cf0df9472e10a823d1b4a45ae1418069087616fc11687270d521b7406780ae801338bc7088e3d1c72039406780089d3f194419782d31c662afe73c82151b352ab6331865f233e09b4328886d065e0b4c6ff486d804a4684014865301760fc46fd8df51be63814704823d0b7e12ec5bb43ef87de37e235cc6630cbe01b48cf826d02521ae416981fd0efa2c7c4368e62952b198c32e865101662dea436c651044e2b1c2f18abe8efb194454b8a9d0bc62a5235cc025234200a400d86630cbe01b48cf826d03ce194c3288305065245ac19783310126023c05d817107e605241f886b91bf637e47048df51be6381413e8069019e10f425d823d10da461235cc6630cbe09b402783ef0e9616fc35c8aac8e970a0c0348e831c723adc11e80cf087a461235cc6530ca2191c2df8a9715822bf459182af0c5e0b243a586b90ea60bdc25d8e3d047a3a221f7ce611c2a39bc73580cf04fa019c0728009887a12ec00441298cc6197c1f7877d00da04a48b88e9f237309b48cfc1bd04713a7e8b891891d3d465e198819ea313194419d82d3065145c60948e431cbe45c41058db2a2e346248b8512fa25e0a428b8ce5f22e23a348cf83ef0efa096c73a827f00d201443288ec922ea02bc36f86ad0e32461c1609196a33f03246d95197a32e0ca28b8c1291c86397c0d4877d00da0fbc11d86630cbe0a2c1368239004a4684712806722f6033c8b2c27900a2194405791850dbe0cc435683290e320b040f941298efa0fbc11d865104ba098473a8e8d00d209dc09481711d92383c8ba804f019e02bc36f86ad0e32459472f9171230a461c8bfc33105820ca2094c77d07de0984331865d0ca204a439cc32f06560b4c1a741298efa0fbc1308e8d1b66032c12e8e751cbe06bc02891cb0e7205248d68e25008646e4036809104ee01a411d86512312467c1948331052245fc3998ec30d4a106c20886a30e4a3acc75e822b006a)) (q (ReplayFast.packedGroup 6 0x1d449408995104e256c32889c1163e198c323865d0192331c6fd834b042a0c148f04cc7a50201bc32981430292029c1988b1f0c360cec93482df1c0237d40bb8313039207348cf819f1bf2331c3864bbb8f9e1caa4cad16901d626523a8c6892502029c331861b0cba0d3c16c8933030e49a43a88995824604946eb47518c364a0405382d905b62c7c8d080250402184c18286470ca219744e0895b05520bdc3a888030fc226544df85810c89265690b82191c651a2694080a70c36194434482d90fcb061c1954689a502029c58f925f132a25a43448335042a2eea344c95b0ca22704323876b0eda1dbc3fb87e70ee21d4c3f2880905ee180c34492650c7226fa92fc06f0cc6184c329861b0c32197c94181250246375c92f8dfb248e03ac16f81470166467c14d8273036a011c93d81e1021e162c942528781660a82942c4950ac54a0e10d927b824649ec70652819b0e37cc93fc123137949f606a9272a4f7190c17652798f1a1d9c36c52778d861fbc375811a932b19444ca52758e5a1ebc36b52579c22480606a82610535331e3e7872b04592f6603680d504c248025ddc6470ca227044ad8969061247824cac9c112b60c244b4494b929603e407e8a4e9297265407f891c814f029c5dd8c4b17b2331c4a581231b05331e0538c4b17b2047c4a54bd98ca2495c5fb865317b2382434184ff198e383a8b0c65122c149ce130829e8c6f18dc938c65b0fc61fdc3fa5257862219446bb52558e861c863ea87209777029c6258b1f24aa01bc92380eb22d202ec4a58bbb0246198c32f8d8124e20b146c78b8d233e362c6c982730486495a938cdab0ca619445fb8bd90d0613fc6d98cc7a4d62f825ddc6511c12361402b8cc706221a0c5dd8e0f074e17ea663c651198e127c1e08d5f0a22381a92acc4b014e37cc92a894aa4df190c174494b8ca2252c18889c0a4d71984328865d2482146a8b0c0bb1c121a0c88cc5f71c1d1b0623a84d522c11af635e8798814f1b040538e8f0ca630cc88c8ea909fe30ec8dcc4a105d1029e360889d163e1944053924d0cc619846ec8169143203e44ad40a78cc6197c4998e1917ea385c9358e11039a082405391b91c2549ae4998bf51c2e2e349358e129aaf198c33080b31aae0a6a5fac65106760ca2360cbf50ca21b049268df324aa252a5face8f0d8219445fb8b1f0c261864323865f05520bdc3a888030e7a1f8415c81c7039e2fa42b2858b242e190c5fa52178c4e18da360c647055e1b040e39216a4db468c394526b841e361a934c06f0ca6051c0a186630cc2009400c80eb03b6355e130816e9a834884724479f8fee1e7a360c6c10c5e0abc58f864705ee1d443aa875b10061f9c3b8873d0e9a202415c82c9039e082c0f78d4105d2366a6a0c64722aa184c30c865f24d649a43298d4109fe12846ab526b8ca634f427f84a11a9d49a62d08564a4cf0f0c23646c1855e2c7c323865124ce35e431586c0a4cf0abc3288b1f0c8e0bdc3a888030e7a499c747924d1c31499e30986190ca2197c15c81c7039e35a43218564a4cb194c32889c1133e13fc25089a8a4c71f9c3f252618dc602ba92fcdf31266375a3c9c7f70f25497608f82baa4b70aa415d512d8e4a44b41484b4f8ca22d0c5c98309169d47f60d791fd230d495e32892571685496619d8e18a4af2e4c1888b328ed30cd43b48750a4ab048c6c3525385520ae2928d20f1d49493e0378234a49b061c197524b834e08da923c06f0ca6491a924c06f0ca600bc0188dc91bca491e075815902894916157831105ed490e3289241888617da400c8031002456a72ece5d153148fe15482f70ea2200c3f08636a47b38542df8e1e9cbb0a2c72e8009014e39341078d9aa22b44546c34e5d9cba186c328832f014e47a416d523b825e141471151e98ca2161c2f94e5d814e0a2c32880bb0bf6161c8f44a8f888602f249ec27704f23912053c28b014e48842f08305151e48ec1698df71b1e086c091893d1cb948ee053828b24421944897d12f065d45de21c9218a2cb08547144a8f814e0a2c91091650ca62a3c3288a9d0cc2197405d8443065e146c1698a9109fe39628b2c0a70516488449fc6510bed24ce07591a0908f06d40ed477d816602dc8bb40a7814e1df48ca86630cc2033c42380192342473c8b28933041e48a46c28043008e05ac6c08d8302aa047c4834847a32a211c8d091cf0efa033c05391651266083c1088daf0afa19442f9493d8c8e194449f90fd0c8624f28b2cd931bf2083c0918924926719440d7893322c9211e3be8651108e44be05d85f6908f00943be80cf014e09e4028865106560cc40ed9229108e4614499c4310bed029e13c91950ca205c404d8933065e0cac160833123a245a4012801903b648a489780a6a3c30aa490b477d8d4a194c328877d16ee2a5c5c9820f0a0a36aa3bec6a502e204a413c81e700a2465432989330b7e47448b480250032076c914877c926705d46fc477d8efa15b4408d13522611a9614586a48bd30144370871b015e17a40fd46b5845a1ab605786b10e4d1aa63f787248d4b04a491086a50d5210ec91146a98252488435280cf00a209f43568d9300d202bc91986dd0dc61aa435a87270fa208446d7827d10220a3c9078da50b7e17ac2b681ef23c22fcc17083c50b6120460d78069045a16fc91146ad80e2) (q (ReplayFast.packedGroup 6 0x1b4403c8dbf25063924199827b042a4612185c6dd0e1202bc185819ea33307e40938053017619449078e550b7e49ea8bdc02f006236fc9238ddaa2ef013401a83b500b545d63299176840f02ec328820722df10f42fb9174a2c30a2473a4ebb819202ba6ebc333052d081e16082071bae2e34715c653226a38e26ebc207133e0b046dc818702e202ec05b865303fe081401483f11d4a39ac0348281236e08642c08eba840f267c1608db9024e014c0c3817100d6081c2df8e6505122e3471591b7043208142c08e72840f0b046eb9161040e161c160916e840f02ec32882070bf606d4721516180d6267c6dc818702e202ec32883d11d5e39d414091b69baf07fc10281b50b0e390c2c082191d9936e60fc812700a637dc4cf8df9241e38142df8e0f1aaf02ec5d4c65107a122060b880b30d060c7419882a087ab02ec328857f0bf507e60938053030e05c405d80b7009a194c30d865103ce0b7c6eb81f91c0238240648285254222049528d57015e36e436d86dd0dbe00bc3f787f10fbe1b3c353871922c2082c6fa89871bf206bc1ea81fb028a15b40a485fb00f2383c11386831751458605b918703e647bc6fc4881830e07e470082850192375c30d81e705be049c029804d0cc619741a58dfb041e0ccc440916083f303240fc8dd7024e014c0b880bb009a4664107820b1c5e45ec3e7929ea333375c0b89249050a048c6dec04d22d61ebc38e81f3001e00148cc41f99bae05c405b804d1b7a492414280c903f2048c8b587af0e3a461c0f991ef1cdd45ae02686cb0de645aa0fccdbd24920a146eb81710176013432892770f9e1b8438d81f303f2003494952ab887a45d293bcdd7253d47768ee81f8a493375c0c38171009a4924064812324ee01626dec0b31b7a0a8294fc6f102e24a560268123023536f610580c91bae05c405d80b7009a1944198929f050a4aac9578e2b1c7a4a0c11c8dbd034e17dc03292951c861a0c18e52af930e39bc4c38171017602cc328829f0bee098473a8dc1087a1a0c03280af063a1b84956c7cf0ec54aae6eb812700a605c405d804d22f61f3c378870d253b05c405b804d0ca6048c94e529f9bae049c029818702e202ec05b804d0ca638d40648123130e39948bd87cf0de21c3494ec117033e037494f4dd7824e014c0c380bb0ca619446eb82c5253a083c1058e7b1c6a261c73285f71d5e4aa62df9197a26a3a926ebc12700a6061c02686630ca2197470080c9050a375c1a59197041e0ccc8b08895062222ca8b0c1871c020ccc70492a102e219448c2823b249e37e411391611819375e70492a1030e380414280c9024e014c0b880bb016e01343298651254a02bc36d87ef0d9e355c6dc802f255204946eb80eb028a052403d807907e608ec1f6924f1c0a37e42df9118a553355c6dc802f1c124a840c38e01050a03240b8804d254a02bc36e87f10d4e1b6c3f787070d861b3c0938053016602dc329805903d20f540a28149033e01e419892a784760a6a1eac0bb016e194c01380dd01d60fc400a8dd71c0a0f540aa807a9aaf382495081871c020a140648171009a4a9405786db0fde1c1c36192471bae00c40928059041637d46ab8bd8a54b01a40328df925474a0c6dc52a18ca610e489a8e04a53b061c05b804d0ca60b1492480c90246016436186c50fde1fc436d86eb0da24a74051827904fe39ec732924f250608e411d8dc9004a01e494fc14902894a760c3812302e2013494e8de501be046294ec18701923aa40b8804d248e372403280af087249428cbce7b058a37ea6abc14902e237d48cb8d56a537465c14d517b84fe06bc03486510dc21c6c05781fb0ada17942fd917aa533478c37d46b1802a02bc35886a6a52f1ebc3964e2f9c5e46ec73052958ca21d843b287df0f5e1c6437181fb252702bc2b6843d0bf245d2948d2911c49261e0db8986a5230bc473a528f87e23a0a3bac7df0ee94a360db8270a5170d2c176528981aa4a0c72282811c9e4a1619d82a0a50701b412d8234a5031944218921b24f717dc72f526ba3ea02ba934c04304ba06dc0ed52278dba02ba663c0df1bed267e038919e930f01c412b823691f705240cf47dda44e067a35cc1b50d711ee602680c100f2016c3a8d2250da51c3e07281168d130bc4115461380d208aa0a1c06f0cc61984329829b016603540a1852ba2d203ac0b740e786120cd2029c04d250201bc05382c1163e194c30d86510d120cc46638171030e0b7c8cf80e700a614ac6a488fb024a048c6eb8e011c1237e40758281028a0c740a487650f5e1b8c38780af09fa068a295c187017619440918e011c121a0c70783d18b0e17ea073d281198e061c0b880bb014e1a243a882e10662194c32889c1133e26fc0738e011c1213fc34189a924d6383a073c0c90ca22704313895b05524a040378b1f0ca6191c1e880dd0022003c07380df028a496c0a48747033e1dc438587ed0fba1f7c90b86110f72166c2ca852a87a30324329899f104e256c32889c1009a4a0403780a70582198430981170dd61bc43f787cf0e0e1b8493281a5029213fc0a28ea9004e03ac18983f11bd602bc75b815512960f442198dcf092e261c20d8ebe998f029c3448331250201bc1608653028645a40a480dd132a499466347538fee1d4a932c04d019205d40cf811724bf478c3854cc78d12) (ReplayFast.packedGroup 6 0x499288cc99f06660a3c8e58e649d0f053c4cf80bb0ca217dc0048e0d0cba198c1a581f902e2013474391cf0ca2474c64a8c09191a179c9488eae9d0f0ccc7578e8708764942743c33303f2386c0a7899f239e05c40269205015e085436f8e350fbe2e3470086ef058239fe091870e9c671b6c0574e2986660bc459d4e0da4ee09ec7324df585e230c26eccdd9050e0a247274dd99cbe0a1475747d98d861f620f4c5bf1865053e0f481f902e202dc0268df31bee38240338dd92542053c6fc8239005206dc6fa820b23de383c1438e0d03ca032c06092a31bf5383605d856d0ade38341e283ac83cb07940fa414f83d202ec328911903d237dc13f8e09254237640fc8df300ce05c402686530c8e19449078e05097616fc6a48c330cfa0bcc06480af0dba1fc437c87270ef208b41f083e30bae00441ab8359220e053c09a4dd9816e069c0d782391bf1371e2df8e648fb30eb41d7805c8d57190c17342078fee1f6430841e9840e45bc0f486ab1b8e0b045fa8e4c9b8f1aac103916f03d239648ba921323ce07e47098123019205c405d804d0ca21c3c93286f1029a1f3c6df86e1250602bc722828324f51aae8b7820703d202ec3288e490bee48821e8c41b03ef0d6c24a839883d3048c06481f902e202ec05b804d0ca607dc1e88dc70e161c343ef87cf0d561b1c37786e11bb2016410781eb03d2385c744806701ca02bc00a843906a24a3a6ecc12302e2013400181189b8f0f440fb8123019205c402681a5033e05246e386eb0de21fbc3e786c30e661b846ec8059005a00bc01a8e331d1214447144e3384f20a5a714c0b3016e371473f8e291d0d376606481f902e2013410781eb1c2e3a240338511015e3a1c5bd92431d19371e0b880c90246067c0a48e3303f201346e38e110232037406f8dd9008e0422719c3d1024603240fc80b7009a082c91b86c30d8e1fbc3ef86eb0e6e371c70b8279052208ec11e82351c29371e0b880e502310f460fb82c1024603240fc8171009a2fd470c8e9901ca0f447199199246d0f460fc8e1900ce048c0648171009a261c73191b304fe02bc21c920f1d2507de0fc81711b720f4470b8e19067607da1e8c1711b72048c064804d00ce039438792650dd61bc40a4814d0fde1f3c0fb86c30dc21c6c91b83d10676371a91bc04d041600cc02c4dc79b8e2f64719521985e20c628f7c0bb127d471e91287368df7039403386fa840f1944198820705820ca48b751a3809a016c8ccd1c70d8545be0fc81889c53106c04846fb8266468c37d42078662048c06481f902e202cc026820703ee384c033870f0dd61bc43f787cf0d9e1b0c3709281015e45bc714803300b208547248e4d05364a2411d8cc71b7d45be06480b3016e01348b78059005a00bc6df8bd9011e392412e893ca2df07e4709806706620324059828d1c922f6414d8dbf047600bc66341f783f205c40598db903ee0a8470b41f782e236e40fb812301920134033870f0dd61bc43f787cf0d861b8438d92871b8a0f44017820b00b136e609180c9041e09e46de4cc7829a01e21eace75130e390a0fbc123019205c4059804d07aa019c38786eb0de21fbc3e786c30dc21c6c0fb820f04160a841e8c1710176194471781af04fe02bc0fd8b7b0ada17ec7464207866207e4331866102d6081c1ea80670cc619840fc816b009a048c0b883d50e1e1bac3f786c30de21f3c38d81f70416083c37787df0df603940a483d1026a12ec74492011c7907de09180c902e202ec02686511b7a016413c827f050e00140198e2f03ee4a0c2b685fb1ce90f5609180c903f205c41ea8dbd04f209fc70b92831c290f560fc820f0416331a1e8c12302e201341e887cf0de2046a1e8c12301921b241e883d4998f495c70b43d18e36198c33081f902d6194c89a8033000a38e4663820f07a1331e09180c902e202ec02686511b7a07dc14282870ada3a942fd917087ab198c33081f902d6013402c820f0416483c71c83d1a4023a0a103c1f90292048c0b8804d0ca6384c03380e50e1e1bbc3ef86fb026a486425d8e5883f305c405d80b70ca6061c0fc8db9040e0f440648e4f22f64664722924f047208ec0128029028a0fc40a48e5500d60f541998e49253e4a0c3e78dbf0daa01e21eac12322f603240cf92650e1a331c3e78ddb0daa491c03c8dbe87a302ec328899f07aa47bc8b783d0a3df194c034806b246d0f464cf818702e201349248e6501920f448f780ae87a3267c05d865105120f4473a51ef9b72048c8f752499b72048c9245277850209dc73d5249830e05c405d804d0ca203248f780af05020a0c1e88eaea3df081c6dc8171009a1b7c3ef86ef02350f564cf82071b72061c0b880b3016e01343298ea91cde0324091806905020f5405786db0dbe1fbc3ef86cf0e0e1bbc94e811706620ccc06e800301be3a240a28deb05360524923823b00f2373a1eac6530da1081e6dc81f9030e05c432982c1040e3964754899f1cde01a41408b8d1c7a0f548db86d18da23b1e89a8eb68da302ec328843b07a23b221eac207058207e472c8b8d1c7a267c737812700a602ec05b8653043207fc763802907aa0fc4764830b8b7e3ada103cdb903f2061c0b880bb016e013432982070192393c091917522f64664722924f047208ec0128029036e05141f88e2902923954035830b0fe2)))) (q (q (ReplayFast.packedGroup 6 0x39222b9c2c50b7e2e8a2b8cdcd250639b225ec3b308ad06c60be8067036112d605a829e87ab083c14943d382fa019c0d88e0e86371b7c3ef87191cea01c48cf8e5f060a376402683d5041606a40f982c51c1d0b0e1628dbc849709ec1428e488363039416291d68257194c89a80c923660c6c7648eb7087604ac75481b11cde16fc1258e591b8a0022125d1b306363b240d88e6f00ce049c328824b1d12083c591923324762b02125c14f0ca23a6419541b180ce053c026865100e2467c72c8239065e0a1c0d381b7058238f410581f30e3a1ebc3718173015d04ae8d9831b1d9210ec033804d02fa0a2405786dd0fe21be439387790256267c73785bf05e206c4118800f026504ae8d9831b1d9210ec033817d009a0a2405786dd0fe21c9c72c812b1cde16fc17881af046104ae18d8e5923663b2421d806702fa013414480af096a12f40958e89041e01c414480af0dbe1f7c38c8647240a08ec11b81a7036e07940f98e3d0ae615c4161824b220d04ae03886dd0fe21a9c36d87ef0d9e0c6c033804d250608d411c8dcf0476069c01788a700f20f4c09580149d7b01cc7494eaf86ba03542174e93887e38e606c80bc8637194c89a831a9c5304a475748a7805e01f23ecc0af0dc61ebc3e885ee86373a4c8d984bb1d7a4aac0bf8067029e013432887d91cd60a0c18d88a71d4a0cbc16080c9015e1b7c3ef86ef24ad229e735865105e21a0c45380bd01b238a218dd1b309763af43ec8e6b05064aac0bf8067009a3aec8d984bb0fb239ac0bf814f009a194436f87df0dde38e437087cf0ec63af4141817f05e21a0c18d83311d6a0ccc7414eb5816a0a823ecd1b309763af4955817f00ce3ad492887d89d6b032c0608e832506372a749c4bb1d6a03348d98ebd255605fc033814f009a194493d87d91d2538e6752832f0582495a3ecc04d00e2467c11c8e550052069c0db82871c7202bc10580330db607943f7856d0fb149ee25d8eb5019a46cc75e92ab02fe019c0a7804d0ca24944749ce6b050602bc36f87df0e324a2493d832f06560b049478e5505a63a4a947c04d230e083c749833b1d054a2625d8ebd05e21a0c3288c52a4a302e48d984bb1d7a4aac0bf8067029e0134328919f047239540d381b7050e38e4057820b0dbe1f7c38c81f305820cbc92882c51d494a0691287289d330cec74c52579cfe49428f7c56d0be506ce0d980aea39f1e1c22c51b38ca245e622485f69c533a0c73583050cc6197432f80d70696372c138823f1c511b96331865f00e208d411c80bd036e1b92721c23d1cb92a56160833122dd1df606a8a948dcb035c13a46d180e602f20d9c6df244a01720a7c0c9029e02ec32981b3226a2ea48d941f99c1e3abc07282f1027106ce0a7899f03f247bc05d917f02520a0c0d991891cc507e68f7814f03661b443be81f9133e473c0b8804d015e1b948c4812903f2053c4cf91cf02e2013405786dd0fe21de43be865322f244d4721801101ca0f8c7024e4383f2390c0a75179829e267c73146e58dc21f3c3d686dd0fe21de439386f9239e05c405d80b30ca61b9409b8135002245e41788eaf226a0f8c75251798dc21f3c3d686dd0fe21de473292391cde39d41ee868307e6142428685111cda0f0423546e582e202cc05b865302921b948bc9257226a052c0a68ea51bca37242df804107c20fcc04852578ca619441788c37186644d4185c683061545e6757917905e208ec09c800f04551b9632986511cca39bc73a86830a1206544d2467f8dca02ba0d8c4d905e2191c32885bf097a0f6c627822f04620f7c33f81b0a4a3382425d8e04a2ff45fc140828317523aba8bfc99f1cca2ea47434e2b8e521f7c37791d29bd748e421d8e749aaf3a1c928477d83f2053c4cf91cf02e2013432892570da206246ab8129050602bc36d86df0fde1f7c38386ef0efa37ac8bf8e089bd7053c4cf925703f206246ab812905061b448e781710ca612ec89a8e05024646a23bec1f9029e267c8e786d102e2013492b81891aae04a414180af0dba1fc43938653029204b46f5812d029207e40a7899f239e06cc3688171009a495c0c48d5702520a0c05786dd0fe21c9c32984bb226a052c0a68de71b962f64715877c9aaf355c0a746d18176194c49f92ab0da137ae89a814b029a3adc6f58dcf0b7e1df411d822ea2e7194c8b9527b8ca63aa489a84bb1d49495e91c84bb1cdd494673282831d5d45fe091819f22fe1c3a721c99f239e05c402680af0dbe1f7c37791d31bfd142e341850a9c5708ec0fc814f133e473c115822f0356390c2df8e2aa4931a0c2888508a44308ec14f5213892a12a28f3c1210231474e02681230231472e059829ea367053c4cf81f922c3014c91e8e2487c716fc1f151198ca6194434184bb14c13a1e14091609b8b462474c46fba44a1e2a0d9c14f01763a1c0d98e7b175200220d9ce870176194437d8b7b0bee3a320d8c1b30362175c88343db85020bc4008801302720f6c11846fb83f2053c4cf91cf1d0e39841408171009a02bc36f87df0dde07e47438e17029e267c73082f102e20134331865f1bf6048c07281170df60b040a4814b029a377c6e28b8d04da1df274fc7df1d3d3a1e32e8663029e02ec32885f700120d2c4cf81f90ca63a1c88c8c9518ea302464682271c2a3994098812d062245d66fc916f8246) (q (ReplayFast.packedGroup 6 0x35021acc007236607a4004917106ae019c093804d1c920d6455680ae86b3053c02686510dbe1f7c38c83591cc201c411c832f1c5e069c160820b03e50d6632991351d0604ac28541e9a36604ac1ac899f0cfa0f4c37c81e887a746cc1ac899f025619f409383f886b338ec8d98dd907b604ac033804d07a638a4727867d06b2083c038856d240a079411d924a87a746cc6ec8067009a02bc36d87ef0e660f6c09586530ca20f4c37c8d4d186a0c2414b820f1cb10f4e8d98dd907a6397a33ec6531c52399489a867c87f34a441fc46f98ca6194492b43db800e46cc73d8e8d1d1205f4033804d051202bc37087cf0f5a0f6a33ecea50a1716fc6a343f98256194c61a43598ca619446a68d470bc6350a1abcdd90e3a45c2185c93d04fe3922003c12b029e194c3288007133e0c2c21881f9127e4aac1ab8e291d7e036405e88e50bce237a1abd2ab07f10c2e0b98357000e267c0958067024e053c02686630cc2194c328830b06560cbc19882c10a1624fc094867d050602bc36f87df0dde0d6406c8ebd017a01b446f816b0b7e20e40a68dca8cfb053c7368df901b2048c07280bd24ca01b40a68dc08a17019c026867d18660a0c05786df0fbe1bbc2208359809a39fc703430b86ae001c4cf812b029e1be449f8dc70a160d641854dc79d4e38a406c8ebd1b8d0d6632982f11aae22641ac430b8ca6194473a8e65061639b237cc4490cfa30cc37c81e91aaf194c32882f10d0630da619c44908823b0a33ec4411cd90fde0578dc90db90d6605e80d91d850d5e0b98357000e053c328832f058246241828359133e0fdc71a435786b2001c1ab893f1d52142e4cf83f9825607a63298e6f1d9244d417881e91d6d0d5e033804d06b2001c8bf80af0dba1fc43bc899f0256194c323865107f2142c7328e29226a0d5c752450b8dc21f3c3d6812b249237d21fcc93f06b3001c4cf814f0ca20d64197918902e60b04224812907ef019c0268e63050602bc36f87df0dde39fc6ff43599c76001c4cf84491aae04ac033804d0ca6191c32880af0dba1fc43bc850b1cca38a489a8ea51d520d5e2df8ea1186635241f0835706b20bcc33e83f707f2441a285c007133e11246ab8067009a02bc37087cf0f5a04ac3298eb30a1639bc1788c349c7705f40bf8ea8800f053c30d86511d32001a71ac5f71c5137a600280589bab4774057422b84fe461a003c00704563a9c06c812b029e194c6ea893f1c5244d46e3cea5017a194c0388dc711bd3756003822b0df31104753422b8456194c2b892ab1d9210ec7634571886224fa115c0070256053c32986510ae224fc1158e591cae397c185c68301b2239405e422b82fa019c02680070ae224fc6ec80af0dc21f3c3d6812b0ca6194489a822b0df20bc4619830b186d1be60a786f91d7e39bc06c89a48df305f41edc12b0a150c6e0a69118845705f4033804d015e1b743f887790e4e1be409586531d860c6c8b980d905e206bc1ed83dd113204dc11583f300ee052411d80951ba915c60be80070256019c02686530ca202e42248dd9015e1b6c3f786cf0d86110475f8e571d861a0c61b82f11cda15c44c38239046a00bc71d801b004a08ec91b807901f205240848de89b9f19448f74dc98fe21de24d2c07101790f8e03983ec800f112c0958067009a194c6e481f9000e3aa4727817f226a3a9449f8dd91c5202bc36d86dd0dbe1fbc3f887df0d861be43bc86ef1d420d4400880131c6a0ebc1d6856d03ca380402b811883f3194c21a84331d8d001e0be8dc90256019c026893f1bb202bc37087cf0f5a001c72c92491cbd001e329913500ce05f402680af0dba1fc43bc812b0ca2001c4d28dcf05e230dc1f1817d00ce04ac36e87f10df207e26e7c6e10f9e1eb436e87f10ef205f4095806724f60c6a4d2c3af00ce05f402680af0dbe1f7c38c86dd0fe21be409586530ca20d440088013075a04e42b681fb03ca0c4402b89a4800f194c89a86dd0fe21de409580670ca2001c6e782f1186e37d41f1c3e32511373e32991350dba1fc43bc812b00ce194418d92571b9d001e36e87f10df21b6c3f787870d8605f40958067009a001c008805b24a204d292bc6831a993ab602680af0db61fbc361805d000a07926e4c12b00ce013432986470ca202e421892571d5205fc89a84491d4a376471480af0db61b743f787f10d9e1be439387791d42001c008801306ae0d6409c8dc91cca0bcc2df8d49045a0f8433e85d707ee441a6e4d283046a372411d83fb00f93a861f183dd1cca0fec9418dc89c6b194c89a8ea50256019c02686610cbe0d44003801106a6017409a8ea10426082c0a48ead1c6a0efc2b0804b17b210ac1cd52898d063ada93dc44b0cc2194c328865f1b9e1a0c284845307ba339c91c92830855373e75b8e6f07ba4a0c1fd8dcea4af013409584490862019c0be8dd9015e3acc37087cf0f5a495c0be84310362142c7044eb38dba1fc439386f902fa019c8b9831b07b63aca92bc17d086239642858e5e9d671b743f887790df205f421880b5017204ac033917306360f7417883f307ea0fec09b8eb31baa05240228090a4a3065422e4df588961974330851b0256194c764831b0a2237d291dc93f1c5148ce328861b1d330cac197833b05b538f63298dcd80e60fc26e2cb1b163e178c5934b23a2de381238ec27d050e) (ReplayFast.packedGroup 6 0x362c6c08051058a10ec01c814d0186280c8fb83d713f9051e30d82df2366051a18dc0070cc619846d991151b56355c6c9928302d60c6c6c043d98cba198428d80070ca644546d58da90a2230c21acc0071b65051e0038d9305e2051a185c0071b0d0bbe0038d9c83f3036422080bc829f49ac03e4147800e363c6c285731b6504ae34082ef07f104a60038da48233001c0688da880a7364c003c651029e0464003832b065e0cc416091d10ca601bc0a7814701ba46b40a4800722de05e47044007a41e0324094899f0256194c0fc806f029e051c06e91ad02920464328832f05820cac198800700a626548ba822912b907e632891790dc504ae08c8129029e194419782d30656198c32e812b069e194c037814f028e03748d681490232194419782c106560cc44cf804d0a1626548ba80b500d246c2095c1190252053c328832f05a6001c70c4129819204640a786530c361944094832b065e0cc4160812b00de46b40a382db0292009406e833b04720c2c8ba412b8232053c328832b000e384c13c92591c2d04a60a7865303f201bc0a3802504720d640958119000e014c026865107b204a4256843b243617942f39239041e2b1c113913087b315c41acc1f90ca601bc0a7814701ba00948d6814902320134328832b065e08e419882c1132a45d403491ae83f304ac08c8305000e385c70f8e1303f210c421d923a83f3083c0038e1f00d604640a7804d0ca202bc91a86df1c2a1f7c38c9203065d04ae08c814f24650466329812b232e001c0958e011c36194c037814f028e03ac6f2812101ba00940fc80c900a601ac08c8e4f133e39941f685bf1c520f641ac81831d510d660268359015d0f662188ba886b3013438e4119825638040ba81f9025639ec0038e011c36194c037814f028e03ac6f281210192482436187ef0dd6037402681188257194c89a800700a646cc095899f102246cc095899f0dc6194c037814f028e03ac06e80c91d0e01341ac8e051bce39ac090806907b202bc9558eb687b301348d24359a36604ac4cf86e30ca601bc0a7814701d603740648e87009a01ac1ac80af07ab10e421d8ec886b3001c029899f096e013436f87df0dde0d642df874a86b31b7c3ef86ef009a24f2095c12b03f246cc6ec83db0ca601bc0a7814701d603241ea83f106b10f568d98dd903f20f6c0038053127e088c1ea867d08760f6437c43d5a49e08ec035865300de053c0a380eb01ba46b40a480c9009a02bc36d86df0fde1f7c36786c30dde1b941ea917b1bee376c03c81211b7e016412e916487ab01ac02680af0db61fbc399823b07a91b960268dfb1bbe1b94724493f957224fa1edc0071c4a1b8c70b8e1f1c2601ac21d83db030237ca1edc20f019601c4003804d015e1b7c3ef87191be60b141ed81f2927b479c6f8474ba3ce377225bc74b1c1d12b67418e610b7e3a321fcc4b7095a441a1f8ce551c0a379c10782c5024236f21f6d2771c1a39820fcc00700a6194c8d981f91c524aa41fc81f9a366053c33086530cbe07e4556899f0a1624f4371844b00e60fb41f88eaf01792ab63299135236607e40a7850b15592ae6329806f029e051c07580dd000e014c026806b087616fc7228ddd1bf204841628ab9022d24fe095865300de053c0a380eb01ba013473a8ec9127e01a49558ab98de21f3c3708eba955b001c3288e251c261b8c4c38e111c46082c3418b268a17198c33086530a151b8e003916083f346cc371812b03f2267c74391b3133e24f432980b9029e051c01280dd235a052421881ff05822ab475e80c91c0e39b403491d6955b02d4003805305420cc48ba8aad0b7e2c8a556d16f1c1d24f60038053029e38847128ebd247907e600386e3025602e48d9814f0ca6376449e8147004a03740758239226a07e249ec4411c4107e606481f88dc702e48d9814f0ca604ac556899f1d0e24f40a3802501d61b8c100471d83fe1b7c1608e9e8dc715b44cf8e87000e04ac066843100a601342c083a5157201a405786db0dc61fbc3d786c30fa22b3c2df871d0d0617ba567c0cd009a383c6f88ecd006204841db805a9573194473a8e6f1ce61a0c1db8cca955b04ac8d98dd9019a02e40a78653127a051c01280dd01d608e489a81f98862001c029804d03f201a405786df0fbe1bbc49f85bf1caa38143728de6927f01347078df10dca397a0fcc431017201340fc8e451bf201ac16280af23be48b249ec0cd086202e40038053009a194c7129135247a387c4c39283046a01ac7088dbb047602bc01983fb23ea01f2408c1811c1e38143a5c5bf1bf11b96162922a8a1701bc8d6814701d602f406a816e87f3001c0a786531c3639940f4c06f03d107e6003814f0ca6387c73581e9a3b6051a095c181030a3822003c0c90256053c00381e9086202b43a5850b0252002433e81f924361b946f5820f07f11d2e0f480070256198c329865d0e96142c33e881105e20d2c472c333180520460f4850b25563aa23a5c1e9000e04ac28592ab0cfa1be421d871d8ca63b1a37cc6630ca619747148e7500e2467c72f834b041e0ccc56741f983d24aac0fc8ebe8cfb2dec746450b8ae207a21fcc04d0ca6194455c8b0315fa178c11385bf10210f6e0d38237047648121e9c3f308d907e60fc81e886b3194c3a541e9800e04ac32991b303d200241ac8aff041e))) (q (ReplayFast.packedGroup 6 0x196e3ff865a8ecb1ff432d47638fea196a3b0c7fb0cb51d2e3fc865a8c231f6c30846b78fae1842273c7a709cd11ee3c7847a802b1adc00a46b38d660052357c6af00291a9e35380148d471a8c00a46e381920134371431985e205f4140831884570144115473981ca013c8e446e182e61b8239ac621227d1cc6023913887d301cc1f4409780da025a049c06d01251596311856487d701cc1f5423380e208ca11bc071046d1a4e32886928d1b194434646918ca21a42265c6530995133632984cc8993194c264409180da0242047c06d011d025603680948ac7188c2b1456b8c4615aa2b3c6230acd15a63118568892f189424b46458c4219120a0c06f028105160378144899f194c267472d879e051a11cc07104711c9e00392228e4b001c6d5471d800e36a238cc0071b411c560038d8e8e1f001c6c546fd800e361237cc0071b051bde0038d808de3001c6d746ef883e19e2375c6970cf11b9e896822c8d8f083c0678173035e019c13c805101c204940a5803124121b0c36286c70fde1fc43ef86a30dee1c5439286e70e160054370813523da461c11681030342149c23c82f30c62090426d91068dcb176433c46e38fba0162370c06701c2052c09946df8d8e1f7c39b82968dbb1d0c36dc7d50e61059e065920882cb059c33b81648d5b1774136468184f6033c19982908b8301a40be82f10b8204ca33ec2090525179e323829087db05f402882c50e1d08be027926c815f0fb41179081216240bc84f8f2d200e048c0bd80cb035e019c10782790bce19f47ec804102f6032c0d78067041e09e40288149096e48dc02c8061015e418401a83af01ae020c86f90e1076e43941ad8561073512de072817b0d861fbc37591d2815f032c03083af096e08b439387f10dba1c2405781a108621434228847121c112de0658059006a437c036823b01260fcc20d84b68cfb03940bd80cb00a2466490445e78bce032c13c805100da08ec11e90610086023c04b80d707e612de87090e3063712dc21a85110db61fbc3c3845a845f0fb418d906f20d63c2480e8ff500d20bc40be80e50cfa04cc0a58fbd1c560104034827b046208bc0d381ab0476076c81f467d85e201a413d86fd0f9e1cac118822f034e06ac11d8739207d1796091817d01960134178806904f61c3c37586f10dde1fbc3e787df0d8617943958761045e0a3c90c45e5809a01a48b587af0e5a37a4118431b850a0c6c1628feb1ff23bcc7fb8067041e032c17881af04621c9c3f887351bad0c6e18d8ef5204e3fac0c08db886370a14028806702fa179417881af04621ca439387df0fe21c643af918724320c6c323c33105c517960be867d21250fb632385e507da41bc8358f09203a3ddc13d806905e2032c017823f045e1cb43d786d7198d0fb616283ed1fd5179632385e50c8e019c0be868120de41ac7848ff51eee09ec178804d01ca08fc356822e8d0305f40338051050a1a048498ff905e206bc07282310d5b47543944681850a01440be80670d020bc40d782310e521f7c3778719230e083c77980e502391a060be867d9fee36e478a4647a10242c4817909f1e5a3e4413c8067035e083c065823f0bcf39e411645e5a03a3bd48138f6920420144142820f00ca08fc8fe45c1846215ce5dd86fc87db019c14282c51ff23bcc7fb8f5f041e032c17881af047e39e4118434da2d60d163d78764863742ac1078f2285df0d34335834483631d9c3bf41478ae2004c328833b250e0caa0a1c7ef0ded004e0098570825701940628249007201e2009c0071b3a001c6d280130286267c1f6865d0cc60d2c0a3806b000e365c0678d85009e0604199812b1b06037c08f8dab0872469a095c0071b26365c33186530c8e194432f92471b0209c411f8b4f16962d4c59d85bb0b8204ac6d541438c360b7c32e866300260d2c171411981be047c08b401380260bba053c0d50541004e0a381270026029c0d8899f000e36946c991e90b7e36ca009c1b1133e051c0038da51b2647a46d9801301b236ac34182a10b7e10ec14080071b0a013c0bb806b0ca20c6c4e080af023e030c6c192471b01004e003899f1b2616fc21d82811b0a013c0bb806b1b52046405786dd0fe21c9c3bc831b028608ec116801303560f7c6c583fb2402360218dc6e10f9e1d8c140800702ee0b04198831b063915c60038d9a83630bbc0a3861b05be06c21f8c1cf22090f6e02780511bed06c609380a700de001c32986511b1e36946c28051050a01ac0bb82c5036236cc21d85bf1b26493c4c392830476362c6c080c30072053c1eb8bdd06371a0c6d541b180d6014400392431b52046421980af0dbe1f7c38c8dcf03f6069c0d782391b25051e18580071b3a051c0d8865d0cc60d2c18d43d9836a078218dc99f07b506c600381b11b39092e05786e10f9e1eb428341b1825206c418d42358d5a08c20d8c147133e490c0038d9305e20f620a3c30b05de001c6d28147046a12b412580071b1e0d64067843b000e06c46c24235828e0fc40388235047206dc11d8571049605f403384ad000e363c067922900a20ccc8c244b781a610d405744ad800e365a1fcc6e1015d0fc632e8663028e0d2c1edc0070ca6364c6cb911505e223920a3c0071b0e001c6ce80071b4a46cc6ec86630cc2186c16f8147130e4a0c0b58067000e194c6c78d851b66) (q (ReplayFast.packedGroup 6 0xd46e783b300ba4054361864323862eec1744dcf817e02cc13b83b7169e01726e5c495021e009407681e30ab6187a6ddc35b07313686014839a998f02fc0598277076e01845a7c6c31b421b2a2f2cd9d035e014413b80690bca08241078eff1dea3cd4021817301a636943b892610e0e4a5c116823b051e023c0a481a30a223cda2f2c5e50ffb3bd47f586e7824624ba2f2cd9d025202bc32385e50082010c6dd8cc68bcb033c0d7827700d22d3c6e3892f0246380c321893f1fe21794176816102c60cc419e87fd0dcd371e6dd892e998f3504663814b1f692d3e5a7927f20292d3e0b980cf035e014413b8069137a048c80883b7169e08ec04983f31b1e370621a90129b7f26f46ddc12502463e826dcd25f243d3676120901c9b271dc48da4d8f8ee2473a5d4c0cf16a5191e12080af0c8e02cc06b8f35019e05cc0d7805104ee01a46d29261231a1cec0f982c124620c9a323c0af0482367406781731b1e3cd477980e51b4604a4020827717523bfc2f2816102c62d4c11d8093083e19e46c98afc8bcb01040d7808f0c8e08ec16085e50459363e6d18129008206bc028827700d23694930918d252e07cc11682c1047608f404780931dfe05840b18d8e9b67487c94c81349b5f05cc39491e3243e3bca6d5c7790bd936a68fd92271b4b10d479b4da18e7648c46c14d9d925e3bac6cdc11f1de5365e02c802f1f15360e0d78d829b270b043af822a9b1f2bf46c5c6790bb207722b9c1330ae608c2323c0430c8e0244089826904ce13dc57e86789b0f0b0402e8d85a2fa08aa6c1d1c31b0307cc16083269aaf1124888447788ee040a6a0c0cb04ee08f45674cc7835e014413b8069198e08f47da8e3701c2059c01886c30d8a470c35486a3108a07cc8fc82310a4e040c31882f308ef494c23b86b70e79331e06581af04ee2b3c1168fb50e5248940b345e58bca1ca2601cc030cf130ce16082e2980709a420f809297bb05ec072921e97770b040f9426f889202f2135c26f0cea09aa5d4c1af127f09dc11e893e96f70d6c1df839c96a706bc5a7c277127d2d2e88f854e8ddf381470186ef20212a56115919b0e7109061208f090436422410a8a948c7f0cf431f4a95a0ee40fc5a58ff501ca190c1748a9505d92d2e72a8e510292052c7de85578fae1cc42ab861e96770cc41934241819e3c241208f77047e053401780790da6489402c85e782463fd2120d07704823ef42f38ff4960715840ee45e78246010406785e7047608f481f84b700b2018401a908316064214591c0d70836024a581c3af076e4224472c4950ac21ece1ad839c8c8f01040898109011e025c01280d70f66078a2f3c27702e6033c09188e5058201a42f38059000a191c37345e784ee05cc067812311ca0b04365873b0bcd2bf619e82e70d2a0ca2567c1ab006608b494080588483013406781731ca609dc034814b024a038401880590d861b1436486cb02861dc4422870d0e7604d408181a108ea135427e84bf0f3a1fcc1208292957300e40d58aad80f249d4116422f845e08b2501d1e3243d265613b81ab127f39e4116435f86be187a49ec04304d2108c04948e5a2d61ce494b9127045a1b2400280588d1701648c787388c7f18fc172432d8d160cb2453c6970d19204602c88038d861ffe1f7921e8ffb19e411d855f03b91fee3b287b10a291d7e38d912702391796917822a815f179405782c10ebe42c481390931e320a0417881af04621ca48f18ff90ff3048c39c475f8bca02bc3af8f1505821f4c7fb47f78c8616c23afc5e5015e0b043af8f2d0fa6401a3afc1af04f20b043fb820f1dea0ccc1788319046247ec3af47f7835e09e4160822b0e2e47ec11882f11dea1f4c7f547f581ca04722f2d01d210241ac83780af05823c242f28ff48637034c18d47f182fe46a2373c2770dcd053e032814e83cb01440f247ef80a237523f3c62b247d17a614385e88fbf030c8fb47dd82ea46da2e0c2810b811a260348688897b033425e47db84f6375a3dcc0650f711f5e0239132823305d408c47d582ea474a3e9c1751b711f4603288a68f9f09fc8ff47cd8c9e47823e4c64f24891f1e00391148f83011c0ed47bf8c9243f23dbc64922a90176026805c80b3013402c405f809a017a02dc04d00b5018602680608b8f192c2e345c98c9617222e2c64b0b89170e32585c28987193426144bf8c9a12fa099c067026507ce02881f280fb019403e422d80d208b209ac067026904e6033813880f3019403c43df80d60f7a09bc067026d07ee02881fa83eb01440fa411d809e047208dc04f0235045e027811687bb01ac1ee43e180d60f8203dc06500f501fe032807e846301a411846858c921a1217ac64f05e9131632684c48983193426042fb8c9e0bea17cc64f05f10bde32782f68d0f1924343474d8fce1d323dac7e70f7d1d8e3fb87628f031fdc3c0472f8fee1cba374c7df0dd11dc63f78e328d471fbc351476f8ee21dba3adc7710eb51d1e3b887468e471dc439147058ee21c123d8c7b70f691e8e3db87a28f331edc3cc47858f6e1e123bbc7b70eed1c0e3db87028f5f1f543e647ad8faa1f1a3c1c7d50f051e9e3ea87c08d6f200c35b476790061f22273c76709cd1e3e3b387d28f1b1d9c3d8477f8ece1e323bcc7af0fa111ee3e7847a8e1b1f3c38646a78fe21a9a3b9c7f10ee5) (ReplayFast.packedGroup 6 0x534120823b03ba158486f929b0e161c243839225240e1dc402d807b08620ebc1d983f308da4382151c0070d8e3a8c83090bd044b2f641308043012613ec15182251b150a8e1a182a289fb09fc03480510e5247ec912922f244e016403091f9086200d401783af0ada44447c9447784fe06bc034805101c200c40a580590ae61b0c36286c905e6050c8e186a3108a1c3409a822b23f2149c0d084790c6213f423b46e981d201fc3748ef5169e02cc06c8f351de605cc13f806900a22ea419382c10e72449c6d283f897530cec7914b4fa50a3c8a3fec7fd05352bf61f791b4955b09fc0d7806900a247cc9178d808ffb08ec11646e9826e3bd2371c72923c6046a227c4d30e9508961a082a2826f1b1c79640e980fe4074729906b1e121ff47bb802f01821b8c0a6817315fa113c141908b054202d406c90850dd2016c3dc86c30d8a1b2412382250286481c3868133026e01ec0d080e909ae144488446e9875e0edc1d9908921060d6c2be83ac889f01fc80e906b1e121ff47bb8173029a0304017804d00ce093481f86e901b24214556805b0d861b143648771240e1c3403d844f03412ab6060802f009a0ebc1db83b32112420c025856106b62ab41cd86cf07e601ea374c6e900fd2bf619d9076957303642364aad80ce1dc421a908690231a6434747fd80fe0354374d077250a1b8e80e906b21021b1e178895a89fb134c0268771159e13f412291088abf13dc33c40af83421c34357407f80fe02bc8554557858208aa25bc1a100f60c6e9038708815f01fc0579096845f00bc0a686e282cf1ba436940af80fe40a411781af04f202bc11f807f029a090479140af80fe40a403f8f8b045e01fc0578f2302ce048c7ff41679ffe059c020820f1a82033c82c831b0166035c8668cc721a212dc02c80352186158424a8b7a896f033c13c8b4e8637083c0b3804102e6033c18d8dc70476024c20d84b71776430a18dc20f02e601a413c8051219a2ea411d809307e60c6c86741679d221b1c7e7407f815e059c03f906f204e424c7418e811f0609fc0b9814d018609348278f190abe00bc3fe8fc71ff2039440882130aae42da3fec27f035e05342af80c3049a05cc18280e10ae60bcc3fe83ef0faa3fe249fc0c30d8a1b24903870d00f6067c26b910e849b090c55c4241805e0304556407f82ce08bc13c80cf00fe40847b481af047e08b439492251fd63bd4107802f0246016203fc07f04823df412687ff82463fda126c02f029a39a41078173019e1b8c02c86c30d8a1b240a192070e1a01e403d81a1049a137432d875b1fee03943e990f102651b9e15482f4848309e40d786e7005e0902373c20f0dce3d7a03fc07f1e29191e929915105e90f1e203807a80ff191c77987ff005a06bc0b98067019e09e4028811f1db63bac11f814d007608b479791fb252e125491386d7021e01fc01383f307320f1c6d28f3491cb0cc461947ff835e09e43ff46479de609e40d786468fff090476d464781ca3b6c11f8daf04590906067814d047e2ab2117d01d048241aa0b3c0af0252059c837902721263c640d7827f0abe08bc85a86470416084c85b87ff1ff1200e01481e08fff05cc072855f209e032474083050aae3f1c0a5857305e61ffc3fec707033e0ae439f876b0669155e32182ed05d2155c19882c1029245ba323c55f019205cc3238ff901ca2042323c0d7005a00d4859841b012608ec3e7856d2225157e0918ff8845f03240b98ff904fe06bc072855f0416084c82790b70086191c8d18035216615840ee823b045d191e74083b32166158431fc1bb03c1157e0728a9505821ffc3618061076e49bc85b441da43e449c35743d1888211aa19ec56104d3190c2d94167825202bc134906b1cce408478a805104f2083c06581671f8601047fb817b01ca048c3e982c1067a428c06b841d0c8e411c1e890a70c7e099c0ee808f0abe058433c43d19fee032c1078803008201848bb83af07a24282323c1230bcb200c91b433d9fee40840bd804100ce0cf421a90a4867b048c3b887dd0d86411c02c8061006a0ebc1db90a111ca429a0b3c0cb2042019c13c8051060a03840188173029604940b386c30d8a1b240a18771108a1c3437081350206068415482f508ea135427e87590f4612fa134c129015e36740d785e501ae191c104820f04223bfc6d18f3900861ff420e855702c2190c176833d1805099e13482670cf1107606b8163083a02423feceeb1b363bd47758ef304ee052c0b980e1019e36bc116828f1b72067a323c6470ff91bbe90a87f28c8f179406b80cf0896367405786471b7e01044de812315fa40541e68643127e08ec047809302c2058c3778b53867a0bb249fc93f0f9d2bf602080d708962d4c11d808f012605840b1841b0dde402c57e8035076a361a6e3c0cf01ae06bc028827700d208b439491fb244a478c913805900c210c40018035075e11b420d87d520152eee01a8058927f15b42d845e59b3a06bc0288129015e179405f893f0412083c1088eff1b463bd479a8f3917763bac2ab808102c2058c32181dd05da157c6d4c33d0cf12eee0b9814b1b3609dc0348da9045a0a3c0cf87071b4a1dc249fc0af060a24fc77a8feb024635043e68ac0927f17946ce8129015e191c05f81af04ee371c020892f0246380c808893f1fe22d4c11d8dcb2016))))) (q (q (q (ReplayFast.packedGroup 6 0x10541ae83989b831e643b24dbf8b9a26526dcc7930f7a152430584869b5f0c2417c4da5871e125a6d1c2a7061a0b2a6cec7610f5e17226cdc38f0ad1365e3aa914724b5362e3ca87549b0f14c401544c389fe130a6c1c7950911360631386389a831f8c31c4cc7a4c6122430086389867041c24b4c038a6214bc01547fd89aa1ff25a7c0ff02ad2c0e3d78760959f196c2fe863895731fcc154921505f52a5615482fa940706dc11b499580d601a43ff493fa4e218e247dd2630c711ffe29085c88ffb11d426247df80d610ec3b847b98032076a3aec4fb22860bfc05e873980da05aa18dc19f063601e2395c04501211ca602381e082fb05f40bd872882fb05f47f48183206105f60c0817d030a3fb2394c17f02fa402208cc037009e030c374811907de1b3a374c15500f11b5e31181e08d8f00d4065821b076a0172354c0c50d470ffc01d814e8bcf13d40b745c1888617d2226c5dd08590cf605a85f6863301e418d81a0854706041628116844b13a42644189818e00ec203807c814f13248d5409b847a265203fc09b00fe1ffc78a407f814e032477a82a3013601fc0c483191e45062605380d11e69029e04d833d014e048c7f540a7867a0a8c04d807f089a029c09182251ffd029e03f809b05460cf42268189014d13f606c829e814f05cc06c827f035e014427e82f1014e08c421892970dae048c0fc83c100da11b47af83f3005e053403d444d8b8209fc0d7805100d205cc0918fff089a498419d86a28bcb160c30f45c182e606bc02884fd014e048c22644fd8246401a228c5370c3d11366e09010867b0a8c04d807f1e463bd419e831981b20c649428f2c87db13e433c433d9e463cd418c8f2d04fe05cc034833b1de6039494280b3064e0b046d291d686333bcc0d7827f05e208c439592ad01ca0b142e0819306310a8e04d85e71e1108d61b1861e814f01a414082f10469026e053809b01923c52117d17d03e9026e05380c90135089619d8476826f0d7c1cc40e988820eb204dcef5014e03a403f809b026d07ae08784f902d5026e7918ef301ca0cec0d7809b1406027405f87290ff9029e074807f014e08bc112909720420cec1f6820b0426411c853920108ee3df4851802f03d63f0c023814d0ae642842b081dd03c208ec01487b9075e12541ce41eb9fee0fb410590470426429c19d92011efa11dc851902102a215cc850856101c20a8c033805102f61ce40f5833d047607721f6c305204239a41458ff702f603941f68f7d005e016436186c50286481c0a6807900f604d42eb893e87db3fdc072817b067648042f29046844b029c84b80a72042427c0be80e9050a08bc0338e6b1cce014403f892f0416411c1128f7d029a0fb401786ed224e481c36483f900f6016c21883f3075e113455c90a287db0fb47fb433d805e1ee403c845124d50a8e01786ed224e481c42286c900f201ec081805b04760dbc0ee85612141089606a8224848306a491b917d03e508be78a80a781d201fc0d7827f0dd20a8c053822f1ed200bc120820b0426406481b9029067611dc19e805b0d861aa427e447781b20a82120c02f00b21b0c81481af04fe1aa4116823b067646746c1422f814e08bc105901920520cec900422f814e40a406a833b2402406413f92a7159d029e0b9827f035e01a402880a7045e082c10984771f164164868802f0d8e02d406c90cd029a15cc12090c30476012c2b081df00521d748f987df244a0fcc02d83af07351d7621b90d30afa1b8e1df83ac8d8f0534910824088ef11dc19d806924c21a8e94b84fd89fa08b223bd28501b20cec23b814d048213f611d829c88a3114422684b688ef3e5421a8f96845f029c117429b886a1dc2117c1af04fe13f4116829b04620c143278d970d921c34362920705163e2c017822f048e05340d0807b09ba443a14dc1af04fe13f4116823b06760a6c0598d83064e1b0c1608059152a00bc7af40a78d461b2438684770416029c198833b20b223ec5ec447784fe1a8c36181af0d5208b411d82310c9e1b2438686c70dc611dc7e746e381aa0104047814925351b1e35186c304fe06bc354822d0476035419d829a8d47035491b80a7067649cc82c42a3854640bc0bb86e9054601fc07486a31ed200bc817827f035e01a402886c70416084c80c903720521b8c05a80d9206a0cf402d86c30d521d743b8822d086e08ec81c857d0bf20a7433d8331063a0b147f5433da06a0ebc1d9833d20651f062b085b28dc71b1c1099037041640647b4802f04fe06bc371805b0d861b1436486a90ee61c34116823b253605240aa80771f52011c3e081dd004a14e42b08111206611f41be46e38d8e082c80c8f69005e09fc0d7806900a22d3c371814916051b8e023827f035e3fac16286e3045a08ec5ddc7c1175300940844b4f9ed200bc13f81af00d201447d481551607090411d929b075e1c2438392070ee201ec21883f3089a11b481a46c784fe0b0c7f546a381aa3874003892f04164064112902886830d0433c45578d2e1a42151c6e901d201fc15180d501b205cc3638f9121c205342b990df035e09fc120823b049a41842ab8213160643922b9c02f0766101c02d875100f5155e85e802f045e016419886c32386155c17142a382e61ba4074892f0426082c13f81af00d2014403f82a30d8e41848728f91005e) (ReplayFast.packedGroup 6 0x39bc0858e891cc501fe737824f103a091c37788df10c601cc037807100fe007c00b84bb093a042c731882b1d92203a377c6ef093a21cc34e82af044e007c00b810b1cf620ec26984ff10861a441828e688ddf007c00b886f093a042c7574247903a218c127882d09a239ac12388e110f20abc0398071044e425c11384bb0ddd091e039806d00e20084037887511be01fc25d8246905b0bfc40e869d0c8a01b4037882d02d921fe28f9106905b1a7475486210cf2207405c80b7016220b42fa868d065e21fa416c0b9016201cc03685a10b4a177c238882d092a109a443c07300de13bc2664885910a3d841fa8f5c910b0fec1ff900c910713ec416487f853e0d1a431c02103fd20b6039806d105a0f341e58426905b02e4058807300da008c00b882d073a11c4213482d817202c4039806d0bb2396240cc36f1b81093e0a8881d1126093c40c8e6f1111209619783489033127440c882d10c6221c17f888b017202c401180170946220c41284fb110a11ac1cc883988a60dbc862482589a6397c327806d00de05b40798e4e90332064445424f903a2094663882d025a093c431482580e620920a8c1511121093e038806f203e089c4474151903a21e4127883902a2210475f806d00e2008403784d9025a091e157864f203e3d947f382470cb61d6c17b82c503fe406a0a8c879049e207441c884110fe235c11385d1055e01b400f801700e2138c3778f7902a2042c7e0487f91a6093c41c88410c9e138c3158e6b127d18463088799090d20f6036801f002e01bc087816c9073331c474424f90f223bc43f824f105e193c79c883909a643d43f187630ba220f279cc06d00de0bfc27c816d01e6226678c90f4849f2264127483789f610aa127c81d10fe18ac327806d00e220dc26d86390fc61cfc3b19253049e09147bc4e358bae230a43fc50d105a0bfc43f48ef91de20660ca881891df21e471a84df0c9e23bc2ea8e0c91df18ac26f864f127e01cc03685cb0bae174446188ef11a613dc1c7842c9c6b21e440e84df1e721e6423e81490c9e01b400f801701fe044424486010c723d2c71a87e29e73193c3f5876521ea397a79bc12d05ed3cb67d3814d1e9521ce4158817032a21ca78cc7e30e7e496a78aceff05753c26036801700e200840f082729dff1d1c3f686389deb01b4038827104d6176c7394ef38f4e1d0a775c2a701f20aea766c2a70575331e17f806d00de452243fc64f1cbe222c40c887f24b6331c3a388870cb620bc26988889d9301c4037883d044e3f9408f8fa49d8f0c443df4ec38e82494a40ec81d05d13afe41788e09d771f8c75bc73f24a53ace290854a9d5f20e446f82271cf739ec0a68e7b00da01c40a58f469d5302dc0398651065e004a663c4db0eca1d2c3cc8cc691871744461481d903a226617f81ea8b8f089c2e3487f80da01bc07980fd02da13e4443481d893a2072417c07300de13ac266481d9042207443f8819105a221c15482bb09c61d143cc848900e611d44448225032a222a412c2251111208641280f901fe2082412c80f01fa20da40ec073104a207427184d509b620e4112883a904b20dc41081950942234240ec81d105e0abc15d87450f32122423a8e6f1071207641282a705761d143cc881d00e6089444c889b88ea122240ec81d032a226a412c01f002e042401081ff00da01bc737882509423aa4757812d02463b7a757c19511b93aa67ce814d1e7d2096157806f104a0aec096873d1f3a3e8c90a82c505ed3a9e26e874a9d4b1224751c2bb1d431d1c3cd41eb80da007c00b806f03d6059274fc0170042076a74cc02f00b13a4634c86909d1b0a841354e89825a2382377c64f0dde0bea743c2fd00da005c038802122563a0e36b82729d031ebc3ab4e7f8ec21e9c2a44e7b80da01c40378f6302aa3e9273cc27101620a8273ac52d0c3d39ce00b802103c139be039806f099d39b632787629cd723dc2e888789cd3193c7194e6791de173447b4e618c563982403d14b100d399635f82ca9cc701b40378f6502aa3e9a730c2cb0c721afe35f87ec9cbf17444474e5988e210aa72bc2a922393956039806f09991af635e84889ca705540a58f6a9ca302c414f4e4f88ea360e6c1874a9b8337042434e498cee0d3a722c1bd040138ee8c781169c6f01140494ad995e22b7c1b88ad89c6b1cfc3b1824f057d38ce2e882270fe6485417a4e2f8cca19740e1c1c3038a187a715c06904ee4982371c35b0dc538961f58dcd09da132a711c06b08721dc2710c21b20f93876142818523e5386e0c381409c33110423642f38c9e0bcc1034e178b32330a70ac5930b1a32f2400c8010fc1384e88186349c2314842a74e0f87f60fd47a74e0da4e243d2704c4490d190d8e1b1868d0b060eb204dc5bf0135381e01783fb00f5380e11f8e029c0b011c0874e0380f249d43094e018b7e0f7a6ffc0df01ca3d026fdc04f234d37e6025802a9bef14cc30f4df585320bf42ee808504e137ce2b485d90bb6025a6e7c4451b9d37c60ba91e5023537ae0c383269bd3126424f83989bcf09946f2c0d501251db68a3876c9bbf0c4487a90fb22a5377627d8ddb811a05ba6ecc51f0a95375e34e86789bab189c360411381d60502086c11300320432237c0d708dd373e1b083ac87430af4306854e872f0e5c00e83a09b97035c0494dc7808a)) (q (ReplayFast.packedGroup 6 0x15f436a49c9939207340e789ea939327240e889d6a0d7185430c9061a2c6080282cc6290a3e223c31a504f89f605ba817c155205d411e26a8475090d40e626a84752071407e01b901e9fd306a47f4451986820bb228bc5170a3140de0ba9036a07f0b046f5431b81860c6a81cc793090d40de0678dfaa06b05d4819c0df243d40c60c1921ea05f092403c502989f2125a28cc5190cf1409e0aa80c300f5407e0aa84b682cf00dc0618166a03b12a480cc4f7092d405613c827f1e21404e160811a80fb092403e500d8a5a158a3c6c7e90c751bd6283878d0de90d061a18340a013089c87850078e8e0afa7ffc63522b20aea7fec0cb041e09e47fcc7711bf61b0c00180589fef06bc0f24ff584fe47e2120c20b04813fc640092169fdb48bc0fa4feb8072053a7f4c2091c653cd69058ecc9c87390c0294edd9e6a0ffc76e489b89aa226a77fceff24b53f9e105905a9fcb180c15d4fd98fc61cfc7664fcf8c6a1adc3f04fc78a4217342a54fc38a5a159275fcebf1e193ef62d985b10a5a15a2161c28505853ed639f82be9f53048c7fe416782aa059a7d3c3ef022d369627b8da49f4b189c3424fa38bba02342174fa18612456a7cec17b23513e563f18f938e7e0ae27c1c1cf24a53c6678c863a9ed707442ea855082cf01ec0b381029ec3176c8954f5d85c21fea79cc5db0cf13cde07e848e9e373bcc15c4ec99d923b9c08f8ef09d93048c0928f9e8ebf1d7c0fd4ebf84123c6a6eec3011bb93abe39f82ba9d533ebc7db821b1dc13a2627786789d073f2477282131f7139a6750925a9cc7083c105904c9cbf19c47414e35a31e046a719c27903c9380e277816e9b6706a414381f48dff44841d646d588920eb2344c58116ad0bc68b181fe82670bc411f86890266000c0078db28d131bfc8e692970daa1a2400280789b6709dc70147f582f61fd2479c04f03064982461c3650c3d22de13f81fa915f060408e489189da21e61f284c8903305ec072814b023e36ca3d1c395008e15a21fec6290c561a5c2ab88a707fa1e8c24c8c4911422e9461585f1064a02f4625849f182620644778c1e903318042fe84e10b9e20623d1c4d109e613a42f08c1f186a230c62543fd8c5221e46b785570c56229c43c8bf3064a234445b83050c0618042fe85f11a8e224453c812d05ee1d543ac875b0f2a1e8c32d84c5115e13c42798d2707fa33fa457c8f7017a1a5c30084991a4e0ff44778cfe87fb0ff42434891914e17c447b80bd0d2e18042fe84f50932146c693849f08ce39a46628cff171e0dbc2eb8dc090f3234445b8557114e178418286970c5218ac30185fd1c6621e45f7889117b62cd42f888c3178e13cc4578323030e2ecc4a68193140a0234180816a915f13cc479487991a222dc45385e110f213c427984f5115e397a43cc8a70d2e21e4221851a90f312642ab83250c0617f418288b71c66234445385e10d2e19443008e351cc6005c011806d10f2238446b88c31192146c22685dd08c60d9c1ce86230cf2121c18087911082485479b4e638d2e155c45388d1064a180c2fe8305116e38cc2f088f31cc6146c45385e10932397c4578e69817a035c72c4e6396f2230c5b24e5f9a1e230c66a4e59860205ac2f38e4f81d6459a457c8a70bc23964314862b0c06180472780fb032612246c588ae9cb3268446189889c9f29744618a409c6b01cc1f188f3817a23be233851a91a313a434b88d0916f229c2ab86970c5218ac2688499116e234628d8e550996229c11284470aae061c1b080bd08ce0faa467c44706ca0faa45bc697116e135c26a84d919aa2f4446b8d2314a20c942f8886f08ce02f245bc69717b6350c68788e1064a17c427184e1017a297445b8ce2918717f42ff83d70b9e22f63b087af0b8522e63b3873c915f155c18288af117221ac5ed8ba509d2132c09382f69173155c1828c7509d2132c09382f7181122be2ab88a7060a22f464588af176617c419280bd191a302417a82f7044e049c0968b51117228aa45ec557114e0c14435832317de22445d285f105ea0bdc05e8bf3044e049c0968b35140a22e61808081229122de233886e916b22d448c80fd149522d607c80ff1321224e10080210179223e3f187bd0a91218e2e9886291171a7c89443a186e60e84245860b0c1e153c77982ba87431e5c3cd87a70e8e0e82444c60d0579220e1b988758a421522439c6010c063a92437c4f50a3521ae1908e9090d3373c264486386e216642a446ef8a5a1bba3c1c7610f06102a42ec3010bba0234138484386fe0e340154839808a025a416c02103fe207405c807300e217d4448885d11e623dc0f7882ba0d241dc2df907e8ff71a74322476581e60af2117c74b228e0ae20a8c22f00b901fe450807f0942054447f46ef8b46158a25fc3050d1d093e26d82af062239a2123c2491ef101fe0a888ff103a02e4058806d0046005c34e807f048e127473784a30c8a220c2358399049e234445c88dd1182135423a836f090e3e243c8879d097e0fec862424f903a1a74251807f048e127401180170c8a220c1cc80b9016211ac73782ff0c42193c75487650dde20e443488c3049e22fa377c867116e1bbc127c475049d1d9643588b5119e22f4377845309a61fea377c5cb221638d2127c4db00da01bc3b2879902ca03cc2444247893a210440e801f002e) (q (ReplayFast.packedGroup 6 0x4b9e3f9879d21fd4b961c792e386ba0faa970c6271e294b7e96f85cf0ba22da296fcb930bae340a96ecd770ba22e5a96dc60109894af695e85cf0ba22d9296cc45319694b5e6a385d116f14b566ba85d117294b4e95e85cf19c54b462e88b34a593183c96450d98be64362967c1cd05714b36298852d0dfd4b2e2e88b7ea34b17648d252c9a3c2125a963cbd509ae2f0a962c1c724194b0e0dd81daa583049c2624d498c9219346a452bf839a48ca932c64d24c94af667f85d7171d4aee26f84dd147d4ae61ae9116a56f1a543464bf78c4e18ac5fb52b59ace17545c75149a29217f43048f14a567485c958d1050fc618347c952af8c063c6a8bfd17f0c754ab626e84d319c14aa626e893ea537073494d52a783a2073c548462d89fe18b2952c5350c3d4a8e0e881cf153533c60ac849699cf33c426984dd19cd4a861538f1497af2f7c2698bd699e333c426b8d3aa53f114c28a4c61a0f2083c7924c5f98be318426b8c7298bf134c26e8c5ea53b28942698a26a537189c900529981e63b328a4c93f0e96180c8a452938c72071c8bf4cfd8c4e18a467e5291839a2c12947c2a723393fa60678fe8a5130c3487a87e10a1e43e43db4ce999d2137426f8a3ca50313944ea4ce999d21394531527fa4fe33c42728a6aa4ff137426f8a44a4f713ac93bc04b008e125a93ac1d1249549ce93984d309b22922939cd0909be291a35dc6bb0c691a162e78684a4e317347098874a4df17543b14a8983a2073c544526b89c649aa8afc4fb22bd49b626a84e119b9441e07e84888a7b14f488352598e8e4962935c4d509b6295a342c629127d18b62f1862d0d09499623a8dc0a4bf0a9c1038d409b730dd46dc52598c060ae292bc4d509c2136c66d525181fa468a927c4e32455492e0e68af0a4933a8c2475247839e2a72922c2e105ad48fe15386310d6d361e2b585650726361a91ec1cf151948ee28e81c70ac936766ce90f49107166444152238c52488a91cc043012d48d60e89233854e0ae2803d0070cb548c63b087af170533ce2e69230970714942f185c296c72e0c2ea85d316c52e0e5c185d719e548c62e885cf16c148ae07f91a298bb31749158a3709ba2922915c4df09ca333a62ec4e109b6138c51d47c598ba139451147c38f861f143a3879924560af2916c28b04d9468e43991a2a457183c246436586ca14da6ecc1cf1bb1488e2c68634a1c34384246522186c211141f54f958b9a1d8a6cec2a71f2922f632585210b9a22f2476cd9d11d9486e199868311654866328861ea41310fc2385203a4b60aec1538ba0961f167c2c98b0e934f065c0c989a697470a9c5d15201a2fe18e28acd1590c7547fe2cc8a32a3fb373421f842ea3f3065c48e51f7804e3732619c4f7072230ca47dc7550c4e23ea8fac2fd1bad47be34a8690a3db3ef42b551e9804a08e28d3c0bb234d479e0938a94a3cb009c00e810ea3c303cc15d51df854e0af2232c4650179477607e82baa3b7189c360469b8c421a6c33c46c181fa1b023ffc5cd0ffd4756317830d0d0d474e079812702d9473e1b28dcca3931a643464fcf8c9614943148fcea36f193c72b51b58612485c8a686e6a3631e643e151afa4b6456490b51ad888e469a8d4c36506ba158a0e2c1c5036e15928d3c239005237328d2c3870ddd468e31c90e38fc61cfc3c990e2a33f183c244519d9f2a18ea8ccc7e30c753f963b1874b0fc6451c7f28634a01b168480651978bc635628c4c5e31a45461e07f80fd124545fe7da87e2a2fb03fc52d517b8bc61efa6c7c0d31b1d45e629083f18b360fc28bac01d03c145ce14c82749baf18846eb5171952a45449294801900218e28b2c04b085d3f667ec90f4a2c31e6c3a38ecca2b70e4c8aac1d90ad13f4e7e58fd70d063f4a8a9ca7f01fe34aa8a5c7552293451c15d513f872610ba6f8c04f1be11f3618487cca27319243b187e3242d44ce3f18634a2633f442888fd2a25b03fc894c48f223f3a8415f5119816608e40128140a22b065c649510b8a5a21a2884ca790b9a29ba87ec5cd1aa143962e68d1c9b3b192c2e68d9ca1c71224870c60f05752ae63278ab89b3b14846ce50df8c92434e313893ea19f49c431d4e5989ea3962099c27b0265377e3178dde8633030c18c47e78c9e1f9a82cc58d20b140be067902ea03f030c80f4e5f8cda397a85ec0d3052d38760288e1c80fb00e403e48838b9a220a85bc6250c3d385e2c68e16878f031c1e346e9806e1ba2261c4d3098515ce06385728fb7033c3ed41df8096077a1eec43307b9409e01b90269f4713ec7d14e118b9a384285ac30d0f6d1f4606087d09c3f019c329806b226a387a859c653028a009c8d580bb1b9a061c009506b8d3242ca581c57b20d526561f5835d092d1b6e03380691529094e47a89950c96172c43b876100ca01a436d8253039a216a4cac64b0b96176c4768b03132942ce190868ea163009400c81e0a15706d410150a78572183c24350a582460b0a851d18f00b5428606b80948d0308f4340509f888e17d245bc1af116d425e0238110a11313548445093a116359c2e98cfea117173c2e68cf4a113138c2708a38a10f26cc4c48375132d2b5e1ba837315ad32ee65f8e15197542160d4828503e5077e12b8561036e077a841c0c7086e053a840c61f06be41be29a802a87bb0d4c1fa83dc93d7) (ReplayFast.packedGroup 6 0x13643b1540f80964e62237c41108dd503658f940b8b9e2b9a403c62f100e1eda0d9c04d036550268b18202909301c4036826b1091501e0c19032a80b13ac265540386420ba2a00c0cb00b938460e78e10a7ff1b2402d53fd89b6468a9fdc2a925c14fe618393f2a7ef13743b153f581fe3b329f9c2a905ed4fc615782c8a7df13e48a053ed89c6123a9f5c61d05b54fa639f864f05521adc3b184d125911af635e8634a7cf070c11c502f8b0e080201bc037205d42f613e90bca06b047c81a536b811a4daa2e1c5cd0b854ce62e69338a4e71a7c437526ba4d649ca8adc5dd22b521d62e688749b3717646cd407d818a01f2374c0c30dd14f9627484caa74713bc9d153b98bb64ee29d8c6492761476689a801291030a2444047f1809e4762214c0670fe1109e2148673084d4f8e1d9803500b51c6e38d86c900b200140fa4f9d80ce3e729f0c29901794f7e34b851aa7bb135c3a553db8d2e13a428d45c18b821a3a9ecc0ff24b54f5e0248398a7ab0aa49e9c0f91e294f4619180bca79f167c58f53cd9aea173c68253cb847209ca9e4c4ff0f6d45ce04091728e7301bc39c53c780da01cc21653c59b9e03a421253c38a5e0e142b153c18ad615942978398a4cb135493253bf8c3a0b629dec2ff0bcd25061848940a0731f8c81c8b5a995332a426d84e119394eee195818702d54ee629881d70ac907160e28238a76f05bc0b580eb1c094e4e9c98c9684a3089c12848b9844e4e3445c85c49cbb12b472e86f6a76b0aa49d35391839a4e429d9c23d06694ec6327864b189d30de326864f186d4ebe1c2849698634ebc61884d718314ebe26984dd182d4eb611186e6a12319ac0b7486786124bca123d091048e411240bc8171092015c433539980e64e629d5c4db15f14ea63299386a74f0c2417b4e43895a004c721870e956b2ad42708ab6a74b0bb416b53a3827a132a295c6790a5605aa9d0c22705e94c6e059931aa73f012c2b14e5da32a397411f8052878f00ec1e3531d8c3a06e498e539d830e459a3dcc0250f714e6e0b5816f00de4e5407589330092004c9ccc35d00554e5e88b852f06ba15a2721d1951c8508b62df822ca72b00a4012865322ce468405d8e3d9c7a004a25cc753040e12e417b4da38c5e368a9c9cc55060e2ff29c8d2f30eda494a890c4ef26d2132c1f5813d22414e3e09d84ca9ccb189c7328d80a70f4e1430f5371a6e24e1a5cdc30917354dde0e691709cc74ddc77e8e6320794e360e69252a71702cc195538585664e2a591c04516454dde9c29376a7170ad401550fb8c4e43ea7fec0511ff94e261768570a70f302c1888bb48f07114c3c15385842a082478343b988a60ee29c1cf29215e083c83e538190864dfe15a861ea6fb0aa48ce537ba4a630ba41bc08d106d4de618482f492c30c1c4b05377a0da398c78b5375856e0d7a9b9c049021d4dc61868309174d4dbe27a869aa6db03b430f5361a6c241b41098f16a6d713ec226536989de13229b3c2a9054e2e7a986cebb242d4c2698684db26114d9632190c4a6c702040b54e59817a020472c53618422086c783535f8602020414c8270a6bb16645df48638a42218a9adc6270c562fea959c1d12565172611183cf0b91170e29085c28b1f163c6b853598b32166c56e53578c4e3532694c6490c9634a29aacd0f09ae3352651c37519454d4e1718644a47b074491e535189aa2de2688c59d15fd339667284d509ae335a672cd1109c23392651c3731945119e233846101794d3e70690df17d94d3626b8ceca5cf192c26b92e6a55f4abc2a5534b8c3e41be299906e87030e0424b48018c4e20023c6c78d0a953c6e26d8aec9c233c6c7084eb38b9a3aca9a4c59b164d4d1e1e784cca68b034c22c478d8f4e1e3292fc0d304fa4812881c62b24bd3ace31a91031d654d0e750848ca6830dd41b98ca0a67f2b8c26b8afaa32f465c6b151dd854e4772923c1d1248d4cf60938168a67703f48cfc74b223a1e548cf52b5a56a17442e68b84a67314842e2532f839e4cba988c4db26214cde26d84d31a154cd60e78a98a6670dcc8235331893a343a997d2331de63aca996c49d18d94cae78d8eb29a7b19343258d3ca65319343258d46a64f07bc2bb446580360094087445f88be1192679c1d1045d2d8e6798b62a64b05a40b593238082043a990c2a71d454c7e07e9248a63b158c02581daa1f718e487d8686a63702ec235531988a632b298bc04502d93a8e07e8ea311354c564218562a6270d9c823531189a6343a987c38d0acd4c3668a84e119dd4c2e324864b1af14c2626e8cd4a60f03f444d5305854e447292bc52d0acd333e92b8ccea5a7192c706431b8a020c6a239c4730c712d6e5ad85d70b9e2dba5adccd30ba22d6a87fc47521fd342600d80290731333e66784dd09a63332667cccf09ae342281cd03925a54c0e3008dc0a603188c73a4ca9993213746544d498c963522567cacf0e8e0ae43048603127d4bfe95e92eca5fb4b5c3b152fb9a4e17445b84d0d8c9a192c686513f89f61764044913ea5f32c242cf8cb6a5ef13ec2ec801d01120e4c8fe52f5854e18ac1644d3989b6135469c52f3851e0cd2978c4d31a212fc6313862b0c522fc2977c447256d2b3e3f68acea5db18ec931919d0c121d2a975c4dd09a62f028fed1fd08594ba621680d708e12cfe0818b3f0341)))) (q (q (ReplayFast.packedGroup 6 0x32262ea85d316d1301e7b28f2c97632fb46448307188d25864b08bb10622301a4b0c30d06122e824a8c94112c225ba4a0c94112a140ee9b893929fc343d45f64fdf819248727dccc6f01fe28b249bd18713350b669c282d8920f241c07c80fd13c9241e49b80ff120d3ea6277938e9e0b13ec2124efb9f523c8277cce0f1fbd3bde77b8fe107fe3d4a77bc40707ea3d42771d1e320690f6631183d89dbf01240884ca58d06329276ac28704263ab2769c1cf12093b460e78b0a88b349e422c4e83887a1f7273dc62105da3662735c35d07392e6e5cd905f20fa082c7944b9b9736084c1068efc973740f410c8f06949b246c07e8a4c96a74d849c149419282250a4e6d31d03b924ae10682131e05249e493892b033606544e6492b95a2064c4ea49279256249c0cb890490773a0c41d8eed041e3efa470c0ef028120ee41d82111dc523765a988e1207623745a988e120763bea481c30d173523a65e98c2f060e31c2470cb53042e08641068f0491bb084477b48c1803600a41ce48bf8b9e4b9a429c4e1127d2146327864b1139210607f945a8e73176439c483188ea03ec2444829a1ea4534878482180da01bc27c9430902f03e48a4473989ee0e3c9e3410b8e72042c4108829102d1ce6036806f01e6059439c4829905e2384036806f09a2136426b88411192514c0b28495278d205e0858821102e1cf43a392150fda360448188a1055220a476a8e6b229120a641788e11052210409682f7032a0c142ab88e8904320a4036801f002e01bc08788d702ca03f48e28840902f496c450481389ea1baa39cc82901f2210237fc6ff1182134c45f46ff89ae137446e417d85523a8a085c8ff0046007c00b80210216128c37f410b8216005c036806f02ca007c24e810e826719a433587388217127400b801f021621440589497074e01b403880210b16208441881330c8a199c33582a11da6205a099c85101620a8442882e3292e005c00f810b104220c41d386f900e601b4038802100de205c0ed81e128a2133498082a5059e0b44409817d10763b7c7728ef91dd204cc767483b8426086c7dc481780da01c41358853102e5264a4748319cf6203c418819b1075214e038806d04d601bc76f8ed123263b3a428c58b1eba20743fd4813902621447518852a933090c11f8faea92f128447f54958642155a886c5dd2219524e0918ffaa077084c10d821920753b5618081ea9da709c40ed4ed180da01c476994931da208f476a5493847e090c77d5491816e01fc193548f80da01c47a38f43047a3d22a46c14d034104ce0a681329e2348549f94ef980da030c0678ed4909b215c424822710993b4e7698ef904923c426c3c5d91b0d522e6e780e9085552260148027056d521e2ec8562a90b192c2e784e50ec54cbe2e6932ea90726941394c25984a285426d8a10984b137c2718c24a90331a426f8a229c27166470953f194a6136c534534d8cb234ee2cd93f09847308c26c84d51421308e50984e318451bae32886ea94c3298426f8d3aa53b4a7426f84d918e54ab626e84e5142934d6956934d1a6945562ed839522a951fe139809181aa0242a3ec53103ae366a07ac2ad01ea0aeaa3dc4df0ec551e61ba88748ea31d443e85471876651c24a2c94501fe242272fc02100e2005c0368e5f00fd3e4e3de8f930c1a1532953c5d3255d200e025880307394a46953929116f951de30682b8a8eb188c31085b2a8e7104406b843f08d9515e2ea9456a8e33ac40259466a8df06a413c81f4a8db021413a546b88361caaa34c0cd27c5519e31186250f65519607e89c2a17b034c85e54638552518611382faa8bf0e9c2d9545d839e4c32993c631264d48b618390f1066a088c916545b89c644721f6c62506020fb2a2cc0f31e3112fe2f084bea8af07449575455a6ca439a6d0c01b1b414fc60e792aea0e3176c8b650418bb6159235fc3110c56165475f86bf242d3afe0f793f096a72d4c75f8f0096a72d4c107820b20a12d4e820821520e119063208b52834714440d154538ce619d40b551c7a85a08548e352b38c4e17549594fa589fe3e9259fc0df02ea2cfaa28c6730cee09c2a27ce3d06ba004a709ce131105513618882af05e9512e2ec856a9ecb05547b254498182017233fc17701a219faa23c6910be51da687883070ed15116a22905f215e082483e5445a88a085c106906ca88b4134108903ca8871a64a1fd3d10d2150f627187629ecb052c7b2458d8b1a50f4592458da87e16345895441839e0734598458d8b1a2c6aa1fc5950b363592a1ecd6b0b2235c2a1dc59d1ad550b6019942ca87300cc02d5437841e1c6a03cc02f00f150d626b8a5ca8674db4084472983761ca209ac0e5026950c617f816aa85f070c11b41e38ac2078a8e3d1c7052150b610a8058a85742cc1855429805e016aa13c0b3017611b2a0fc1410032507aa12c2af05ed508e92d8b44a843454417b5183809600ac1c281e29ec701a40338f62a17b09f48c190bca83f009c1cd53758052009c9ba541d8bb6158aa0dc52d0b421592a0cc1bd03fd505e10c8ee2935f26bc641896f032a28ba4d7d41714d6064c4d754178336065c491541596062d5c2b4541387961fda28ac43d086e1452958c04f00a20b32957d2b10bfe4aba958d2b10c69471627191a283c7012c0f147ab8a0e04d48e287aaa823) (q (ReplayFast.packedGroup 6 0x2c0e79f80dd02391fde79f845d01ba009c00f81391b6e36d405e81f9017e3d4c767812302ea045c3f8912700ce00043648f4100b603bc1d783b7224a3d5a3edc507205e3d623c7c02524391da615a80f08d8f1b1c7ab471f81923b3a2f4c2131d9d117622e802503fe11742f48f59051252ca2f4c45d004a40ba22ecf4504fe47a47a341f58ade0a1c10981f50e3e1dfc3c7845c8a0f10dc21d8f531d7a3d421a6c181244a013c06682811e8e1b0c0058771050a3d142c38e4485470604091822d252a09a60668db71b6a016c1db8f571606187a116c181009e033400080030066045c7a191e316ae161c7ac8437051247ca0f8c1771e99079610794008367115c1f991370956141a0a1c283045904e67678143075e04e47a980cd069a3d1405d83b3076e3d3c7ab86e30ada15f47aa8f591e7e37a48e3828729463e747a681871e81050e09c8f53293e050c7674151850a528a0a1c1391ea603341a68f450286019c000800b1e82061c79f8f4d0246428c151414382723d4c0668143069a3d140b881511eae084c0f28eac82a305447ac857d1e960f143fb415182723d4c066834d1e8a01440b891c7050e47cc912805b000637ec79f40cd819a3b3a0a1cecf0ada04e47a9834d1e8a01440b880bb028605441d68dcf06a20d6c7a88f4f00d6383c01a91f303661dd4109837b1e963d5c29c826882870d347a2828503e207b47a691c702861f6a0a8c56d069a3d140b883c5077a3d5c7a7821302a200d47ac81b300d6427c7a841399d9e17a47a681871e7e37fc09c83c9a24e1f5209cc1391eae17a47a68f55238e3cfc0c38dff01920f246f48f4100ce0d347a2805102e21b2491b8f430ed20fe26f4c43d08723d646f48f508ed30d347a2827f04f21da21e4c3af07923d3c01a90a3206137a61b089ea8bd33cfc091834d1e8a0b140b8811b069a3d14162828502e202ec3799127068a46346f4820b041e3d0c7a484fd08ee095c1988f47063a032403481af116e19ec2f4856d0bf23d626f4c34d1e8a0b140b882c3210a08ac0658f430ed33d1c7a4825709f904e6064813883cb0a147a691c7296a050e8c780608273471c1e0931b1ea201ac1a68f4504263d546f48171027245dc91b80591e9e3d0c00291130ada0794719827f296d04e6035834d1e8a01440b880bb01661b0c364922507de050c711870d1c3a09fc13c8f4d030e1f6c79f8f4108e237fc25d850d02721da40d2531b87824c6a0a8c213050e054298dc34d1e8a084c6db8db51b9e15b498d8f4f006a0ed402e86c323863fd49f38f46a63702ec05990a49bd30d347a28213017602cc7aa84391ea237a41d783b51e9e4296206846c9bd3027c7aa90a50d8610e47a8836100ba00b401a83c11e9e10346f4931aa14b0fbc04f834d1e8a05c4a5e8f4d214a3cfaa5ec1871e7e37fc3ea54bb81963b3aa5ac171030e52d479f54b9819650b23edc1870fb63cfaa59d31d1e993a0e9c98df18b0208023eec1231d9d0d3679f8ecf1be203240918e831eb240bc0da8f430066016436183ef29660d343ee54b382e252caa5acdff243d3a0e7678123019237c40b88ed51d0652d4000800300661fc47a1827d050652de7a489871e8d52d60918df11d0603240b894b500b2002c71d54b5a38e01346f8817101923a0c34591811e820a240c38f4c9be33cfc76781231be152ce90f81871bfd37c6a5982051e7e3d2c1698df0a96752b476782191e863d2c5c682d3069a3cfa3eec7dd1ead52c627884969d070b040ff9419036a3d1c7a1806905063a0c76754ad8b023d5a6f8c34d1eae37c41608581040937c61a68f571d9e03247a687dd1eb20a242c08e451e8e01a47aa843d1be11f7605d857f0be90d36767834d1eb21f7410c94b11e851f761a68f590fba0b042c382048fbb3b3c06481710fba3d0c019929500b11f761a694b11eb11f6e3fc8f40869b3b3c0648f4d02e252b47aa86830fba3d2410d834d0fb60b0439b8b8d244a50b47a147dd9d9e52b46db8db50fba08647a18f4b171a2d5c16888818b0a187a3eecf55087a22041608b8d1e861f748b5d41900d23d1a440cf4d1eaa03240b8916b068a22021a6c0c90666086c1a6831ca963161c5ab54af84ae0a7aa56cecf013a0a0c144827d1e8e3d347a481bd030e3cfc7a08123130e3d0c01982190d16487616081fe8bdf042c05e445d850e084c2188441088a17bc7aa8f531ea20edc066921d0a021172741ce831ea952861418f5904ee3d242c394a0a95709ec1448f491eb22a3e06c8a8ea95350647a354a788660d4c1ef54a5875e0ed41d6835b1e9d528e0c0804f058a1d7c8f991d7245e003c0fd475f801600343af527980d206bc93c8e328feb07ec8cd87f4a52b463c94a54a19d9e03647a994a11e8a080476780d91ea652849c98f44a94301a413f820b0fba527e21a8f54a38f048c79f4b3b84ee08f459d91c6a93b0f047a9549b9e961ae47a15499801e07d2a4bc14902810a06034828123e5523e1af8df8a8b70cec7a553939b6a36dc8b1538f819a01729c1c0d308b919f611e867ca6c32e347a1531d85a63d2a7fbc0691fed4b9e1608deb9bd63d0293cc20f1d9d3b5621e8f54834f09e402881e5240a069c0d7823b046e3d1a0a8c56f1daa00040068150a43b01ac2198eaca38b08547a151939b2e4fca7b2c3bf13d53cb6180808102dd) (ReplayFast.packedGroup 6 0x3b3c10a81171e8a0b144254117a2d6045679f8f4d0302017405f8ecf000a0b0408a8f45046201a4035800b1e8e3d440de826f1e9e503c7a181fb1ea603647a48123022e463ca16426f8462002c00082c11e7e060402e80bf1d9e09bc7a480d91ea60ecc0918e3b00b509be11880671e82002c1608f3f1d9e001409c8333292e45ba066c0cd052508c61608f3f0302017405f8ecf009a1dc48f9870723c607ec79f818100ba3b3c00281391ea603647a487f906661f720fdc2a31d9d04561608f3f1e9a060402e80bf016a3b3c026811505860904109820f1e863d5c7a480d91ea6077e0a1877123e61fc4361922f001e4f8c0fd8f4f0ada1b8a0a1c05d01b23d4c79f80bf1d9e01a40058f47022e077c8938f4f0d924f8a08ad1c71d9d026e12b829c80bb07c408a8f4700e204e405e805d01363d1413c94bb1d9e01340a184451ea201ac1079205047604547a38db71b6a50ba08ac1151ea6050c02e809b1e8a09e4767820f2976013409c8069035e3fdc71591f30ada4a5c3bc922503ea3d3c1ad826f1b9e1b547a88f590b7e42f411885ed06620c245568f4c84df3b3c02e809b1e8a083c08a8f53244a07d41de8f4e83eb00d41d9938e822b04e422081150bde1e3a08ac4411d9e017404d8f45041e52ec09c826f134a3d1c14b856d22263d3c01a81f50ef648949178059022a08aa0fac3c108820a5c2b683ad06a207d47a88f59027226947a385bf02860f4c1ef429783ea3d447ac844102720f0413789a51e8e16fc04d8f45035e050c02e82791d9e083c0028ff50e2e47ec6e4823108da0fcc1f084ab025e0a5a137c4410286017404d8f4504f23b3c10794bb027209bc7fb86c684df017404d8f4504f252ec0fa8f5100d63b3c0268143041e15b48898f4f006a08ce8e3918083eb11040a1805d01363d14a5d8139134a17bc7a38f570786373c2b6927903e337a479f414382723d5421a84391ea621b47a84115822a3cfa04dc09b1ea604e422080bd0046042c7ab8581078603a204dc05d051604e47418f57021602f404d8ecf1eae0edc02e821b074a2b72066c23b046501767a4805d1eae03347418f44819b09bc7a98139028603342198344819b07c40a1831d1e8e09fc0348ecf1e9609bc7a980cd1e9207d4026813923e648bc45b82c10542207405e43458da23d420f8cf4b1e924a140f84143863a3d1c0d7827f1d9e09bc7a980cd1e920134218844508923d547a88f590fee01a4930929702850c76767831d041637fa18ec26f1ea603347a481f502720d144d2831d086211142248f431eaa3d447ac806b1b660a1c8c6845c868b09bc7a980cd1e9207d402e8f5702723d1c034827f1fea46341a280bd08623d5422ec8f31e7d0d167a3807310aa3d442be8f590b7e215a18ed4af1e9109be7a482a100ba3d5c22083c31b6a36dc14f81f988da117c23885dd111507d6150805d1eae0f1402e8f570ada16c40fa8f4503f23d4c09c8dcf04de0c742248f58863b3d547a8843300d603341988ecf009a178414392b728b63d34341818524c20d1418e81ef164d09be13780bc83f315b47ab8139088207e41e1826f80460eb20fac56d08b9017602e856d03ea017408581390ade09bc7ac405d82163b3c00281391b6e36d470e805d042608647078f451e863d2c05e8b8d036a1ae4168948f1e9e0ed47a78f4d1eb2111422083a51eaa1a4c2138ef71949017602e810b02720eac05e405d80ba07d622e8f4480bb38747ac813903ea26947a3871f1fea470c3618ecf294a3b3c02e80351e9e0d6c1de83ac83eb3b3c0fa81af1e8e261c0d48f429c3b042c09c826e9c1f3b3c10982191e8a2d5c7a14dff9e9252bc7a14b0384fa47ca0a1c29f0476050a04dcf49297611242228f591ea208040da81bd1e863d1c10b809a8fef060c79f47dd9fbe525c7a042a39e960b0416982d11e7e0a8c7a647db8afa17d23c7cf571e960f34321857d0b611c6e1ad8f6488bf11b4279847088bb4e4c1004297a2ce3d020f2c3c31eae042c09c845f2441069e034899f1e8d001679f8de91e7e00143c78f451e960b147a682c10272069c7a4833b064d069e22e94bb0e3607942b68ecf041e3cfc00282c51e9a0b040d3829700ce0cc46f54297a976069c14b800d1fda1cda3c7c78f00091c6e7678f3f0fb6048c38d47db83ca00141608025027207fc7a28213041e3d5c7a4857d0a0e3d6238dc09f015607942b68f3f08ba037490f91270e363d143afc5871daa3d62363c9a51e8d079601381e5075a52747aa80cd1e7e060c21a8ecf004e07941d683af1e7e117406e91c7243e37ec893800127fd079679f845d01ba10c422284411eaa3d447a9818300d603343ee8dfa800b3cfc22e80dd000a10c422284411eaa3d447a9818300d603348eb40059d9e07947a48027000a0eb479f80dd1eaa060c08e9127024652ec2b68f3f08ba36dc6da94371e8a22042c380ef1eb23d0421e8f9c83cb07947a9801f027207e20f2cf55019a009c00283ad0ada3cfc22e80dd1b6e36d40c1843523ae019c3af8f411e8a03bc44040059606449c3648ecf000a3d140f28f49077a0f143638f4e83cb009409c87db0fed00167678b03224e1b24379918d075e11740f280051e92027c3fb4005875e11740028213078a3d5a002c00500b9079610781e5000b00140f94b039e7e2c0c6f4c1831ea9))) (q (ReplayFast.packedGroup 6 0x9d265dc4e11b7103ee07d86bc994b188c79c4c5b830e46aa607c0ff27d92ff682c836724461f8c9f487e0976f35c42f18d749677524c78f4b0fa00a048c7954b0389da17641f3838308592b6e221847095b331c407f8a2e8d97125436546b580d21ad256bc7b9212d2ab6a44823483ef01240fb4a4d85520af24c9d06105b525467f981231e0d2506315863692570c1434948af839e22263b0865b0f4e1d1c40348198baa07443de873f100f51dc2a54805900e201439f875324b620649d348579d76360242ac4db2675212e0939462906f4d04656837119a920766c593f28ff3137494f47f7879a11a23f8c17503411f7607c80fd14451f4e92982bf01f203f4508478f8c46456c9d4477b8afe08123afc5f10d191d061c3944a8e3f1a641a4471789920512006c43b00191b7e79883fb1e5d1b46442900a8d171a2c3558ae48d9701248f2839c8d8f01d411f82468d572b64345836f15b51a2e56b8ad88d03293407f80f9132517be271912c8bdb0c9c34845e9860e0c4462d458f82d601040b4454d809a083c13c91808a0f158c29791fc88bf4dc45fe445da5b2338a1e4cc0f176e4fe462b4005800a0f241e9c599161d0f262c78d6a858b073c16282be874b300c2b343918f7a1cfc444854a869b073c154920c868f0d1c847906704163cf21a3c92b1e1e0864821434586ea3842199c39120310cb63029104863b14b42d1930e85af0c040b442c59de61532161d35707fa34da151c027003a042214dc0fd01f2294214bc0fd01f2291a149c3c50b02373a04dc09b1f0a3dcc11e8f7e850b03e453f42818cce19d41a3426f88c6446a134cc4b14f24f546ba42598d3e0bfc1a4425780ca09dc11f92048483189c24b836724e108ce15393d28463138c07f8e69091d08b636e82b883f7176c2b441f38e824afa0f8c0cf24090796113944c83bf4fc427184df1a2d06f669c92f11a2d069e06b808e8273177441b41178c3a0b5a08ac415257103360678b02815b25044a8830d0622254a055c2ff0695026e04d90950486414204dc249047e412a02ec6692121003e068829a801b0d4c70040059976385c6644003800a0b0404d8f451e7e000c02e8b8d1e865284a544005800a00347a4400581363d140018f3f00ba02b47a680051e8e5284a4d4005815a3d3404d8f45001e3cfc767812300ba02fc0028139037a02ac7a0868b005a00cc7a1825703b502b602e80d91ea6026c7a2800f1e7e3b3c0918003015a02a405f8289045a3d6402c86c3069a3e9a055ce1b046e459c2778f2c81373d2c79f8ecf0246017405f809b1e8600cc00182851e9a09e47a4833b04fe3d1c007800502720a7412c80ab0d560b043458f411c36380c8b340ab800609e47a482851e9a0cec1438f59027202ac196935305c902ae79f8ecf0246017405f809b1e8648dc36183ef000602a4809409b80060a147a682791e920cec13f809b1e8d003e0018ecf001e3d1413c828504fe082c7a48f4d1e8e3d0c7a5833b0135003e00180ad00ba02c47678139034e3d3413d94ab1e923d4c151800e801b000c13d8f4d04ee3d1c13e8f5904f23d1498e90ee8007000c0ef8f491d9e083c08a8f44800700340ef805d01b603347a88f3f1d9e02ac7a280030d860fbc8e181e51b9e15b4a4c87d4819b10e47aa400381563d1479f8ecf0246077c02e80db1e9202fc02c811700063d3c889856d079250da055c0ab26c23cfc767812303be3d24055805d017e04e4a1686cb0e7603347a3868116763d32066c6cb0e76077c7a4805d017e033208ac1df1e92003476781152389077e006805d01b2527c7a94143878a27aa055c00d058202ac7a2949f1e7e01747678f5301b21f4c7a440ab858202ac79f805d017e3b3c0a18f43293e3d4c06c8f49024638d4a164143836a1d7c1004115836a3b3c10081151e92086c3448f56822b04e428385871eb1003600681151e8a050c0d3d31d1d9e08145c68f43043252b20a1cf3f1d9e048c79f8175022a3d140d38f3f00ba02fc767804d2302000c01987f11e860b045c641159e7e3b3c091811500ba02fc0a18f4903be0cc436f811500ba02fc767805903e200040f941df822a003479f81df02ea07ce0a18f491e7e3ff476741df9e7e017405f8ecf00ce02847a0903f1b79050e08a800d1e7e017405f8ecf02ea36f47a582c10676050c0338dea82873cfc02e8175017e3b3c0268ff8822b003479f805d017e3b3c026820f0bd2082c7a48f571e863d2c06c833b1ea6048c0ba81430ee21b0c08a41439e7e05d4767812300ce4b9c0a1411580ba02fc05a80b11d9e00146db8db527c63d3c02586430dc60d6c17593852101003679f805d017e02d4767804d1e9a06040068f4901b23d4c09181151e8a0b14161821304823d5c0ef8f42822b00347a481151e9a003e7678b8d1e8600cc02e8f3f024603647a98181017e01340ff9419037e3d1c140922504d1003608a8ecf001a085410782311e8606d47a2400d80ba02fc767804d1e7e3d340c0800d23e648bc8f181fb1e8a0b140f9800f115d07ee08a8ecf03f600cc9b041fb9e7e3d340c08ecf009a017405f800d0465045e767803503f5003608a8f4d1e7e01a4000800d1e8e045c7a181b7046207ec36191c303e62e347a241f3858a07ca118cecf041e07fc7a241fb80ba02fc76791c700b1045e08a8f3f1e9a) (q (ReplayFast.packedGroup 6 0x44c2548ec91f4d0b1e1d383c1058e451248bc301031e027c18082fd0cea127425093b1128e28a44c782a910822e8c26d874d122d2e8e1548ec3223a071ca0d88b5039e249a4c7cba3131e2eb4511498f81f2258c0cb898e97470aa488e87cd17462eb6524819b12252e8e26f8193131d28a6514895517463002514cc2512f326d48cf4947894619dc434494383361d3247dc61d132523a615481cf1c39202627180ff1cad1f36a4084e309b6289a3c7cd2d09b6358a3a6cc7f0326299a2f6c61d056a4c52163c6770ce2198c3358675070e1d04133842e85270c045d840ad948a493c66c409f813e19dc72a86630cea13241b080ad0526128c43493010bda506a149c0ad058e19dc264809f06c23954172829305be18743c7922085cb19dc26483611caa198c33a82e526023f0c2f6c1d927090b9633b84c9088a0d8417e8675075a3d3c17693be84bf23ec9da40ad860219dc0c780ad05fa132c09382e50942269c2e6825f12c22c7c62581cf0f990b9632c8bb10b9a3d4c6ba42c7860219dc265818f05fa1f920cecf851311063e33b86710cd61a347a684c9088e25e204fc2fd0cee19ac04f85ed0995027e056865906020bf41638943013e0c1c1848a0911d203fc8d1845f094226ba04fc23b05fa0c0451480ad058e0aa44a183290cee12ac335818f0a1a4f9411284a10a36049c173810d27e63fb47fd90c11f961d5449b81750dea407c931809f1f0e360417284111791063e17e8301135e250c17e8301015a0b1c33b8947032e066c0ce818f0e9a3d2c9f9474d84760bf418080ad058e0aa44a1890905cb1d4c3b5875b10121d543a691472466368c89e91d505760cd4819828704120b924a3c2a90956251c40281790996049c9fc87550eb6451c3a688090576368c8ea811f087a1bd24a3c9ff0326251a5ccc62f0cee18e456ccb990fc5250e17e8301015a0b1c32c867712862b644fb922b1759250e17e830117ee2ed44fb8943094206545d74bf785fa0c0405682c7180a128464b937117ed301633b84cb024e0c0405682fd058e0ca44d7830105fa0c4431787c90eb6202434385e1021a0b8c7f68fd312c603fc4864bf785fa02b41808fb9176a0aa433b84cb024e452ca124ad98c5618e477f87e315b22e663a98f4b0f910b1e1638c0d173218bc50582a712a64f4c60584a1032a3012163c659058e2e8c4ab819712152e8e0cd819314290b1e19484a105ce0b1c5ce8ba7167726d48d142c7821a0a9c4da8f9f1f960b1c1868f1518a926d661580ff1435201618382af100a42d24bcc5830be925866bb85cd1ad91f465f585cd17e50b968f886f2815b1274056425f990a173464640ad9e9222441808677093619c433580ad06c63d32056c2fd015a258433186710cee3d2479c8f9d1caa097c199802b270a0b643f280f084bf03cc12f426991020b6a12fc2fd0602126c12f849905ca1f44134496185fa0bb23eac9b30b9a26f23e8c5cd21fa066c64242e585ca17344bc89bf12b627042cc91ae85cb26d44db93fb12b102b617e82e505fa19ac7fa832904be0c040568b3b12c217343e88bf70faa03e453e89d91e5e2862056cf491452097c05647d59e2a3bfc5d147d1a6e235e2056c67705fa0c043358ff509920ca40568fa70fae41547fd8f1f0602198c11d80c91fee1b0c36283ef240e1f543e880dd1f0e022c0844ff7a46e41cc0ff81bf038242da7d3c47d203210547d34ff5a80a17b634881870bd93fb67e58fdf823e3fea7d3c329015a3f2c7fd8f8701be059a134cd751aee189c1344f9d8566458c16d4f8599de06545204c7d893a16ca12fce3b04be0e3c910425f8cee126c24e84970932097c63e83010ce2198c8aa943298fb14b42d8425f86020bf433886630cea15ac2b1825f0e6214b4176899321562d4c4934a298cee0fcc91084c8935328a463e8a65032626a27bfc2e71d923dce4d5896b032e247a7b2cd61222a29fa7b1c19b123d3d660e387cc9eaf48ac50d4f55919e13227a9cd27249e29e27a8cea10579200618488009e9f0f141de85629e9b132c34892191aa7061c4704c87a84e05025d8ca6f1a3a48ac6b5496192c22ec2538ca711aa6065c64349a794de269c6424f4b824e132a7a4d2211c753d1e30b8f409e8b47fc5374f43a84a0bd45ee919b1fe93d0630d93e69e7f1c5c26647b786221eda11fc173047d32ee2e98cba906313544184f3987ce1322128c5d104a13cbe2cd945c9e1f05d47ef4ed5886e4d1270bc0251c2d3b3e17f9172969f138c5a74e21841e388275fc3f5294d36e61db8db895b7036456d4ebd8a1a0b0a1c0c4f7070139768e08e5c9d770304a144ead805e5122237c43f08dd23be27988ee9d071a5c3af4e3b89d6132271ac0651ec538ce06b946a8973193c25c43c3878616ca715c2b505b5388e17e93ca9c3b17349954e1b886e497a70bc01922413846331939a9c1f194c30f4e018a5e4b326ffc2b3254923be34f88ee8deb1bd48194deb808e455a11fc0c3291901e611f80789bd301141ae8415073536f621f90a49b7300cc10c938e934b061c4d2433986720cfc33c45098a121ea438347d9830a1a0c3ec4a299b7206540cd8a289b7347e44b44db78c623afa447c20116ae14c42b246058c6e18d4302888e8b4b16943fd4db589e61baa6d9c0f32679362e2968d9a9a730c040468d17a76e) (ReplayFast.packedGroup 6 0x3fc2bc849b132d131e69385cf19a90a4e1808579093629440578293098d14162d1867c898f0c0453342938af2141415484c7013e0c0423e84db01fa24544078909120a1a1434082930fc618ec2c5859b0cfa2462149c47d0c661cfc3c99253208e073c1b382928d0b11d42ca8704852719d437782928cfb19c4331867527721bbc29693808b73167c4ea45798af2066c18085b90af21414154864f098e03cc04f86770cc62454484890f09a619f448c868512261cec340852d120a43dc2cf87e3233a1e4c0e3904706ce07ea39dc4750b261c167e7891c8d0b203c24b93af1b4a0e5448893852602246c342891c8cfb0c0448785991da646722dcc1970af302bc4d580af060203e453345058602257407c8a1a898f0bf418084c70a0a02bc2bc8445888a28522bcc2fd0602131c28280af01f2065c4ab4505941603e44a944c785fa0c042638503945603e44b544c7855e18ac18390f51cc21f8c3f087ed206a1d4c3a4876f0de643c416483350e7609fc067867d1b39122e8c3893701f22952189cc4b0b9e307a173cc1f0ba63112172d3b92629097e025856116f5063e0608e98827f10ec8eb41318af21b8a057c50d013e0c0411d84a1093e126409f818f0cf60b9417386270c72097c3f187ed122a244c485880d1016243c3e687530f261dbc0c8904702020aa4184885701ce04c41b480cf015d0b9e52f915314a6064450e425f8c4e18e43f1873f0fa6097c6118b3b1421097e31386390fda1dbc3f187530e7e0aa4184925b04be200407382f521f603f414b812f0332140c257827d035620cc25c90df0b721ad2172c18f027e128424c809f0602064c172915301fe26d412f812d13190b96172899927f62552172c4e32346268c4af889b055204b43c89215274d063e09f84990942027c335818f04d2138c07f91a305ca1a4418281931346257c44d812d10390b960c989c684d3064c4cb418f89420c0424c809f031e29545088a5304d20a6c489426987fa3bfa0c7c50d031e297c48a8a130586077e07e8efe831f13540c78b3b1439063e0c8818f22a50646734889a831f13540a7d1a301fa247a057c2f705ea04bc0d580ae827f1264250809f06020bf409f814f144a288c516890d09aa49420a7c4990cd6053c9278c6712c631c460080f903171a44154812d24b60c14a10414f893212843358c7718de454c64b8c0b11361a440968791060a3c4209fc2fd060208ec09f8649029e31dc6379153181622c44b684d5025a11d44188d830f221e6c0c581910f3a48543828747098a13049f98b4f149a10e418984011fd5053e09f867b0c92189c0c78965103e258c4a984d5025a11d407f84891b061e443cd90f90f3a48543828747098a130426393f3169e29342828313080200e4061814e831f03e40ef8eff0cb2468c600413f944a288c51691db1219027e18082fd013e245c0c7813f093209a41728a2f145a282c48682a90fba4b82172c499031e077e17281df09c6258c6008c6f01f24fea0efc6490e96451c86f81de85cb31c4402896f09c6205a134c13f09324f940938301031e09a417282e7032624dc12f89b485cf1f344da80fd04be2952172c301031e04fc9f2812704d2027c48b86770932127c17386710916295450f8a3505523bfc92d862b0e861cf43a38a090f4e48543f68a7d05ee18ec44183050b160b94539448b9b024b8412f87e30c1e0a945088a0d0f26122c1b98e0f2216285a3e6c92304be242a173c49927ca049c0c9914909c6266c12f895484d30c0448b8677027e126424f93e505fa063c04f880505ce21a4176810d04d223840c382dd0b0e3f4c76487cc85cf043419482e726e23f2c7f687cd933203fc49041df83be302a222c19b121504fe33b813f0995077e7dc925a827f0c04093891705fa063c04f813f09361f340ef88050c9211141548979185920165418c551a5e193c40447cd860204fc24d82fd024e063c04f89af21be309412f87cc88bf306426f8a0e888b19243f99215088a28b49da8a1c888b19243f99215223a03e44b693b512bd0f2632790ce850b0a144e142c789ba1394533413f8cee21a409f891705fa0b1c1768268858f0c0433b84c9244204fc338866310d237fc1b08e5511c203bc9c28f410166022c163867724121322163c2fd0cee19d416342698ce2198c13442c7885e0a84a07826a827f19dc264922105fa0c0448b813f093604347bf413f858e04fc33b84c906c2111409389170ce2198c22f9125056e201417e8301031e4ec448b809f07912016a3e84a888bf19dc180886905fa063c9d882c7027e13241b08127122e027c72a8675131e0f261e48a7108be27dc9a7445f987231e412f8d548793063c9d8845f100a0f246208c8317ca4fe48a690f487934d9c33b90df1b02189c3f18f150ea603cc1e48599140e30941208c3a940f097c5cc8bae900b320453481931359117e0c784ab08be137c4fb8a1d140e28b4541850f100927de26f89f70c5618e43f187531452287c9fc8a2e9453137c3e49289141527de4fa8a0904be27da22fc7f30e964854931845f21be18ec706935c88bf28a45d3845f27e528a651487c927f2325a514cc0b032e28724c7cd870a5a4ee4a078562928f137c86742c78cee132491086710cc60c04470861f0282251c1e282c6928f0bf4180891705ce19dc264818f07e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x254c64c46038c0632f22f4c67d175619f42f48bfe8cfb19f41838903177d2ebe11a9124975b135c64e4ba38c4a4fba5ccc4df0c6d147e28f862917f92dee11393388f77511c34747678f761d9c99c499b89ee44aa0bec17d093a221465e8c13199218ec3f1873f1f062b72377c99b0dde327a1ffc3ff16f60fec1fa8f8896f7430c2038f8a8dbf1b7c76e83f5080e3b6a1ffcf8d219a0ffc8624b4f864252449e84b3b8156500c1a74ad1a73a1a42555d39d01552a568b3943095073b34538c0f31bb929a61b38a53a592440a524d375073527de18089f6946b21bc05e80d70bcd28c60c3854310de107ca294a27830e05a2457d34d115d025606a809492e30dd44b846ef8ba63282301c5d516a90bde26a84e1193505f665682f702fa180c27686ef0d2a18843468f4d0b0621a2377ca270ca2180c60982f70d2a18848868cbd196e2d542ea84db131e1bba516d22126d1289e25082f69447029c2664611a4e62a3c4b7460385ee263c6568ca11336128465b885512f5150ea13886e85ef0bdc664453d8bba44aa29dc53d0a76150c30842f785ee32b45118cbd02fa263c4358bbd0c0632dc26d8a2d1c19180e45d84ed11de287443442f7982632b40be8a2309da32f44c78a27196e136c5188603099613246628127079e173445e87f30bc2485417b4a31910a32b40be8c13197a288c5138cb709b6263c31b8a2d8b9a3312514c33504460a2c42e4a2798b222ec5138bbd0aae0c9423393da944f43d43f1875327f2049c9f24a23995a32f44c78a23195232846648837133628966e08601127d288e4c78ca119920ff44cd8852943b3a0ca214a158bba47d2506ccbb2265282e18293f2940f0c04046936b02da0f3c960417d995a304c65a817d12f527de2ee808d04e5275638f832327c20d3a17bc92b05ed26be65d9198933b0bf41a7499b8ba632f23d1c3950f46125a04bc0971072010424b4999995e328c65f498f8c9e304a4c6c6910d1a0c142f082f50c1a17120fec1fd0b111b7e36f8ed892f33a848ef46bd8bfa181c35e496f8d3e0bfc1a7496d841236324b2cf270a223c924b1c2e905dd257e275849692af176c1f64955860e4ecc87849538c9a4f72187c2a7061d24de180808d0bba09d2490c3010bb64dba29ec53d1b81247624a93729237012498b4919a7a21c7a48bc6290c562aaa48acc1308a6307a488c89b038e447a487c65922512436101890b8a6206d42b24905829a052c00141199f3604647f148b18cca19c41a748ab801238f2442c88511534d6465e88998b3e2c4a442ccc928762c9240fc23d1ee120761ce83990bb23f0a40bc32723920cba407cc0f01fe3d42406c06500d63da2405cb97051e3252402c28f17291b4644286d11ebe101c80847dd94f2173c52047d3a12e3b7c2b447cd808607823d3c4dd25011e760b981751ddd1cee8cb8d5a858f0b1c52084df19dd1c1622383ea8e0702cc05d84708abf18942af46ef83a23b0a351c29b01fe247a33bc4371b1d16e60b2816f09de4e7202cc0310192049402c4507853a42b2282c0d908e113165db8d7a888b495411044018baa174c5b24293838e494a0abcea1113502be0a291ab004e02ec1d6409f85fa02b404f82931925027e2228157013e02bc17e8293080203fc996440198fe06440ca849d12c50a4e0ab80af032e064c4d5409f813e0bf463a8157032602bc04f8157032e26720abc0af0602299c18082fd1ec628aa056c157015a11141498f190b3e0bf456a430f8c563ffa161d20b24b5061670483ac82af1114154864f052602bc04f866b24b61cf43ce921502ae065c0c291af1ffe180416184d9025a447417b8a95098a0c142dd86911abd06160568157032e02bc2cf8b0882af0a4c222925b0e8e1fb405680af013e0c040ab926b21ee468c4e841578526111492d87470fda02b4057830102ae16e431d41578526111492d87470fda02b444c83af060243dc31d915d02ae066c48d41578216162c1808f45060219c4331867527863f0c29681d9270e272a056c301015a055c0c281970936066c4874185852602b40ab809f015e0c0493591a3032e29420abc293015e027c18082fd253a468c62c849b18d902b622282a9052602bc04f830105fa08ec37780ad253a315c6398a271152126c0968c6908ea10045d7925b0e7a1d143ce92150e061e643fe84c105ee055c2468439030a0c3c06186a288030bf4057844511560a4c2828c7b0c520aa417e8fff0b2a2b42056c44505520a4c04f80ad080204b41618f1488030a4c057809f060228c424d926b23462922056c293088a496c39e9215055202bc180866b05ee4ed41828401015a1a445354401815e027c69b40ad8526111492d873d242a0aa417b8305276a1d14381879d0dde193c057866b09b244740ab80750a0e126c05684010ffa1a4468c45078d2232e2056c293088a496c39e921505520bdc18293b50f3a027c180866b0936141c34880ac8a0f19dc33a83870a0e11342c583cf25b63ffa377c44505520a4c057809f06020bf433586ef18f2298c698812d24b61cf490a82f7276a0c143488d548ddf1bbc2e680af1ab51bbe22282a90c9e0a4c057809f06024474935849b146213646584445815e30f417e8c09060202bc0cb84448d0b180c757467d92063052149c2fd06020a4c28145798b463f0a149c29301f2) (ReplayFast.packedGroup 6 0x203e296880f038e3f0c2e58da2901f3674612880f1b53192c5f94da39f86176468c9251129a363e3158e0d2542192c07f8a789b0733142e88b549af302b45de4d77838e02b46b9cd9d1779357e056935b1abe071c62bcc571b3a2532612c36706de521c6ce8bc6901f203c6ce860f17e62cd450285d109c630926afc8a90b1602b47e185d90b96495c1b38d2fa7624d6c512863909c21f8c5e38d0716ca33fc3a981e5183d203e6ce880f1409346627184e11481330e303848699830aa44074829844e20a2429c2a70c56192c9278f1514de03cc6ee8cf52116214a65fc62b054e03f478a4cbba29a079265cc64f0c962d0a659cf55114d32be1808ca499570e0ca434ca795ea16546914c41a7c20bf41a54b3f8086011c0b740ad815a126c056849f194e310459f8af5195349444984ca7874e02b2651cd6f0b9e33ea5d8c4dd09a6338a5acc4eb10d1233e0828107074907f626488cf0d1902b62c981fd0ca22d64311810b0a5a4dfc0568c690a5a162c92b856320e22ec264fc38f290d02b608581fd16b2328c64f80fd27fa468c97c84e10d2e525419283fd03be02b460f4ca395ea167c6564c9f9262167c4bd40ad8d2e188c2ec8db508ce02b44378302993b192c9e7898e9937188c70785312241326627a869f2281325e2ed888a992b26ac26d899698ab26f42e8893a83fb07f424c8c54990713846714c5598aa16546418d231ae6189c2ca89b903be3122641cc5516b2320c2ed859f074e32b44bd8ccb16aa03f494d4c8396b2162c2968c550b3e0e9c656897b199603f431392930ac9315e07e920098ab31542c9849f03f9315662a81c718ad320656f84e513a131e627089ce98ab2d642c58fc30bb2172c5738b2715ea138486f4b1d80523152172c5db05c907f60fe859309362c7262bcb2710ae2b0a58ec1fd167e07f458f859316b22c741c3940b18f207f462081c7159d2c760fe8c8103fa2c7c3258c5718822d642c58b1d18f6158a640c305190131e62c58c5703fa18cc63c82ed19060c1419d88dd1901320e5ac858b03fa315c62093b1163a159463dc61d05bd2c762e58c7b163932065938dc521f531e662b81fd0b262d64620858b17361d0463c85db1886410263cd2bd27622c7262bc1fd16ae315a62ac027003a45b42ed8c5498af31e41b38b590b1607f42c987411882315c9dc820098af4ec495e8c5698f7165486f8d7298af437c62b4c7983fa2d642c585930e8231042b592210b9619cc2648d4921be24fc639c6291ae52c7686f893f0c522c72620cb1b0b2a348c26d8d58967f16544dc8d23167e356258dcb0909b62bd2513d0f3153117de6b785d11715164e2c98add0b2a330a2c9c59f0b262c6a285cd770b9e341a0fec3a703fa2d640568c6f0c46162c296904103b2042c2ed93c3270e4ea42b1838f222e004c9dc802b0cc24e1424a8c4101e2289c1d5850b0bee00242c441fd96b214b4311810b0b1631cc3dc916d18de2ec4025918303fa4e1a5d8c6230216162c2b1865f0ce62ec219bc3371b5131ce5ac852d0216162c2b292570cbe31bc634c38518d131be31984a898d314b41ca8bf697fb2ff40094c67820a40a262bc93f0c0218a46e08d2498ab042c2c588431806158a621c61d111e0b6a620d3850056187c85980f0864b0c943484c3b8b9e0f5c9184c2581fe360a60cc1c304d930562e993f6981f13a433c4c0b89ca3342604c0190125281e3278a068b1f163c0499430980b257ca0f940498030bfc7014bff8c4a383a5fec1471cb92fde31293869793027c1394bbfa002048c7924bb984da1f341384bb7a90a254c52344738c4e134c27f8472976b13849284bb19bd6125a5acc63316b2127c44241fda36607f25acc63316b2166c4428b0909362bd459f893096b318cc442849f16b12eae27184d514b11db6929876d01cd2d666a88633110a26cc59f849b1a392cfe26d925095b30c2487d4aa18c92192c6b44a078c96310a481c63317611f9e09c8fa3009639aa3e7c2a725891bbe043839a8cfb047c59f460389aa11d49a1925a8bd30c04214c08d09f605aa17bc2c919910bd61889215284a049ca0242c9910a0b2417b817d18262ef466583110cfa1f8c3a99425024e50143e742c9910a0bdc27c817d05920bfc60982f50852332c188867d24c61f9c8d792b3024e03cc5aa940502da023465a86ef12a63282214c603177d0bd617f84f902fa33045dc83110fce36cc8d742c985ee13e40be85e9197a19f43f187e10e7e1d4c3a48c13177a18ac157942505ea0b2c164812704fe240c7638ff1087a316435d925d019e10a2481c62b1ffe515c07982d716b11f3e519812d196914fe34f80aa85ef33246568c130a7e32f45de8a0718260bdc29f8bbd055e189c51980ff1ffd0bde6568c130a7e32f448182f70f9e281e70a859b06220abc31386391e2a39943f187e101fa1d4c3a48f4325e91f3e277853f15b2485a29dc7cf25e90bde609853f12060abc65e8627131e0bdc65a847509aa14ea481ccbd182614fc301cf2f154114fe0be8cca85ef05f45de862b0c6a0bdc609853f0622332a29fccad055e18ac0be8ccb1bbe32d431a87e30f26411c26a84b90a7e44e217bc7e30f3e1e4c4c78cab1966135423a889b208e433c17b80f306ce180c27d8a068cfb18d490b862b177d0bde93187e3131e1bbc3b182f7194e)) (q (ReplayFast.packedGroup 6 0xb2431586350fc61d4c1aa84b1033630e24b3cfa3273204e249fc1cf0c2624a477589d081c724fc91a861301c5218e32590ce8773015c1dc48298a421734315882909360fc45668a0d159520a629085cd07e22b2c4318ac88d471a8c56992bf16991a8e5448fc685371a8c14d89968a07140c76646b38ba22d42357c2c90c5618d43f1873f23ba26ca309c5cd21ea1f84325862b054e11fc49f44b3859218ac31a87e30e7e47744b344b19052066c5be447b8c960b244a0862b0c6a1f843a487e30f961d4c39f87bd10ea3f1c91a80e286ab24e4804895881c700fc6df85210c9618ac1538ecd0396440c958835501c61acc357929708f612c425985c30ffe4fe414186129d6717347594e038bae13841b78e029eab173c4c44f518b9e2f1a759ceb30a4249c47a5c1c706ce148a7a2c4dd128133462e8947a8a83250426885409473334451c4f439456066c5334a53937a08cc53c45419b3a0d9c2a08a5286c738241b14f4185fa4d8a03cc0c100f10cb62fe832c9d870ebc76141a381a2068a6c3ccab1b0d385e0138e169c23198470843258d2e0c92655c52f19552036033880c9e73198c32f93ca84af01348c040c5818a095a2a6c0cb0a990d362cd834c9e2b136c31b4f1188921f6a33bc27d0ced1eae0bf87aa8d570fcc355432d8caa0cb2119c62b04651b1e14586c6801f05e40074ec3876e51c20d1c179034517263278ec28a4727dc2e4936a86d70dac291854894d318ec3f1873f0f7a192c2908a6910e925264a480f914013bfe1d384a89ddf0074045804923f91af616490cf0d7a343271dce3b07d602ec08994049dbb0b249948edb999e433a676cced219d354e6a993e4873f01241cf498186e60dc44c04ed9a652433a602c0bb180924662f889189da71bfc86746b786ce21d223fc52124e211fc35b4eaf97c6136c5e84a6b9342134c4d549c19a42136c6aa40fb8c0e192c6948a7d01f62702530ca6109a613645354ea1a762433a74cc471084d39ae041904e94b3134c26f8a5897972f2c27184d513f92f2e5e584d913f52cbe5e684db17bd277e4ef84df165d344e99b8d129cd328642718c2899db0b2432785fd0c0e192c50c8c2901f6256a52dcced14b6135c51f4ced89b213946704a65a57629942728cec9ba7193c3258cb91ba6286403b8c1c9ccb13d49de80eb2861398632f861e90a7359c4298d1c9907136c5824bef89aa320a164c2c909362fba64ace5d197e325272eccbf0faa4b4c4de4e57887a092a6f2c13d27c92fbe5f783a7059135ce1308de497df329c5f78cbf1ae5385626c8bda9b83315c3b14d838b96157c8494cdd9a3a166c57a4a3599ba139451a4d73937216544984d3399c6173c6a34d199ab6173c6774cd981e6257a666c4d9199933462698a3a949f334452784e1147d334627184e519a52f9e68c8be693af275c2728ae499672f142728a0097df02b45f78aae996313945374c9d815a2fac2cd8aae9903110c40b4c7998f2294426f8d1498f3136c2718a6698cf17d44534c25854e167a60dd24f14092fbe2ca8bee98170a9c5d24be799aa13945284be18c5618a45f34bcf850e06bc2df86b49787193c3258ac0970349b466884d71a152b8e61384e1183528f651e8ae296d3319c6014ae39816292a522cb6909ba2e02510cbe109b62f3a4ffc9ff09be13945e149cf939e29542708a44939f138c2728cd88f8b1f1427184e114411e9e3d38ae309be273a51ec4e309c228f23ecc43d0fb12ec62e88d6893ff27e426e89fe94cb4aec53245939902138c63c42c98592164a5d6c4d709ba34ca300c4e91965167e27180ff24910b26300859f015a18cc2c58c250591226631982c88c0335cc2cf8633015a32742c58601059222646c18bad0c660b2444c8a2c975b2ec45d68cb09af332842728a32993b167c3008d831af2162c05686330592226464e8a329b0735e42cf898f1b0638326bcc59f1af136d62ee855e9ae712643004d5f9abe50d45204d5f89ca1364671459f8c0212642cf484b87fa4d6a31cceff0c7203cc3f181690ea6212a6a9cd530aad327631584e50466262244cc52d193d167e2cf8601015a162c44c852d193e2abc58f8c9d25f22b9c315940b255134be26e8e0c9133166444c4bc189ca13645e04cdd94b2135c51e4a3589b23372454cc3909ba306a300c8a90a5a18042c58a35184b02b42969041038e35ca51ac58b2082071c056859f1b3a2aba300c601195a18042cf8af4944b188c2ec8db48c0322a43008a35015a2ef45aa8a25039a367251ac6010b3e22a4512c0ad0b16309451284db09c228d41fe86390fc61fb43a9876f155e36740e38fc30bb2318c5b28955183d28d66ad8c7f17c62dfc4148c3c944b315c51a862b17e62cd42e88a25159d315e327864b18953096056858b26b64ec451a8659184a367495081c7090a3f0c2ec8d2e984b02b45574a358c721f8c3c9873f0a5a24fc2e585631f860d9c0e390a68c0318045aa80ad177a3674518c1cd15b928960e38a2506ce495a407c045277918066af88a90a5a02b42c5880f038e36746128bf3166a192c2e88c570c020ff46e084db17c5203e40782ff1abe1a6445480ad0216162c92b8fc306ce172c2ec8c6f1d060ff431c87e30f26380c2708bc7254203cc3488a311469380e6618a24901f22a4056858b101d368e2ab88ef27a1) (q (ReplayFast.packedGroup 6 0x19442f2489396fe136c5b84805900a2c92424c0b700e202c405c889310913a367c48b1e9093042c0368848991f01c403680b11d19212604d88dd109131de1648cec95d34ad486749dd89963cfc0a080bb07d5268e4d183d7131501de4ee8ae900ee2a6a402c80519251d9e3b38fc698cb319464783d718ed3fe61c186ae88a306ec22842af855e51826b9c0431ae52b86570933e9fef4af41649329199e18da7fac5d7183d2bb65768b129fdb0cec3dd4feb8d1a38242fa4fe38ba633527b1c5d3178d2bb62e98ae695c3134c26e8ae093a3274426c84e315d939be05d814099c32d6c2eb85d1208e3382692cd251729296649d85d7131124fe52c893e99af35d42e68d6a9333335c4cc4c4d8c9e192c626435f9b420d7c29b4d45a356061c3484d258bae3412644d04719a9069e7b1897a811f47f402081a7011e109405a91ce96d718dc31a89a7949e42243f19263134d29de95e90ce9377317486746df99121b7a09ece6f027920c689c874b0c6e1e543148d45137634944188a7695b334b47de8ad9185527964f284e309b22daa70ace1514093f7e62285d516893f76275849b10d13f4e5e684e11789279e60f84e1185527964f284d513cd30e626d8c389def30f426d8c2a99f34c4469b84d51a2907c621e81f092e7174c32d47ab81ca1eaa36fccf90bae2e22368cef70dbe0484368497192e625c44bb4c05a41210b24cad2b9180a26527e5cfbd09b61cea7decd2d2312349a744c6531d11347e6b585d31a0933dea3f826c99af335c68f836f06e633da66bc37106e6335a451c87b044e228a607c653181d336e26f8cda9f733ca409190029f4f4f9c13543e38cc2194c32f8013289e0f8a7cac5b31f293a660368073016202e474c4f9f896a14127a5c5b31e953e767cd86510a7e12b489786a49f3705d437e4f95910a1bc2491c31112453e2e38381a29df3229c2218c669def3bdc77c8fdc9f1317345894f87804e0e727c2cb0908a62b9a799cf330246403a7bfc44108e13dc622491c88b834f442e04f6988d20ec27b1c9ab08a626227a5c3b105ed3ace278888a9cf301241ce4e5da07a3dd4121906887c710bc1f14dbf8e060cba6a9d13915f1337e22085048763337c6a983b707623c826a9cf2907664322698c38f08d1157e2ec855e971747ac5c54d2f8b421fea689c4531a09342e10082da99d7416c792820b20f1337e86b8f25076a4312668c34f0692472c1974ccd8ca613bc6524bef97de4d525d6cc0317ed2eae1ca810712bd2da639c838f16d1295e5d68cdf09a633aa51bc4dd09ae139452b49a7934e333451b49e393c6139426b89e693c7278c26c8b5c94272eac27284d714252eae60b84d9141d274e19284e9114e288c22383eb27ca009c0a049d193a613544e84a4b9756342c26c8a4a9477136426b8a3a97834f9c4fb4b838cb22e0c1e79368827b132426583e7027a00aa0a5d3b50296496a553ca05249e2f424fec1cd154d27e65e089f909ae27f25e9cbd309c6282264ac4e3140131ae3258f51219d2ede97592c696a317342e78bc4969b276407f8af295a701c40368e78959b193c4a0460b8c161232429c0f310a52b2e1b7898e959301c40368272951351b405e4a839d8e16dca264a698a4249c47a58fc694c714942f19326934f173c5db47b58f6a51e24b4c4dd0c6d250e689933709aa34c237fc82f0dfd24fe69884d914c524a631985b090a70d9c4af48299aa6187a3c6c64b19a11bae3258f948d5f17647de944a8a8318ac325863686ab173c4a940e381c62fcc071835512d224bc164862b0c6a1f843a487e30e7e256c183854089670ca4747430d839e48ca071c0e3129a0c3407182c917662abc59a863b0fd21c8414781cd044204948bf430d89660c34071819314090c3625980e30d5e0c342ed83010966038c3118813059218ec3f1873f0c660bac5fd8ba50652496c1848fde8d5f066c5f1430d8592038c557830d17d512ce0718bb2861b14842e681cf0f19038e259830d01c60b2431586350fc61cfc48f948513121abc9fa89968d5f3b34351c0f31b49140e29690b689670c34164862b0c6a1f8c39f84b309320a6c76644b38c5618d43f1873f1286140a186c35501c60b2431586350fc61cfc498830d257e24ea186c96b1262188c31586350fc21d243f1873f0602176c25984f50dd6271418685418c5648cc35d820925e912ce4d5864b150626242e78d2e86ab0b2431586350c660bac3f1873f1d9a03cc76440e386aa038c23dc2c9136618ac31a87e30e7e3bac537435586aa0b24071862b0c6a1f8c39f87bd127e3f1a071c35501c61abc68e435589320d52071c4b3059218ac31a87e30f961ef443a8fc70b9a1f843a487530e7e192c071435586aa269c49385cd1a750d5631982eb059211ec1aa88990b661a8c31982c9095213e4414447b85921f5423d8d3b136511ee31586350fc61cfc3de864b125a21d4309854112510d5625982c90c5618d43f187bd0c9629a424d8853256a0d544a08fc708f6136c9484853992a214c8728d3a94d3126c58d8e5d15e920a65348b1289670b2431982eb151225ac25988990b661a8e02b8f288967126c164862b0c6a1f8c3de873f0d461f2c41484b318d52a2631586350fc61ef439f86a30f962b4c414ceb3105128360838105180512c66d28d9b020e041439c8c0286ab) (ReplayFast.packedGroup 6 0x197c4b786ff0a7d04de19e862301e231bc89d8136867b03c41aa852d0c4618e42ed82fd04da09d40fd8ef50e56011405a89bb070a4b949c2911924320cf485b8007095a004c3be879d0d4926ee68482388c7326ec07883550a5a29dc3288639257a0b24319863b0fc61cfc5b58c6923da19cc85b8b75892e0a948f04b6b905e21447694a7785924ec44dd92bd058d295e71d895e9377126431c48498d3e188c33c8c0f272e390a31cc0f106aa212431c832120d60a047e1857f05b918e695e82c9276226ec424869f0c7221a633a834e909303c43198849292a12a2424d2bd1092317463b484981e20d5434f86390cbe19d441cc34b0dff0b3c98046398d3e0d5429693b1257a0b242b4836722762dd45b589cf18ed0d56319886905fe0d542ed883886ab03c45da83548ab334d4673917b14ad0d56434863301e20d5453b93b105fe4af427c82c90c7616c43f192630ec61bfc46783950ab215944248e171a6a339c618840b0c4e18e22acc65f070a0e542ac8bf694ef0bfc27c869f12de331c29f82cf0b622a5453b88cf919e40a253bc65f0c46156430f48698c6621a40788a77176b1a6419087ba94ef0b2453b8ac7a57a4ec41634a958c46159430c867894ef12641aa49e3a72e004a4eec5b123da01149e048698bb60bf441cc26d0b624ee411c455d988615921aacc6f0c660d542ae85b123da172c40780f112de14fc1698321059223745f78ac6906313d47328a948abb18cc078855d101e4ca4311865f0bb650bc2d886730b961a7ca4a88312142146a418c2c90136278c418480f89d221a22aec355125215aa1aac0f10c4644ec1aa813785fe13d44b7853f264a0b3c9b991a1101e04da1aacd0906aa176c17e823904d90d5641c913b1a121a7c07882c913ba19cc2ae8355046e026c4f194951a9229da5bac4e906a927760789495227618cc2d893c1003a27746a488391a120d9c164823716d6026c5cb49dd89d227725b5c627242e1f8c3c98b6a8a830c8438f4355a7ca321c28d40f181e2142c16483551b5215045db90ce8a8328b42a04b5f976e1d8a5aec6991745204e26e913886ab12641aa450b9ea22fca1aac0f117a22f1c5da894c81e303c41aa850b0c560b2499488128a17142c2a080e306aa13bc31185db22564ec4164862b01e2204e22e940d0c6d102e20584dd09a62d72285c35501e20b2431592bd178618dc22ecb0909ba2b9a1aac54109ea18ac16486230c6a1f843a483550602176c409845d01c64e5c4458619002607ec8208305225e38a415392f50ae204a438782cb0676504c035843b02ea12b42b68fe888bb404c1aac54101c60b2431586350fc61cfc0788b1f25320bfc3a984f502d2049c54c9463158503c65ba845d0a82038c07884f90592188c5af85db22560b2431586350fc243e493184f906aa142c6718d07201e307a5fac4f903f6283424b43559ab634dc1aa8cee96eb03c42a0845d01c613e4164862316be176c895862b0c6a1f8427c900b0a16341c17a8c1e8a1718ac31a87e30ea613742854b5f8c5618d49318ce10f0332e495e8b7f1d4e2d9222ec49901e1102e5ba895316bd0c6e3af944281e315040718ff70bb6188c8179397059218ac31a87e10e922fd464c87e30f260cc40a4831b2256102c1b381fb0c3a14c42968e23105a057c0b180f1207d102e6998edc86374ca4164862b0c6a1f8c2ed823b054e0c6c1b381fb0a3a14b422e820686370b2431586350fc61e4c18d840a88bb0b2431586350fd21eb422e84751a5a412c66a445d9a9a351c5318d4288173224671431b859218ac31a87e30f26410c6998ccf0fd61ec43f487ad0f02412c79b848f208e040469b8d4714c6350c2bc8cb508ba1fe418d840aa0970b2431586350fd21eb46938d151a1e298c2398d230af24c62699c4c7208e34ca5fac013060a4bd42b8922917ea12b2821cd4d208e34b281fc5db0a62300c0438e22a05f15047fb84ef2026188c2ed80e322564c24164862b0c6a1f8c3a9850ba76218ac79a8e0d01e60b5c09383130f92142a809c54109de194c2ed86231116038a7fbd02f202618ac7fb5013a05e150480980e2a05f0b24670902f257a18ac1648cb91e2b2dc478a8b7ea05f18cc2a080e3205e038c818c69f05fe18cc668c2e919a1404e27a82ff0c560b2431a8ce10fc61e4c3cf8b8f16ca2dc48098b78a05f4f6c27e82e912dd404e87f8db31135403e18893c89b1f03fc553c87321c618d24ffc607219d15064ff8aa713fe2f9c1648d8f1a4e131c2a04d8f8c560b246c786350fc61cfc9fa87dc9b1f27fc5f38d8e98d703fc7f24a5396e24fd44f849ff89320b2452989ff18d62fca529c62b14a6192c80782c7858e433a808c5a324ad38ee1518e3a958f44e4867864f158d403e7a885cf054e29049e98988a0172f8c61e82f51ac540263b191390c96340a3a8c751031d401614390829ff70adc90c4ce1839a4a3a5adcce116b633544a98d0e99c3411c6718cb51c062de2243c48716b644e46964cc399861d8a5bbc9f1166a3bac49d4ad995b231b2424c5551092300a5b5cb6b19c22d6c8238b5d0b9e2dda2b3c5b10acd303e34f8c0e9b574b445f946f39b561bca596c5d30baa2cb2200c4011ff53ff63138649242e18dc3f18ffb24de174c5454ffb9526175c57246f583061bd222fd2ad08bd3fd67fa8b449f13)))) (q (q (ReplayFast.packedGroup 6 0x7eea4488c2838b3ea41974137839e2c62078c2ff1d11025631980f1012a03ec0e281370a5a45540fd8385191e4e149c48502826f03ec29681c503f6176c2bc8095013e34249e58045137604dc67b431d860233320e2c1c505924af41bf932906390dfe1bf80fb038a0b2431d87e30e7e14b447d8bfe86ff03ec0e282c9012a03c495e829d0dfe12645b5431d8c761f8c39f92630932102a0e2c633012a0bb416480fb038a168c0788579232a426c296829d215e417c808831d1e520854426837e838b071431980fb090e495c2548f11114d121e0e282c9090e31bc1b38566890f0b241b38486844b3e1456e41c581f607141de9010838b0b240e28bef18de4884112455989c20dbc31c4487a57a15620e2d2bd038a121a2b3c63b0fc61e4c9318b5b0c761f8c3a9855727ca0c1409393f313cd156631c833c890f18ec3f1879313fe121a19ec55d219d04de1368081054103ee04a80f10c4618cc19e80fb0f3a03ec24d813683fb073482641378f760b2431d9263257a1e0498490cf159e07345e140fb812a03c431980fb0c4616c419e904081f718cc2d881370f7603ec95e80f1059218ec3be87e324c6233c39f8395070a4e140fe9329081507f670b8c0317fd04de2ac87bb257a18cc09b91ed0ace199c33981fd1db9156604a829d0c6616c43dd80fb1a1208dc1b382c90c76156493187810136371c9b4440ba19e30c4205938d15c1156631d90391db904de3dd80fb012a18cc35087dd109202543dd82c9107204dc618855918be0c246734137859203ec3dd80f10fba385c3be8bab1806194c31d87e30e7e42dc09b88fb854a47844af484989f2176c18085b115291f7631987bb012a0b2407d86a111f60c046668ccf0c761f8c3c98d490bb6433c699836723d91eee07d84f50f763be49ef47bb8932127c07d8095059218cc3dd85db23da176c18084f522764dcc4ee816e8f772b649d892bd219e138467e8bb7183d0b1e60f84d7186903ee16480fb012a1eec24c82c713511eee07d8499012a1eec3ee8cef032e318a163c64b058d1eee2e789a8867b0bb419e46398c721f8c31a85fd260518e63c98cc28abb193c3258c28898f18642b440fb81e20b2407d838d8cb218e207dc0fb18ba33b207dcbe7071a127c4e980fa890718ec4d3838d8d7a433c326864b22fa343207dd139219e17f4304864b1a5203ec2cf8a7c838b433c2fe80fb8c6a1f8c31b9009159634a204ac0f1012a03ec0e29011063a0e342bc437f86fe188c9c28e60871b19cc32f837f071214b417f8623107a4e1a0e2c095093607121aaca0d2051071607d8aa701e20d541908095038a0e3417f833f199a0b24241438d8bb6188c64c86190f39071607d8aa70bb60bfc04a826d0aba0f2c0e2435586aa1a643dd4355812a03c45da8aa70bb60b2407d8c69098e0d5424184ef1caa0e32263c2ff06863334241c63b0fc61e4c98493b1219e131c65188491a660c4c92882a909063f3c4de4c6985fe188c64c8c0f13c52ed604a80fb154e176c17f826d1dea09d40438e4501e231ec0fd837f270a0b7a553c0f1176a2a9a5dbc4e103be2622553c0950592127c47dd30910710e361c6837f154d20e695e8ea08abb176c17e855d04d90cf630c88fa829f18d490b8c7281f7025424d883918ba025407d85790b9631da07dc0f1176a20e416480fb18ba131c927814e81f703ec2fe833c9073127c04a479d83f60f2c8204639898e212407f87dc8abb07ec298823881f72f9c19e913901f504de1ca838517590256078886b012a0bfc09b80f1059218cc31c84f9176e176c8f68395070a31a49cb883900da4e142ae879d0a05157631185b10de20d042ae48398bb609cc41c85b1038931a62ed91ed070a0e5431186531c2e20bc81f9386976f025431c8bb7026d310e27c810702dd2ede7a48bb701aa38dc0498c09820e40a25dbd1cb16eb13e417f943102de2b1e0829166954f4e1464d4a77981220c23cec013067615c231cc6330c7202542ed91ed22761e742544849954e131a3cec5db05fe188c27a8c99181e384408a801323424c9231cd2bd059218e49848ea08c7304dc04a84fd24e5163e27a82ff0b1d025609b80f1012a14b431c829903f61cac3ce88398bb60bf413980710a5a07ec3119155070a4e147118bff272e051c0e1479d8c72176c17e80950a5a07ec09b82990e5626ec1394639812a14b409b80f10592188c31986390ca239443ce8c6923da19cc31d87e30e7e2dd490c479d8f3a31ba3e9d36d0fa51e7607894950c734af416493b1058e12649d892bd05920cf204ac1370c6602542ed82fd053247b42d8872b0c7102560788bb5012a0b245634095893218cc04a85db05fa27742d88639838a09ca1aac5690ad6505408b4095a57a04dc04a82c90c6616c46e9833d97ce433a09bc0f10c460d54296833d05fe04dc2ed826d04ea07ec77a808713760e144cf938517fe4ae431c84690ada42dc256870f02521c5438e806b1f3610cc7f4463989f23acc11c81f7272a0b5a09bc33d05fe18cc3ce813723da199c1a7413781e20d5419e81370c720b243be86fe8f3b0cf40788355026e18e431982c90efa1bfc8f6865f0cce0bfc41c477da57a2daa37fc395070a14b49c28bff2572390c634463989f20bfc296862312de14fc1678e61109104de19e863301e20d5409b91ed0952) (q (ReplayFast.packedGroup 6 0xb24200849919d2184422f80f90906192c4d84483867a100424c8095059207c467490ce88bf07c404a8ce90592218c53643c981f226da19ec1f1012a28f4481424186ea12320f8c1f1067a09042ff8401015a34ec1e4864f0f4e433a1e4c45f079217f442986108803025484943c99426433c3268c16867b1264120c33d18ba090219ec5ff015a0cf41208659139e274c24142418bfe07c405680950482424c69d861101fe2b7a120ca3f0b9a090219ec1f10bfe02b419e865908010cf690b87e30f261cfc89c85cd19a608a451f42418792283a114c0ff057e151c87041f18ba617fc05681f10ca208a412084d70c020cf451b8a650c763c643f180f30f7a1ada19ec0ad13a63af452d863524e2148424342418452174c2ff80ad0c2217f4079836712be3b62114c1f10bfe08a427284d709c231744e98a46845317fc05685d30bfa0dd419e41f18bfe02b40d181f10fb213941148841048249c4313849924fd090624c8a648453287c5098241143107c62e980ad0f8a34ec3ec945709ca138452789cf142220cc41a8627236a0c241148ff10f7e1aec0bc81f08f8b174c3e29139181a28bc6388c9128f23bcc9ec42419c760902300c6251426117c300882890830d9c24c927f146e33648d747d98ba634ec05685fd0c220d9c07987d912be352486747d98ba602b42fe83751aa5181625591368bff068c07145fd8c0a17fc2fe8e7e8d6f1adc4af47bb930626441b789768c7326044b846119fca17f43048ffe8be328dc51c45ed8ca22d722c9c4d3147514263258c3a87db02c4620432f85121f62120c4eb04810cb615985ec83470cbc43581a285cf424c86741a3865e0b2417385930f760cb431c8299034617c442441a3865e194434c809505920b9c17f85930f7618e4319832d03460fb419d8323105a184442041a386760a6419182ff029219ec19884ab110e21245478919086216ac86d90d702f2144428481a28c730cbc196859305920b9c17f86990c663bd431c85f110270ba44ea4639812a0cbc16482e705fe164c3198ef50f760cb42d58205109a204ca21844321264ca493986390c660ba2426c5f5088e4da2424c32305fe4f44037806d28a6520a1f6c4f907da09943ee816a9083424c16486330b563a7476d4639a88a18e2409c2ff1d9e020433994530fbb05bc075939c8f770cbc16487b505cd1eae17482588b27025419782c905ce19445b187ab0bbe2d743da83231dba20c42c992728f6b0bfc31982e90e3d1eae1648a2d05cd18e657089170c6d164e06b8dcb0b1e00649ce432da3920cba173c095065a2bb417387a70c710cb604a832d212634ea173c32f292a0b9a196c32f05ce0254a4a859285cf0254173832d0f4e2bb431ccbc3219d0cb61738639039e0cb49a687ab1ec622223d5c2e70c72073c9474639812a164e6749093140e433a173c09505ce2bb431c8bc30932164c4a0874b17e62a8c3da8aa48c732bb44eb863885cf0cbc04a87ab07fa18d43f181cf0e7e494c1738d3a8f57025424c8a3d0f3b424c5038c4512820aa4500884117991e06a2b8a988dff0a9c1548a9e8b8b1f2c2e246df839a2e1231ccabd159a2aa2197c2c9065d159e93884878fc61f841b393e8865f121c19785671a762c9a2b3c5d31a0d121e19780951ad90cbe04a92170fc61ef419790930ace121c40986388acf424c6a8881319e9121e61e8f2f16110cbe24392170fc61d4c39f87bd065e025431986df21261bfc6228ac3039e159c3de8fc70aa20dc42528c108dff13d434f82fd24b603cc9de8169024e4fcc182853f04ca0fb42528f948dbf485c3f187bd0c921b7c37f85030c711bfe57a8f2f039e3f1c61446df812a424c67a913909c23472281c4e10a0518e657385679e5e073c7e38c1c890f025484984870ace34ec57345a38c4e276c8bc8a788acf34ec89c84e513b5121e67a8cb1090d140e2e98762890f189c32490930c6d100669d859322710ee61b783b887230cec135432f812a0cbc24383910dbe02b4a2b8d3b15390e46243832f015a1004959839115163cbc59e4391812a126405692b30722140c5484391812a159c5b180ad242e1f8c3de81cf0722154407983672051159e24c80ad2566168c7978b3d0ba634ea200c32f015a485c3f18649090e0254959856708021eea2b3cb631a75121e04a8d6d065e02b404a86490c4e485c3f1873f170a2d8c31b84870ace4e344544487812a126405692170fc61cfc3ce8b6322724e34571432f85920cba1bfd3491ad90cbe1bf8095090e0cbc2008639256619245488a8b1e8a2a12197c09506fe121c19786df039e515c1968a4511110cbe04a837f090e485c3f1873f065e19244574487890e159c31c44878f02485c3f1873f0dfe121c5b046ffa42e1f8c39f86270c921bfc2eb8969252248cc5ef46ff96fa137437f477d887a1eaa1bfc77d012a12643ee8af9153a2c5c5758ab306ea0dfc41ccef31ed51f762008649242e1f8c3ce92b30f772a2c54684e10ec51e765728af109c23ff23c0cbed19c22e223bec77d012a35b4a2b8b968efb126404a877d2566485c3f1873f090e175c89c92bf1fa51df690b87e30e7e1df41978d3a8efb2db45b084e10dff2d8c89c4639953a515c58b45a38f4e3ff22b3cb0515ca140e26e8ffc890f4afc5e2440b840a2e6a1bfca9d246a2c5a197c30d1659) (ReplayFast.packedGroup 6 0x263c5078a118cb6496431b4a0f93ea32842e78cc494172824664814913ea35dc0f849f5941233244fa8cad09c6363c5048cc913ea02b45058bbc93eb282466482c913ea32f45048cc91b4a03cc78c8c12941b138c6c74a0b995a03fc5048fd9199127d6504853902fa33244fa8cca941325ec60984a1055218844c78cb70336316434e849d195a03f426d8ea3223a32d42e580f1032a28ca4ffceb50be9277e39f879313bd1506170854093eb304c7978adc869b05f46658627197a304c1a68adc84531e4c39f943d09c608a245cc5d11171279e0e381a293c30c446db49df8576183c88346dd851e1b724eec1c71d6d1b760e682510dba4e3248dc91b1909275e5bc828f15fd275674183250179274e3a3875b0295273e0ec81d7005503be30f81bb01de503a148c0c900c104ae06782490256064c148474d9e8606543a649cb8b4241024ddd24b16d926a602580452795269e0368073085525de3118976897b10cc1fa84bc926b269c49a828f1275269e147896a930300647c349778bb244024b8c0d922bd110e22185f881f703ec4b4c38f2895256e6d280fa928f19a472447bf815a1efa35ac0510d69228e45188f891ef23242e788f6924b1684322491b96260a3c5c2491988ee2172421c8c310851ad60d7827f0d69245e1808d16920b22bc47d4903920a394c7d548fb8bb64f2a477d1511499233e9dc802b03b2361a461c2011c55046608c9016915f176c29881d70ad122a632984ed1429218e310886291330e3c5fa486986ca3e8a431c6510d2a4432284cd711af6352c68285091ae9150617f854090a70e3c357484d8ca6189493d92c2909315541aa46b38d663232420d395264914ae27d85d90a551b9627d86e4906b049c50548299ac2201e26d8d2a8fb31f6457784d515f51f662698f1a8f9f31fc26d8c6c8f8b074499a4513980a11a2287c50f0a26418a3d3c62120c20b7235dc1d1039e2492151c2a307011ade33388688c2713e4083891b20510c7e17f831f069117f66b084dd1a0917c6327864b12b5166e2348599000a16a487545999ac2344c6644551838633da2a2ca370be2164c66d451fa7562c32282c5dd04c607c225bc07100da09c21cec0871885008e00b8023073a4f1a252c73f0ea614ea044c4fb011245921b2c08d060213ec6ee836502d5123606184b6890f038c087c487021e166429c849f1131121e087859b0b3214e444c89310936166c29c8c9d21ea1f8c3c9873f19ba2c6c07e8f370a8a477a161d1f722cd043e0a986330a72121c08786250586177428284a5091914162438153058618ec3f187bd1bba03cc282836710ea1cfc7da81cf24b62b02282c153021e121c1618fa326d610fc24d85050c21135e20c841b1c223262246cf9519310b0e161810f0a724ad4246863b06ce1f8c3de88750aa2206426b81cf1686147c599448d821e121c80c80f3058618ec2fe830f091917f63f1873f2566508a161c1530f6a054c08784870d320bfc19185fd0ebe2d3c3ae863b01061f8c82787cb01e6041456893690d1a0f3c2f085c3058620643158b328bfb126c2f6832305fe2d642fe8423273a041482745fd8d3238243ae442389f6108c678410f82a6121c2fe810f09f61a642ee8e870c220a64704943e8c2321748dd8936858720641618b42821f18cc0a982ff0bfa1a64087858f85d20d3a087c153090e0bfc087829f0106450c06c915f209e0d960759372821f17f42c78153090e0bfc31985390cda0a7c041914301b2413c075810f26e6006c2138eff06ca3fea300c5471bd517f60a9848709f617f404685dd1bba50c407582ff276e043c00d93ca8bff0f2c1e68fa28bfb163c29c92b527624d6ca2b8f148b831444948458f890e163c0a98461998e1a7c93988ef143a11842e0458f82a6121c31985390b1e1a7c93984630b663e5488685a385d23a6a2c7d03102a5159e34f82ff19a1121e31d87e30e7e068c0e387bd090e201a2a3c02922e914ee92d8db327e5147e90b87e10e921f8c3a986270622159c28f853b0dcd099e13393b68803163c53b9166840f07740d1415381c60b240a984010a8e192c2e685a30c4a13dc2fe85ff0bba44ac103862b0c01081e2fe84010bfe17742d184f70c4a44ac0a985470a421734325927106ce18d43f1873f080213dc9648207054e18065f28947141117fe2fe85470b9a192ca2b85ff0c56277c86745ff8a8e17f4a2b85a30b9a192c2b38b41173227822b3c5210b9a159c31a45fd8932168e2a385a30bfa184c9978af48bfb173432585fd1a762a922fec4e318d5168e2a385a30c2629422d1c9f5055238740e789ca8a8f054c2a385a30c4a10042ee84f722562fec94781cf164d168e5f9862b251e3cd40e78b4c8a8f515c59a9335251d135ea2b8b92891b515c59c41538b46189c2a3927106ce123490b84010b9a1f8c3a9873f0fc219ec3249139287a137c0a985fd2016135a2fec62505fa1774a588c0f01e63f6470a415398562f443e4815324b5168e2a385cd0b45151e90b87e30e7e2fcc1868b1e89cb073c4ec448da566485c24687e289af135c26984d914cd135e69b84df14b9123639f8b76890f4a3c7b144838c561f3c0f844018906166c2008ae6890707c40e3928f03e2071c7b192ae88bf0aa46054401859207c40e392a6867b1f8c39f8753029507c60f88095067a))) (q (ReplayFast.packedGroup 6 0x39340238ff3206e06ec06e802b06c241dc354823b22d90a06783825192a23aea116d36d1bd504ae0328f07009a1dc43999227240e00bc8368e63207a04ac12b422181b241b413e8f0701ae3dd40178065017e02c47258e4d06b641ec7f98951087a05e412b90371cc603740dd8df884133c1c83c83b30dc641d20eac90b03fd06f66f78ded0cf104ee0de813b0f9e3bdc11086dd1635059e14781cd0cb21f8c3f6872f0e7e059c12a41bda61207540de8357015a08b409d823b0412094428f9457261a320c4dd420983aa06f41ab80ad045a0d6490b87e30e7e0a020eac357041214b42688c7919f2188c72a82ff027608ec0ea916d167e4ea20eaccf9041214b48d285d909a2188c1ab8e55037a15a44c781d486af06f4164813b07b628846ce81cd06ad0f6e116813b037a3bdc3c78eaf1976485a1b2c6230dc908b663c813b037a19644bd82c910d6043c1ed8b2f045a18ac11391330d321d4c3e5898c8413082458d4359a69a2702140c13b0cb234ec9c683da84130a040de934d04110a0677b8c7912f61e3c0de813b050235642ca92170fc61cfc9c6428198f225ec3c78fcb027606f432c84db194e348c90b82210fc6089c29285c4837b06f44148c7919f2194c31182ff0d3a1b9498441bd837a0822116cd4f09b6346a0decc7919f2134417f8653037a375c41441bd905204ec0e88ef70552088411381bd060a191a0dec13b044e33e40e884d1045a0a2c14081bd22e21d0c09387af268e1ffa1abcb0709b62bca128cabb09b62ada116c2a9027607441168250837b04ec0e882e124a648d40de42219a4e136c6ad41bd973a136c5cf413b86ae04ec0de822118f24c24449836506b2250a09dcc7904424c2444984d10c2202342ee82ff053210a49db813b119e0f94a4143db9872309a1abc893261208844548cf884430884984427382da088c8f3422184420d5c403827286af0d5c44943598cb20fda1abc3590cb234ec58d42738442224c1ac835707b6357413982a91da238721fbcd3b0fb10f6e44983590cb20f6c69d8aba85f7071c17d43db8442224c63c835707ab29c478c435998f20f8c1044357859220a217dca7124b61cf490a82a9060227dc11182fb024e10a2156c3070dcd09ce61684db187d08864498c792612218c1104231915e4ee42d38d08844331e418084d10f9e3bdc11084db147a358a110c301147a34b2104cd1d09b635420eac3932751059e96782bf055a0a3c3b7872325e60884092817702ce136c80f417f86461a4201cc3e312d20a6c01c412f868e27fc46e4039a896176c9dc80090c4600e417e86790842388a08acfb71dda082c7df40398c46176c0048fc328960f8c4b4810d06ce00e4160811503be04bc2cb8af5158608c44ed412f9a4631241188a74822b176c7e193b90a723edc77681151f6e3bb4019823b04023efc0d481d50e26470c11582391f890456105888f1f7d00e6a0482e301c62e6c3228b24801b1d347b940098c320f8c85986530bb600248208c9f0ac6071c1b3800d022a1f1c6878c3519822972006c653226a2ff2004c009001a075c11c400d8012267c1f190b31c3e198c329861b0c320fcc2ed823b121e0e1c1c1942b0e1e1c54028800d04ea1bdc0a38039081a46b4392871d06b205fc802400d933e1c5402886530476106c12d871d095a082400689eb06b1003670d8aff025e2b0a004c61922b6198c32983e30bb600241398df30d5a04540a340098cc619842ed8561278e00340048271089a3a4c217400987c6176c11d80090ca619842b09135084900265ec9191002650ac02984ad0252490c0b980cf06b200242df843b0d6a1c52006c5db0cc215841f190b31c3e194c1f980bb02e20f5401391fd1b9a2f6421292430e32014c25686fd0e4a04a41ac88ab06ae0034067804f25560fda1eac5db0cc215849e381d707c608ec4e7852b17b222640b891910252014c2568df124860f54067835907b62f3c38a48998ac219841b084248a571584330920f08990f8e3118301011a0d946ee842901d62264886831d0a564e749ca80bb07c608e448c48999bba0c0421480eb00de0d9404688990cba188c9f348cf89f6132244cc9f710ba273c9438b0322cd0d961b288cf0ac24dac51483011bba10a40758361139d0d965148899060202341b28904919f233c514c073016202e46638a28919f32ac18088cf1bba03ac2144a2982724dac1c384708dcf3774079925b0e7a1cfc90a876b14521b9a51ec309011a28f43b5873f0ea6496c8e993f2947b039c1458429126e049c7ac47c3857a1f0c3a2854f0c171e643054a3b8b56163486e4a398192364a487c6231cc215a2133d0b1167e099c42081e0874303f448783a084cf099c0ee4a37916a121c8a94a338ac20e5a518c01b175128be5fc8a1f821e2faa50ecb3f03b5283e46e8b2494134a8c5044a0ba3960d2a504cb15039a2e1a4facbb11711263e3198ff9012925ee17f86230ca21a6437248bb89ea4eda0efc1df14120b2466441df9412332460982a903be0d360e3919c83bf304c50481df199605f44c78a33199222ec04a937d069a0c0444c8a25195a32dc53893fc869b28c45aa41df941233241a68a091992485c3f1873f03be071c9298c1283bf28246648627012a304c8d780f31b4a32b40ef897a931f282c5048cc9029227d40f881c71af2) (q (ReplayFast.packedGroup 6 0x2a47f980351f7640d478391270d92478c385809d006a3eec0639075007a41ec0bc89510002016c02c83af088211c428680ef0349031e83d8179006a3eec4a880c71fe640d48f191270e161b24054809d033e0cc478380c900b102a683d8ff3006a3eec06f807b20ee10e40bc806b12a202a46fd40ef86620326146847720d9031e01a8fbb029205547198f74806f052401b872a818700d47dd8155018d02a60648f0680f741ec0bc807b1eea00d47dd8155018e10fc061895100020f040548ff30dda03bc903850d025611aa03dc07b078251ca03dd07902c241d44a881730d8601ea0b9c3ef03e905860b981611ee9031e83c80c71e0e06cc83b8e070da6478c0fac0a920f506ce0b0907920ea25442b98f06815300d47dd8951015105ce20a922082c300d47dd895102c241ec7f981832066449c3648ebb1e0d058683d83af0002058489b84ab02e636f483c4173806a3eec4a884351fe6144437a416187e610547ba8ff3006a3eec4a88183206604c63769207204d04ae01a8fbb07e610448138f748153501c7f9407987e60fec1cc80451ee900eea3486fb097900d6008812b002214344a8814900763dd40ac901b02e601e483a803520f203440d0870b244a01eea348f06806b01e483a803b1eea056480d817302c200440a4850d12a200047258e4d1e0e00d406481a10e16489402d83af088211b420f851680f300ec7ba800100f2106c03d40799e0e00ec7ba8159203605cc008850d12a2052483c80d103421c443bf870b244a058427a80011c9a01e41489439207a24f434d80371ae62d4c1df87c0806f0fcc20a803708ad01e61ad803b1eea056480d8173002214344a8814920f203440d0870d02c20ebc1db907d092a4f5c12f8429015100ee01d907500f2406c088c0eb123901ee1dd8e1880f33c1c01780c1007641d400881490a1a254411f870b0e1248949038ebb00f60ebc1f981f6807700ec0608f06807700447f9803b029214344a880011e0e15cc83c87f10e161c24912920722ee01ec83e83f30882499a008c011078201e2030cf0712a2489475d80611eea2d4c93e8b9a802341e4783801112a2044483a94690d921c3406881490ae63dd40ac901b02e60684288907a82230ef403c40118022043203cc11120ea04c483c807903bd04c60008f7e822301240088e4b1c9a1ecc1ad839907e6044480d81311dbe00940768ff31cea0d6c4a88dcf075a355c83b843120f62f7425d86ed1b920f8411c882a8263004402487b306b60e641f181310f72009400880490f660d6c1cc83e312a206cc2aa852d173608dc6e78d57105624ba0d9ce4b1c9a4db2098c01126e502a63648951000240f4a5c80a88223004402487b306b60e642ec89510002392c726806f01d600ac83d8f0702f204440a484fb02b2056c7ba948b0cf200bc1d58e2f1bd6397423883190a2241e2008c49b026241e4008849d036500460989079092a41d403c847d12a225d4783803528d21b0c36283ef0ee60de41be80110a7205f44bf907b0a02487c7f941b3892a41d407989510806101478383b3229225f20c7c2490ea104c600083c11efd04ae24c810c81bb39cc30040c580ae077a058c0c708b201ea054c29f20d900de2199076800300dc83c907b0a220002042c3c5175d000601b907920f610d400080c520ee0d840548f7501aa3c1c836827d04ee037483f90690f161c149128085082a280c83a8e6303e902a683d80011e0e031483b80a9006e41e421a80b1017e04ac36186cd0f521dfc0d9412b81620942062c03720f210d405880c50f161e2491287751b92481c095906d01aa0a047ba412b816200dc83c827b04fa09dc839907f02563dd40c790750e3604c4783418f87ba0f1c25584bb0292316c80d41319c423ab2095d069006e41e4783812b20fa36e4934903c825741fc058803720f2162c38d9075006a0fd40fa83531d7e0dec10a8766818b02c401b9079017e115c1fd8f7501aa4e0c8364001806e41e483d8435018a3dd406a906d01ba3c1c01b9079016202fc4a8804d0f161e1c912800f0002016a06ec0b1006e4e0c83c40c5806e41e483d8435016202fc0328ff3009e060c3b8824b0f0e12ac22b83f307f60312058c03720f202c483e83b71e0d031689b9076816300dc05a80b10afa0822058c03720f202fc05a8e4b1c9a41fc21b907b01ba41d4371835b026215b48918ff3009e060c78380c520da03547ba895100ca14440778fbb092a01249b680b11dbe41cc0a48289147103be0aa8afd206902c605980b1270a205a062c04f20f641fc05f80b301620a2c0628f75008a4e1440b82ef20e61a4c90d832e818b00dc83c907f04fa0a2c83d8183009e10dc05f80b51c96393403288f30ef217ac7a390691056031471280ef1cc5037601b907900f30ecc783403781ba41fc06c906d1e0e035c7ba8951006e063c71080b50fb500de06e907f1e0e035c7ba80d920da02d40588e4b1c9a01e41d780371f7604ac83a83b50fb641f2095c49522260d6c38d80490b0608b440e40798782077a01bc6c5240e055401b86e900f240f411d8a0320d1037683d80d920da09f4783804d01ae3dd40178065017e10f40bc92270ee2481c383895104ae03747dd81550dd20a3c0cf40dd82f2035c7ba80651e0e10f405f80d920da09f41109075009a254409580b11c96) (ReplayFast.packedGroup 6 0x2abc7068d9d15da071c04a43198c9e433c31d8aed0fc6277404a42e595860a341728319164a02b431d87e30e7e1d4c92981c71b4a2c4c3e280c304b10c6624e828c85cb0a3413d828d090e3694589428d851a2c940c68af5027632a2157c1571d990a3657a818d1612188409d893101fa066c0ca8ad513b61a741578b27051a2bfc0c88ac2851b192414642af831a2c240cd8ad5051f1504147428d81e2172c146428f955e0a9c57a80fd031a04ec990924915fe0d9c0188a2c83ab1dec0ea428986020e72120c4e104810a06180936284e302ec64040b38d3e02ca0bdc52d139504d60bd8134838b192c23f41999f3a25ba09ec4ed027902ce05983ec831703fc0c5418d8502126457a8931038a2b541478b2705122abc07e850d10b6216413887e30ea6375457f93e5024e2b0c6d7880100f20a0c0cc818d1cad0a3e4688aff09422c941fe849915ea1b04498427f8946077a0e2c27f05020abc0e28b1f05fe1a7c27084d515ce2bfc230849f0ca62c9c0ef89770c4e384c58941c5855e0b24147913912622c9c0e29495155d0abe319825984b224c2148c36f03bd0a3e7468291051e0324513429189e65032147cb1f144e0024a05428da23a0aa456142778326276a12cc9db164a03e412c80ad1e322b0a12cc9db04662aba0e2c2c1038a46e476441c5858203cc24c8af5094209dc174879904b2226c57f88d103890a260cd8b09197e0a062508b2484ff126457a427b893a2c9213bc7eb21ea2c92139c5cd14d109c6056921684b716b47ae425786424912128c59700ae3c32125c6231ec109265bd84bf274108fe4058b26845b24d4498422b888a494a110c6431fa1082607e89791e6d07f66bd8309192507d61768d0a837f366c04a41b385d20b3c94541a594f6297c1eb8a428343268c4df419f808e2eea0b9d39f0ac90586188894e82ab27944e88ce1179504fe2978568825f510454281d1155104ae9238b17039a2e22031c6bb00c503be504905e81b7327c1c7873906a903263118c96818f07bc00040c389f60c04046827313ed0306806941b009636ea054c3bd2019027609687c8813716dc03cc3090f7d018e49c81cd125900ee0ee803b170a0bb4031403b80f200ec3e28781255e18ec3f1873f1f063f7a03dc4f309ea07c203cc2c90075018e14e891b03fa2c4a01dc29d100a077450482ed209900d69658d5a80631a6401d84fb278e00c401a80f105fe194c6eb80631162500c1a5406392e20a7a02dc6ff057500ee4bd85dd08c219b401d9143024e0bfc041904f01e613ec03181dd00b621ac03c85cb09924adc8f783cf081e1784182807b152e2a4c54385c31d024fca03dc07b15762b0455e81d10a1e22f203dd3f30eaa1d5c8a387af149a07442e38b1080f301e454d8b21158a282455888ef055d01e61648487061e2aa2031c65310d60bc202dc03b0106016c06c842707ce018c95b91ef0676050c39a406392f63a4419d8b9b00c30f142d9405f9fde048c77e405b8076020c27d80db081e132201dc4fb1caa3ea443c80bc806b17749b58fa31d9e3ea4436403192f60bfc0ee808d0bba4dac1f28fa927c246ec138402d807600d425183af058238ac000805b00c600c40568b1d013601ec0308f791dae08ac03c91c300561b0c016804700be126c00180fd15ed01ee018803b0002128c1d380ad1ae215bc109807a813700ec715803500b600c458e89cf1405018601d83a7006202b425180011ae215bc030807b80f63caa030c0310076000425183a7015a35c42b782c1075e018484e807b874617d203cc1b905b5018e01d803500b638ac0218c0305ca45b49c282da806300ec01a805b1c564fac16d82e505660cb40ed86730cea011c50e849b0061016e01d8001058201bc038806300da01cc0858f8f1e52426c868902d018209fc02d900321ba05ec072813e80c33614756405b81720e9c2fa403b874e2d5c01ac741012a128c59283a700b61d0404a84a3007600d424d8ce48077188c329803b00c217cc830834680c3194c030829d00f202748e44061a0c2237201dc5e1098a1a34333856500c214c410088dc806b016c3a080950946026c2f084c5006a0a7403d8810806b128c3a08095013613142f0805b11ba00d4347820505a60c844028f17215e0864826403589461d0404a84c50076199c34c856b12160bb401a409b8c4602a446e809b040217cc29881bf243102a63a080950946016c14e84b50bea0d1c102906b0a11026e04d80a91e7a085483340a98436085c781409d8d3208141909446813742e478e821920a501ee14e906b0676102a030c29d111e204419d8b9a80b7128c3a080952772027c82085db0a5a080402d806104da2c945cd80790bc213148e482ec80f32e6c1a3812f0be60d0c7f6406184b6283a02dc5db2772027c9e5403b80e201b401b85db179100de085806d00e2394404d887a806b210c101403185363f52000d07b00b641e428880d101863dd401d9075000201841f9872b029200dc03d9077006a3eec1ad807908fa3fcc33e80311e0d01867f980351f7641ec02d90790a22034403d90770872116c771878a8077016c83d90790a2201ec83b8951007500de83d805b20f2144403d907712a200dc83a803b80763c1a01bc3af00b6030c7ba907b20f21444068817912a200041e580610e161e2c01b81a080b7))))) (q (q (q (ReplayFast.packedGroup 6 0x51c33c41198116012432e90b70b0a0462094c0af011612640098625179204a49f3411982324faa094cbc90c32194c79c899f0b12368489a8adb0855045e37790288117004c24e85af01ba1264009849d0092027c312808b09ee17741c08129216e36d429b81c3038209b44fb814506820cfc08b414585da2e6c49341298026127400286f08117004c24e80050de203740098049013e189485b835f2052125c33982350115037631280490026037432f90b7035e12742ee84990cce0d8c7a4814501e604a46f381d922460e720ecc5dd0b52001446e82d116022c2c59484ff0b3506be11a81ae8253012424e801301ba197c2ee90b70932189411a8f49028a027c9f582df025214d40e18a31075a09ac05a80bb16ea0a82094c12907fa041420141458c4a08d400d8107008214dc0f8888127d60b7c7b2812984720e4206ec0130092189406e90b7025205140d7d163110214da0a2c04905be037485b93eb013e189424986410cf104a602480dd216e027c31280290a66124c33c814527d60124094414581ba012485b85330052080206ec013093a3e52057cc7d0027027c0248013216e03742989301015e124465281298402046632082de815f126c05785db093a47b2057c049002642dc2ad81d909360374980849d013e04a408c895f1c0202bc3b441298ab6176c31284f906aa146425b411981ba1274176804900264c042ed862509260cdc5ab82de81bb012400993010c4a264a029c4c903424332009c57100a6046400982d30ca20b0409480dd0dfa1c540a3806b126612b41858f9b019e09e407291d70d4a10c42fc411980a6126c00486530bb6127488b85b12351014e24c849b0ca612742b691350ae20b04009812905a61cb437e8715095a09e406e9213126622bc18582390fea06bc02940dd8ae2004c169871502521cb425682790dfa01ac16086f901be3e6c06791d708721c92045c53708a2006c2a84049893a126c30e804901ba176c2b19155056a186c04f85b101162b4c1d48bac81170374024861d0bb615a42b1858b038e022c24c82a5023240a42f680f3276205149e685fd2239051631d87e30e7e0af208cc0dd009218742ed85690936158c8aa858b038e022c24c82b5054a027c52b8109028a125c08c81b38cd206cc4a3411981224674234841481bb127424d808b0232027c0f582b3056a012481481070056189430d80dd01e612649108f49075216bc00282d1069a0bb443584690b3213142f990ec869b3ee40d090d085a3068c1768fb91e322572045c049056a0acc0454119869a0b4415981e100861f5c24c82c1047616cc44284690b3204620a6c14d03490b46024849903be0d8416882ed0b660e2e442840486c316cc7b4408b89ee17749e3808b203200ac084836126d5012615a82b300920e2c036835b00550e2e24c82b3056a01249cc809f0936127424a849102de1c5c1c584191b4a0e04739938488330acc15a80492732027c24a849102de126c24e87170831108647b85c9114110662348415069b0a941a6438ba79617741db81f10829012615a82b30c3a027c8aa849901160124025838b008a26a4339849d076e05bc4ca81f10e2e10562cc890314fd022e04f85dd01160ccc02393ca882316cc1d8440f8ce60784564440b85de1a821a6c0ad069a07c2202c1a30b3211a48328f3b211a082c0c643fd805607ac08441f5893a18940fa82ed07f9100e0f88f6483eb0ad401281f487fb0ad4715857111010fee32d911d0e8e0aa415f8ac5039a2d1a1fbd2fb24a23152016c86b00590fd6056863a805b128c17683c500590fc615282b887df335c9e683e325a90fb66f08de30cf10fae0da87cc87cf4a44031819513910836106941687c317244ae43db821a38143dc90b1001244321e5c83924690f1e4a280f901fa27ea1dfc4d114290ef64918908877713840e785d306ea1f0a1dbc41908d10046008905d04163c9a1d1c3eb1e7d0a8e92d8c3c811f0a8c04743a192be37a4266439d91ba06321cccfe71e490df62d3873486f70dcc1d043798e8e51da1acd25318790d5e598810f166d0d4e24e813a86974bbc1f54347868e1f5431389b30a420fc40c6434786960d1c164893b12ba4c348d781c701e602546d283e305350d2e3138d40868f1e3448f864b0ba21d8c26e850d02761f2c11d834717060d2c4d98989137221346c5434b859220621a3c5f10ba229ac3b1434385c215c2162c1cf057e0b143058744865f443c2e4865b0516071c3ad93ad04d90cb60e7818c8633173486942e585fa00242af42ad9cc60632147c4f5195d0a360e380f31b4a025213dc9691b16126c2d8425983ca09620c6c1e513b606345848195126109de0f28ad504ee24c20f2cac300b7063402d845d051a03cc32782a9281a447202dc28d01e60634584827b155e24c402d87470fda43d4592819b15aa079424e8af483cb24c40c68b0904f62abc14680f300b61d1c3f690f5164a188426d82ad15860aa47518aff0ca6443454c847d0e7a48541478b1f03ca2c9a156c27b155e2b0c327828d01e61a7456a82ad144e4c1213dc18d16120b94592827b0d3a2b540cd893084f70b945928621051a03cc56182a90c9e063413d8af50276064457f8653221a289c88e427b84f60b96561828d01e602b478c428d851a09ec1728ac3031a11743278319015a) (q (ReplayFast.packedGroup 6 0x2ec09e8027101a01ac03287e51f2201ac0328f5f0bf60264052806b00ca15b42c381511eed04a6180813d00d60194013886309f64eec0a28f90817704d409e8027101a01ac03280691efa02ec0f44027826a009c05d92ef088e0cac094814c804f04d409e81471c6a44dc42e928722ce009c0758ddd07d1053609e8e35256e1f94032813d00d24adc0a28f7a828f04d48d692b7029a0cac094c129256e04d409e806700d601947b68f6f1ece1a0c24e8146829b469c09ac49d027604d447a83e300d601a44764145828a22b209ac3010c42127409d81350d2a094c7444145828a24020a3c8a511c6236c3fe87a50eb61b6a09ac13511cd0516184889e827b023409e4135826a09fa09ec06700d2239c46384dd11ea227c2e78ab8826b231c22984dd00ce01ac0328069115a240447a889f0b9e36bc20487850eb104a68d381e8822f045c08cc4a111f9045e08b88fd023204a424e88d4825301ac03387fd0f4a1d6c3d08795260e1b6c40d41199046127446680fd112e365c36d411791fa045c033806911ce20fc44f88f509be2ae42e885cf10ee22a4463411785fe1a743108e89020f0d4c12940e58a72022c11d80af8c6600ea045c10f015a515a015c02b015e13e416b402b892a126c072849d0082010c312810706522e44908802b03f2176c0454107892a126424d849d0086041c01585dd0bb611a4045c2f705d21042015c0e5015e13e47a084950932027c24d8613020a12740218625022e11a4015808b216e046415b8341115e3d2a045d06f0a5a3c22015c49b093213e424a80af1e82045c234809f0c26041424e8043105a16c40158c0305ee0ba41d8402b808620b424d849901ca13e424a80af1e82045c082849d0082010c312802b155a37ac0d1808a80570394082849d013e02bc309849b00861894457856300560adc6fb85b08233010c04f8625216e0adc0dc8c18822f02342898fa2820f125424c849b09f202bc072849d0082010c31282eb01c640ec85d8f1f03be0ecc85f828107a211045568e2526d5039624e80af09f2010424d80430932125407282eb01c640ec25940e59e821c641858653029244d439386fd0f8e4dac09a83d10e021c740d883dc815f12740578159020a041c037849b00861894072811720de15c485b82b70372070c5e08bc90bb60bdc52481190821045e08b8119093604a40ef4119893203940578159020a13e4020849b0086027c3818469023245a46da924d081504a624d81170b6203941d8411981b211a42ee8512822f125405740e580860ba2057d02906b602bc24e804300823774072924d12c5039681484f9093a1264020849b0086027c31280e5073636842d9888524ee07fc20240e585d215c423485db067205bc764826112ba069c04a90bf02c2271a057c0430082126c04f80af0086038c27c849d05d6010404f832920763a3c08b8ddb01c9045e24e849900821a844ab40e589f2126c04f811702dd02be27c849d01c64c2c175849920520d9c1c083851a3e05bc03a8ec903be262c4d684dd0f05010624e804080a735640f78be280831944021809f0082038c34c8db51e920104021805301c6194404f86991b6a07c40e384990a8a1084021809f0082038c34c82e90e3e0c8c1a780919ee24f82029c651013e010c02080e30d3236d40d180430082038c34c8651013e36d451685ed04c6208404840418ca218940208053145a30cc5e081bb0279014e02080530932126c38184691bba2b1c2f44053808202bc27c84990936010c08c8599226a0bac07280528233377424a8fa281cb4334632819b1ac102be02084f90932126c0218625049614f42348599110a16cc17490d68123189427c853d04961a64328849b008602ac1448a49205204145558f411c124f42020c4990ca2126c04f80af0d3236d423480430ca2027c05786991b6a126c7a491350122006c00c82b70c4a126402082e90b3243347e881a501f20682020d219003a006c04f8047008223ec29b8f892391024602182e90ca2027c05786991b6a126424d8f491a8a44d42cc8469069e024481590cd029a3e32057c4991ec9022e26285f305d228ea024d28d04e9010e24d86250092004c0458043093a02bc00285af0de102be2a384508087022c009849d0092027c05790b701ca046424c804b008e49dc02183330ce604a423485b303be0ec416f833b237d04a617693ea8233189405780130c7e022a072c013015e012431281af216d037693b81e0815f001c330865301160b041d483ab226a38f405784971266387c8e886fd0e4e15c4392830b05a610e40728bfd0e2a051c12e9015095a033c8eb40af8116198493b8013073638f43299135000e0b0436586fd0e4e1be42b8872501be01ac169818308722ff438a814704ba106c80a84ad157e475a045c49b0026127402480dd0932022c05781190252406424b8661216e16141c541298116004c24e804902523e542c290b68253022c05781190026127404f804901ba1264312838b09ee17741998ac9025215c47159080825317747ca833705bd04660578013093a037424c81190ce6177424b83b705da22147ea90d71e52069c09090028233127406e8499023240a480c84028233124404f8ac90116012424e8625023209d402281290cba07d48404129a71219e208cc09f002618940948de90232) (ReplayFast.packedGroup 6 0x1403f801709f621ac0878d3d05fe00840378169010204ec1694081884617b2037c031000a0bfc27d802100de03cc435810f00fe00140188d3d05920bfc34c86512646360c8678fd917ad01be018800500fe005c079810502764ad435e402182d6393c0b7401780de21ac00280310d321a441388017017a020401086731d9e09c48dd935f27a101be037886b0f6a0012037c30510d6043c00282ff0d32005c041806f05921d7c5f086350fc61294622406f800a01bc04684d110d6043c01882c91a7a0b9a055c261034501be002886b021e0bfc018802109f613e4037816501560cec0d18547038e0e7c164911707fe4a3c5e240ab8ce646f4a28406f800a00c401084fb273a42c40d1402185fe1f74a18401785fe01bc010801700da103c0b54083a7c20014319811280ff00149398633000a21ac03f8083198e00c434c81350d2209c4a21408386461eaa03fc005040e01fc34c8323239602aa03fccc708ce49ca002c005093e098a002c17d0106194434c82fd1b6a0c1c835810f00fe18cc0028a6f141a3472041c031060e41ac0878d3d0ca21a640be82fd025201fc319800503e2071c041430780fe11242fa417d80fe21ac0be83d3143e21ac087807f251e0a9c5f089c927a6018a059c10f0c6611ec517407f84c65254018810f1a7a0b2405992b504c61a6403f8307064e0c2c4a08ba0864f0b244a08bf286171d843d7865b0eb6089c4c643078c6625041ab407f80fe00c40878e831b4628d2059c2631d060c1c17e8321064a02cc05e8021002e103c77a85051d0d0c1e17e80310d3219440878307025304a451a4307821e00c469e82c9060e22347338940860f0bf41318e830c661a6440942f98532510a131c03110d6043c49f826285a70b245744263859218ec3f1873f0062043c69e86332406433c51b85cb21264ad4312899a8107020c867414197423bac50b411385fe1a6459d40839b3a098a018c031022621ac08782d311a2020c0939405028204ec164879c810700c4089886b021e0b4c46886990d224724182808309de0c1c44382f8860f111c26442f989de0c1408782d327a23cb407991931889020e16481f119d2020c0e3928f04c72d445f441138d3213b472a889109961a449e882991bea184488c403185a621ac08788d10d3219440898141024e00c45b185df174604ec34883050107281c32d875b059225049f98ba08063044c4358891274601fc34c865104c62e8ca21808318024dcc018426382264da42098030828313bc265411385a6098c8e484ed0d321a441918a2307ca17d42768323099623840898141003223443198651074e1794a33901c85ef494c7fa42eb8ba2294c96842d79b3a36aa169c2eb05a6188c46886330d3212a416b8f4d0ce63d3a16bc6990a5a3faa169c2d3012a362c7ee42d385ae0b4c4af42d785ae0bae4bd8a2c85af49ec275824b1775030e27587b9018639bca0242d3871e3d220aec13b02b903ee07d8849037d0b46326844e82bb07440ae42c38e1a076215ec65125850ace39f8c2313ca4e344e8428993de28345b742818ba2312a13fc4f300120322135c3f50fc602b43b19139186d098e0ee81f084bb196419a825502ee1232129d253057e03f44ae425185fe32640b493951439090e93d8bac8483188c3e94239a276342415b40038006107211ac0030a99033600180cc801f000c00741f9800619da0fac0030cfd07ae00186b0802b000c00a41e980061a9a0ecc00307f1070e00187708383000c3f741af800646120d2c915187906866808b67044e30820cbc375039e174c1dd860d0c1e153c8d8824082af03fc0ab82bc82c3176c00489e282bf2494333941a82bb1754444415b951e4ada0acc9a10942066c69b4151894204ea0a6c9d718e9051e9278d0e828b343c9278a5c827b2de4a2b8d3e826b02d472c41299b6a292a08fc1ef058224341284119812a4bdc5b481be822f03f44ef4107848e1b1c121904c818745b43dc83a28177117c15c40a5893234aca328c5124e613d434f88ff093234ac0c88d4b26d23ea4265843f024e464c1828e390155028e09d85c881431a7c2a18830813302349de406b8b223762034c0f3018501964cf82391e8e00949ce82de800701940018067859218ea032c89f0fc61d4c36d405b821a1894a194027839a0632001c0030232239a001c003032e009a001c003107d009e08b88ac800723f408b84a10005002e07e8d148007002c013800300b5009e0058865112a019c03480648007000c013889e80cb45c40e6884e804f0c24013405b90e221940cd8814804f019c03482f90ea61dac433805a8007000c005887d114a019c034937710c1000e005806700d2009c0019195204a38d4033806908de408c28888e68007002c8ca80270132002c08392ef0d2a1944310806500d247bc95b81870bc20c9c7bc82cf1eb6187c28e82c31d12056c001811f102a257441388b90319009e005806700d601a401391952041009e005802701331a54328862102ba057c0838678804f01ac0328069232a3df2005c06b00ca01a409e8135004e3df4406800b23de47a49ce400b817604f4013880d00ca01ac0348f7d00163e449c589a4801701ac0138065027a02647cc8129026a3d7c7cb800b014a028405180670d06127445988a511c6232c46d830708ea047445f86f28133))) (q (ReplayFast.packedGroup 6 0x3b2c05e8eb904fa05c43ef4029888200bc74583ad1b9e3b140148eb91c1605e41008439024608d472d40bf805e3a2c10a86230c4a0e5c20d80bf07e6063c6e841218c4618842d98dac823700bc10982111b2903661e080d882172ee40ee40d9821651d401786230ce219b4220811b1b5a3a2c02680cb03ba151c11d83ad0ada3b14705818301b2161c72d820f024210e475c9473237d048613c81c111ca06ba06cc183005e3a2c065804d0cde185433886650cda3b2c2c4827d087a03640ec81bd224e0484819411b8c461884442410b8c4618846cc810b07863a6a085c02f1cee086c0c640d9808e0f6205fcdad00e3048c705406b8c423412017c02f00d601c430b82db06760b7a017c02f0b0201ac0f382c100e20cc414586230c42189405f833b01b23aac70581770216270c0c6811b07ea478c3f4870b0e42087410f81cf1e1e493c4c8410b824636b206cc621005e188c08540bf805e188c310810b1d3501ae311806b03ba18841748e31017e018a035c06b0c420ba44e180bf9b32048c6fe406b805e188c310812b00d616cc2d1406b81b201c405f81a3021e188417485ff00d50366017812b0c42168a05fc071017e00bc0e380d90257188c310810b874e221206cc10f0c464c349478ba0817f01c472f80bf005e0a6408580d9021e188c6b6410b8cca0c6a06cc6211af502fe03886230c42077405f8a091c620cec6bd86650d2102fe311862500de043c1bf8bed02564a3a058c20b000101c601786230c420e9c2d9888500e100be31186210b5600ba035c66f0c4619c433286250cda22d408683ec805f188c310858d016200bc74d833b0cca1a4403540b18c4618842c6807185da3a6a035c6210be61314765402f8c4a01bc31182c90be63b2c01789871c7e01ac03881cf1b8901c66b385e31ad901ae3118d650592261c71f82230c4a01bc2f98ecb1f7a19bc336848707ea1f8c3de87cb026e21d4a3c87ff06ce33ec1e79283085900be312806f059217cc7658fbd1afa01c4738802f1ade188c6b2862500de3ef4164848707ea1f8c3de947919f601ac2db82c90b7a121c1fa87e30f7a152c0e3887506ce1f2c2918b8a80d708a453a402f859239c4312806f0c46188401785e30b6e35b424383f50fc61ef40358258805f0b247388d7d0c46359c24383f50fc6140c11480b1005e33fc448810a805f02f401780d51ba102c63118d67059235f424383f50fc608a453c8fa9021500be14180bd017e03646d6824d1d8200bc71f8ec3086e02c2085c6231ace351c26a862500de0b246be8623090e0fd43f1822904d625848848c4b01df3cbc0f240718cde188c310862500e201cc05c810b1caa35f47388eb90bea399c76585bf11e223e4469889d11be23ac31482a901dd081e0f780c70c863efa0ebc6cb1bb906ce947828d061d067e184853a82ff1264037417d827638320b5c5b101b5058613f869f063a0a3c29f8d7302c103be23a80ee82cf0c0451e4165839e2b02083c6090c96252c15d406f80de00140068107011d03965b880e51a3905569c6818c826b0a045a2410780de041c094c13b07ea1f8c3c980ad07ee433c303855d220e17c2083c06f027604a409a8655020d04d61fa8dc10fc504a603783f50fc61cfc056813b07c602540e3811325d9041e1fa87e3015a1d8c84987d5022e0f54615406f811e01bc34b8107060204a44688325026a27547048c66825313d441e4107811e0fd405688d1000a041c09483f302aa059c0b28c7482cf0fd405684d518da05960b3818c82ab4d445b84129820e23445f7410787ea1f8c083864d07ee1d8a083c10702aa0fd43f1806f064a1a5c468812910a24bf20aac3f50fc61cfc0568095038e0592094c46710dd041e00280ae80df0014083863300de0c0c512803a80df07c40e388d102aa04a43a387ed07ea01ba0aac10702a9059617b92ec82ab07c40e382c925fd04a69298a128227494c189410791a24ca404783f524c61f8c05686970ca2027c08381f1038e04a465284d1022504a68498763255e2e02083c09f064a1a5c27985dd144a041c233851a82270e343a5410789e6008c23189a681df135443f408f800a038a03dc5ad0e6900c663090ac80433d742bf906a803f091c083881f1f01005e0ee80ee800b00c400286510a5a188c30f8017000a092c010807b00623a0c04781d705fa18cc15b801f05f206ca047d495004100c60188017000a092c010807b09e209fc31985b1011e0c84089941d0a5e1b5445341138c46156c11c9218811f155c0104031893e008601882c9038e21ac01040319d2221ac0188017064600142ed82fd15924f841388699012a25ec17282c90676043431d87e30e7e0a6c89882a2806318cc4358699002e0bf42c74017800a00c400b897b2652023ca4a808302760b2405dc3f7219d023e0188005002e25ec04780839b4a067c041408fa6520b240aa82c90c761f8c39f808f219e289c17581cd0511023e16482d7219d020e2ec8d8b037e13dc4ad838f011d02065b88a0d13e101fe32694108043456405d4017802e1264010406f9b3a27e2010c01700420c8c0028031012a1a6403792bd00624ca4164863b219e0acc3f1406f85fe13d44188b3f1b9621ba010c557002f21ac0188005012a071c95e9329059218ec3f1873f05720a9c5af40058d3205fc00b82070062) (q (ReplayFast.packedGroup 6 0xcc02580b3000a02ac3f587b10fc21d2487c87e30f3e498c31582a7256203e41688d6d09fe377c06a40f98e7e48cc3a98d5516fa30f4a2687c91bbe09142578e6c81ab134c27f93c91f4a11cc3fc8317062a145422a81f503b206c48e686e1098613042da847907bd00ce087800501561f8c39f803324b63f645d04033800a043c05580330fc502ae6c08fe08067027408780f3000a13ac39f875300660bfc164863b0fc202ac5c48c471ad2518c09383a102d902ae0878c450c660bd45174033815600cc3f08d80806700cc4a482f5015502fe68e93f514dd02ce3198fd9145d027604e80b281572fb45398233136d027604e8633005612a204ec09d013213d434f82fd000a02fc07985e71e5a02ac29f921108da146a05fc09d059202fc90b87e30e7e026408791af1742279c8ef4099804613d434f82fd0bba0264886808d0bd2303c777939503c24f2a05fc10f000a35b204ec10f000a0b2404e8bed14e60a9c31583c91ffd027601182c905fa02fc06a85dd181e012c08f9217061e1f8c07c8753013a257208fc023017e0bf406a85dd181e012c26c810f000a2a843e890d281ab043c0028aa1059207c40e3928f17d232cc5a88a10817f0b240878a0114da0a9c90b87e30fc243e424180230ea6189c17e85dd181e285c0258ec70f6e0c44a2685bd097102f67668bcc80c3043c68e404b817e048402583f3017a04c40ef849d0256114c23480610a720dc4688839728a90186025813103be047c1b780d5024202f424e813b134201845bc411fa66202f206ac0bd093a012c1f9813101aa34fc2ed82310182080c0c6813100960fcc05e80d5093a03044d081df17b6350c0638643023d04ae09080bd093a04ec4d0804b026203540ef8bd51a2a0a9c07e836f2491018606a80fd263e44a415389fc809702f434e804b05fe04ac67184fb00c20d941f185d925ee15c43218a950f7221040ed4061809604c40ef89a11a7e07940308d0e81ab02f424e804b017a02fc1a182ff0d3a04dc1b282e1063e035409e8ce281ab0bfc34e836512de20c449080d4827b34dc09e8745186a343c92d80fd134104f63bb8131017a02fc7ae858b03be063468783b9134104de09b856d017a04c412d80be826f02f405f8f5d0b1604dc6a38d3f186a23a40c64137817a16846a140d581aa100205fc0bf18e904c625180bc8257127405e4121894202f208dd391031903be184832e817f056405ecd47017a352c02580ef07c602fc07183f50fc6192c67185cf0ec600ac5f740efa652352c05f92d701c60fd43f187630e7e0b24025813d01de04ec61a8293023103be5bc804b01de07340f240ef9a9602fc07183f50fc61cfc63a8b79057e143499492d70ec61fb43b7872f0096052424c8d0f01fa0404270814d04b902f605e8d4b090e34fa05ec11b1a7e012c05e8d4b07ea1f8c39f83e3012a071c07740bd96f2352c1fa80bf0fc61cfc05e82768237046c05f81cf04ed046e6a583f50fc61cfc077d253186902fe05f8d4b000a353402580ef186902fe69f811b1a9600146a682c9017e485a08dcd4b00960f8c04a81c7000a353442b8c348217485c3f18753235e36cca3140d98ba619245a5837912e5034e31783110f6e1f24343877d0595032e2ea8cf2815f0dcc0ef407d8a7202ba02bc2c928b23692025c04b18ea29740c989a0809701f402b8d4b00960fd405fc7e30e7e2de412c80bda71a30d203ec04b0086015c0a28d4a80af268402582e109461274086829703be063402b8ee68097012c03e8d4b02a634fa03ec04b1a962f6c52e82c90366051a025c4a1009501860e7837a809734dc4d0819514b900ce0a0895c805f0b040714029826240d2011c62104b200a403e8033004602f4017804b1b4e36346cc8d9104f2034c31181dd047615b43108e7b05d20cc416088b7245e1cdc14a404b8c46188410d820f28be396a017c02f0c4600cc03e86211c8e046ca2f8e8a805300cc011802f017e06dc36b804b005201847428d951c8e39f408d83b31d160f140ef40618052188c01986210196086c10780611cb5032e01180bf24d200a40db86d70096188c0ee823b00fa00cc3108da71b1a35fc6cf811b0312101c6d686d90b661dfc1d78ed50afa36c205fc6210066096405ec0bd017e36241078e26817f08544b640bd805e3654716820b1c8d01f6019802f0c4618842d5858d1b5a3a2c72d820f04b100ce01786230ce2188433680330b5616347228dad1d1601f405e8e3f04da085454c40bd805e188c338866d036a042a03ec623047607740178e8b1c7e08f47384071831a01ae3e286de806701ac01980230c4616042c38dad1d823b2c026818d042a3a6c71f8ec300e20fac35c8eb11ba23aac7058407030207e2035c033005e16047454033804600bc33786230ce219b40358e8500fa06d403883eb03ba39f42178dc300662ee203ec02f00d636543108e2d04320962038c04b07b101ae035821b005101ae0118da7005e19bc31186710cda063410b8d89036a0f641f581dd009610bc6bf8bb91b3e00cea0c8407015a01aa014c62104b1008e01186230c420f04442402387820364017866f0c461884312866d024201342d98e8b1c7e08540658033017e3ac434586ab0052008c03e8071297101f62b68441005e3a2c36186c52386481ca37807d1cb637442c380d728e6) (ReplayFast.packedGroup 6 0x1bc0478633000a010401d408f80de0104067806f011e02b40e3884d009605fc164859325fd033e037808f015a36940238041037102b6319827b03e1023e056808f00de033c070c119012a362c41780fa819f071c03783f50fc61cfc24c8358815b01bc02080050c6600ec056808f07ea498c03780cf012a4af442680f0819f01bc27c86510c661ce406d827b0bb221248b687a302a502b604783f524c601bc056804b05a24ad404192bc815b01bc0028633109a07c413d803a80af494c0e38057012901f64af804a802b078424380ad01c226bc03e8015183d01f632780e107ea498c00a8539212601f407a810719fe1d2c05683f50fc61ef443a836d06ee3f1c31387e1002a07140d682b118c60fd43f6876f0fc243e47d080e700f210f4067817904fa23140f5410787ea140c3f140f5802a01bc05680e101ea26bc68140f5802a02b41fa87e30f7a038429c90930c9e1cfc43a8763090a496a03ec0150a72424c1fa87e30e7e01f414983f50fc607c4032813b1cd9038600a8cd5002a3f8c03783f50fc634a43b18d3b156a0fd43f1873f0ea6038403e806f1a52305468a806518da00547f187631a760c04268819f15f1038600a81f1038e02b49534015890e01f4021801502c2121c1fa87e30f7a043c0ef8883185500560b0848707ea1f8c3e581070cb2148403e80ad255e071c3de887506ce148c08781df1106072c0e9836b269a07e432984ab0ea61cfc3f683f324b603cc4af806f027604ac6368165002a496c07a80e1276a29520b2c1f511b1005609d850d002a139c19e8af882c3041c24380ad0cb24abc1fa87e3269a195c3a9873f00fa05940d8848707ea1f8c39f81fb24b603cc05687bd020e19640b081f883f701f424380ad07ea1f8c39f8753020e19649578165008639a20b2c06902c9041e08781df090e0fd43f187530e7e02b403e81fb020e01a4015816518520dcc7c94107820e07ec24383f50fc61cfc50c84e524a5041e0fd848707ea1f8c39f807d0292010c08382291a4d07ee24383f50dd61f8a0fcc1e1090e0fd43f1873f03f2494c0e78793021e077c025933300de2be424383f50fc61d4c0fc873f03f6494c0e7807d00d24ca418c81b083f7121c1fa87e30e7e07e492981cf0ea601f403481e113a107e603e84870086121c1fa87e30f26043c0ef804b26664ca43e587bd015a01f40378c29185e173431382731846434a0fac9d31065078603e8043090d06c6579822913b1043e03e849b021e121c1fa87e30ea61cfc03487cb0f7a02b44ae81b10c4e09cc0f08fb501fa30a20f0c48707ea1f8c3e580ad00fa043c3a9873f00d21ef40d8862704e605920d8c48707ea1f8c3a9873f00fa043c034895d093601bc3e587bd015a30bc07e868504e6313a087c49b0536121c1fa87e3065a3ed2078c2d10095022e078804a80fb022c03e810f07ea1f8c39f87c524a62d120d1c4c90095022e045807c833350140254161905e257c1c0833306ce4e140f08548819311f403784ab09aa09aa050c06f1ad902662b8865323b20cec7cd84ad23661a92032c4f50d3e0264064824b07c60c7424f80a102c23e6c032826112de12b4352924124e5019627a8099019218642ed856907c6127c34f831d0142058417f857106760664136806503ee05a204cc49f0056128404c82ff09ea1a7c0d881a3072e270c44285b313323cca0f2c2fb0b91078628e8bfe811303fc8c94049811a027c2ee804904ea0224858896683b3010c68e412b8bba13cc09541c18af603e20dec0ff16e101a6929925b038e01a20ddc8d10095008e01182508373008c15e41b7804607ea0d9c02307b506c60118266810b008c04241af80464182078c02301e1064e0118c0e831f008c7d3417d80460cda0bbc023193105c6011942e82db008c29e4159804622020a9c023270d05360118728828f008c88641458046383a0a0c023275104f6011936c826f008c6ff413180460d02095c023111504860119162823f008c1784117804606ea085c0230cf103e6011861e81cb401c982812e81ab48f44dd40d383be158c1d8852f0a5a03a205ec0810c6602ac0e384a9109636749008bd101fa253205dc0231d3e076c2d881b9269502ae04082c9011e071c9ad86350fc61cfc9298ba5059206cc01940818066025404080ab037e25a439c8848815700cc04a808107c60b24055813b011e4ec405d40b3a5f61d8a055c02301c602542ec8c990c32186c48784d724e5020601980950102362c4948968813b023c5f886350fd21eb45068a7914ea2a0429285e30ae9020604e8c1b0066025404e86330bb247b41b382c91ea618ec3f18793010204ec247808f0c9618ec3f1875302fa28345408a831369020604a82c90c761f8c39f80e304fe063495f8080813b06345e880330592023c04a8f530c9618ac31a87e30ea61cfc0718d2d257e2dc413f817d150630aa030c4ed009500ce243802f97d600bc0ef809d0066043c002806117da26dc65f8d2080c3043c00280ab0fc61cfc3c980bd05fe01844c889391c06260c27d82c91362042c4ac40618c4e02cc02586c100c102ce087800501561f8c39f80bd02921f843a490f90ea612ac06a850d01662f3415380d3184d02ce07e80b2817b22d405e8ecd192a468a06ac005021e02ac3f1813b022e0392019c4990c6628bc0ef810f013a)))) (q (q (ReplayFast.packedGroup 6 0x142fe4037800a00da078c0051ae1039e00288a280ef001403b40e3800a4a8a070c0050b31033e0028c4c8193001469240c3800a3d9205fc00522a502f600282848167001426240ad800a4b52055c00519ad02860028c92813b0014682409b800a29fa04ac00510bd023e002887a810700146b04081800a35ea03fc00518a101e60028ba680eb001459b406f800a34aa033c0052799015e07e91b6807700141f74033800a35d2017c00517f100560028b94802717641c1813e800b00140178067002a00cc29681bf038e01bc9d8801307ea1f8c39f82c9109a0d6402584d300ea44e492981348067019c019804b00de0054033803b01c2071c017863300ae126c0b5405787ea1f8c39f835924c6044c168403b80de019c00a801300ce00ec00a80ad00ce20bc329806f002a1ee48b68242807700ec002802f14c201e4037805725be09aa02bc07900ce020c00a403b80ae00146a4806f07ea1f8c39f8067005e005416480ad038e0d6404d803b0d460afa02bc04b00de0fd43f090f9005e00140c6807900ae0fd43f1873f24c6023c2e882d1039a0d6203cc06f00ce004c00a406f8142019e00a802f00de019c03c85db00fe071c09d82c925da4a3c2858bd107c6306a03fc579010101e60378067005e0e9c04081c702760b2416b92ec80cf00bc09d800505924ec403f80670bee433a033c06700de01e400a407f80ce0014037802f002a063404a807987c601fc03c40958592053c3f487e10f5a1d2404e8b8f012a2cd44f08b96813b4ec45f8813b05920274625863725ba1afc5f9409d82760272033c005005e019c00a409d8ba2433a04acb4914c62caa033c2c9029e1f8c9d8813b0e7e019a03fc2c9013901e61648005029e1fa43d685f31f7a01bc00282c9031a18cc08682e91fae1a044a5848b14c60f1a037c07907ea1f8c037873f18560a6c92d4079800a00bc03782c9141a2a04533802f00de04ec8d19251068e252a012c025118501be002802f002a04ec037812880eb4b743b1406fa7620fd43f1873f07c6019e04a81c702261d8a02bc9ef13e627a431689ec807702540e38112805f019c01780050c6600ec2b380e28077005403785d900ae0e1c137807500ce118c017803b000a06341fa87e30e5e01e4939823e80f34b745cb81cd04a9015e037801500ce1264002803b0bb218cc02b92f70726194c3578177038e038c1fa87e30e7e094c9bd405780de00540338499000a00ec01784f3031a18cc05e83f50fc61cfc3c980790d5e263c1b380570096411c5b9938d185d015e72a8de500ad01e61fa87ed0ede01bc00a80670932001401d802f25ba17640c686331d3e45b43dc81db18064e140da8141009601e49d280c9060a2dcc9798c6c80f313cc34f81b30045019e24c8005007600bc96e818d00f2019c3f1873f0ec6182432592cf172501e616480790fc60fd431a862b17a501e632b92dd150250f4696402f80de0054017800500760f8c1648a81141a34b2037c03b000a01bc00a8095038e0fd43f1873f24a6314a037c49f0179015e9c28c03028900ee03780ab0592485c3f1873f0c9200540c6803b227204d49c68057235e02cc07f89f0807702ac03782c9242e1f8c39f8015031a01e403f804b0076138c05f94230d462dc205fc1cd271a0afc3518c2a80ff196416492170fc61cfc26a807f017d01e632c82c90c92005404a8be7018601e2037c01500de09fc04a81c70bb60bf40c980ab0592485c3f1873f0c92044c03cc095038e357c508406f815601e432c80cf1eae038c16492170fc61d4c39f93d9055229e40378a2a819f005405582c9242e1f8c3a9873f017e033c24c8c2a80f3005405582c9242e1f8c3a9873f00f202fc067802f1855033e02b814b18d902fe50d805714a101e63138649059218dc07192170fc61d4ca1e8a791456286c8d793b500f246d424085bd05e502ae055849f03be005404a81c705924c3490b87e30e7e189c3248113183e156431b8c2b00660b1a055c49f002a05241f1803b009612642ec82c9242e1f8c39f80ab017e0b2490b87e30f261cfc00a818d0c664c349c681c716e24c4c35740bf826a032461540ab89ea038c0408023038e117c3b240a1893602aa01dc0150ca60b2490b87e30e7e06342ec803b01c605dc4f892bf1409023e4f7938d143100ee24f84e9002a18cc01d898f0d5e0e4c04785551caa0502047c0150bb23f0c407403b802a071c32982c9242e1f8c39f880f07e24c02019c015005e213407080ac805f126c00980aa802b00bc01d801514dd00be06780bf011e00bc002849b014200ca067c02f059202fc95a9138817f137c047801509323542050c3f524c6005455089f50e95023e1648015011e02fc06791390141033e01d801509c629ba05fc0151a39023e95a802f811e00bc00a80a0805f0054021849b005d026e90b947b0fc5023e01d801514de493c01d801503b2005401782c9242e1f8c5f580150e7e126c05f403b811e00ec04d82c9002a311490b87e30ea61cfc986806913cd023e0c6809b0592485c3f1873f002a023c9c68b848137001400a8d6c807718cc01d809b01c60fd43f187530e7e01a4047409b800a00546b6909301c60fd4931809b019e012c00a895319e9033e18080e307ea1f8c3a9873f09de067c047409b802a3212047c015188901be04d9378800b) (q (ReplayFast.packedGroup 6 0x411c045829a80d3005c2324067800a2efc3218f3b0246405a02dc11500af083409a404b802e0a6a01dc017053600ec61e895d032a286a01dc005013204c47ae8017021a47d40c6803b02fa0054408804b00ae016c03380c5032a3bb410b81b7035a3b846ac8d51139a4c02033c0051eba253418889c480b73f6c10d8ee880af015c062821b077a3f6a02bcee9140a0c44540404b90763f247728219171a3eba01dc83b03aa07741f38ea8805b4ba42344027804e00b400a81b70336322a016c0050b16128c0d680c50c8a19743338017005a31b464280fd0a5a4034773813d123900b60cd8027800a162c00b84a31a2a191406281ad036e03f4333865d1aa23564296900d1dce04f49b940158946001600b800480130bf42ee8ac927c22a22002c07f00de001404d864f00122022002c07f0c9e009c09d803b0012196c3a3875b00d2009c00a800500fe04ec00480e30b910056004803b00fe009c09d83e30029009e01380a5005900ee037809d09c2002402b807e804f009c016c0bf0282002406b4027801201bc0258081005a00ec03f81e500960204037803b001200562e480270029012e050867b00de002403f80fb00960274270805780ae043a025c07f0dce046c00a403b827613540dd400980ce02ac004803b013601bc025807f025a022406183050aae03ea025c0090076018403f809b00de012c07d81b50111002605680090256020c01d809b032a043a025c04b021e01bc03f80fd032206ea025c10f027601bc02d80fd0076035a019c0330095016e03f810f00de03f409d802d0322015c0568047001900ce41a8690805f1474a0e402d806601fc154801700de0274017802d0d32016c328818d068a00142ed810f1d4601d40ca809a805f01fc327805b0a1a005c09d80670e96451c0aa8014805b016c03f864f00ce00b40378855021d00b6016805b0a1a01fc07a80670c9e0aa488e80f300fa1fcc90a8199037e049c97193f3088e24aa016c05b0a1a01fc07a80670c9e0aa432d876f0fe64854050822f013a005c0378169005a0cb4002402d80ee005404f807f0552019c02d864f0a1a03d411781c70bb600b4916802e80ef01fc154806700b6193c28680f5045e032c4aa8005005a00ba02dc07f013a020c0dd801700de127c02d82910c0501d617f8167021501c6148904680b703f4087404780c205b2021c1c105aa047a020c2ff1cd500de2ee8061085500ae093816a8037071c0ab4017893a00dc24d8885093a00dc002801b002e010400a81d100f238740194017893a005c0158141006e006c05e802f01020a9c32480ab2239005e01b849d0936006c2d98016806f127400d82e9093a00dc087849b0932369407084691fa204947924037893a126c00d80430bb20e3c01b82e901a500de01b80470e62127424d801b05d215c498085b0808f010c24e8037008e126c00d802b020a036c17485710175010e24e80f30036010c0648499019e00bc07a93048087127401b849b0036176c015873105d215c498085b1092a034a01bc49b093a214c24c849b00b61274249801b08d2038401b8e9720b601c498080f100860104090809700ea01dc0bb407180b628c400d80ed056d016e24e803b093212c40798186808702cc86c4037893a006c174401d8b9e323200dc49d00e2010c087801b003a12641c78385071206e4070871d006e14b409b919517ee076c04780e7012a0734824403781c203c42d881b702963cea00ec01d0932006c0388043006e041c08b86730bb2126c24b810900b603ac296922102e2044c0bf411780e2010c00d801d006e126c8f641078cbe131a01bc7b903b6042408b8661092d007624c8043019e00ec81480f3003600740e381db022e058480384d30105007624c8043019e126c038803b205203cc08291ed0d5e197c04e801d0aa603e4152808309ba447200ec0370749006e03883951812126c00d8141008602b407980330c96041a00dc043003608dc24c8071072a00740878da5092e11a433981650326044c2968569013a48e436841138b620714089418781ea035a038c49d0936043c021807103ba22142d9818d018a3c020bbc0e108d23e320b4c29124c9044e01980e108d242a487483d70225005e1748016802745b4009414b818a06320a2c1cb2199035e8db807e81271384148848e804705143dd40198932006425080be803303cc032869f09ea0bfc0b4814b277a146c59180d7093e1284a39802302ee107c0498019030d008e03284f50cbe3e5401191ec830f061c0d141d3818a3bf20e5d0d5097640aa0e2c1b71ab226e40ca8a74837f05940d141b9871234c20dbc1b1031906d6093804a83670ecc0ef405580aa077a0d8c59703bd06b62ce81de83430ed40ef419f86d2077a0c9c4ab222d061e25591668097132c025417f899a012a0b5c4cf0095059e277804a82cb13ac02541618ca6012a0a9c4fb02cd053e318914e8007013c001414b830e282a0a2c5390c7105060a284990281051603784e30135050604184df013504fe1b881de826b3b841098fac824319440908202825319440db834a81bb045c06e40c783a2494c3a1873d0f5e4854154824880f30aa4153807880eb073406380748233114c0ef4005800a35aa00bc005002d044e00281a0814b0014052410f800a270a083c00507f503ee00281fc81eb) (ReplayFast.packedGroup 6 0x1a7417f8365031a26ac5bf8d51094601d2007c005005600dc4d5800f009a26ca007c037002e04ec0c6800f0e7a1d143cc802f127629640e683e0805f001400482e1129a005c4cb864301321a7465785db02ce006c037864d08ea26e41b3802f247d003e002800905c200dc4a68017132e00ac0c680990d3a4afc49d8caf0bb6059c00d89b9001e1e442518070801f18c40c681ef08ea19342ed82a70e92003c91f814f059a03dc08085270a5206040014037800a005c00482e1006e1e6c3a3803917a203f492d8ba4807300dc3cd8747002e00e48ee8d14807300140c680370f361d1c95f802b00120b8400b803923ba2dc42ed801b040a011a01cc005031a00ac00b8039094611a4062829102320e5c7984039831a00dc3cd8747002e0c3468e4037800a00ac00b803b006e00e468e8d15009b128c002818d0012190c00b8469027e06b408c839721cd00e601c80048077001400482e1002e00e45e84037800a00ac00b818d00120264170869d006e32bc2ed816700360814251804d260e00ec0f78d22809b005c68a800b1135011e69181ef094600ee0c68469018a04647854037800a00ac00b803b006e00e45b8403b800a005c615803981fa128c0494037831a073401585d7002e028a015c005002e04ec17f818d00120264170869d19aa2f1c4c480fd005600dc44d8f3702ce01fc2e584a3106e33d465281f316c900de002800905c22f1c4c4801719aa03f48b0402d80c200b2019c01701a900b600280090c8600ea015c657004318243038ea4803f001400486430d3a1d0401c401b800a005c06080a90009003e00280090c86477c91d923e8013001434e86450946019c0078017021a063400d80090441006e002800f002e043400d8ee71bc61a7432281b31f9a097c7d881af0161006e002801b1a5e007c2508d50803f001400f8017001e0a6c086818d1a5e16940e780af1f62200c7e6401f800a005c007829b021a06342d2801e803700140c687fb0b1634bc2d2800f002e019c086801b003f011c4cb401b802e143409d8013136606545374013815e0b12004c00509420014004869d0e06004c4128dbf05fa3e7c1774013800a003c2348013082e0d0c50a8f5d081a106c1db8703232a029c7cf800f002e006c2b08555003e090460389f08037003c00b898111823b7c0f18c07003e27c2009ccdf00260014697869d133a07743fd85810559004e2208cdf1b9e251c35b802c8013005c007810d000a00240098d2f03ba005400d804d0e6a0084110802b20b500860028015001212847cf80050012004c69781dd031a1cd42c08e628027001439a8021002a006c00484a1001e005c086829b1fa21fdc00980e88057005c07f927503790086002801500f5006e225802b0232006c010804d002e06544cb4021800a013439a858b002e128409d80ff10e600cc306860f054a0aa422f848920d6095c3cb85e103ce00843d68577189100ce002804d01fe00242cf82bb06ce02bc39e8745242a1e6444d8061006634bc00985d9278900ce002869d0066311200dc04d002e335407f802b001e043489840098056002400a811900a90026028804d002e01940368073016e02e446b88c9114200dc00482a90035019600282fd00c9019e00b800f0535015602a800505fa005c02680ff11ae019638f83230d3a02444ce4055800a014400b8735001e04341104051800a1cd42508651079a1fdc50a84171d32001417e871f06461a740ad899c809b00140078017094204ec0268005002e286c5378a510552128c057829b24910136002800f002e04341be818d001e005c48f829b008f0314773402b800a12840078a67000a013417e84a1002e30f468a869d01fe062c0238349060a0c848c981290055013600284a116fe001425091951ab600142508017187a003c68a822714ce063407f81cd1f822b5c822404180164922008cbc7032e2faa007c00505fe1a741a78041002a003c6b9804d08d2001400782ff0d3a0d3c0208d730022013617f8017117500460c6800505fe1a741a78041001e35cc00a8149002e0cc40088f25009a031402a8645276e28cc9b28167004618143448d2f21aa40041ff90cd000226140bc84391e1e07b41614011800a0bfc34e834f0082003c00a81c7051619140d3858b018a08ac0d2400f800a0054020801700fa0194234800f072e34240fb817b040200040c683991d92069a007c00500fa019434e8015002e191402081490662019c8f28069028637c40c6800100a211a40088399034e2c3c143800f1f15019e00284690d3a19147648067034e06340bd85db282a33aa03ec005002a010404182ff0d3a0d3c27e8005002e0e5c250807d0d16008c062808112ca4a42041c0050d3a0bfc1a4834f008200548c58017010644ec0fb85b88107001404181071a5e0bfc34e834f002a12d48c58017010a15a4339816f23ca0eb2042c00505fe1a741a784b50c3a0212041c7fb0009019e7648469002e069c01190c48083001425180050d3a01e4322858b05fe01dc1a4834f060a12d414f91cb1f3e15c43ae804106ca049c07986cb2326257461e89651df606cc0334081872e415c77e80c50d1501fe002869d011501f60ee9057218a170486340798942001203bc0050d3a02640a34075800a03140d681cd03ba3c043218efc80df001400b869d091e))) (q (ReplayFast.packedGroup 6 0x5401e865106c603e41678044800700a4000c015000200f47048003008e0ea42fa40038002010400e857d008d000603c800d002a000c000801105ba00142c080190319001600882dd0b02063400893bf0ae2001433386690cd604cc00b83a905b205cc59f800700ae007c034802a800f018c043818e8007005400380110ae2000400180050cd219ac01182db056a012c00b932480470b540ac40038046000401785710086005c7648003034e019c0134023800200bc2c08023000615c40a68061028e089400f8e62800f1c0c01b4001800e00440008ee7002a0b046e78ef11e4e3c8c02780df0306047421c91e3004a337c2218f17019a3caa012c0070be60142000c0110002005c0128e04804f063473180570056000c43481a68003001c00a8efd0ae2012488880110582009c1d683511e423bc47938ee7007e013c0c180df023a1bb40f481a9035600047228f12800f001c00a802d00924442016c18d005a00540628003034e06cc029402d800e005400887030059014e00a8dcf002e003427d8f050346172c2f992651f7a432a028c9650e763caa024c01100b60142016c03700a1007601e8184802300540c68079005a0074008805500a626aa008c05d00f2007403280110056007c0eb8fa2803f00ac180823b0ae2000c0d380c500a600647648ef103ee013c0ba80d11e4216042be8001161e10dc14381c30d9e062400f8ed6802301740018079005a019402f8049034e2f8c6a882a7002e004202fc1dd00c64a440e9405d80f200b400e806508d2015c2b884fb00ba017c2ee808d126e037448b405f83ba018c948805e805b00740328079005a00540c6801700de13ec036805700ba01ac2ee8d3880bb00bc02e8b8d16a501b60378071005e0f8c036802b16a501c6034806a80df11a4001819b034d01ae01581dd00c601ac0e9406d80ba0f8c89f884680d3377409c8fa306ba39e2033c7e703b900b60168067002e00ea033c031002a136c00e8079031a014c02a8033015e073c10440538046006200ec01500f20074234800300a60814000401d831a019410284fb0ae200740a3808d07c617740118b9b0a8e522a00ec02b16a6398c2d6801d22da15849e2405380a6063467d81ef178d014e08c80530319018e0ee806300b24132032c0790019018601582ac803b17642d6400980120072002c645000901760af800480b700243a74059801208b202bc00908ed0156492800480a31e9c002404d80121aca025c0090fc9011e95b8004808b47bc00240418e6a001201ec695000900ee0048c6c80730024631403780120caa019c009190900c6004896a805f1684002402d80122eca015c009053900a600482e2804718f4002401f82c60994085400f801e244a001c0050946000a00dc4a70009000e00284a10006007c0258fd0800700140018017003e3a5c00d805d0c8a06340118147072e28cc68485a10051006e00f8003002e2efc0228dbb1bba006a014c20119d5008e5df801a800700140a480170276007c7e88bbf1d2a3a5c862803d1e4a068486b900121aa18f406f8175206a1bb48938dc9108a1b2408180590522067c014800300463e3415581c91b9e416c11790cd24d210e484c85bb07bd007e00f90d71d2e00ac01690c503423c92016c91d0d9603b4980402b800a007c86b8dcf0c8a3c9433481a1034643140888144803f00140048e970c7a007c862818d002e04342328023004e02d46f882a10061008e0028bbf0b42006c0a38022804f0eb400b91e4803f247436585550279006e004822d0a0d006600480c5004e3ca2008cd15015e345409d8040801f00241348c6c801b0034004c005094600ac002801905fa003c04c80170d3a0a6c0088ca50012007c48880608013001400480110c8600642ed802d002e003c14d810d031a0b8400d820500b6071c2f78291178e33ec0db8206802300b40178011054e167c14880af19e900460028017001e002414d818d05c20042017c005005a005c00780090536006404c82e10256285403082af17c606544a6402d800a005c0078009053600640c6809905c2247c502802d14de073c0cb80af14820efc104402d800a0634004800f123e031400b829b00320bf4086864301321a742ed8ca51dda06c453a801b00c2064450d4019800a003c0c6800905c2005c00c802b005a27c450281cd123e0544104402d800a063400482e10b3e17bc15381cd166900ae0028017001e00aa00cc005001e005c00c802b94a2265c0ca84a11a2900660028017001e006414d802b057e1d143cc889b05221284007819d001e1764016402b800a0d9c00c818d0012190c00b81c7039a512c5b8829116c900660c6806b0056077400b800f021a006414d81a11dc10066002800903ba005c007810d0c8639047db8019116a0574483402b800a00240ee8017001e04341708643005600bc46080331f6e0f1c45a83cb120d00ce0028009002e003c086818d05c20a6c0ff8056805f005c007810d05363eca015c005001e0024170812f006630944e4400f800a128400282ff0132005c34e813b001e0d9403b92b5005600cc2e48c2a8057001400780770012026434e82ff06ca0b84015802f129a26cc4ae89bd1276031c12789c4805f00140048099001e1a7462b807705fe0d9495a82e1002e04ec07e80e48057001400780770132) (q (ReplayFast.packedGroup 3 0x3d54077895c801300140184003802e000400289c5132e26cc19680031312421c27080d8800700144d98001138a0cb4018800300b2001e3b6895c800700140008003138a00c40a9895c80070014001800709c603fc4d9800500060634007801b0019001e48f800580f2005c00280fd0076066c005400580f2005c003803b027606340028033002a003a002c017000e00ec09d80050022002401c83e30019004600b8007007604ec0268004800f066c03c8011000e00d2008c0171a2a04ec0024007802e01e40c68d150276005400680071aa2003e0d68012800f01e41f18d18800b00848cf4003802e003a000c0030002) (ReplayFast.packedGroup 1 0xf200240008005138a000c49d818d00b207340034003802e000c2ed800500022714324813b001226f400683e30602)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39266 : (runProg 6 (evenMask 217) (s39266,get4 s39266 0) p39266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h56 h64 h68 h75 h76 h80 h84 h87 h90 h93 h99 h107 h108 h117 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u99 Z2217 99) 107) 108)
  have u111 := (R u108 (R u107 (R u99 Z2220 99) 107) 108)
  have u123 := (R u108 (R u107 (R u99 Z2223 99) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s39266 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R (R Z7252 u28 28) u75 75),(R u1 Z4 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z4960,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1934,(R Z5511 u93 93),Z1934,Z1934⟩,⟨(R u57 Z2940 57),(R Z6200 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z287,Z4319,Z7599,Z287⟩,⟨(R u7 Z1143 7),(R (R Z5055 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2143,Z5636,Z2143,Z2143⟩,⟨Z3230,Z6510,Z3230,Z3230⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4727 u56 56) u120 120),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u126 Z1546 126),(R Z5170 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2411,(R Z5748 u117 117),Z2411,Z2411⟩,⟨Z3449,(R Z6804 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z722 7),(R Z4849 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z5297,Z1743,Z1743⟩,⟨(R u99 Z2649 99),(R Z5956 u68 68),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3672,(R Z6982 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4012 u76 76),Z7337,(R u65 Z29 65)⟩,⟨(R Z996 u28 28),Z4980,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1968,(R Z5540 u93 93),Z1968,Z1968⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6276,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4412 u56 56) u93 93) u120 120),Z7661,(R u7 Z308 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5090 u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z5660 u56 56) u120 120),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R Z3315 u120 120),Z6572,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z548,(R Z4749 u76 76),Z548,Z548⟩,⟨Z1586,(R (R Z5188 u84 84) u117 117),Z1586,Z1586⟩,⟨(R u57 Z2512 57),Z5778,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,(R (R Z6840 u28 28) u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1764,(R Z5425 u93 93),Z1764,Z1764⟩,⟨Z2694,(R Z6000 u68 68),Z2694,Z2694⟩,⟨Z3737,(R Z7047 u75 75),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4112 u56 56) u120 120),Z7499,(R u65 Z66 65)⟩,⟨Z1080,(R (R Z5009 u56 56) u120 120),Z1080,Z1080⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5571 u93 93),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u108 Z3116 108),Z6395,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z335 7),Z4528,(R (R Z7738 u28 28) u111 111),(R u7 Z335 7)⟩,⟨Z1341,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1341,Z1341⟩,⟨Z2318,Z5697,Z2318,Z2318⟩,⟨Z3341,Z6682,Z3341,Z3341⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4799 u76 76) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1643,(R Z5228 u93 93),Z1643,Z1643⟩,⟨Z2570,(R Z5828 u117 117),Z2570,Z2570⟩,⟨Z3566,Z6885,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4900 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 (R u99 Z1849 99) 108),Z5456,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2738,Z6056,Z2738,Z2738⟩,⟨Z3780,(R Z7108 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z166,(R Z4187 u84 84),Z7533,Z166⟩,⟨Z1114,Z5035,Z1114,Z1114⟩,⟨Z2058,Z5601,Z2058,Z2058⟩,⟨(R u126 Z3198 126),Z6452,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4640 u56 56) u120 120),Z7782,(R u1 Z392 1)⟩,⟨Z1427,(R Z5140 u84 84),Z1427,Z1427⟩,⟨(R u62 Z2365 62),(R Z5728 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,(R Z6734 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z695,(R (R Z4825 u76 76) u93 93),Z695,Z695⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5262,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2602,(R (R Z5850 u56 56) u120 120),Z2602,Z2602⟩,⟨Z3609,(R Z6912 u75 75),Z3609,Z3609⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4923 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,(R Z5490 u117 117),Z1895,Z1895⟩,⟨Z2825,(R Z6130 u28 28),Z2825,Z2825⟩,⟨Z3858,Z7158,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R (R Z7262 u75 75) u111 111),(R u1 Z11 1)⟩,⟨Z971,Z4965,Z971,Z971⟩,⟨Z1948,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1948,Z1948⟩,⟨(R u57 Z2944 57),(R (R Z6224 u75 75) u111 111),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z291,Z4340,Z7621,Z291⟩,⟨(R u7 Z1149 7),(R Z5060 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5642,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R Z3234 u64 64),(R Z6524 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4736 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1557,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1557,Z1557⟩,⟨Z2425,Z5761,Z2425,Z2425⟩,⟨Z3470,(R Z6812 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z754 u75 75) u80 80) u111 111),(R (R (R Z4856 u56 56) u76 76) u120 120),(R (R (R Z754 u75 75) u80 80) u111 111),(R (R (R Z754 u75 75) u80 80) u111 111)⟩,⟨Z1752,Z5302,Z1752,Z1752⟩,⟨(R Z2661 u123 123),(R Z5974 u68 68),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3690,(R Z6993 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z7356 u28 28),(R u65 Z33 65)⟩,⟨Z1038,(R Z4987 u117 117),Z1038,Z1038⟩,⟨Z1973,(R (R Z5547 u93 93) u117 117),Z1973,Z1973⟩,⟨(R u57 Z3020 57),Z6352,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4441,Z7680,(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5096 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5665,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3320,(R Z6592 u111 111),Z3320,Z3320⟩⟩,⟨⟨Z605,(R (R Z4758 u76 76) u84 84),Z605,Z605⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5192 u84 84),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u57 Z2522 57),(R Z5785 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3521,(R (R Z6846 u28 28) u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4885 u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5430 u93 93),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R Z2713 u120 120),(R Z6012 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3750,Z7062,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4124 u84 84),Z7507,(R u65 Z70 65)⟩,⟨Z1088,Z5014,Z1088,Z1088⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6408,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4544 u56 56) u120 120),(R Z7746 u28 28),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1363 u28 28),(R Z5115 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2342 u105 105) u111 111),(R (R Z5705 u56 56) u120 120),(R (R Z2342 u105 105) u111 111),(R (R Z2342 u105 105) u111 111)⟩,⟨Z3355,(R Z6708 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z652,(R Z4807 u76 76),Z652,Z652⟩,⟨(R Z1655 u80 80),(R Z5234 u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2581 u58 58),(R Z5834 u117 117),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3572,Z6890,Z3572,Z3572⟩⟩,⟨⟨(R u26 Z866 26),(R Z4904 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1856,Z5462,Z1856,Z1856⟩,⟨Z2744,Z6068,Z2744,Z2744⟩,⟨Z3801,Z7126,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4212,(R Z7568 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,Z5040,Z1121,Z1121⟩,⟨(R Z2077 u120 120),Z5610,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3202 126),Z6471,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4664 u56 56) u120 120),Z7835,(R u1 Z405 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5146 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2377 126),Z5732,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,(R Z6739 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4834 u76 76) u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1714,Z5267,Z1714,Z1714⟩,⟨Z2611,(R Z5859 u117 117),Z2611,Z2611⟩,⟨Z3614,Z6926,Z3614,Z3614⟩⟩,⟨⟨Z919,Z4930,Z919,Z919⟩,⟨Z1919,(R Z5495 u117 117),Z1919,Z1919⟩,⟨Z2842,Z6152,Z2842,Z2842⟩,⟨Z3862,(R Z7179 u75 75),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3979 u76 76) u84 84),(R Z7278 u75 75),(R u1 Z16 1)⟩,⟨Z977,(R Z4969 u93 93),Z977,Z977⟩,⟨Z1954,(R (R Z5528 u93 93) u117 117),Z1954,Z1954⟩,⟨(R (R u57 Z2948 57) u58 58),Z6240,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z295,(R (R Z4360 u56 56) u120 120),(R Z7633 u28 28),Z295⟩,⟨Z1203,(R Z5066 u84 84),Z1203,Z1203⟩,⟨(R u108 Z2173 108),(R Z5649 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z6547 u28 28),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4740 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1566,(R (R Z5179 u84 84) u117 117),Z1566,Z1566⟩,⟨(R u16 Z2463 16),Z5766,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3475,(R Z6818 u68 68),Z3475,Z3475⟩⟩,⟨⟨(R u16 Z769 16),(R Z4862 u76 76),(R u16 Z769 16),(R u16 Z769 16)⟩,⟨Z1756,(R Z5308 u117 117),Z1756,Z1756⟩,⟨Z2670,(R Z5982 u68 68),Z2670,Z2670⟩,⟨Z3707,Z7003,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4072,(R Z7367 u111 111),(R u1 Z37 1)⟩,⟨Z1049,Z4995,Z1049,Z1049⟩,⟨Z1977,(R Z5559 u93 93),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z6362 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4461,Z7699,(R u71 Z318 71)⟩,⟨(R u57 Z1254 57),(R Z5100 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2300,Z5680,Z2300,Z2300⟩,⟨Z3324,Z6622,Z3324,Z3324⟩⟩,⟨⟨Z618,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z618,Z618⟩,⟨Z1606,Z5216,Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z5817,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,(R Z6858 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4890 u76 76) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1830,Z5437,Z1830,Z1830⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6026 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3757,(R Z7085 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4152 u84 84),Z7520,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5018 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2035,(R (R (R Z5584 u56 56) u93 93) u120 120),Z2035,Z2035⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6426,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4564,(R Z7757 u28 28),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1369,(R Z5120 u84 84),Z1369,Z1369⟩,⟨Z2348,Z5711,Z2348,Z2348⟩,⟨Z3373,(R Z6717 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4812 u76 76),Z657,Z657⟩,⟨Z1659,(R (R Z5244 u56 56) u120 120),Z1659,Z1659⟩,⟨(R Z2586 u58 58),(R (R Z5840 u56 56) u120 120),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3589,Z6895,Z3589,Z3589⟩⟩,⟨⟨(R u26 Z882 26),(R Z4911 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1873,(R (R Z5470 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u62 Z2781 62),Z6094,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,(R Z7132 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4227,Z7586,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,Z5045,Z1126,Z1126⟩,⟨(R Z2081 u120 120),Z5616,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3206 126),Z6486,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R Z4696 u117 117),(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,⟨Z1461,(R Z5151 u84 84),Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z5737,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3427,Z3427⟩⟩,⟨⟨Z705,(R Z4838 u76 76),Z705,Z705⟩,⟨Z1724,(R (R Z5274 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2626,(R (R Z5866 u56 56) u120 120),Z2626,Z2626⟩,⟨Z3620,(R Z6949 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z935,(R (R Z4934 u56 56) u120 120),Z935,Z935⟩,⟨(R Z1923 u117 117),Z5502,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2868,Z6168,Z2868,Z2868⟩,⟨Z3868,(R Z7209 u75 75),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3992 u76 76),Z7314,(R u65 Z21 65)⟩,⟨Z986,(R (R Z4975 u93 93) u117 117),Z986,Z986⟩,⟨Z1962,(R Z5535 u93 93),Z1962,Z1962⟩,⟨(R u121 Z2958 121),(R Z6256 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4392 u93 93),(R Z7647 u28 28),(R u7 Z302 7)⟩,⟨Z1222,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5653,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3294 126),(R (R Z6560 u28 28) u111 111),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4745 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1574,(R (R Z5183 u84 84) u117 117),Z1574,Z1574⟩,⟨(R u108 Z2497 108),Z5773,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3501,(R Z6833 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u16 Z775 16),(R Z4866 u76 76),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1760,(R Z5418 u93 93),Z1760,Z1760⟩,⟨Z2680,(R (R Z5990 u28 28) u68 68),Z2680,Z2680⟩,⟨Z3713,Z7026,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4092,Z7387,(R u1 Z41 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5004,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5566 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6380,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4488,Z7732,(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5107 u84 84) u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2308,Z5692,Z2308,Z2308⟩,⟨Z3331,Z6666,Z3331,Z3331⟩⟩,⟨⟨Z625,(R Z4778 u76 76),Z625,Z625⟩,⟨Z1634,Z5221,Z1634,Z1634⟩,⟨Z2560,Z5821,Z2560,Z2560⟩,⟨Z3548,(R Z6872 u68 68),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1844 u44 44),Z5448,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2726,(R Z6036 u75 75),Z2726,Z2726⟩,⟨Z3769,Z7096,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7525 u28 28),Z162⟩,⟨Z1104,Z5030,Z1104,Z1104⟩,⟨(R Z2053 u56 56),(R (R Z5595 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3191 62),(R Z6440 u111 111),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4585,(R Z7762 u28 28),(R u71 Z370 71)⟩,⟨(R (R Z1390 u75 75) u123 123),(R Z5128 u84 84),(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,⟨(R u62 Z2358 62),Z5716,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3380,(R Z6723 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z683,(R (R Z4820 u76 76) u93 93),Z683,Z683⟩,⟨(R u1 Z1678 1),Z5257,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2592,(R (R Z5844 u56 56) u120 120),Z2592,Z2592⟩,⟨Z3595,Z6900,Z3595,Z3595⟩⟩,⟨⟨Z909,(R (R Z4917 u84 84) u117 117),Z909,Z909⟩,⟨Z1885,(R Z5484 u117 117),Z1885,Z1885⟩,⟨(R u126 Z2815 126),Z6108,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3835,Z7139,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4244 u56 56) u120 120),(R Z7592 u28 28),Z268⟩,⟨(R u7 Z1135 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),Z5632,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3210 126),(R Z6496 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4716 u117 117),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1471 u30 30),(R Z5156 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2393 126),Z5742,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,(R Z6794 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4845 u76 76) u117 117),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1734,(R (R Z5289 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u99 Z2642 99),(R Z5871 u117 117),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3663,(R Z6972 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z942,Z4955,Z942,Z942⟩,⟨Z1927,(R (R Z5506 u56 56) u120 120),Z1927,Z1927⟩,⟨(R (R Z2876 u87 87) u120 120),(R Z6188 u75 75),(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,⟨Z3876,(R Z7242 u75 75),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R (R Z7255 u28 28) u75 75),(R u1 Z5 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4962 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1935,(R Z5513 u93 93),Z1935,Z1935⟩,⟨(R u57 Z2941 57),(R Z6210 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,Z4324,Z7606,Z288⟩,⟨(R u7 Z1145 7),Z5056,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,Z5637,Z2145,Z2145⟩,⟨Z3231,Z6512,Z3231,Z3231⟩⟩,⟨⟨Z462,(R (R Z4728 u56 56) u120 120),Z462,Z462⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5171 u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2415,(R Z5749 u117 117),Z2415,Z2415⟩,⟨Z3456,(R Z6805 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),(R Z4853 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R Z5299 u117 117),Z1744,Z1744⟩,⟨(R u99 Z2651 99),(R Z5960 u68 68),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3675,Z6986,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4019 u76 76),Z7338,(R u65 Z30 65)⟩,⟨Z1023,Z4981,Z1023,Z1023⟩,⟨Z1969,(R Z5543 u93 93),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6284 u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4416 u93 93),Z7673,(R u7 Z309 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5091 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5661,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3317,Z6578,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z551 16),(R Z4750 u76 76),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1589,(R (R Z5189 u84 84) u117 117),Z1589,Z1589⟩,⟨(R u57 Z2515 57),(R (R Z5780 u56 56) u120 120),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3515,(R (R Z6842 u28 28) u68 68),Z3515,Z3515⟩⟩,⟨⟨(R u16 Z782 16),(R Z4881 u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R (R Z5427 u93 93) u117 117),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2695,(R Z6006 u68 68),Z2695,Z2695⟩,⟨Z3739,Z7055,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,Z7500,(R u65 Z67 65)⟩,⟨Z1082,Z5010,Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R (R Z5573 u93 93) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u108 Z3117 108),Z6400,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4540 u117 117),(R Z7742 u28 28),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1352,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z1352,Z1352⟩,⟨Z2319,(R (R Z5699 u56 56) u120 120),Z2319,Z2319⟩,⟨Z3351,Z6688,Z3351,Z3351⟩⟩,⟨⟨(R Z649 u93 93),(R Z4800 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1650,(R (R Z5231 u93 93) u117 117),Z1650,Z1650⟩,⟨Z2572,(R (R Z5829 u56 56) u120 120),Z2572,Z2572⟩,⟨Z3568,Z6887,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1850 99),Z5457,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2740,Z6058,Z2740,Z2740⟩,⟨Z3782,Z7112,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z194,Z4196,(R Z7558 u111 111),Z194⟩,⟨Z1115,Z5036,Z1115,Z1115⟩,⟨Z2067,(R (R Z5605 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u126 Z3199 126),(R Z6456 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4647,(R Z7784 u111 111),(R u1 Z396 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5141 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2367 62),(R (R Z5729 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3388,(R Z6735 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z696,(R Z4828 u76 76),Z696,Z696⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5264 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2607,(R (R Z5851 u56 56) u120 120),Z2607,Z2607⟩,⟨Z3610,Z6920,Z3610,Z3610⟩⟩,⟨⟨(R Z915 u90 90),Z4926,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,(R (R Z5491 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2836,(R Z6132 u28 28),Z2836,Z2836⟩,⟨Z3859,Z7165,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3973 u76 76),(R Z7266 u75 75),(R u1 Z12 1)⟩,⟨Z973,(R Z4966 u93 93),Z973,Z973⟩,⟨Z1950,(R Z5519 u93 93),Z1950,Z1950⟩,⟨(R u57 Z2945 57),(R Z6226 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,Z4344,Z7622,Z292⟩,⟨Z1182,(R Z5062 u84 84),Z1182,Z1182⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5644 u56 56) u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3246,Z6526,Z3246,Z3246⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4737 u76 76) u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1558,(R Z5176 u84 84),Z1558,Z1558⟩,⟨(R Z2427 u43 43),Z5762,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3471,(R Z6813 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R u16 Z759 16),(R Z4857 u76 76),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨Z1753,(R (R Z5304 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2666,(R Z5976 u68 68),Z2666,Z2666⟩,⟨Z3691,(R Z6995 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4056,(R Z7357 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1044,(R (R Z4988 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1974,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1974,Z1974⟩,⟨(R u57 Z3022 57),Z6356,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4444,(R Z7691 u28 28),(R u7 Z315 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5097 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2295,Z5666,Z2295,Z2295⟩,⟨Z3321,Z6594,Z3321,Z3321⟩⟩,⟨⟨Z606,(R (R Z4761 u76 76) u84 84),Z606,Z606⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5208 u93 93),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2530,(R (R Z5786 u56 56) u120 120),Z2530,Z2530⟩,⟨Z3522,(R (R Z6847 u28 28) u68 68),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5431,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6020 u68 68) u111 111),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3752,Z7063,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4131 u84 84),Z7510,(R u65 Z71 65)⟩,⟨Z1089,Z5015,Z1089,Z1089⟩,⟨Z2030,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z2030,Z2030⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6410 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4551,(R Z7747 u28 28),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R Z5116 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2344 u105 105) u111 111),(R (R Z5706 u56 56) u120 120),(R (R Z2344 u105 105) u111 111),(R (R Z2344 u105 105) u111 111)⟩,⟨Z3357,Z6710,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4809 u76 76) u117 117),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1656 u80 80),Z5239,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2582 u58 58),(R (R Z5835 u56 56) u120 120),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3574,(R Z6891 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u26 Z873 26),(R Z4906 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u108 Z1858 108),Z5465,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2772,Z6080,Z2772,Z2772⟩,⟨Z3803,(R Z7128 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4216,Z7572,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,Z5041,Z1123,Z1123⟩,⟨Z2078,Z5611,Z2078,Z2078⟩,⟨(R u126 Z3203 126),Z6472,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4680 u117 117),(R Z7846 u111 111),(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5147 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2380 126),Z5733,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,(R Z6742 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1715,Z5269,Z1715,Z1715⟩,⟨Z2612,(R (R Z5860 u56 56) u120 120),Z2612,Z2612⟩,⟨Z3615,Z6927,Z3615,Z3615⟩⟩,⟨⟨Z922,Z4931,Z922,Z922⟩,⟨(R Z1920 u117 117),(R (R Z5496 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2848 u56 56),(R Z6160 u111 111),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3863,(R Z7182 u75 75),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3980 u76 76) u84 84),(R (R Z7280 u75 75) u111 111),(R u1 Z17 1)⟩,⟨Z980,(R Z4971 u93 93),Z980,Z980⟩,⟨Z1956,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1956,Z1956⟩,⟨(R u121 Z2950 121),Z6244,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z296,Z4364,Z7637,Z296⟩,⟨(R Z1205 u56 56),(R Z5067 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2175 108),(R (R Z5650 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z6548 u28 28),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4741 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1568,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1568,Z1568⟩,⟨(R u16 Z2469 16),Z5768,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3488,(R (R Z6819 u28 28) u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u16 Z770 16),(R Z4863 u76 76),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1757,(R Z5309 u117 117),Z1757,Z1757⟩,⟨Z2674,(R Z5984 u68 68),Z2674,Z2674⟩,⟨Z3708,Z7010,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4081,Z7371,(R u1 Z38 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z4999 u56 56) u120 120),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u7 Z1981 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,(R Z6364 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),Z4467,Z7706,(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z5101 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2302,Z5681,Z2302,Z2302⟩,⟨Z3325,Z6628,Z3325,Z3325⟩⟩,⟨⟨Z620,(R (R Z4767 u76 76) u84 84),Z620,Z620⟩,⟨(R u16 Z1614 16),(R Z5218 u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2547 121),Z5818,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,(R Z6861 u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1831,(R (R Z5440 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6028 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3760,Z7087,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z158,(R Z4160 u84 84),Z7521,Z158⟩,⟨(R Z1101 u30 30),Z5019,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2041,(R (R (R Z5585 u56 56) u93 93) u120 120),Z2041,Z2041⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6427,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4576 u117 117),(R Z7758 u28 28),(R u7 Z344 7)⟩,⟨Z1372,(R Z5121 u84 84),Z1372,Z1372⟩,⟨(R u62 Z2351 62),(R Z5713 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,(R Z6719 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z659,(R (R Z4813 u76 76) u93 93),Z659,Z659⟩,⟨(R u1 Z1666 1),Z5246,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2587,Z5841,Z2587,Z2587⟩,⟨Z3591,Z6896,Z3591,Z3591⟩⟩,⟨⟨(R u26 Z884 26),(R Z4913 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1876,Z5472,Z1876,Z1876⟩,⟨(R u62 Z2789 62),Z6095,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3825,(R (R Z7134 u28 28) u111 111),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4228,(R Z7588 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,Z5046,Z1127,Z1127⟩,⟨(R Z2082 u120 120),Z5625,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3207 126),Z6488,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R (R Z4700 u56 56) u120 120),Z440,Z440⟩,⟨Z1464,(R (R Z5153 u84 84) u117 117),Z1464,Z1464⟩,⟨(R u126 Z2388 126),(R Z5739 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,(R (R Z6758 u68 68) u75 75),Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4839 u76 76),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1726,Z5276,Z1726,Z1726⟩,⟨Z2631,(R (R Z5867 u56 56) u120 120),Z2631,Z2631⟩,⟨Z3633,Z6957,Z3633,Z3633⟩⟩,⟨⟨Z938,Z4936,Z938,Z938⟩,⟨Z1924,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1924,Z1924⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),(R Z6172 u75 75),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,⟨Z3873,(R (R Z7217 u28 28) u75 75),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3995 u76 76) u93 93),(R Z7322 u28 28),(R u65 Z22 65)⟩,⟨Z989,(R (R (R Z4976 u56 56) u93 93) u120 120),Z989,Z989⟩,⟨Z1963,(R Z5536 u93 93),Z1963,Z1963⟩,⟨(R u121 Z2960 121),Z6260,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4396 u93 93),(R Z7650 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5071 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5655,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3302 126),(R Z6562 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4746 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1577,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1577,Z1577⟩,⟨(R (R Z2504 u80 80) u111 111),(R Z5775 u117 117),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3503,(R Z6837 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u16 Z777 16),(R Z4867 u76 76),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1761,(R Z5419 u93 93),Z1761,Z1761⟩,⟨Z2681,(R (R Z5992 u28 28) u68 68),Z2681,Z2681⟩,⟨Z3715,Z7029,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4096,Z7490,(R u1 Z42 1)⟩,⟨Z1076,Z5005,Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6384,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4504 u56 56) u120 120),(R Z7733 u28 28),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5108 u84 84) u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,Z5693,Z2310,Z2310⟩,⟨Z3333,Z6668,Z3333,Z3333⟩⟩,⟨⟨Z629,(R (R (R Z4781 u56 56) u76 76) u120 120),Z629,Z629⟩,⟨Z1637,(R Z5222 u93 93),Z1637,Z1637⟩,⟨Z2561,Z5822,Z2561,Z2561⟩,⟨Z3550,(R Z6876 u68 68),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),(R Z4897 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1845 99),(R Z5450 u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2729,Z6040,Z2729,Z2729⟩,⟨Z3775,(R Z7097 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7526 u28 28),Z163⟩,⟨Z1105,(R Z5032 u117 117),Z1105,Z1105⟩,⟨(R Z2054 u56 56),Z5597,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6442,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4587,(R (R Z7766 u28 28) u111 111),(R (R Z386 u68 68) u80 80)⟩,⟨(R (R Z1391 u75 75) u123 123),(R Z5132 u84 84),(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨(R u62 Z2360 62),Z5725,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3382,(R Z6725 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z684,(R (R (R Z4822 u76 76) u93 93) u117 117),Z684,Z684⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5258,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2596,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2596,Z2596⟩,⟨Z3596,(R Z6905 u75 75),Z3596,Z3596⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,(R (R Z5485 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u126 Z2816 126),Z6120,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3840,Z7143,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z269,Z4248,(R (R Z7594 u28 28) u111 111),Z269⟩,⟨(R u7 Z1137 7),(R Z5052 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2105 u43 43),Z5633,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3211,Z6500,Z3211,Z3211⟩⟩,⟨⟨Z453,(R Z4719 u117 117),Z453,Z453⟩,⟨(R Z1472 u30 30),(R Z5165 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2394 126),(R (R Z5744 u56 56) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,(R Z6795 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨Z2643,(R (R Z5872 u56 56) u120 120),Z2643,Z2643⟩,⟨Z3665,Z6973,Z3665,Z3665⟩⟩,⟨⟨Z943,Z4956,Z943,Z943⟩,⟨Z1928,(R (R Z5507 u56 56) u120 120),Z1928,Z1928⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6192 u75 75),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z3877,(R (R Z7248 u28 28) u75 75),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R (R Z7256 u28 28) u75 75),(R u1 Z6 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z4963 u56 56) u120 120),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1936,(R Z5514 u93 93),Z1936,Z1936⟩,⟨(R u57 Z2942 57),(R Z6212 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z289,Z4328,Z7618,Z289⟩,⟨(R u7 Z1146 7),(R Z5058 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2154,(R (R Z5640 u56 56) u120 120),Z2154,Z2154⟩,⟨(R Z3232 u64 64),Z6514,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z473,(R (R Z4733 u76 76) u84 84),Z473,Z473⟩,⟨Z1553,(R Z5172 u84 84),Z1553,Z1553⟩,⟨Z2417,(R (R Z5750 u56 56) u120 120),Z2417,Z2417⟩,⟨Z3458,(R Z6807 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),(R Z4854 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R (R Z5300 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u99 Z2655 99),(R (R Z5964 u68 68) u75 75),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3677,Z6990,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4020 u76 76),(R Z7340 u111 111),(R u65 Z31 65)⟩,⟨Z1025,Z4983,Z1025,Z1025⟩,⟨Z1971,(R Z5544 u93 93),Z1971,Z1971⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6292,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4419 u93 93),(R Z7675 u111 111),(R u7 Z310 7)⟩,⟨Z1235,(R Z5092 u84 84),Z1235,Z1235⟩,⟨(R u108 Z2279 108),Z5662,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3318,Z6580,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z4751 u76 76) u84 84),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1598,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1598,Z1598⟩,⟨(R u57 Z2518 57),Z5782,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R (R Z6843 u28 28) u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u16 Z783 16),(R Z4882 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u99 Z1797 99),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2700,(R Z6008 u68 68),Z2700,Z2700⟩,⟨Z3741,Z7056,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4121 u84 84),(R Z7502 u28 28),(R u65 Z68 65)⟩,⟨Z1083,Z5011,Z1083,Z1083⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R Z3119 u123 123),Z6404,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4541 u56 56) u120 120),(R Z7743 u28 28),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5113 u84 84) u93 93),Z1358,Z1358⟩,⟨Z2320,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2320,Z2320⟩,⟨Z3352,(R Z6702 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R Z650 u93 93),(R Z4803 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1653 u80 80),(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2576,Z5831,Z2576,Z2576⟩,⟨Z3569,Z6888,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 (R u99 Z1852 99) 108),Z5458,(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨Z2741,Z6060,Z2741,Z2741⟩,⟨Z3783,Z7116,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4203,Z7559,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R Z5038 u117 117),Z1118,Z1118⟩,⟨Z2069,Z5606,Z2069,Z2069⟩,⟨(R u126 Z3200 126),Z6460,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4648,Z7785,(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5142 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2368 62),Z5730,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3390,(R Z6737 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R Z699 u80 80),(R Z4830 u76 76),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1704 65),(R (R Z5265 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2608,(R (R Z5854 u56 56) u120 120),Z2608,Z2608⟩,⟨Z3611,(R Z6922 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4927,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1899,Z5493,Z1899,Z1899⟩,⟨Z2837,Z6136,Z2837,Z2837⟩,⟨Z3860,(R Z7176 u75 75),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3975 u76 76),(R Z7267 u75 75),(R u1 Z13 1)⟩,⟨Z974,(R Z4967 u93 93),Z974,Z974⟩,⟨Z1951,(R Z5520 u93 93),Z1951,Z1951⟩,⟨(R u57 Z2946 57),(R Z6228 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,Z4348,Z7625,Z293⟩,⟨Z1187,(R Z5063 u84 84),Z1187,Z1187⟩,⟨(R Z2161 u58 58),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R Z3258 u111 111) u123 123),Z6532,(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4738 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1560,(R Z5177 u84 84),Z1560,Z1560⟩,⟨Z2454,(R Z5764 u117 117),Z2454,Z2454⟩,⟨Z3472,(R Z6816 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u16 Z764 16),(R Z4860 u76 76),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1754,Z5305,Z1754,Z1754⟩,⟨Z2668,(R Z5978 u68 68),Z2668,Z2668⟩,⟨Z3696,(R Z6996 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,Z4064,(R Z7360 u28 28),Z35⟩,⟨Z1046,Z4989,Z1046,Z1046⟩,⟨Z1975,(R Z5549 u93 93),Z1975,Z1975⟩,⟨(R u57 Z3029 57),Z6358,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4459 u56 56) u120 120),(R Z7692 u28 28),(R u7 Z316 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5098 u84 84) u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2297,(R (R Z5669 u56 56) u120 120),Z2297,Z2297⟩,⟨Z3322,Z6596,Z3322,Z3322⟩⟩,⟨⟨Z609,(R (R Z4762 u76 76) u84 84),Z609,Z609⟩,⟨(R Z1604 u87 87),Z5211,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u121 Z2535 121),(R (R Z5787 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,(R Z6850 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z819 1),(R Z4887 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5433,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6022 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3754,Z7082,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4136 u84 84) u93 93),(R Z7512 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1092,Z5016,Z1092,Z1092⟩,⟨Z2031,(R (R Z5582 u93 93) u117 117),Z2031,Z2031⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4559,(R Z7754 u28 28),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),(R Z5117 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u105 105),Z5709,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3359,Z6712,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z654 16),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1657 u80 80),Z5241,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2584 u58 58),(R (R Z5836 u56 56) u120 120),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3575,Z6892,Z3575,Z3575⟩⟩,⟨⟨(R u26 Z875 26),(R Z4908 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u108 Z1861 108),Z5467,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u62 Z2777 62),Z6084,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,(R Z7129 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4221,(R Z7578 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R Z5043 u117 117),Z1124,Z1124⟩,⟨(R Z2079 u120 120),(R (R Z5614 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3204 126),Z6476,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4683 u56 56) u120 120),Z7848,(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5149 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R Z5734 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,(R Z6746 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z703,(R Z4836 u76 76),Z703,Z703⟩,⟨Z1720,Z5271,Z1720,Z1720⟩,⟨Z2613,(R (R Z5861 u56 56) u120 120),Z2613,Z2613⟩,⟨Z3616,(R Z6929 u111 111),Z3616,Z3616⟩⟩,⟨⟨Z924,Z4932,Z924,Z924⟩,⟨(R Z1921 u117 117),Z5498,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2849 u56 56),Z6162,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3864,(R (R Z7185 u75 75) u111 111),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3983 u76 76),(R Z7281 u75 75),(R u1 Z18 1)⟩,⟨Z982,(R Z4972 u93 93),Z982,Z982⟩,⟨Z1957,(R Z5531 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6248,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z297,(R Z4371 u93 93),Z7641,Z297⟩,⟨(R Z1206 u56 56),(R Z5068 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2177 108),(R (R Z5651 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3291 126),(R Z6551 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z499,(R Z4743 u76 76),Z499,Z499⟩,⟨Z1571,(R Z5181 u84 84),Z1571,Z1571⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5771 u56 56) u120 120),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3498,(R Z6823 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u16 Z771 16),(R (R Z4864 u76 76) u117 117),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1758,(R (R Z5310 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2675,(R Z5986 u68 68),Z2675,Z2675⟩,⟨Z3710,Z7022,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,Z7383,(R u1 Z39 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5001,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6368,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4476,Z7718,(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R Z5104 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2304,(R (R Z5684 u56 56) u120 120),Z2304,Z2304⟩,⟨Z3326,Z6656,Z3326,Z3326⟩⟩,⟨⟨Z621,(R Z4771 u76 76),Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5219 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z5819 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,(R Z6869 u68 68),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),(R Z4892 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,Z5441,Z1834,Z1834⟩,⟨Z2722,Z6030,Z2722,Z2722⟩,⟨Z3762,Z7089,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z160,(R Z4172 u84 84),(R Z7522 u28 28),Z160⟩,⟨(R Z1102 u30 30),Z5020,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2048,(R Z5586 u93 93),Z2048,Z2048⟩,⟨(R u62 Z3181 62),Z6428,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4579 u56 56) u120 120),(R (R Z7760 u28 28) u111 111),(R u71 Z363 71)⟩,⟨Z1378,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1378,Z1378⟩,⟨(R u62 Z2354 62),(R (R Z5714 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,(R Z6720 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4816 u76 76) u93 93),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u1 Z1668 1),(R (R Z5255 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2589,Z5842,Z2589,Z2589⟩,⟨Z3593,(R Z6898 u111 111),Z3593,Z3593⟩⟩,⟨⟨Z887,(R Z4914 u84 84),Z887,Z887⟩,⟨Z1877,Z5481,Z1877,Z1877⟩,⟨(R u62 Z2790 62),Z6100,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3830,(R Z7135 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,(R Z4240 u117 117),(R Z7589 u28 28),Z247⟩,⟨Z1128,(R (R Z5048 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u57 Z2089 57),(R (R Z5629 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),Z6492,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u26 Z446 26),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1469 u30 30),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2390 126),(R (R Z5740 u56 56) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,(R Z6773 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4842 u76 76),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1729,Z5285,Z1729,Z1729⟩,⟨(R Z2634 u35 35),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3635,(R Z6961 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z940,(R Z4952 u93 93),Z940,Z940⟩,⟨Z1925,(R Z5504 u117 117),Z1925,Z1925⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6180 u75 75),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3874,(R Z7221 u75 75),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3996 u76 76) u93 93),Z7326,(R u65 Z23 65)⟩,⟨(R Z992 u28 28),(R Z4977 u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1965,(R (R Z5538 u93 93) u117 117),Z1965,Z1965⟩,⟨(R u121 Z2962 121),Z6270,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4408 u93 93) u117 117),(R Z7651 u28 28),(R u7 Z305 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5072 u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5656,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3303 126),(R Z6563 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4747 u76 76) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1578,(R Z5186 u84 84),Z1578,Z1578⟩,⟨Z2507,(R (R Z5776 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3505,(R Z6838 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u16 Z778 16),(R Z4876 u76 76),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1762,(R Z5421 u93 93),Z1762,Z1762⟩,⟨Z2682,(R Z5996 u68 68),Z2682,Z2682⟩,⟨Z3733,(R Z7037 u75 75),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4108 u117 117),(R Z7491 u28 28),(R u1 Z44 1)⟩,⟨Z1077,Z5006,Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3114 108),(R Z6392 u111 111),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z4516,(R Z7735 u28 28),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5109 u84 84) u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2313,(R (R Z5695 u56 56) u120 120),Z2313,Z2313⟩,⟨Z3337,Z6672,Z3337,Z3337⟩⟩,⟨⟨Z632,(R Z4782 u76 76),Z632,Z632⟩,⟨Z1639,(R Z5224 u93 93),Z1639,Z1639⟩,⟨Z2563,(R Z5824 u117 117),Z2563,Z2563⟩,⟨Z3563,(R Z6883 u68 68),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R Z5451 u56 56) u120 120),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2732,Z6048,Z2732,Z2732⟩,⟨Z3776,Z7101,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R Z7528 u28 28) u111 111),Z164⟩,⟨Z1108,(R (R Z5033 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z2055 u56 56),Z5598,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3195 126),Z6444,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z387,Z4624,(R Z7768 u28 28),Z387⟩,⟨(R (R Z1392 u75 75) u123 123),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,⟨(R u62 Z2362 62),Z5726,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3384,(R Z6726 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z686,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z686,Z686⟩,⟨(R u65 Z1692 65),Z5260,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,(R Z5848 u117 117),Z2598,Z2598⟩,⟨Z3606,(R Z6909 u75 75),Z3606,Z3606⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4919 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,Z5487,Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z6124,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3841,Z7146,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z270,Z4251,(R Z7595 u28 28),Z270⟩,⟨(R u7 Z1139 7),(R Z5053 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z5634 u117 117),Z2136,Z2136⟩,⟨Z3228,Z6502,Z3228,Z3228⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4723 u56 56) u120 120),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u126 Z1541 126),(R (R Z5168 u84 84) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2403,Z5746,Z2403,Z2403⟩,⟨Z3446,(R (R Z6796 u28 28) u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R Z4847 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1738,Z5292,Z1738,Z1738⟩,⟨(R u99 Z2645 99),Z5947,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3666,Z6976,Z3666,Z3666⟩⟩,⟨⟨Z958,Z4958,Z958,Z958⟩,⟨Z1930,Z5508,Z1930,Z1930⟩,⟨(R u57 Z2938 57),(R (R Z6194 u28 28) u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3878,(R (R Z7249 u28 28) u75 75),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R Z7259 u75 75),(R u1 Z7 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z4964,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1937,(R Z5515 u93 93),Z1937,Z1937⟩,⟨(R u57 Z2943 57),(R Z6216 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z290,Z4332,(R Z7620 u111 111),Z290⟩,⟨(R u7 Z1148 7),(R (R Z5059 u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u44 44) u58 58),Z5641,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R Z3233 u64 64),Z6516,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z484,(R Z4734 u76 76),Z484,Z484⟩,⟨Z1554,(R (R Z5174 u84 84) u117 117),Z1554,Z1554⟩,⟨(R Z2423 u43 43),(R (R Z5751 u56 56) u120 120),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3469,(R (R Z6808 u28 28) u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4855 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,Z5301,Z1750,Z1750⟩,⟨(R u99 Z2658 99),(R Z5968 u68 68),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3689,(R Z6992 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4035 u76 76) u117 117),Z7347,(R u65 Z32 65)⟩,⟨Z1032,Z4984,Z1032,Z1032⟩,⟨Z1972,(R Z5545 u93 93),Z1972,Z1972⟩,⟨(R u57 Z3019 57),Z6350,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4420 u93 93),Z7676,(R u7 Z311 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5094 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u108 Z2285 108),Z5664,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3319,Z6584,Z3319,Z3319⟩⟩,⟨⟨Z599,(R (R Z4755 u76 76) u84 84),Z599,Z599⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u57 Z2521 57),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3519,(R (R (R Z6845 u28 28) u68 68) u111 111),Z3519,Z3519⟩⟩,⟨⟨Z811,(R Z4883 u76 76),Z811,Z811⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5429 u93 93),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2706,(R Z6010 u68 68),Z2706,Z2706⟩,⟨Z3749,(R Z7058 u28 28),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4123 u84 84),Z7506,(R u65 Z69 65)⟩,⟨Z1086,Z5013,Z1086,Z1086⟩,⟨(R u71 Z2019 71),(R Z5576 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3124,Z6406,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4543 u56 56) u120 120),(R (R Z7745 u28 28) u111 111),(R u7 Z338 7)⟩,⟨Z1360,(R (R Z5114 u84 84) u93 93),Z1360,Z1360⟩,⟨Z2321,(R Z5704 u117 117),Z2321,Z2321⟩,⟨Z3353,(R Z6704 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R Z651 u93 93),(R Z4806 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1654,(R Z5233 u93 93),Z1654,Z1654⟩,⟨Z2579,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2579,Z2579⟩,⟨Z3570,Z6889,Z3570,Z3570⟩⟩,⟨⟨Z864,(R Z4903 u76 76),Z864,Z864⟩,⟨(R u108 Z1855 108),(R (R Z5461 u56 56) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2743,(R Z6064 u28 28),Z2743,Z2743⟩,⟨Z3789,Z7122,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4208,Z7566,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R Z5039 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2071,Z5609,Z2071,Z2071⟩,⟨(R u126 Z3201 126),Z6470,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4663 u56 56) u120 120),Z7810,(R u1 Z402 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2370,Z5731,Z2370,Z2370⟩,⟨Z3413,(R (R Z6738 u28 28) u68 68),Z3413,Z3413⟩⟩,⟨⟨(R Z700 u80 80),(R Z4832 u76 76),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨Z2610,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2610,Z2610⟩,⟨Z3613,Z6923,Z3613,Z3613⟩⟩,⟨⟨Z917,Z4929,Z917,Z917⟩,⟨Z1902,Z5494,Z1902,Z1902⟩,⟨Z2839,Z6148,Z2839,Z2839⟩,⟨Z3861,(R (R Z7178 u28 28) u75 75),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3976 u76 76),(R Z7270 u75 75),(R u1 Z15 1)⟩,⟨Z976,(R Z4968 u93 93),Z976,Z976⟩,⟨Z1953,(R Z5525 u93 93),Z1953,Z1953⟩,⟨(R u57 Z2947 57),(R Z6232 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R Z4356 u117 117),Z7632,Z294⟩,⟨Z1193,(R Z5065 u84 84),Z1193,Z1193⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z5648 u117 117),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R Z3259 u123 123),(R Z6536 u28 28),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4739 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1564,(R Z5178 u84 84),Z1564,Z1564⟩,⟨(R u16 Z2458 16),(R (R Z5765 u56 56) u120 120),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3473,(R Z6817 u68 68),Z3473,Z3473⟩⟩,⟨⟨(R u16 Z768 16),(R Z4861 u76 76),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1755,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1755,Z1755⟩,⟨Z2669,(R Z5980 u68 68),Z2669,Z2669⟩,⟨Z3703,(R Z6999 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4068 u93 93),Z7364,(R u1 Z36 1)⟩,⟨Z1047,Z4990,Z1047,Z1047⟩,⟨Z1976,(R Z5550 u93 93),Z1976,Z1976⟩,⟨(R u57 Z3031 57),Z6360,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4460 u56 56) u120 120),(R Z7695 u28 28),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5099 u56 56) u84 84) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2299,Z5670,Z2299,Z2299⟩,⟨Z3323,Z6600,Z3323,Z3323⟩⟩,⟨⟨Z615,(R (R (R Z4764 u76 76) u84 84) u117 117),Z615,Z615⟩,⟨(R (R Z1605 u87 87) u93 93),Z5215,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R u121 Z2541 121),Z5788,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,(R Z6857 u68 68),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z823 1),(R Z4888 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5436,Z1818,Z1818⟩,⟨(R Z2716 u84 84),(R Z6024 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3756,Z7084,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4139 u84 84),Z7516,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,(R Z5017 u117 117),Z1095,Z1095⟩,⟨Z2032,(R (R Z5583 u93 93) u117 117),Z2032,Z2032⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6416,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4560,(R (R Z7756 u28 28) u111 111),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1368,(R Z5119 u84 84),Z1368,Z1368⟩,⟨(R (R Z2347 u105 105) u111 111),Z5710,(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,⟨Z3372,(R Z6713 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z656 16),(R Z4811 u76 76),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R Z1658 u80 80),(R Z5243 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2585 u58 58),(R Z5839 u117 117),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3579,Z6893,Z3579,Z3579⟩⟩,⟨⟨(R u26 Z879 26),(R Z4910 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1871,(R Z5469 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2780 62),(R Z6092 u111 111),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,(R Z7131 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4224,Z7582,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,(R (R Z5044 u56 56) u120 120),Z1125,Z1125⟩,⟨(R Z2080 u120 120),Z5615,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3205 126),(R Z6484 u111 111),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4684 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1458,(R Z5150 u84 84),Z1458,Z1458⟩,⟨(R u126 Z2384 126),(R (R Z5735 u56 56) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,(R (R Z6748 u68 68) u75 75),Z3425,Z3425⟩⟩,⟨⟨(R Z704 u80 80),(R Z4837 u76 76),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1723,(R Z5273 u117 117),Z1723,Z1723⟩,⟨Z2620,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2620,Z2620⟩,⟨Z3619,Z6931,Z3619,Z3619⟩⟩,⟨⟨Z926,(R Z4933 u117 117),Z926,Z926⟩,⟨(R Z1922 u117 117),(R (R Z5500 u56 56) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2850 u56 56),Z6164,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3866,(R (R Z7205 u28 28) u75 75),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u76 76),(R Z7285 u75 75),(R u65 Z20 65)⟩,⟨Z983,(R Z4973 u93 93),Z983,Z983⟩,⟨Z1961,(R Z5534 u93 93),Z1961,Z1961⟩,⟨(R u121 Z2953 121),Z6252,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z298,(R Z4391 u93 93),(R Z7646 u28 28),Z298⟩,⟨(R Z1207 u56 56),(R (R Z5069 u84 84) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2187 u105 105),Z5652,(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨(R u126 Z3293 126),(R Z6552 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z514,(R Z4744 u76 76),Z514,Z514⟩,⟨Z1572,(R Z5182 u84 84),Z1572,Z1572⟩,⟨(R u108 Z2491 108),Z5772,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3500,(R (R Z6829 u28 28) u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u16 Z774 16),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1759,(R (R Z5311 u56 56) u120 120),Z1759,Z1759⟩,⟨Z2676,(R Z5988 u68 68),Z2676,Z2676⟩,⟨Z3712,(R Z7024 u111 111),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,Z7386,(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5002,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R Z5565 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6379,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4484,Z7721,(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5105 u84 84) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2306,(R (R Z5690 u56 56) u120 120),Z2306,Z2306⟩,⟨Z3327,(R Z6664 u111 111),Z3327,Z3327⟩⟩,⟨⟨Z623,(R Z4774 u76 76),Z623,Z623⟩,⟨Z1633,Z5220,Z1633,Z1633⟩,⟨(R Z2556 u117 117),(R (R Z5820 u56 56) u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3547,(R (R Z6871 u68 68) u111 111),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R Z4893 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,Z5447,Z1837,Z1837⟩,⟨Z2723,Z6032,Z2723,Z2723⟩,⟨Z3763,Z7093,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4176 u84 84) u117 117),(R Z7523 u28 28),Z161⟩,⟨Z1103,Z5029,Z1103,Z1103⟩,⟨Z2052,Z5591,Z2052,Z2052⟩,⟨(R u62 Z3182 62),Z6432,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4580 u56 56) u120 120),(R Z7761 u28 28),(R u71 Z364 71)⟩,⟨(R Z1389 u123 123),(R Z5127 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u62 Z2356 62),Z5715,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3378,(R (R Z6721 u28 28) u68 68),Z3378,Z3378⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4819 u76 76) u93 93),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1677 1),Z5256,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2590,(R Z5843 u117 117),Z2590,Z2590⟩,⟨Z3594,Z6899,Z3594,Z3594⟩⟩,⟨⟨Z897,(R Z4915 u84 84),Z897,Z897⟩,⟨Z1879,Z5482,Z1879,Z1879⟩,⟨(R u62 Z2792 62),(R Z6104 u75 75),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3833,(R Z7136 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4243 u56 56) u120 120),(R Z7591 u28 28),Z267⟩,⟨(R u7 Z1132 7),Z5050,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),Z5630,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3209 126),(R Z6494 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1470 u30 30),(R Z5155 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2391 126),Z5741,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,(R Z6793 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4843 u76 76),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1732,(R Z5288 u117 117),Z1732,Z1732⟩,⟨Z2635,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2635,Z2635⟩,⟨Z3658,Z6965,Z3658,Z3658⟩⟩,⟨⟨Z941,Z4953,Z941,Z941⟩,⟨Z1926,(R Z5505 u117 117),Z1926,Z1926⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),(R Z6184 u75 75),(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩,⟨Z3875,(R Z7232 u75 75),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3997 u76 76),(R Z7333 u28 28),(R u65 Z28 65)⟩,⟨(R Z995 u28 28),(R Z4978 u93 93),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1966,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1966,Z1966⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u123 123),Z6272,(R (R u121 (R Z2964 u105 105) 121) u123 123),(R (R u121 (R Z2964 u105 105) 121) u123 123)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4411 u56 56) u93 93) u120 120),Z7654,(R u7 Z306 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5088 u84 84) u93 93),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5657,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3306 126),(R Z6568 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u16 Z547 16),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1585,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1585,Z1585⟩,⟨(R u57 Z2509 57),Z5777,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,(R (R Z6839 u28 28) u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4879 u76 76) u117 117),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1763,(R Z5424 u93 93),Z1763,Z1763⟩,⟨Z2686,(R Z5998 u68 68),Z2686,Z2686⟩,⟨Z3735,(R (R Z7043 u28 28) u75 75),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4111 u56 56) u120 120),Z7495,(R u1 Z45 1)⟩,⟨Z1079,(R Z5008 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z5570 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3115,Z6394,Z3115,Z3115⟩⟩,⟨⟨Z334,Z4524,(R Z7736 u28 28),Z334⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5110 u84 84) u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2316,Z5696,Z2316,Z2316⟩,⟨Z3339,(R Z6680 u111 111),Z3339,Z3339⟩⟩,⟨⟨Z638,(R Z4783 u76 76),Z638,Z638⟩,⟨Z1641,(R Z5227 u93 93),Z1641,Z1641⟩,⟨Z2566,(R (R Z5825 u56 56) u120 120),Z2566,Z2566⟩,⟨Z3564,(R Z6884 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4899 u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1847 99),Z5453,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2735,Z6052,Z2735,Z2735⟩,⟨Z3778,Z7105,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z165,(R Z4184 u84 84),(R Z7529 u28 28),Z165⟩,⟨Z1113,Z5034,Z1113,Z1113⟩,⟨Z2057,Z5600,Z2057,Z2057⟩,⟨(R u126 Z3197 126),Z6448,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4636 u117 117),Z7770,(R u1 Z389 1)⟩,⟨(R (R Z1393 u75 75) u123 123),(R Z5138 u84 84),(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,⟨(R u62 Z2364 62),Z5727,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3385,(R Z6732 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z687,(R (R Z4824 u76 76) u93 93),Z687,Z687⟩,⟨(R u65 Z1695 65),Z5261,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2599,(R Z5849 u117 117),Z2599,Z2599⟩,⟨Z3608,(R Z6911 u75 75),Z3608,Z3608⟩⟩,⟨⟨(R Z913 u84 84),Z4922,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,Z5488,Z1894,Z1894⟩,⟨(R (R Z2821 u117 117) u120 120),Z6128,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3854,Z7147,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z271,(R Z4316 u93 93),(R Z7596 u28 28),Z271⟩,⟨(R u7 Z1141 7),(R (R Z5054 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2141,(R (R Z5635 u56 56) u120 120),Z2141,Z2141⟩,⟨Z3229,Z6504,Z3229,Z3229⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4724 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u126 Z1542 126),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2404,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2404,Z2404⟩,⟨Z3447,(R Z6800 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),(R Z4848 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,(R (R Z5295 u56 56) u120 120),Z1741,Z1741⟩,⟨Z2646,(R Z5954 u68 68),Z2646,Z2646⟩,⟨Z3670,Z6980,Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z4959,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1931,(R Z5509 u93 93),Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R (R Z6196 u28 28) u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3879,(R (R Z7251 u28 28) u75 75),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39266 ok39266)
