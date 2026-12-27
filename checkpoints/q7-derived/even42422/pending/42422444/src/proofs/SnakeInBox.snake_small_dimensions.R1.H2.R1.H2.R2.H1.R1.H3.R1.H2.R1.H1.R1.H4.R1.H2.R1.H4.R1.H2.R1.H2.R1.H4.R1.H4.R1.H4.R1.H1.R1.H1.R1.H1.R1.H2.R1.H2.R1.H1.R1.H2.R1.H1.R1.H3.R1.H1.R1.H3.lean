import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s29318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864776894657298443) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 954848891365916700) (lf 26941055131685) (lf 26941055131685)) (node (lf 598033) (lf 1117015860944044090) (lf 598033) (lf 598033)) (node (lf 2023543) (lf 7969714097152671875092) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 112157300195339) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 1008926169741606952) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 8486484175180238897236) (lf 136904298930389) (lf 136904298930389)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 15435874356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557171377) (lf 1008906378532012084) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859779) (lf 1130507970141470742) (lf 1859779) (lf 1859779)) (lf 3440955)) (node (node (lf 1297089473536073744) (lf 1032298) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 7047159881) (lf 864791192469504054) (lf 7047159881) (lf 7047159881)) (node (lf 109412288167125515646877738) (lf 1130531062570352702) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506539))) (node (node (node (lf 1204363) (lf 8456044555) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 94561892663336) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972369477) (lf 8486457142587358347328) (lf 48933972369477) (lf 48933972369477)) (node (lf 1693419988264583256) (lf 7453277320681902964756) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 385035) (lf 94568469331996) (lf 385035) (lf 385035)) (node (lf 7010591510958326464662) (lf 7379517379178834346028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1035947768177016922) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227925) (lf 8781695110963702595632) (lf 3227925) (lf 3227925))) (node (node (lf 10404369013426366930954) (lf 14227767354) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 5033746499) (lf 918839882200645684) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 1130531060154433562) (lf 61029942616103) (lf 61029942616103)) (lf 3260741)) (node (node (lf 6644080675) (lf 85765799706652) (lf 6644080675) (lf 6644080675)) (node (lf 99739700883462732043010058) (lf 9150539923744552026166) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 5903624713299868942348) (lf 7449927727) (lf 7449927727)) (lf 3473785))) (node (node (node (lf 1351813) (lf 8456142859) (lf 1351813) (lf 1351813)) (node (lf 7449468971) (lf 100059450884136) (lf 7449468971) (lf 7449468971)) (node (lf 14564352151) (lf 8043699260418551283784) (lf 14564352151) (lf 14564352151)) (node (lf 208915397509228) (lf 855785094336987158) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1187981) (lf 12214255656) (lf 1187981) (lf 1187981)) (node (lf 11585104751532957909034) (lf 7822320301741961707564) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451407) (lf 137999716098084) (lf 69825364451407) (lf 69825364451407)) (lf 3473693)) (node (node (lf 1279039888305635340) (lf 112163608428616) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11953832472922519257092) (lf 112158642372660) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143297191) (lf 1130500274633703462) (lf 131407143297191) (lf 131407143297191)) (lf 3342673)) (node (node (lf 29140078370853) (lf 9150404801462079504412) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 954868679756480570) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726385) (lf 7305604284502109274124) (lf 7315726385) (lf 7315726385)) (lf 3506559))) (node (node (node (lf 13422952580) (lf 7114014727) (lf 13422952580) (lf 13422952580)) (node (lf 12886352044) (lf 1116998268757737512) (lf 12886352044) (lf 12886352044)) (node (lf 1108007568218308758) (lf 954875278302806092) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 14093884496544902398014) (lf 8781505950983259668512) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161207443) (lf 112161729380396) (lf 14161207443) (lf 14161207443)) (node (lf 11732417495893935570990) (lf 954857687458938924) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 6510288929) (lf 1130512367516958732) (lf 6510288929) (lf 6510288929)) (lf 3309867)) (node (node (lf 14966595743) (lf 126458065109076) (lf 14966595743) (lf 14966595743)) (node (lf 12027628456416746422278) (lf 864791188308705334) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500509225) (lf 1130534359763107882) (lf 66527500509225) (lf 66527500509225)) (lf 3539291)) (node (node (lf 57727649128487) (lf 864776897476165660) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731147) (lf 112157300195386) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 8781695091172493295628) (lf 679987) (lf 679987)) (lf 14630469643)))) (node (node (node (node (lf 155655) (lf 981870486713761803) (lf 155655) (lf 155655)) (node (lf 11068262641749675245580) (lf 9150566931048665137180) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107586627) (lf 8456585274) (lf 6107586627) (lf 6107586627)) (node (lf 8523800679) (lf 6272631656766815633428) (lf 8523800679) (lf 8523800679))) (node (node (lf 95118293049477) (lf 116555346771979) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503578662) (lf 123152416636968) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 8486511196778003169364) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 8560199068592405823526) (lf 3244301) (lf 3244301))) (node (node (lf 152833659912198) (lf 12214288438) (lf 152833659912198) (lf 152833659912198)) (node (lf 141300197695649) (lf 100064014286900) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638225093) (lf 1130534358420930582) (lf 15638225093) (lf 15638225093)) (lf 3277119)) (node (node (lf 123705863938193) (lf 918820090991149084) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107668906183) (lf 900819989488533558) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315742797) (lf 1130525565549002822) (lf 7315742797) (lf 7315742797)) (lf 3408241))) (node (node (node (lf 1597587) (lf 864785690750451723) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 1008900880973791272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308436063486623764) (lf 8265123235300205346880) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956054201) (lf 882806691967041556) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1695889) (lf 105563585773596) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 819749698637578284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 1117012562812010586) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 1071964475802632260) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 868410) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 1035933474257109044) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1130496975696117792) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975)) (node (node (lf 11208532131) (lf 981870486713958428) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 981884781439172662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958118) (lf 6493920523659648335884) (lf 1958118) (lf 1958118)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 981884783653765174) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 1008906378532012072) (lf 1450033) (lf 1450033)) (node (lf 16577667271) (lf 918844283602698312) (lf 16577667271) (lf 16577667271)) (node (lf 2056381) (lf 7453205266386399789082) (lf 2056381) (lf 2056381))) (node (node (lf 1450129) (lf 13690830888) (lf 1450129) (lf 1450129)) (node (lf 12953559213) (lf 9150485875051465343020) (lf 12953559213) (lf 12953559213)) (node (lf 1576329145188302926) (lf 138001460928574) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3211553)) (node (node (lf 88521223397517) (lf 13422641224) (lf 88521223397517) (lf 88521223397517)) (node (lf 13758931139) (lf 116555346772020) (lf 13758931139) (lf 13758931139)) (node (lf 9076843046387410583718) (lf 1130507971215212582) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490133)) (node (node (lf 56628540153895) (lf 954848888547131420) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062970472097464516) (lf 1116998268757737530) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974965) (lf 7231844329804901122060) (lf 974965) (lf 974965)) (lf 10470121500))) (node (node (node (lf 614411) (lf 8456192011) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 1035937872303685672) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 8486484170782192386124) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248821441) (lf 828755800930730020) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (node (lf 12886466718) (lf 1008900881645305900) (lf 12886466718) (lf 12886466718)) (node (lf 141302345441441) (lf 1130488178797658132) (lf 141302345441441) (lf 141302345441441)) (lf 3375413)) (node (node (lf 12819095703) (lf 123159932829786) (lf 12819095703) (lf 12819095703)) (node (lf 13490512067) (lf 981884780365168694) (lf 13490512067) (lf 13490512067)) (node (lf 16712016073) (lf 1130525564072607792) (lf 16712016073) (lf 16712016073)) (lf 3342687)) (node (node (lf 58827831877675) (lf 7822320292945868685340) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 1008922871206674490) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 7305604288900155785236) (lf 2023635) (lf 2023635)) (lf 868359)))) (node (node (node (node (lf 286739) (lf 85769020735499) (lf 286739) (lf 286739)) (node (lf 11068532859376786243596) (lf 9150593952646429409308) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 9150485886046581620800) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 828753600833699860) (lf 2040055) (lf 2040055))) (node (node (lf 6346382602072256233604) (lf 119853881704459) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 864785690750517292) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696389844703002698) (lf 1035944469642133588) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162383) (lf 855785095679164458) (lf 3162383) (lf 3162383))) (node (node (lf 12282159251) (lf 116560447045686) (lf 12282159251) (lf 12282159251)) (node (lf 9445602264933595545760) (lf 116553870164020) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15637979301) (lf 1130496975293464602) (lf 15637979301) (lf 15637979301)) (lf 3408193)) (node (node (lf 1008911880453079196) (lf 1116978477548240924) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564270277) (lf 8486421108292781178934) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 1130531063375659082) (lf 7315497005) (lf 7315497005)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 3892740107) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 3892740136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510599237829) (lf 8486511185782886891584) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058410315055288) (lf 1044936278552674324) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 113260302041226) (lf 119857237147676) (lf 113260302041226) (lf 113260302041226)) (node (lf 136352328261814) (lf 981879282807029804) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 123153758896224) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 1071975470918910040) (lf 3162395) (lf 3162395))) (node (node (lf 981870491076804746) (lf 112163071557696) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161600707) (lf 918844280247222324) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 1130514567882424352) (lf 131407277777095) (lf 131407277777095)) (lf 3162443)) (node (node (lf 11476983971) (lf 7084369465202851627036) (lf 11476983971) (lf 11476983971)) (node (lf 981897982089117834) (lf 1008906379203444790) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040902862) (lf 7305577262904345001996) (lf 16040902862) (lf 16040902862)) (lf 3441021))) (node (node (node (lf 188423) (lf 105562444922938) (lf 188423) (lf 188423)) (node (lf 3288703017) (lf 112155286781992) (lf 3288703017) (lf 3288703017)) (node (lf 14161600663) (lf 981894678385999944) (lf 14161600663) (lf 14161600663)) (node (lf 1941725) (lf 828753601639006240) (lf 1941725) (lf 1941725))) (node (node (lf 1812111379) (lf 15435874344) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1130485979237498892) (lf 15101321375) (lf 15101321375)) (lf 3211559)) (node (node (lf 8117288054694580748428) (lf 119860458373196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14295834821) (lf 1117012562409111604) (lf 14295834821) (lf 14295834821)) (node (lf 7047274569) (lf 1130531060959739942) (lf 7047274569) (lf 7047274569)) (lf 3227993)) (node (node (lf 127005875298467) (lf 1116978477548388380) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 981894675969933370) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007735) (lf 828752500785184780) (lf 1007735) (lf 1007735)) (lf 425995))) (node (node (node (lf 1663115) (lf 981890277923356683) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 1008918473160097832) (lf 12282388643) (lf 12282388643)) (node (lf 1549304248956297288) (lf 1008918473831350348) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3195139) (lf 8781695104366632828964) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 12214255668) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926223028272) (lf 1116987273641803820) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564941984) (lf 1130534358286712852) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506485)) (node (node (lf 1318945) (lf 14630764634) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278210) (lf 1116992771199549494) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 61030211084331) (lf 104465953677374) (lf 61030211084331) (lf 61030211084331)) (lf 3539297)) (node (node (lf 90068884478223274941366282) (lf 8486421093999130017820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 116556688949306) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 6051252713483388846100) (lf 2056371) (lf 2056371)) (lf 16643981323)))) (node (node (node (node (lf 1138821) (lf 85771236130844) (lf 1138821) (lf 1138821)) (node (lf 103915460059301) (lf 85770363551772) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728659) (lf 918839884214009920) (lf 1728659) (lf 1728659)) (node (lf 2023607) (lf 6494019607249497178132) (lf 2023607) (lf 2023607))) (node (node (lf 7527046286980775231620) (lf 123153758814219) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642841239) (lf 1008900880973856812) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825607806998102042) (lf 8486511200076538052698) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293455) (lf 972878686393663536) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 12214845494) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 7114014772) (lf 1597507) (lf 1597507)) (node (lf 129757540286628) (lf 1130511268944838682) (lf 129757540286628) (lf 129757540286628)) (lf 3547567)) (node (node (lf 1335331) (lf 7527046286976412385308) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8043735279319965663286) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1071984262918291560) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 119856096297012) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 119852807651368) (lf 4228259887) (lf 4228259887)) (node (lf 972894631594852500) (lf 1116998268758081600) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1007723) (lf 7969903248337021779988) (lf 1007723) (lf 1007723))) (node (node (lf 139277) (lf 136349911810076) (lf 139277) (lf 139277)) (node (lf 16644571321) (lf 8043645201829859950636) (lf 16644571321) (lf 16644571321)) (node (lf 14832738461) (lf 1117019159881777254) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 8781560015069509140550) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 126456722931776) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 981896874993221684) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 1130507971080994852) (lf 131407143526599) (lf 131407143526599)) (lf 3178833)) (node (node (lf 15235113123) (lf 8043600157037493141532) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 100064014712886) (lf 42336231399437) (lf 42336231399437)) (node (lf 909417) (lf 8559955859918876213260) (lf 909417) (lf 909417)) (lf 3359103))) (node (node (node (lf 13422952580) (lf 116557561364538) (lf 13422952580) (lf 13422952580)) (node (lf 3288670225) (lf 7114014760) (lf 3288670225) (lf 3288670225)) (node (lf 999917878626533526) (lf 1035937872572366920) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 69826975227967) (lf 972878685319921696) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12013707411) (lf 11543150636) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956079) (lf 918828890439909420) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843297) (lf 1130494775330652172) (lf 1843297) (lf 1843297)) (lf 3408169)) (node (node (lf 8117414157133615890572) (lf 136353133035596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13758931077) (lf 123153758814260) (lf 13758931077) (lf 13758931077)) (node (lf 57731273269289) (lf 1130511270018580522) (lf 57731273269289) (lf 57731273269289)) (lf 3391835)) (node (node (lf 15436529831) (lf 7822284264148849655836) (lf 15436529831) (lf 15436529831)) (node (lf 647239) (lf 954875276826345530) (lf 647239) (lf 647239)) (node (lf 1007699) (lf 855785093665898508) (lf 1007699) (lf 1007699)) (lf 12885426187))) (node (node (node (lf 42333143932933) (lf 105561572507659) (lf 42333143932933) (lf 42333143932933)) (node (lf 1387172460461703204) (lf 1008922871206674472) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272265) (lf 1035940072937799756) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 13690830900) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691421881) (lf 864791188308672564) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (lf 3424567)) (node (node (lf 53330676293649) (lf 15033417824) (lf 53330676293649) (lf 53330676293649)) (node (lf 5973286983) (lf 8043645207327418089526) (lf 5973286983) (lf 5973286983)) (node (lf 61030076604459) (lf 1130512370872401982) (lf 61030076604459) (lf 61030076604459)) (lf 3359083)) (node (node (lf 11544125578) (lf 8043735265026314502172) (lf 11544125578) (lf 11544125578)) (node (lf 6510190665) (lf 1117012562409111610) (lf 6510190665) (lf 6510190665)) (node (lf 1126035161941164210) (lf 7010483405318030360596) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 85771235524636))))) (node (node (node (node (node (lf 155653) (lf 918820090991050763) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 8265123215508996046876) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644405983100600336) (lf 123153758814266) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 8523817079) (lf 8560009907512451268628) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017453136398098442) (lf 1117004865827602443) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 34638307680279) (lf 119853881704488) (lf 34638307680279) (lf 34638307680279)) (node (lf 136903762026697) (lf 981901274113589332) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 1044936279760633894) (lf 3383707) (lf 3383707))) (node (node (lf 116558702747780) (lf 868404) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115557105825) (lf 1035927976698888244) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859747) (lf 1130512368188047382) (lf 1859747) (lf 1859747)) (lf 3473723)) (node (node (lf 106113677910173) (lf 16644030584) (lf 106113677910173) (lf 106113677910173)) (node (lf 119310502125765) (lf 7527172402059630149686) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176132714901618730) (lf 1130534361105285182) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3539307))) (node (node (node (lf 1335435) (lf 94561490010123) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 864785690750451752) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369429) (lf 954868681233039424) (lf 48933972369429) (lf 48933972369429)) (node (lf 1693419988130267224) (lf 8560081965106489327636) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 9961593105863934033926) (lf 10469408796) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 9076653869361651925158) (lf 7527091331768779194412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 1035947769519194202) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277077) (lf 972881985465417790) (lf 3277077) (lf 3277077))) (node (node (lf 10404369013426299748362) (lf 14630469690) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5570617411) (lf 954868679756480564) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 1130534358689366042) (lf 57731273252903) (lf 57731273252903)) (lf 3342661)) (node (node (lf 2886000675) (lf 900805692213329948) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 954863185017077814) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523735087) (lf 6051198665889813790732) (lf 8523735087) (lf 8523735087)) (lf 3506553))) (node (node (node (lf 1613957) (lf 100059450884103) (lf 1613957) (lf 1613957)) (node (lf 4228243495) (lf 900819985864507432) (lf 4228243495) (lf 4228243495)) (node (lf 14967054535) (lf 8265060189303468556360) (lf 14967054535) (lf 14967054535)) (node (lf 2105595) (lf 828750302701420570) (lf 2105595) (lf 2105595))) (node (node (lf 10805715085) (lf 475176) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909018) (lf 8043681230626878980140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357932669026382) (lf 137999850315814) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3490077)) (node (node (lf 1279038238836817932) (lf 116561655005256) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953868503918762827780) (lf 981901273039798324) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 135805189808295) (lf 101166210785318) (lf 135805189808295) (lf 135805189808295)) (lf 3375445)) (node (node (lf 11611185315) (lf 819740902544556060) (lf 11611185315) (lf 11611185315)) (node (lf 121509793849485) (lf 981890277923356730) (lf 121509793849485) (lf 121509793849485)) (node (lf 892977) (lf 7453178237092054122508) (lf 892977) (lf 892977)) (lf 3539327))) (node (node (node (lf 106507) (lf 7114014731) (lf 106507) (lf 106507)) (node (lf 11879678096) (lf 918844280247222312) (lf 11879678096) (lf 11879678096)) (node (lf 1777753) (lf 9150539935839179931724) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 8560181050895361425440) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013756563) (lf 116559775957036) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372703) (lf 8265123224305089069100) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315872) (lf 1130514566540247052) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375405)) (node (node (lf 10671579287) (lf 14227947604) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 900819985864540214) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 1130507971886301232) (lf 16712016103) (lf 16712016103)) (lf 3162463)) (node (node (lf 57727649128485) (lf 9150449837458353291292) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989319) (lf 1117004865827602490) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 828744804740546580) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 15033171979)))) (node (node (node (node (lf 155659) (lf 1008892084880637959) (lf 155659) (lf 155659)) (node (lf 11068532859376786292772) (lf 981870489130188828) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107586579) (lf 136347898544186) (lf 6107586579) (lf 6107586579)) (node (lf 8523800631) (lf 6493992585651732906004) (lf 8523800631) (lf 8523800631))) (node (node (lf 112710479093893) (lf 1117009263874179083) (lf 112710479093893) (lf 112710479093893)) (node (lf 11437512784544503578646) (lf 1117015860944044072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905947) (lf 1008922871877861460) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 8781559997477323096102) (lf 3260685) (lf 3260685))) (node (node (lf 152835740327942) (lf 105565330604086) (lf 152835740327942) (lf 152835740327942)) (node (lf 141300197630113) (lf 105557411708980) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638225061) (lf 1130491477735243802) (lf 15638225061) (lf 15638225061)) (lf 3309887)) (node (node (lf 123708011454621) (lf 954848888546983964) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564270279) (lf 7822338321638029361206) (lf 14564270279) (lf 14564270279)) (node (lf 7315742765) (lf 1130531063107223622) (lf 7315742765) (lf 7315742765)) (lf 3457393))) (node (node (node (lf 1597603) (lf 94565113888775) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 1116987273641295912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308434414017740820) (lf 981890278997311552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136904835801273) (lf 891813891221798932) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302667) (lf 109961632350236) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 864785690750566444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 1035951066711900256) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 1044943977549987910) (lf 3227927) (lf 3227927))) (node (node (lf 711654513434574986) (lf 16643981370) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161584323) (lf 105560230330420) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 1130500274231050272) (lf 131407277777123) (lf 131407277777123)) (lf 3260743)) (node (node (lf 11476967587) (lf 1116978477548339228) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 9150566945342316298294) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902862) (lf 828743704692031500) (lf 16040902862) (lf 16040902862)) (lf 3375485))) (node (node (node (lf 11074183301) (lf 100064887128118) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 1035927976698888232) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564253847) (lf 954873079279550536) (lf 14564253847) (lf 14564253847)) (node (lf 2105581) (lf 7969714100451206758426) (lf 2105581) (lf 2105581))) (node (node (lf 11879587985) (lf 14227767336) (lf 11879587985) (lf 11879587985)) (node (lf 12953559197) (lf 900814491930394668) (lf 12953559197) (lf 12953559197)) (node (lf 15101321435) (lf 138002266234954) (lf 15101321435) (lf 15101321435)) (lf 3244321)) (node (node (lf 88521223348365) (lf 136352864600136) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295802051) (lf 1117009263874179124) (lf 14295802051) (lf 14295802051)) (node (lf 9076870067985174806694) (lf 1130512369261789222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539285)) (node (node (lf 88858040197222780681601030) (lf 981870486714007580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990904631520952460) (lf 105561572507706) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958563) (lf 7305631306099873546252) (lf 958563) (lf 958563)) (lf 327691))) (node (node (node (lf 1155211) (lf 9329164346) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 109958276907048) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 981896876067078220) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303889002688) (lf 828759099465662500) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 46731190509587) (lf 11543593004) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819284126) (lf 9150593961442522431532) (lf 12819284126) (lf 12819284126)) (node (lf 1153045214564942040) (lf 1130491477332590612) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391797)) (node (node (lf 14966579351) (lf 126458467762266) (lf 14966579351) (lf 14966579351)) (node (lf 13893181639) (lf 1008906378532044854) (lf 13893181639) (lf 13893181639)) (node (lf 136355080093896) (lf 1044931878425788464) (lf 136355080093896) (lf 136355080093896)) (lf 3408225)) (node (node (lf 58827831894059) (lf 8265042150715703230492) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 1035944469373550650) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 7453178241490100633620) (lf 2023603) (lf 2023603)) (lf 868363)))) (node (node (node (node (lf 548883) (lf 1116978477548142603) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 1008892086894460956) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 900825487046672448) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 7231871355800711905300) (lf 16712130743) (lf 16712130743))) (node (node (lf 7526974222789667537028) (lf 1117012562409111563) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091735) (lf 900814488306352172) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696389844703002650) (lf 1035944470984310868) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211535) (lf 1044936280029069354) (lf 3211535) (lf 3211535))) (node (node (lf 12282224791) (lf 119858981978166) (lf 12282224791) (lf 12282224791)) (node (lf 9445602264933595480224) (lf 119852807700532) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 129757943185604) (lf 1130500273828397082) (lf 129757943185604) (lf 129757943185604)) (lf 3440961)) (node (node (lf 8265006124671624773776) (lf 6715389547731715719196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15638012101) (lf 918834386655871030) (lf 15638012101) (lf 15638012101)) (node (lf 1941709) (lf 1130534361910591562) (lf 1941709) (lf 1941709)) (lf 3424627))) (node (node (node (lf 2483134469) (lf 105557411659787) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 109955995041832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307415701) (lf 9150593972437638709312) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531562716496056) (lf 1071957876316946452) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1187857) (lf 123155772080156) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 94565114003500) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 1117015861346893920) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 1071984267011932264) (lf 3195163) (lf 3195163))) (node (node (lf 981871590588432522) (lf 116561118134336) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235342531) (lf 1008916274136809524) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 1130525562998865952) (lf 131407277777063) (lf 131407277777063)) (lf 3195211)) (node (node (lf 12013854883) (lf 7379517370382741323804) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 1008906380545622070) (lf 1679437) (lf 1679437)) (node (lf 7449976937) (lf 7453151215494289850380) (lf 7449976937) (lf 7449976937)) (lf 3473789))) (node (node (node (lf 319495) (lf 112155286781963) (lf 319495) (lf 319495)) (node (lf 4362477613) (lf 116553870164008) (lf 4362477613) (lf 4362477613)) (node (lf 16577716423) (lf 1008916274808094792) (lf 16577716423) (lf 16577716423)) (node (lf 1941693) (lf 8560036935707285307424) (lf 1941693) (lf 1941693))) (node (node (lf 1812127763) (lf 868392) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 8486421102795223040044) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 1130488178260787212) (lf 14967070927) (lf 14967070927)) (lf 3227943)) (node (node (lf 8117414157133615939732) (lf 123158993305676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490495621) (lf 119855223881780) (lf 13490495621) (lf 13490495621)) (node (lf 7047274537) (lf 1130534359494672422) (lf 7047274537) (lf 7047274537)) (lf 3277145)) (node (node (lf 12215181474) (lf 85770363158556) (lf 12215181474) (lf 12215181474)) (node (lf 1062970472097415308) (lf 1008916274136809530) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974947) (lf 828753600296828940) (lf 974947) (lf 974947)) (lf 475147))) (node (node (node (lf 1155085) (lf 1008911876090232839) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 112157300195368) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 9150593979034708475980) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))) (node (node (lf 46732801122309) (lf 475188) (lf 46732801122309) (lf 46732801122309)) (node (lf 175926223028256) (lf 94566456573996) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564909216) (lf 1130488178931875862) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522869)) (node (node (lf 35736342732817) (lf 126458870415456) (lf 35736342732817) (lf 35736342732817)) (node (lf 1646665) (lf 100064014319670) (lf 1646665) (lf 1646665)) (node (lf 59930565173291) (lf 138001461477438) (lf 59930565173291) (lf 59930565173291)) (lf 3359079)) (node (node (lf 90068884532267570048622602) (lf 918820093004709916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1008926169741606970) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 6125039689778361270292) (lf 1859795) (lf 1859795)) (lf 16644137080)))) (node (node (node (node (lf 1204357) (lf 3489988619) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 1116978477951549468) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 9150503900445091135552) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 7453250299084138692628) (lf 2039929) (lf 2039929))) (node (node (lf 139275) (lf 136347495776267) (lf 139275) (lf 139275)) (node (lf 105015642742935) (lf 94565113954348) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 1008926170412744794) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 1044936280431722544) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707987) (lf 12885426234) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 136347495383092) (lf 4765294659) (lf 4765294659)) (node (lf 129757942939812) (lf 1130512368456482842) (lf 129757942939812) (lf 129757942939812)) (lf 3178821)) (node (node (lf 2617548835) (lf 774704904928591900) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 8265096208204882935862) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 1130534363923857512) (lf 7449960551) (lf 7449960551)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 7113965579) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 123151745187880) (lf 7449485359) (lf 7449485359)) (node (lf 990909030104334484) (lf 105561572851776) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007707) (lf 8560199058696801173524) (lf 1007707) (lf 1007707))) (node (node (lf 3288604689) (lf 10470015004) (lf 3288604689) (lf 3288604689)) (node (lf 34638576115739) (lf 864785693569187884) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 136347898544234) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 8781695123058330501190) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 12885770304) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734143692867) (lf 1008918473160097844) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526567) (lf 1130514568150859812) (lf 131407143526567) (lf 131407143526567)) (lf 3211601)) (node (node (lf 8338730055520019054755) (lf 8264961085922410414108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928551710733) (lf 1116992771602710582) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449944113) (lf 8781316788803793485836) (lf 7449944113) (lf 7449944113)) (lf 3383707))) (node (node (node (lf 13422952580) (lf 119852807700491) (lf 13422952580) (lf 13422952580)) (node (lf 4362477585) (lf 954868679756480552) (lf 4362477585) (lf 4362477585)) (node (lf 1108007568621060246) (lf 1035937873914544200) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 69826438225983) (lf 1044936279357980704) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 11543199788) (lf 14161191059) (lf 14161191059)) (node (lf 34638576148527) (lf 8265096202707324796972) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338137) (lf 1130496974353940492) (lf 6510338137) (lf 6510338137)) (lf 3457321)) (node (node (lf 10805829787) (lf 13691240524) (lf 10805829787) (lf 10805829787)) (node (lf 14295801989) (lf 126452293746740) (lf 14295801989) (lf 14295801989)) (node (lf 8121032777) (lf 1130512369530224682) (lf 8121032777) (lf 8121032777)) (lf 3440987)) (node (node (lf 126456052375714) (lf 8043645193033766928412) (lf 126456052375714) (lf 126456052375714)) (node (lf 778319) (lf 981896874993221690) (lf 778319) (lf 778319)) (node (lf 1007667) (lf 882806691430170636) (lf 1007667) (lf 1007667)) (lf 12886040640))) (node (node (node (lf 42334217805837) (lf 918844284475113544) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387172460461703188) (lf 1035944469373550632) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711950553) (lf 1117004865827848268) (lf 16711950553) (lf 16711950553)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251))) (node (node (lf 85771907383428) (lf 14227767348) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691389105) (lf 900819985864507444) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 1130496975025029142) (lf 6913024067) (lf 6913024067)) (lf 3522871)) (node (node (lf 1297071879269613584) (lf 136354877866086) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 7047028807) (lf 8265006136212335362102) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133265261609034) (lf 1130514569895690302) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391851)) (node (node (lf 94569476931722) (lf 8265096193911231774748) (lf 94569476931722) (lf 94569476931722)) (node (lf 630857) (lf 119855223881786) (lf 630857) (lf 630857)) (node (lf 991349) (lf 7231844334202947633172) (lf 991349) (lf 991349)) (lf 819740897712504839))))) (node (node (node (node (node (lf 286725) (lf 954848892238331932) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 8486484144393913319452) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 126450951569466) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 8781370836397368541204) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 112158642372619) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 1117012562409111592) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930377) (lf 9150566961834990714964) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 16643981364) (lf 1237015) (lf 1237015)) (node (lf 106115288670369) (lf 100062672109620) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 1130514567211335702) (lf 15504007363) (lf 15504007363)) (lf 3506491)) (node (node (lf 123705863954589) (lf 819740897712603164) (lf 123705863954589) (lf 123705863954589)) (node (lf 128106595147973) (lf 8265042165009354391606) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1130514570298343492) (lf 1941613) (lf 1941613)) (lf 3285391))) (node (node (node (lf 1597579) (lf 94561892663307) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 918828887084204072) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 9150539929242110165056) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956300009) (lf 8781442893991406600212) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1187979) (lf 100066027552796) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925142) (lf 7822239236948668891180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224362949183415074970) (lf 1117012562409242714) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326229) (lf 1071961177267748926) (lf 3326229) (lf 3326229))) (node (node (lf 120407194837147) (lf 15033172026) (lf 120407194837147) (lf 120407194837147)) (node (lf 6644392003) (lf 981890277923356724) (lf 6644392003) (lf 6644392003)) (node (lf 65428391780423) (lf 1130493677161185312) (lf 65428391780423) (lf 65428391780423)) (lf 3162439)) (node (node (lf 3422904355) (lf 918820090991247388) (lf 3422904355) (lf 3422904355)) (node (lf 120410416455883) (lf 8265123229802647207990) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324327) (lf 6124985642184786214924) (lf 69826438324327) (lf 69826438324327)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 100064886734902) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 918834384642424872) (lf 7449468967) (lf 7449468967)) (node (lf 16577716441) (lf 918844282260521032) (lf 16577716441) (lf 16577716441)) (node (lf 2056429) (lf 7231844337501482516506) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 12885426216) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957843482) (lf 8265042159511796252716) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1576312652513886286) (lf 138000118751274) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3522845)) (node (node (lf 1279039888305586188) (lf 123158724870216) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13490495683) (lf 1008922871206674484) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266394310) (lf 101166210834470) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391829)) (node (node (lf 11611185285) (lf 864776894657544220) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871693) (lf 1008911876090232890) (lf 130305886871693) (lf 130305886871693)) (node (lf 860209) (lf 7969687071156861091852) (lf 860209) (lf 860209)) (lf 10469212167))) (node (node (node (lf 221195) (lf 9329000506) (lf 221195) (lf 221195)) (node (lf 12886352016) (lf 954873077803057192) (lf 12886352016) (lf 12886352016)) (node (lf 53332287332425) (lf 954875279644983372) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 8781695102167609573408) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 119858310889516) (lf 14161240211) (lf 14161240211)) (node (lf 105565935550622) (lf 981879283881033772) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025212065) (lf 1130525561656688652) (lf 123710025212065) (lf 123710025212065)) (lf 3457325)) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106405347334) (lf 918834384642457654) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638257865) (lf 1130512369932877872) (lf 15638257865) (lf 15638257865)) (lf 3277151)) (node (node (lf 1333122667527872548) (lf 864776898818342940) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 7449731143) (lf 112158642372666) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 7969669061156398088212) (lf 2056439) (lf 2056439)) (lf 15033524320)))) (node (node (node (node (lf 286731) (lf 1008892084880637963) (lf 286731) (lf 286731)) (node (lf 11068532859376786292748) (lf 8486511165991677591580) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1745107) (lf 7822320312737077985344) (lf 1745107) (lf 1745107)) (node (lf 7986798647) (lf 7453223277486374420500) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552835717) (lf 116556688949259) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512780695877238806) (lf 126450951569448) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 9150593983432754987092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 8781695105466144456742) (lf 3293453) (lf 3293453))) (node (node (lf 1252030384766599174) (lf 109963377180726) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 7121298999747529801888) (lf 109955995090996) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906660549) (lf 1130493676758532122) (lf 15906660549) (lf 15906660549)) (lf 3350935)) (node (node (lf 864779649745649808) (lf 1008892084880736284) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15638012103) (lf 8043699250522946633782) (lf 15638012103) (lf 15638012103)) (node (lf 893005) (lf 1130534361642156102) (lf 893005) (lf 893005)) (lf 3482023))) (node (node (node (lf 873787397950750852) (lf 1116987273641295883) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 8707655931444491223180) (lf 94566456066088) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486509076) (lf 9150566950839874437184) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1153058410315186392) (lf 972878684514615316) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1695883) (lf 112160655638556) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 900814488306401324) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 9150621011627589025888) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 1071965575314260038) (lf 3277079) (lf 3277079))) (node (node (lf 8043492070650799079562) (lf 1032250) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 1116998268757737524) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 1130507970812559392) (lf 128108608643271) (lf 128108608643271)) (lf 3293511)) (node (node (lf 12013838499) (lf 85770363109404) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300426) (lf 981884782781349942) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1958094) (lf 7010429357724455305228) (lf 1958094) (lf 1958094)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 100064014286859) (lf 13221666949) (lf 13221666949)) (node (lf 3288719401) (lf 100062672109608) (lf 3288719401) (lf 3288719401)) (node (lf 16577667223) (lf 954873080621727816) (lf 16577667223) (lf 16577667223)) (node (lf 2105565) (lf 828753601236353050) (lf 2105565) (lf 2105565))) (node (node (lf 1204243) (lf 14630469672) (lf 1204243) (lf 1204243)) (node (lf 12684992669) (lf 7822338316140471222316) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195727) (lf 666609718919331852) (lf 123710025195727) (lf 123710025195727)) (lf 3277089)) (node (node (lf 103914654638229) (lf 13422805064) (lf 103914654638229) (lf 103914654638229)) (node (lf 117111747322053) (lf 116556688949300) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 1130514568285077542) (lf 1908841) (lf 1908841)) (lf 3178841)) (node (node (lf 88859811084653856798556166) (lf 1008892084880883740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 918844280247222330) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958547) (lf 7453205258689818394636) (lf 958547) (lf 958547)) (lf 11543085067))) (node (node (node (lf 1269899) (lf 918839882200645643) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 954875276826345512) (lf 3959873587) (lf 3959873587)) (node (lf 1549291054346960968) (lf 9150566957436944203852) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3162371) (lf 972878685588357156) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122323) (lf 136350985551916) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581121) (lf 1008900882987483180) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 792714906532446228) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424565)) (node (node (lf 14966841503) (lf 14630600794) (lf 14966841503) (lf 14966841503)) (node (lf 15503794375) (lf 1035927976698921014) (lf 15503794375) (lf 15503794375)) (node (lf 61030211084387) (lf 1130534360165761072) (lf 61030211084387) (lf 61030211084387)) (lf 3490145)) (node (node (lf 58827831861283) (lf 7822338307344378200092) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 116555346772026) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 7969687075554907602964) (lf 2056419) (lf 2056419)) (lf 1138794)))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 548899) (lf 548899)) (node (lf 103915728511147) (lf 1035913683316555804) (lf 103915728511147) (lf 103915728511147)) (node (lf 1794259) (lf 7822338327135587500096) (lf 1794259) (lf 1794259)) (node (lf 2023655) (lf 7305658332095684329492) (lf 2023655) (lf 2023655))) (node (node (lf 7527046280383705464964) (lf 119855223881739) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 918828887084269612) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844702937114) (lf 116556689129556) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244303) (lf 8781695107665167712298) (lf 3244303) (lf 3244303))) (node (node (lf 100066162565266) (lf 123157516910646) (lf 100066162565266) (lf 100066162565266)) (node (lf 9445602264933327044768) (lf 123151745237044) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 129757943185572) (lf 138001058578458) (lf 129757943185572) (lf 129757943185572)) (lf 3506497)) (node (node (lf 1008911880453079184) (lf 774704901707366428) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15638143177) (lf 9150503894947532996662) (lf 15638143177) (lf 15638143177)) (node (lf 1941677) (lf 1130534362850115672) (lf 1941677) (lf 1941677)) (lf 3506547))) (node (node (node (lf 4630618117) (lf 112159514787892) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 112155286732840) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573217476) (lf 1008911878103760960) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056315) (lf 7453367392674450538516) (lf 2056315) (lf 2056315))) (node (node (lf 2214731789) (lf 126454307012636) (lf 2214731789) (lf 2214731789)) (node (lf 16644513974) (lf 1116987273641410604) (lf 16644513974) (lf 16644513974)) (node (lf 14832804045) (lf 1117019159479009382) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 8191327250706466537534) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 119859653066816) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 109959619084340) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 1130534359092019232) (lf 135805324288199) (lf 135805324288199)) (lf 3391821)) (node (node (lf 15235080355) (lf 7527091322972686172188) (lf 15235080355) (lf 15235080355)) (node (lf 5167996997) (lf 1035927976967716918) (lf 5167996997) (lf 5167996997)) (node (lf 909421) (lf 7969660049559096819724) (lf 909421) (lf 909421)) (lf 3506557))) (node (node (node (lf 581639) (lf 112159514787898) (lf 581639) (lf 581639)) (node (lf 3288702993) (lf 119852807700520) (lf 3288702993) (lf 3288702993)) (node (lf 14966907031) (lf 9150593976835685220424) (lf 14966907031) (lf 14966907031)) (node (lf 1810621) (lf 855785095008075808) (lf 1810621) (lf 1810621))) (node (node (lf 10134659219) (lf 16643981352) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956091) (lf 918828889097732140) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070879) (lf 1130491476795719692) (lf 14967070879) (lf 14967070879)) (lf 3260711)) (node (node (lf 8117414157133615939724) (lf 126457528238156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295867589) (lf 1035951066443415604) (lf 14295867589) (lf 14295867589)) (node (lf 66527500755017) (lf 1130500274902138922) (lf 66527500755017) (lf 66527500755017)) (lf 3342681)) (node (node (lf 15436406946) (lf 7379562406379015110684) (lf 15436406946) (lf 15436406946)) (node (lf 1695823) (lf 1117002666804314170) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 828755799320117260) (lf 974931) (lf 974931)) (lf 1138746))) (node (node (node (lf 24740152582149) (lf 1008911878976176192) (lf 24740152582149) (lf 24740152582149)) (node (lf 100067571941522) (lf 1117004865827602472) (lf 100067571941522) (lf 100067571941522)) (node (lf 14564368585) (lf 1008918475173527628) (lf 14564368585) (lf 14564368585)) (node (lf 3260675) (lf 828759099599880230) (lf 3260675) (lf 3260675))) (node (node (lf 10182981046450943836164) (lf 12885426228) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1441187619047604256) (lf 1116987274044571692) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214430691488) (lf 1130491477466808342) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3359031)) (node (node (lf 53328528777233) (lf 15033253984) (lf 53328528777233) (lf 53328528777233)) (node (lf 4899528773) (lf 7379562420672666271798) (lf 4899528773) (lf 4899528773)) (node (lf 59930564976683) (lf 138002266783818) (lf 59930564976683) (lf 59930564976683)) (lf 3424615)) (node (node (lf 90068884532267569981440010) (lf 9150503880653881835548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978770998051014) (lf 1035947767908483130) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859763) (lf 6493974571253223391252) (lf 1859763) (lf 1859763)) (lf 1032203)))) (node (node (node (node (lf 1335429) (lf 105557411561483) (lf 1335429) (lf 1335429)) (node (lf 103915460059277) (lf 94561490010152) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 8043735284817523802176) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543863466164312) (lf 8560054943508725055508) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 139271) (lf 136347898544139) (lf 139271) (lf 139271)) (node (lf 135802505322647) (lf 1116987273641361452) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 9150593986731289870426) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 8560262124484747264048) (lf 3178773) (lf 3178773))) (node (node (lf 10404224881745549475850) (lf 13422362682) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033730115) (lf 8456192052) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1130514567479771162) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 2885984291) (lf 9150359765465805717532) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 8486457137089800208438) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523735147) (lf 5534689831825006821388) (lf 8523735147) (lf 8523735147)) (lf 3424633))) (node (node (node (lf 1155205) (lf 9329000500) (lf 1155205) (lf 1155205)) (node (lf 3154468903) (lf 126450682724392) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573102740) (lf 1116998269160849472) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007675) (lf 8781695095570539806740) (lf 1007675) (lf 1007675))) (node (node (lf 270353) (lf 11543085096) (lf 270353) (lf 270353)) (node (lf 34638576050203) (lf 9150449846254446313516) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 137998105485324) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 8781695125257353756746) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 136352327729216) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 112157300195380) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 1130534359360454692) (lf 127008828350631) (lf 127008828350631)) (lf 3244369)) (node (node (lf 1351717) (lf 8486322014807327686684) (lf 1351717) (lf 1351717)) (node (lf 5167947789) (lf 900825483422728250) (lf 5167947789) (lf 5167947789)) (node (lf 909361) (lf 828747003226963980) (lf 909361) (lf 909361)) (lf 3408255))) (node (node (node (lf 1638532) (lf 119856096297018) (lf 1638532) (lf 1638532)) (node (lf 91880723694654925561987088) (lf 981890277923356712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108004269683425430) (lf 109959619362888) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 14093884496544902529118) (lf 7969849211738563002400) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403111059) (lf 105564659515436) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705591) (lf 954857686116761644) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 1130500272888872972) (lf 53332690018337) (lf 53332690018337)) (lf 3195179)) (node (node (lf 10805829783) (lf 119860995244116) (lf 10805829783) (lf 10805829783)) (node (lf 7822338331541218279556) (lf 8456585268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121032745) (lf 1130514568553513002) (lf 8121032745) (lf 8121032745)) (lf 3473755)) (node (node (lf 26940786663461) (lf 8265006121918684200988) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 1008918473160097850) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 909828289194442764) (lf 811091) (lf 811091)) (lf 13422911560))) (node (node (node (lf 80999653353768227677749252) (lf 981896878281670732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716796102272647188) (lf 116555346772008) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711885001) (lf 112158642618444) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023))) (node (node (lf 116558702747794) (lf 14630469684) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691389089) (lf 918834384642424884) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024035) (lf 1130500273559961622) (lf 6913024035) (lf 6913024035)) (lf 3359035)) (node (node (lf 1297089471455658000) (lf 15436071014) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 5973286981) (lf 864791191127326774) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133265261609002) (lf 1130522266477199422) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3441003)) (node (node (lf 11476942986) (lf 8486457122796149047324) (lf 11476942986) (lf 11476942986)) (node (lf 794701) (lf 1035951066443415610) (lf 794701) (lf 794701)) (node (lf 958549) (lf 7305631310497920057364) (lf 958549) (lf 958549)) (lf 819740897712504843))))) (node (node (node (node (node (lf 548869) (lf 981870486713761799) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 981870487788011548) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 126452293746746) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 6125057704176870785044) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552868493) (lf 1008922874092453972) (lf 112711552868493) (lf 112711552868493)) (node (lf 65425170161687) (lf 1035951066443415592) (lf 65425170161687) (lf 65425170161687)) (node (lf 1117015867454554312) (lf 981901275455766612) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195149) (lf 7453376409769309945894) (lf 3195149) (lf 3195149))) (node (node (lf 1252030384766599174) (lf 1032244) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 141300197695665) (lf 1116992771199516724) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 1130525562327777302) (lf 15504007331) (lf 15504007331)) (lf 3522875)) (node (node (lf 106113677893777) (lf 85765799608348) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490512069) (lf 900819988146356278) (lf 13490512069) (lf 13490512069)) (node (lf 893035) (lf 1130514570432561222) (lf 893035) (lf 893035)) (lf 3375473))) (node (node (node (lf 1335443) (lf 864785690750451719) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 981879282806915112) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623812) (lf 954868682575216704) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303956185273) (lf 855785094202769428) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302673) (lf 10469457948) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 819749697295401004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 119855224012890) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 909834889216999492) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 15435874362) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 1008911876090232884) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1130494776672829472) (lf 61029808136231) (lf 61029808136231)) (lf 3211591)) (node (node (lf 6644129827) (lf 954848888547082268) (lf 6644129827) (lf 6644129827)) (node (lf 120410282221763) (lf 8486484158687564480566) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902862) (lf 6272559594774731063308) (lf 16040902862) (lf 16040902862)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 918834388870463542) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 954863182198259752) (lf 7449600047) (lf 7449600047)) (node (lf 14967054487) (lf 9150503904843137646664) (lf 14967054487) (lf 14967054487)) (node (lf 2056413) (lf 7305631313796454940698) (lf 2056413) (lf 2056413))) (node (node (lf 1319057) (lf 13422362664) (lf 1319057) (lf 1319057)) (node (lf 11585104749883086422042) (lf 900814490588217388) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576329145255452750) (lf 138000521404464) (lf 1576329145255452750) (lf 1576329145255452750)) (lf 3178785)) (node (node (lf 88521223397525) (lf 126457259802696) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 1035944469373550644) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394278) (lf 138001058676774) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424597)) (node (node (lf 94569074278532) (lf 918820090991296540) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793800333) (lf 105560230330426) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385143260479536) (lf 828750301761896460) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 10469212171))) (node (node (node (lf 352267) (lf 136347495383051) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 1008916274136809512) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 8265123241897275113548) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 828753601907441700) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 123156845821996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886466742) (lf 9150566939844758159404) (lf 12886466742) (lf 12886466742)) (node (lf 141302345490593) (lf 1130534357749841932) (lf 141302345490593) (lf 141302345490593)) (lf 3178801)) (node (node (lf 14966579355) (lf 14228111444) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 954863182198292534) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915977) (lf 1130514568956166192) (lf 136904835915977) (lf 136904835915977)) (lf 3318163)) (node (node (lf 1400875) (lf 7527172387765978988572) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 981901273039798330) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 7231817312605183361044) (lf 2023651) (lf 2023651)) (lf 15435874315)))) (node (node (node (node (lf 548875) (lf 1008892087766876188) (lf 548875) (lf 548875)) (node (lf 11068532857727317475340) (lf 1008892085552283676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698586323) (lf 8265042170506912530496) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 6494001592850987663380) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552966797) (lf 1008926172627337306) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 819749693805723692) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 1008922873220038740) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 828759099868315690) (lf 3326221) (lf 3326221))) (node (node (lf 100615985488019) (lf 112162400469046) (lf 100615985488019) (lf 100615985488019)) (node (lf 9445602264933595545776) (lf 112155286782004) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15235326117) (lf 1130494776270176282) (lf 15235326117) (lf 15235326117)) (lf 3375425)) (node (node (lf 1008894837821505680) (lf 85769020833820) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128107668906181) (lf 8265060179407863906358) (lf 128107668906181) (lf 128107668906181)) (node (lf 892973) (lf 1130525565817438282) (lf 892973) (lf 892973)) (lf 3359091))) (node (node (node (lf 1089541) (lf 94566456066059) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 100059182432296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 117112149942421) (lf 981890280339488832) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315186360) (lf 999900282278887444) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1695903) (lf 116558702215196) (lf 1695903) (lf 1695903)) (node (lf 12886417590) (lf 918828887084318764) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 1035951068054077536) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 1044946176573243466) (lf 3326231) (lf 3326231))) (node (node (lf 981871590655615114) (lf 109964048269376) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13624729795) (lf 105561572507700) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 1130512368859136032) (lf 135805726957799) (lf 135805726957799)) (lf 3342663)) (node (node (lf 15235063971) (lf 819740897981153308) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 8486511180285328752694) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040902862) (lf 7231790286609372577804) (lf 16040902862) (lf 16040902862)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 105557411708939) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 100064014286888) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005383) (lf 8265123239698251857992) (lf 14967005383) (lf 14967005383)) (node (lf 2105533) (lf 972878684917268506) (lf 2105533) (lf 2105533))) (node (node (lf 1543675923) (lf 15033172008) (lf 1543675923) (lf 1543675923)) (node (lf 105565801250972) (lf 8043699245025388494892) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101321423) (lf 1130484879725854732) (lf 15101321423) (lf 15101321423)) (lf 3326241)) (node (node (lf 6936696433977169445004) (lf 116561923440716) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13758963909) (lf 119853881704500) (lf 13758963909) (lf 13758963909)) (node (lf 8121032807) (lf 1130525563401519142) (lf 8121032807) (lf 8121032807)) (lf 3211609)) (node (node (lf 88859811120685952352403462) (lf 85769020981276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097464460) (lf 954873077803057210) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 958515) (lf 7969714092754625363980) (lf 958515) (lf 958515)) (lf 425991))) (node (node (node (lf 1400971) (lf 981890277923356679) (lf 1400971) (lf 1400971)) (node (lf 3959840803) (lf 981896874993221672) (lf 3959840803) (lf 3959840803)) (node (lf 1549304248486494280) (lf 981896877409255500) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3187075) (lf 1044936279626416164) (lf 3187075) (lf 3187075))) (node (node (lf 46731190509573) (lf 11543756844) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738356162593) (lf 1035922479409578028) (lf 35738356162593) (lf 35738356162593)) (node (lf 9445746397716005191840) (lf 138001058529300) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3473717)) (node (node (lf 8191210140627843104918) (lf 136354072559706) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503777987) (lf 100062672142390) (lf 15503777987) (lf 15503777987)) (node (lf 61030211084363) (lf 104465953628222) (lf 61030211084363) (lf 61030211084363)) (lf 3514795)) (node (node (lf 90067113590792198824411146) (lf 8265060165114212745244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1117009263874179130) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 8781343814799604269076) (lf 2056403) (lf 2056403)) (lf 16643981319)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770362912779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 1035913684658733084) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 8265060184905422045248) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 8560036929110215540756) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046286980976582794) (lf 123152416636939) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802102669479) (lf 981879282806980652) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388194831515674) (lf 1117009264277127252) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 855785096081817648) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 12214681654) (lf 1269787) (lf 1269787)) (node (lf 9445602263833815416992) (lf 126450682773556) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 127558517031076) (lf 1130507970409906202) (lf 127558517031076) (lf 127558517031076)) (lf 3522881)) (node (node (lf 1008911880453062800) (lf 7084324429206577840156) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1044953874296258756) (lf 918834387998048310) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906480301) (lf 1130534363252768862) (lf 15906480301) (lf 15906480301)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 116553870114827) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 116553870114856) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217428) (lf 1035933474525855808) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1040507) (lf 8560181044298291658772) (lf 1040507) (lf 1040507))) (node (node (lf 3288473613) (lf 10469851164) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261814) (lf 94566456180780) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 126452293779558) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 8560199086184591867974) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 123158187999296) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 954875276826345524) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 1130496975964553252) (lf 128108608413863) (lf 128108608413863)) (lf 3457357)) (node (node (lf 12013887651) (lf 7822239228152575868956) (lf 12013887651) (lf 12013887651)) (node (lf 5167996941) (lf 1035927978309894198) (lf 5167996941) (lf 5167996941)) (node (lf 7449976881) (lf 8191020978444014092300) (lf 7449976881) (lf 7449976881)) (lf 3539325))) (node (node (node (lf 1179780) (lf 116553870163979) (lf 1179780) (lf 1179780)) (node (lf 4362477609) (lf 123151745237032) (lf 4362477609) (lf 4362477609)) (node (lf 1108007568621060294) (lf 1008916276150272072) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1153058959399813308) (lf 909828290536620064) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 10403094675) (lf 1032232) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 9150503889449974857772) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708908190) (lf 1130493675819008012) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309863)) (node (node (lf 8117414155484147122316) (lf 13691076684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111747289221) (lf 1117015860944044084) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500754985) (lf 1130507971483648042) (lf 66527500754985) (lf 66527500754985)) (lf 3359067)) (node (node (lf 126456052375714) (lf 7527136358968959959068) (lf 126456052375714) (lf 126456052375714)) (node (lf 647243) (lf 109959619084346) (lf 647243) (lf 647243)) (node (lf 974899) (lf 828759097855049740) (lf 974899) (lf 974899)) (lf 12885426183))) (node (node (node (lf 42333143965709) (lf 105560230330379) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140480991253) (lf 981901273039798312) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885013) (lf 1035940071595622476) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 13422362676) (lf 117108525670547) (lf 117108525670547)) (node (lf 175926222913568) (lf 100059450884148) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 1130493676490096662) (lf 1859683) (lf 1859683)) (lf 3408183)) (node (node (lf 53330676293661) (lf 136354475212896) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964805) (lf 7822284278442500816950) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801099) (lf 138004682702958) (lf 61030076801099) (lf 61030076801099)) (lf 3457383)) (node (node (lf 94569476931722) (lf 918820094346887196) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302231113) (lf 119853881704506) (lf 5302231113) (lf 5302231113)) (node (lf 1728691) (lf 828750302298767380) (lf 1728691) (lf 1728691)) (lf 774704900767711243)))) (node (node (node (node (lf 1597573) (lf 136347495235595) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 819749693805658152) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 8265096213702441074752) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 828759098391920660) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647185) (lf 10469310492) (lf 647185) (lf 647185)) (node (lf 135801968320663) (lf 94566456131628) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 1008926171754922074) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195157) (lf 8781623053369664536624) (lf 3195157) (lf 3195157))) (node (node (lf 10404368996933625331722) (lf 13690830906) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 6644342851) (lf 900825483422728244) (lf 6644342851) (lf 6644342851)) (node (lf 61029942616135) (lf 1130525562596212762) (lf 61029942616135) (lf 61029942616135)) (lf 3227973)) (node (node (lf 3422855203) (lf 819740897712701468) (lf 3422855203) (lf 3422855203)) (node (lf 58829979607107) (lf 954863183674900534) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523735143) (lf 5682263784414951669772) (lf 8523735143) (lf 8523735143)) (lf 3449251))) (node (node (node (lf 1220741) (lf 136347495333899) (lf 1220741) (lf 1220741)) (node (lf 4228243499) (lf 8456142888) (lf 4228243499) (lf 4228243499)) (node (lf 14564352199) (lf 7822338331533634011208) (lf 14564352199) (lf 14564352199)) (node (lf 2056411) (lf 828753600967917590) (lf 2056411) (lf 2056411))) (node (node (lf 401425) (lf 426024) (lf 401425) (lf 401425)) (node (lf 32439015923739) (lf 7527172396562072010796) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701903) (lf 137999447662624) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440925) (lf 8781695132953935151192) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305635348) (lf 12885934144) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926090784102505085681668) (lf 1117004865827602484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 1130496976098770982) (lf 135805726941383) (lf 135805726941383)) (lf 3260753)) (node (node (lf 29139809902627) (lf 819740901202378780) (lf 29139809902627) (lf 29139809902627)) (node (lf 12249124496039062568972) (lf 918839882200645690) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893033) (lf 7231817308207136849932) (lf 893033) (lf 893033)) (lf 3441023))) (node (node (node (lf 1638544) (lf 123151745236999) (lf 1638544) (lf 1638544)) (node (lf 106114751766673) (lf 1008911876090232872) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568620961942) (lf 1117002667207360584) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 14093884496544902529086) (lf 8191210140623480274976) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013723795) (lf 109962706092076) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705583) (lf 9150539918246993887276) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338081) (lf 1130507969470382092) (lf 6510338081) (lf 6510338081)) (lf 3260715)) (node (node (lf 12819112095) (lf 123159530176596) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 136347898544180) (lf 1630279) (lf 1630279)) (node (lf 7047028777) (lf 1130525563669954602) (lf 7047028777) (lf 7047028777)) (lf 3490139)) (node (node (lf 57727112241189) (lf 8486367050803601473564) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989323) (lf 1035940071326974010) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1044936278015803404) (lf 811059) (lf 811059)) (lf 14227767307))) (node (node (node (lf 81000833945388945089052676) (lf 1008918473160097803) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387172460461588500) (lf 116556688949288) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709622493385) (lf 1117004866230616140) (lf 123709622493385) (lf 123709622493385)) (node (lf 3514795) (lf 972878685722574886) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 15033172020) (lf 116558232961156) (lf 116558232961156)) (node (lf 141300197744825) (lf 981884780365135924) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892579) (lf 138001058545686) (lf 1892579) (lf 1892579)) (lf 3391803)) (node (node (lf 10625756967207516209168) (lf 16643981418) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 7047028805) (lf 9150449851752004452406) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133265261412394) (lf 1130525565012131902) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457387)) (node (node (lf 1417261) (lf 9150539909450900865052) (lf 1417261) (lf 1417261)) (node (lf 794697) (lf 123152416636986) (lf 794697) (lf 794697)) (node (lf 958517) (lf 7453205263087864905748) (lf 958517) (lf 958517)) (lf 85765799510027))))))
set_option maxRecDepth 524288 in
private def p29318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c1458289020a072481482b51eea35ca814c6351e9a17b43228b05097618fc2f285ef194212f48148caa960b158c28a46fd91a618d4582826d0df940b6303861f05120784178502b897618fc2f285ef130225b425e8975205311ec22d4b0591a618d4582826b0dfb0b0c37e87bb0e1e409e12b82f08f3b1e7c3ce46998d32028a812cd170dce34023a2c7af0e89408e2ff826b04f540860648fb8a03307f46ab501785da406480b8c08a03f348c2de8d12a03b11cc21b501b978e406680c82d305ba30ea80ccbb905aa2df280bc2d716dd40561358278a02735ec1f08d82a02301b40fc500f82b63e9a373c1630dcd403613682dd05853dee0618f7a8f731eec3dc8f54a01734442bc8d1ca0131184803c3f30b59401601f8ffca00703047e8500181ae3e427ffc1a9038d33ae6758fff199e04dc6694fff827a04e46744ceb99d6342c09d8cd49fef17fc7fb4ffd80ae3fee05485ac9f0b05a47c24ff9815e16b27fbc26b1fd13fd608380d3019e33a269bc1f101463e7436e4cd79a6e335c66d4f1f80823c7a7f9c63f1aba3c6c6ad4ff18346149c0e74fef8f2e1b4a69bc207040634da7f6c0510211352e31f83e107ca353478d8d4a8ce701443394feb817e028a7f4c2791e8a0b0a7f3c7bb0df93f962ff82791ea6187a66bc20119ad3c3e01f8f0e9fc72ee42cf8bb49fc335342938d868d0f1ea43434fdf9f9e3bda76ec5e30c823b743c746619eba19827eec5fb1eba3d52341c6830f723d227edc04701213f0e033805303463f0c0f886d11fb31ea436e4fd780a63f0a7eac139014601fc7e9c6910f4e1a127e8c06b007a0242603cc070b3a30127e7c0591f9b1924323803d007e055a7e5c3e107ca361a33cc72f014619e434d4fc98d2a028a7e3c7970e513f1602980551a953f0e0d181cc9f830c841b34fbf8c7e0f841f28d671e363592373c06d0dcd3ef678d8d889f77346c78d8d1c9f7300fc02b4fb79f5e074a7d9cfb301453ed63cb86aa9f671aac3cb86948ce7028c34a86730d5604327d8c06500ce34427bdc06b02963dea353c7a70d4d3ebe00e80569f5b1e1435b4fab836207f27d4c51d06cd3e9e0a48f989f4b1ea43594fa3845e08cc7cfc06f1f3d3e861198f9f835607f2392c7a70e493e763d486929f371b1c0be4f998c7e3e5e036812e9efb3df409c806b19cd3e5605186950ce61aac0844f938182015a7c8c1651ec93e3e06a81148dab1ab43c286d49f1b1b2434fc7a90d3d3c0603781f88daf01c478046778cee1b5a7c5cf1b08c13e2601e80569f0f1ef43bdc7af0ef53e1614981149f071b5c05186770d311b9e31f86e69f030e4402e4f7f80da1b9e06e813284bb097405186e70f4e1a42337c63f017e0974373866f0d22028c1eb83d91eed3df609a8137027233c46738f7b808a02427bcc63f07c60f7c7bbcd8d1e36364a773cee71eeb3dc47b9cf6d00ad3dc605382ea9edf06a40e94ee78c8a17b47738f6d00ba0e541c885128f17171c33ec67d0f153db632285ed0082010c28c4f6b8c06197c767861c9ed3007c01581c69ebb1ee434187ab8f561902773cf5d1dcd3d9e06482629ecb18fc7afc06d02653b9e7af863f0be217bc2f282a708b611740b683ef09ae3b9c17e82e89da3180c7684f638bde17947b0c37107de116a7afc2911aed3d761498d769eb70d3437dc4b508691a0634086fa9e8b3d1437e41b588ee18c20d9c1b3036a17e233fc67f0f453d6630285550c393d5e08c813e9eab180c7a44f538f361bae3d786ea8cf71e7433d871305e13d463098667055a18c27a7c1af00593d3630586609e970bcc145870f0deb1eec37a4f498c6e1982376c6ed05e619ec3894f478f723d163dd86e89e8709ec781c6411e061bb2310c5fb0c411e4e3c985e28e8f1e7c3a347578eae1eec35d4f418ebe1dbc3824f3f8e863cf63dd87569e771d5c3dd87989e73062c27a4f378cf61be41454f358d7e3cce3cf86ec9e630b2c32b4f2f896a164c1aa83c89e5b101c205833f002e1c6c3d3866c9e57144c794c65108693c9e30582d705113c9600d802906b907de03781ab03ed3c8e22a844f01cd3c8606480569e3f0e5402e4f1d81b203ea774c32f1dd13c6e03883e9065e0ec278cc0d501f53c5e05380a909ad3c5630886329e270b2432b4f118c2a0dc2787c0c700b1001e003800300020f641bc836102123c363958f0b8f0a1ab2784c3e90a6b0dc429685350bf13c1e0b084d69e0b02b40164f038f3e1ec20d7c1ad035e17e222cc61508b20fa41b84f0187d60ec277fc6110c593bf6063815d03193bee1f980b09df3179c2f9845a9def031c0ae818e9deb031c02b4ef3818e0e4402c47638f4e1d8a0cbc4b107a506460cb80a703213bc6064805a9ddf0e4c02d4eed81960c141324eeb88061c943d387389dd301c41f483a888bf117c2f484589dcf190c32384f489cb05840c6818f0cd2139432b4ee58c820bc43d687af0e213b8e25c82cd0cad3b8631d839b0b123b7e24886410eae3b763dd87aa9db718ec2c4839b0afd3b6632086e50f1a1eca76bc5ef0b2e3b562588656893318ec260849907c21972769c63b0736125a768c61f0cbe3b3e3cc8ecd8f761ee2765c0e502593b262fd856108d6188a763c5fb0c0e1882762c411082600b2761c63d04da0b4c16041db8362076a30ec5fb0c393b061fd83ff18e5) (ReplayFast.packedGroup 6 0xfcc3698733218a430c05e8d32a18b02f469850c3857a18fc24689228e6702f469644c9a16a3ec46ae8d3f00a61ccc6b083e1218635746b083e11a7e014c34a86970f2e1e143948765099243146af44c99aba35841f084c91a2141a66b085ed0bca356c2a590b920d1431622a8d5b064242e41b3406180860182264c4c91aad1cce2d68d5d07ae34fc02990b51f620fcc1f887332187028c05c8cdb1ab300f47c947339aba356c1908d111abe12341eb8fb10d261ea439983a1076a0edc6ac8cdb00863e4a85ad0b5047e08f46a450b5a16a355a369c3f11f8a0fcc1ea8fb101461a5434b87970f0a1b4c38490c3210a02a48628281022a006c02b50c585da0fc47e290c720b6431468750c787e23f146a490c58346420c0e750c38d2e1e143b283d51aba34446af8d292183123485fc4df09891a8e3c286a2a17b0ff449250bb87aa0f7482a8d7882f70bbc0bd506da1763422516cd671aaa15e46b64a219446288416a8a2ca0af415c8368d54a0a31924323863f20a136462dc8d90a17715e467d50b99ac2149c69f50b78c8e18fc322806d00d601c466983cf10fa347285ac2431a7d41460368f990266035c05880c501960562650cd491b0618fc2f685e50a9635e42938ca096f341445bc50b385de2de27dec63f1f793efe7df8d6ca11b42346c150b18b7a360a857c5bd1ac1421e8438d60a15b18fc15e865b17f53e0e31f8d891abe365c78d82bd1f06363a43ec3b710f940be81781809947360c6a4863f0bda17941af85270a96328c2ce8ca0a1571ea439950a980de02c21d6c0710759429e065818ea14b34fc8238cd8a147337c8238d56980f149c60350a185360baa84fc63f076301c41d8509d980e167c60450978c8e191403983b7079e2f845f285a517bd3b7e2bc8b6e998335848238ce6834f1acc36e8733034d32f60329096802b1b740328015064607d42b88ede83e702a413141a7857a08fc0328635091e41cc2bc83a303ea21940f98c0907661644008819d034e06940ff8659023a04d403d8edd197a33040238098a137191c31f864307de135c0588443019613d284cc2390486350284bc0d3212b0a1433950939a9e365c2f685e51b12152c848c5271809423e2bb8edca11b16f46b14d839dce360a845c0a30d221e9c844c71b0681421e2de8d549aeb0c146ba508581520992833c6470c8613c48338d30a10714742d4508199c608bc555c203155541fe03781fd005618fc1f683b0a0fb16c428e81cca0f734d46c18f7d057a07fc091801103dd1a6e34d80a29a0f341c2468d049eef365c246863f1eed41e631f8d791afe3c6c2468d7a9fe73fcc2468d5ea0ef029c131500ba016348a83ac5e50bde1182839c23f057a004c00a8123073e07d255bc201156d0a0e14382831db93f2e7e58d8d07ba364a838cd7f02d63402837c69101452aae17782bd155541b682b82391aad3eee31f83df07c63eea835d06b048a091c6a4506b9aa6090c6c14fbd9f7a363a264c65b091a1322834c63f1aae357432d848d1945419e26f8c029f0715e45fb41cd9f060732832cd090c7e17b42f281f5180a1b742a587a91e361a4c68283e10145418e0b0816d1a591e463d787910bc5418652782d51481414631f905105a60b5c5fd4b798c7e2de461782dd1785417e02580faa0bb16745db505b857a0b8280cc0ab0332068c80c50599ac2084c69e4f8b8c7e17942f7806700d23e2c6ae5057847e08d46b150558a8216c2829c6d5020d3de61f38f78a0a318fc5d682d516d133f66b1828519f9413e7da86b4a09b405c5e34f9d802e028c7ce86708dc31d9c370504ba096348a109c1ab0425412e15e8d608e3f1e5c38f504981aa3e12397c70d0e5d411e035821703f13f4e7e980a2a08b1ea4821c693014541066aa82bd1ac53eae0378faaa07f345417b421380de084c0fd503d857a07ba81dc16505d140e603381ee8dfb17ec37e50379eca035c0ac503585aa0bc2819c6490c8a07f411850318f7a1bfe3d786fea05f3ed4365502b8f0a1b7a810c5630c5d40160538264825f4084689812f19d240142de8d22a04304bc8108ce89feb032c1324fdb8e821c34347468d8dc21d9c3464f6d80d6031410f8fda9a2b1e74389412f825e240c68a82b901d2191c2f787e9204a10dc21d84830fdb010c02e47e98c92191c0ab8fcd1f2504be4818635125204bc68787e91a1a3fdc168902a8fd3234c0ee8d131eda3c82097c7eb12521fb43f489811a2a04bc074828111a60a541488cf31a2e3fd416f86ad0f0a1b7c8158d0d037e07040f88fab1a2140ae324864320563bd47908312a05703a432486470bde013c023843b02ae40a6481902592c603c445b4fe98c3e3e9e320879b0f5e1eb27bac6ef0db71e3436d4cc9803600f40ac8130825f24a4097891705ba2602595c0a71f7119fe33f8748825f24a409789168dfb180c30f412f8dfa18d41368f75037a04bc1738cc91fd22caa097c12f1ae60bac0b28d14825f04bc175812f02ca05a40b68d1f20560ad2097cf75204a345c7d38d63060a04bc81782b4825f01b431f8133205204ba817c10502ce40ac6bf50298c92191c013801b01ae40a40e34fa780da192431f86430c8a0924189815b02663e9c013801b038e07f41175029843e05623acc7af0eb13dd64c0860b04da234c31a82c30e021c1c3cf87190df2)) (q (ReplayFast.packedGroup 6 0x1b4c42890a51a4e0af42bc80bd208a2fda428c28510a20af467d46d38da6211615e8ede90873f2c0328d531a1234d414280d3017a19ca3f4c5e50bda152c7e58fc50c92191c32283cf02aa21743f48cd91a4e0edc84b8139136a0b744fb47e98c8a191c1e7884510861fa242ecd531a12339c42e8285076e0af45b2487ba0ea21ae00a80af0b5a02ac0ae816b199613248348d5e90bb019466090591a6a0edc05c80331fa9212600b86710f521c9c7e0410d8c8a191c1e7810d1092217414285b91aa121763f4859b1fc521266a9828510912156064801d10970e3402d48498c7e33047bb83b717190dae1b5805a908b191432383cf050a334468183b7212e149c16e8c788fd318fc3f48ba69087149c67083b7172616945cb47e9976a0e6c5c846df8576196476e4015802a01bc264c4c903f91ad64e189af05aa26c2264c0c91f5d04363228647079e18fc6838cd1076e2f6c63782dd1719042601983b7017201d67e98080802b3ec4323863f0c86005426483f50fd2212403a8d7b1b0615e46b98109021a1ab426b844309e91ab61af907920f504361f790d0821303241828fdf031901d62f885e5055642d415e80751a9a34146c980530346034c1428b7316de169482981ce80eb0af42f885e5055642d431f80c900ea1ab40848bf720da15e41428d528213032403a863f021a135c22186b51aa633e46a581a700a2034c3d486a902111ad615e86470c860a148368cff202e2f1c18284f48d5b17c42f282ab06be0fbc86886ab821a3e0c5bc90ad060a35da086c48d1a0e0a146a74075857a18fc421884516d22dbc1ce906d0af20e7c0698d53034632f408686ad0d561e143cb86750dbe1ad400b81ef023a00bc03a81ff026a024467348498fd213241fa85e50bda152c4248d7b1a9235e46c180c90a4e15e48058ca09093179426485ed0a961fa41fa85f1002a0aac15e88491a9a34146c98fe1050a2db2424c7e909920fd42f885e5002a0aac85a8fb120ea2124064863f0bca17bc26b845d08f2017a424c2bd0c7e212c42a884916d121562f285ed0a9621446a98579202e351c1828bc690a30a146818d0920da4242425c2bd0c7e21445fb8b690af2212c6a94851857a3f2c7e288491096354c8698d2690973f140d182851a0633d4684906d0a4e02f48324849815217942f6854b0c8e19145b78b6d0af20e6c6a98d8d16ca148c1e783c91b3600f477747e989920fd42f885e5002a0aac85a8d571aba34fc67d8d61050a0f84369835f108e32f431f83ef0886135c06486470c86191427a80b919b600f43f483c9070e016a3f4c03d00d60324049814b0fd1211e31f8d5f1fe6196c5d646d39ac2331431f85ed0bca18d46ad854b21722db45d38bb7176a0aec24786590aee15bc76e44c98be2179400a82ab0c8e1914423812f1a2e34746878cf301920a1426483f1016201ac36990b6908f17c42f280150556191c31f86430c8a211c264835f07e216c429888492136135c035844306da0f3c27a884b1af6360466f8d7d076e0e0443d484b8c7e0af4422886b10ba219442a82d7073635d442848498be2179415586470c7e191406480b100d60f3c4248d7b20f221f466f48498c7e0af4422885d10ca2154683839b050a3532423c5f10bca0aac323863f0c8a355c6ae8d3f19f6032414284c907e202c4035884b10921b4e1e7839b108d13262f285ef20110056323864309921b4c1fa80150192301c22a8fbd1946112c27581949f7b132436983f5002a301c22a835f216a3ef46bd90791b0615e483dcd7f1a5a191c31f864309e2137c64d4fbd88aa0d7c1fa8fb1057a41ec84990d51f79424e15e84550c7e0f842bc886117ee12340d38d330f521a4c05e80a2a0f711541af8f771b2e2fd6323864317e9301e6038ca3218e3bf2651c5f10bca433a603c5e50bda152c0648c071af635246bc8d831946149c2bc900b980a046450a8fdf9f9a015a603c5e50bda152c15e8fdf1a9a361c6038d929fbf191c31f86431996135c22384f499970af466585791812196c8494ccb8c8e190c6cb848d17eb13c486543f5a01604ba00ac0a90da6191c321801507ea0fbc225836b09d63f7a1fac3f5099e4322090c5792139005626486d307aa02a485a8fb10c7e17b42f2863521a212ec22a8fc50a9604846bd8ccb1a9a361c8628d93057a149c0518bf50d261a543d48797002a1ca41b18f7d86e6017a090c5e50da617b47d884c921a211542a58fc507aa02a485a81211a9235e43998d830642149c05185790d2a3284602879702321ca450a836306e63f3a090cfc507aa02a431f82bd1efa2fdc2bc8d35017a028c34987a90d661b7483d81209efb0af42f285ed0a963f141ea8f7d0af2069c60287a90d26028c05e8d270a4e34ba7bec3d50152354c69a81a3017a028c34987a90d661b740f781f503fe0e6c7be811d000603447ea8cf119ce01147c950d187ea0d7c8688d7b1b1e364c15e90d58cb6419a868c6430c8e13c41ea90b521a235fc6a78d971a663e0c02990d3817a411682281a6a1a318fc24690cb1a5a360c26f85791935432e31f82bd215a2fcc26f8d348da716b436980cb0be217942f783f307e2115c86590cf860a0a8c866d0c30229432e0ca8efd08f23f3a864cef7218f3f3477a50c380363bd2369d0b52186342c05e86d30b59430e2d684c9216a) (ReplayFast.packedGroup 6 0x413215dc2bb1085211e31f8bc3178e12342bc8d96821b0054084810d0dbf359c2de8d928d2334c46c980650c7e3de432d80a3185e2f2c34881190f4e1b1c337c4df02fd043600a81f5021919662bb856f16c21b7c5c043f780a601bc0fc81ff043619bc0ee8d3c857700540facd59034f01bc32486451f4207e2086c6430c9200541898109213201943688843021a01ac06080b107aa0fbc7e290af057a1fa434987a90d661b740fa80110346048c0d38d5283eb030401e806b0c8e19140f781f503fe15e404a83c91dde17146cd410d802a0424321864906261b443238645045e055415d83f7002a0424321864906261b44323815505760af4322822f108e210c31f85f10bca04340d18053213201941ea86590f521a4c1af4659857a019436e81a703de080c67342bb8c921914117863f0c6a35846628d2919b60bbc09c89db132e27144f289e1091e162c15d8659211d1b4684c863f0be217945168d411aaa41047df8d6d10c230245fb8bc70cb60b5c0d390171ad21ea415586d108aa3fc46b241098c8a192400a810900de07e40fe81ab046600747c945478c8e18fc3218d2b1ad2123427884df18522fcc16a8c9e82133fe408443f79a4e2aac66c4109802a426403281091a9a357402981a3057a151c3998d5d1ace19243238645045e338c10180b703de1b743d4869301460f3c1ec8aaf1b0e0fdc1de8aad070e36122a3cd5d057a359c32486470c7e190c1898d3105de2154060803d0a8e132631f8bc31796191c3218d8f097a2f1426484ee90ab35746b386490c8a4202428c4550555212634b80a29087190c3248015062635640b7c6490c8e1914117815502de0af44218847091a34cc5558ce4908f18fc5e18ab105de080c66a48438c7e34ac66e8d69027212344e5416f8c7e355466d8d291abe04e4177848d13b5042600a816f1a7e0af408487331a8234fc32486470c8a08bc1e78cd9076e080c557410982de34fc15e80151a821924323863f0c860c4c0848d27018200f41778bc3091a151c6a7416f802a05bc80386ac8fd30f5c7f5405986e60162356c6ad0e6700f477a46d381a20472356c6490c8e191411783cf0da60af439986490c8a08bc31f8cdd19ca12343568ab08e6718fc1db8aaf17b6080c2468d688da71924322822f0c7e355466d8d5f091a0edc56786ad99ae1aae0208ef482df005484c86490c8e18fc32183130212030401e816f0a8f0fcc26b84f5099311e402c416f80a6019409082bd03460d7c34987a90dba07bc0ff816e86bf0f5c05180bf017a34aa0b7c03d018201ac32385e50c8a17bc7e880951f9e0f241c8838708ad0486321864709e218fc6aa8d291abe0bbc24684df185104263218649002a0c4c323863f0be2179432283cf02aa04241f9810d89ae13d422382ab108504263248645045e191c31f864309e2042415e8849091a272c5ed8bf317862ac403d817719a90426321864709e2355466d8d291abe0edc17784df182d005600a80ab021a345c68e8d0f00d2014c1218ff907ea348c109904703f20f846868cd303fe0422086c01501560194369810d1a92014c80c886b20d6360c80981211aae428c10981fd1a7221546c0852103be02e40e64121802a04343698d491af621ac6c18579024217c42f282ab02de418c0b0901320d640640298065015e029c05586470bda191439980a30d261ea436e81f103fe0d7c01e809510960f242a38327070e0dc21afcd7b0c92191c3228cdf079e05541db813913e505be0b78d73060a0aba090c15d02d61ab2086c6d3002a02ac2f885e510d604346a68d9302420aac682828506be35740fe88551b210d7e6c982bd16e616745b7412190d604346c98015015605740b58d8f0cb6048415e84c91ab904868338d8e821b0054055810d03fa084c36985ed0c8a215428a410d802a04342f885e510a20aac435906b0da6058405385ed0bca210c01e884b0a8e217415e81210bda17942a386450c8e354c6848d9b050a2db43f483c90aa20e1c5b1410d8be2179442882ab10d61b4c1af8015015605bc35581e7208e07f41af85ed0bca21542a3810c8d57211c15e86ab10f9211e6b08d3f19f60a14423487d8c7e2dbc5b485791eed214600a816b02ba21ac83586d306be02ac08984c900ca214415e887b1b2e3e0c69983e10af2069c05e87a90d262184051487b891a2fd2435cff9002921760b08d291a7e33ec1eb80bd1979210e32486470c8a0f3c0aa885d057a1fa443582851a4e210c66c486b99ea210c668485d9a5234fc66d8cfb076e04e414289b490a3190c32384f10c7e34a47f98d5f09be2e9464f82dd17e521266728d33108704e41db89c68fd318fc5b78b6907362d92369c065002a02bc7e285ad1f961b4c6bd8d491b0635e480c83210a4e1fa468080d3108615e46ab90a3042634e40198848908717946a480af0b5a360c6bc85270bda152c32486471942301424681191afe28540b08b2b02a51fa66a480af0b5a360c6bc85270bca17b42a586490c8e18fc082815d20e234b42468ca10af2355c85190470272055450246d38bca005405785ad0bda152c2f886d31a9a364c7f087e905563414142905d17691fa6323864302ba05ac69884f11b1e137c32d8cae8da7005405785ad20d617942f6854b1f963f14032863f0be221ac155887b02c21fa403990471086))) (q (q (ReplayFast.packedGroup 6 0xb1631e82c4858718f416146238bf6188a213c5fd084d197e31b865e8cc718dc33147358f3e1e4a398c79f0ee91be63cf86f88d231ebc34847298f5e1cd235ec7af0d791c8e3cb87508d431e5c350471d8f4e41ba31ac7a70c691c663d387308e2f1c6438b47078e321c1a379c7190de51b1638c86c48e1b1dbc3b6470b8ede1d7a384c76f0e911b0e3b786c28dcb1e343bf46df8f1a1dda36ec78d0e6d19b63dd866c8da71eec3bc46d18f761dca366c70d0ed11ade38687548d6b1c343a046b38e1a1c8a358c7850ec91ab63c287528d2f1e1436646598f52196234ac7a90e3919063db86408d271ed432046918f5a190233ac7b30c8119c63d886408bc71e542f1466d8f1e178a00bc675002d196633880168c6b19b400b410780a2041a2d3c5ff202906d630881b48aef012c78e4547809e3bba1d4c071075102660358098812b01ac04a43ab80e20eaa1d7c071075d07ee03781fa894318fc25044a38c7e128a252c63f0949127e31f849e812701ac049409180d6024204bc06b012d13260368eca825b01b4096412b80da04aa098c06d026107f603781fc891f010477843f780863bca1fac6ef073b1e34372435f8b26195a0a8d0251631053e0a88655029d0c562cb822a861b11f477f4283850604e409b8db28507373409d8dfe84bb057486641f98b2e0f220fac4d7082a12920b7d02b0d6d04ce3b3870a825f0c54327830c81471e9c3584059804e074a00ac01500da18fc02c815b218604ca02cc015025e028c324864700ae3e4c0538058825f035c5958f64824308c40628264821b00740138f65014e015a051c03f00da1924323863f199101660ac8f98802b00547d580591a3a0fd40978d1b00aa0f74190810d0146344c68b80c71f56344411f8fb10d56015c686802f007a010c1008cd31a3202dc1dc807481473eac7d88d171a1604bc68d80551a2208fc68980bb01461a543cb872905de190c3248313024206a47d481d48243344c7d58d110c921914686822b0402288c2d481e30a66348202cc059018e3dca02cc0591af600547d58fb1021a423485d8d2d1ac602ec7d59057025e35e402a80a30d2e1e143b285ad07e643046bf40598c8619240868313002a3eac02c8d671a62357442a82ef057a00f40608bcb178e1324803859d1b25016600a810d0c8619241898fab00b2421c15e816f0242015c323863f0c86029c05484d709ea11e402e4121824221ec15e8d691a660bbc423416f8c8e18fc322803f007a3f340218ceb07a2272c4e7839b138d016600a812f021a190c32483131f56415c7d885ad01520fcc0b7812103ea151c01e835f0d261a543d487970d661b7439490730b523eac09781f50a3a14cc02c83d706c617146c5410d821a00520fac6430c8e13c402a8d5b1b1234bc15e84df10bd04be1f89054821b192408480c91f5619141318f89046104260208f20802b00540848d1d021a04bc0fa828307e907d66898d0f00a601a468b90990fd20f5c687805303e904be08681091a3a01a400a8d171a1e42640978d130c92191435582831a1a344411581dd04022882097cd1300a6347c7dd82ed0d5634340ee825d1ab2334a086c1091a3a005468b90991a26192432183131a16043480f8d171a1e04bc2f885e503f20f741ce8d1b10a242ca0fcc0bb00a601a405181f58d2a1e5c39483f30b8a169c690851d0a623f0468d410d802a042468b86430c920c4c6898d0b05de347c6858d1d025e191c31f86430c8a13c426f8c290736305c6ac83ce821300540848d7b1ac604348588d491ac607d40fc86ab1a7107e61f9806503ba066c05f83d7046e014c83e41f59a9235fc2468d630d5634e40ee82831ac634e4324863f0c8a355c1158201144d043608480151af642346a49007021907be020805a821b34b40328d630176014c11b8d7f07be028c34b87850eca4302084c01502121b7c0868283002a042408681f503f21b442de909900ca35b46a9805307ae02fc05186930f521acc36e8283018e01946b0904b034607bc0ff820319ce3f447bd81350da633c20fcc28303f10aee2478edc83f3019484c81f90b7a05842f685e5145a41040638865016242741f7854a83f30bb46b68d530d560f5c05f8d3d0576210c673820107ee35820fac10d021200540fa8d931b1e196c14186ab1a76359c32486451aba08ac15e8ab683eb00540fa81f884bb081c05b825c857734f405b820710850a0e03780c70d56015c00e803d206607ea0fcc0150d5a04360848015213219242f885e50c860c4c08681f91a9a359c6c98d3100a60bbc05d86911b1e05ac1558d0520360a142ce8b8083f3043405586430c92005418981090be2179415d84bb02d60aac38481f9034e086c1418d27197e34ac69a8cf51a4a0a140ee90610cb10a0e0ff85f10bca0aac5bc848f2132019431a86b505de02ec80d839d108615dc2b78845198633e41418658908b406c029825d0b3a07745c0828519ed210e6a98d3d00a6077412e46b58be217941558b79091e35046638d6d19fa196480b8ee10d6a16745b946b596f2046416a86b5011e2e5a32ccb79091e18d432c901a8e1317c42f282ab0c861924189909910861c246938d291a6a33d414288448e132de403282ef0176406c1ce906d00a2028c34b87850e1221742bc8cbd1a7d21766a98d61050a416a421ca2d2082) (ReplayFast.packedGroup 6 0x3f1623e86309f8701c40358593079d358e6b184e29f8311ec31845e38bc61c242134fbf80d6008400c806d01fe055a7dec4b9079d3eee37590229f6709ec7d8c6f30f4a18827d4c595045d3e8623f84349f3709a413d4f77859601ac0368f769f1707041348f8b04f1344e2578d129f3317ec16e875e9a5334a43204f959e06169a7c9c79b0dd6169a7c5c6f30f4a3de27c4c6071ef717ec7bd4f838f3a3de27bdcfa71ef3157430f4f778966062c0aa4cd18bf6119c34986710e1233427b9c0a50032015a7b5c39b09213d6e20384289e5b01c403684a91e593d362148f4b84f63cde379874a90cb01ac010801900da21940a74f2d881e1292795c265045114ae29585f89e431b94381478b8f1619d278ec22f014a0992784c4ff0bf13bfe65f857c9de718f43484d8f8c7a363a777c6071ddd3bc679b87be9b371bcc6cd4eef85161884340c6810f493b861358f429dbf01c40368edd882a12923bcc60704da09ec3bc828a9da3181c13682d31e9519fe33f84288c6318443184ecb814a098a6ffc67d0ce9335666a86709a3334642134dcf8c761a426e6c655062d366e3d2861e9b2f04ec6e74d93836207526c8c0490129363e2c581e90f563f9c1604d8d8c8606de0db81b90bf1362e0d481d490bf0c9c42f4d898a4e0d926c3c3ab076212ac6644d8589b6131a6c1c0c5042e02526c0c6090cbd35fe0658d7d82c202c215fc63d057e1e423dcc7b90f3135ee20384929af30da40164d77876e0ed46d74d758bf63e9c7634d7384a63b926b6cc6f0af935a62e3867d0f41359e332861108f60abc318468d84061a326b2c04b01fd1a3603e868d2071358e38686928f2b00e43ca4d61819e034c6cf4d5b81c63d7a6abc71105e535560288f949aa7013c0164d518a32164c2ca80989a9f08d40ce820103e1353605481d5003a016a695c3e91a551f067d9810a85cb059417245d38e161f043ae86e50b3a15ec2e9865c9a9711cc23c835c8447088c06280949a933ccc3894d418972023c0ac4d3f8e1a1f0269ec6670cad34ee25784348207035c09540fd8206006c07e4d398b3a197a69ac569061934ce21a85f30a2534c63728ce29a5f103c21a4d2d8902345a695c32f06e134a636281429a4f165432b4d258bfe19d2690c04907820ca41ae4d1f84d21bcc13c4d198e121a4a68bc4a9081e10da689c40d2039338e2c38ce29a1b103c21d4d0b85aa0b12684c58d0ce1341e1aa843a8aff162c3d586d30afd341630c84609a0718641524d0186a233fe206843899fb0d4421e4cf98cd213aa67bc26905ae0a2a67ac6750dca1602679c40d086d33c61aa851899d71c04799902299cf0ce428d4ce589761282671c59d0afd3386361869299bf0d447954cdd8a0600b266cc5b90cb9335e25e849499ab1d1c2144cd38c061882668c79d08521754310487d8a0621f2665c40f093d332620a84a0998f34541794cc5831206140584cc384a60832660c0f1028532fe3728674997b19042e8862099471eac1358fe7058d32867d3861c993f09ac1634c6f8f3a1df2603cfa70c413016032806317eb05dc0a04bc38f3a18825dac407092d2e9e03483e10e392e4603580c301612de600d81c696cb12ac2524b2b8092024a58cc3ad07620ca40cb4ab78d0e1c9a3b3c0510ece3c340834aad877200d403a4aab89660562516c03d0125288e2698415093d28860b180dd025513ce2cb83d089db13cc32684ec8d9301f4364817c940b03244e2c0431ddd265e0b1811490fb1404016487b882a129c265849e828f035c0ad8147025514fe05c8035077a020229cc5390a7e17e2435c4b70cad0cce19983310bf10c0e18583030cad219607f84b702a92186206843490bf0e141b8485d87b61c723a4c74910ab009c07d43018602195a428c16b0229211e25a8656908b05b477d401782fa1a5c00b484388ea10347ad47e989c2100a3ddc31b06c11b2634386c8853b0a7414c85f88f6f1a843444785817604f401887848f6b09ac16047b3877a01fa3d8c39300b91e1610187848f5f3fb436a81ce8f5b3fb4113cf0b002d089611382250cad0bfe17f82b88f5314c42d747a79fce1eaa3cfc32706b91e5e38e8f9a8f2b109407a47939fda413c08f4755864e0dc212ac2550ea91e3e0698fec845b1c5c3204229845a194c114478d89c205f23c2c07d0d1a07c23bfc6410e2e0bca195c32d065617e23bcc6f50dd11dde7ae865c8aef012c2bb8f1905551dd61c681ee8553035482f42a1854217ac154407580c601d20e6c0530399198631b86608ee71024796445988b2116a3b7c32f1e111db6033903c8ed312ec7c5476787be3f023b2c6371fb91d7e31b8ed08eab08f47e147538c7a3fda3a8c63d20191d2602581c68e8318dc7b547378c6e3d322c1c6390b0515fe31c857e8b0318e42c0457d8c7215f22bdc6390af5125631d8494892318ec248411d80ca04720e5c05303950206031808083e3019c0f8411f80ca047a091c06502450d8e02a836280fb018c03e43a380d20e8a1b0c05506c10d9e02a836686cb01541b241cf80a6073a085c05102150e8603483a080ff018c03f408380c6020a13ec5ff04f909ee2ff827a84ff17fc13f442d8bfa10b2215c5fd085510a62fe842884f317fc13c461f8bf6187a32ec6370cb90b0631e82c0892f18ec24b44938c76124a163c63d058d)) (q (ReplayFast.packedGroup 6 0x454e30582d70cbd454619a83b0a29f18e427c86050f2244ca874c63d1dc317fc7705015a0463d4c37e4cf599ea172c2e68581202a125a67ac7ab19ea3cf4874514d866a0ca428941b9837206ac28a514b83fa00ac1d8512f968644bc5a450e38c0a438c68851058a9e415c88287bea293119c2348c52a027153c80951478ab618728a2c34f1f95450e19c8512a283058c06e812ca27f06f428c513d8c4242863cd86eb0e8a428289dc5e1085144e68308622a26f1bb47cd51358c6e43e2899c79b0c3d44be8978b4ca0eb1a44338879b1e6641d430f5131a03a0ec2847c563211d415e3049056a25f3e1c5a24c378b3e30da896c5bd1c6544ae2cf8c90a2533ccc13f512781e222ea892c4190bf13cfe2038bb51e7e109a891c0f1140d448620c81111a09447e07888a8a23b17cc08880e6a2373e6c88ccd4905ed445e17b8d150c3d445612f823285eb08b417a4f45993e3d142d351138b36324a888c5c305ed443e3dc86208b0713e42d28582a21b0d3c28c47418b3a1d02885ccc71d8d44261ac9107838a1462717ce271c66196c71751058f3a1bf2881c70122033ccc13d50ff8bf617f45a54d818b3e360287ec15b016143ee1ac83d2a1f31a443cd86fc8f8301443e050f781e222ca67ac63919e943d616a8752a1e718dc348879b1fe543c631b90ef8c063dea65fcce30b0e32fa637cc6f19c543b60bb813ea16b03c40bb8e00a14310a484ec5e104f5328e31e8ca29a5317f40788d28a12318dc3018c069f4f3e9c3114b5d8c6e18e45ae507f88ce2412001c23900051b2605a86c89b0f0fb46c3467987c619e2833c0c700bd36161ed8d848f0b08d43c24fe3806642427c3c59d1f0d174e2c385d29b130f946c447b381721eca3b6c23f0ed91da608287688ebf17ec3af4fa1895e3e82723c1671c8d3eae0b390b49a4700c484e4d1d8972419a68dc169214134462c38fe29a1f0b5c39b499781ba265a425c0c91095152e032863f00d2347478d8d1b00ce34447d58d0f20fe348c2f685e50a9543ae31f813100523e5c05783b102ca00527e0c6651f8143a62ee8496a1cf11d443050e580ca019c64f454b8a4e152c3f3420d841a206a3f5c6370c762252106c20d0fd520ee074827e8aff062c7fb420d8b0a083403480670afe338c2ca882e8aff161431c85ff197d083631c85ff00d2019c2bf806300ce3b642de820c903720ec2ca882304a2206a41dc83b0b2a208c2c2806900c6019c10686e30da6338c42050e398de1882870c3ed0b613abe16981771bf1392e7578eb30af23a4a6e2c58f15b9365e6e28d971c95316e257843698b3316462d859b18b931662cf859d18b1437e30b84ff0a8929a62a7855d14d143760648264945b030451650db881e128286cc16702051ae6283802c8a6314c435c50d7836207ea86ac0c7207900ee01d837f0681391e1f58e46a1a703747c250d18c2a1512867c5e70bda17cc866c1b303a9432e03280d31f3919e603280550cf240ca29fc31b07b214fc3448fc706c143260c78f130319431e064903ca18b12e40ac50c3896a10ea860c149012542ee2038426a17319747678620a073066c81c435f89720d7a85bc0e91a2542d624d812c9b8b04f409b8dc4a16702ec6aa50b1819e3fb2857cd150c4542b668b835ca12712dc84950a58b221a42851c25305ed427609e80b500fd1ede01880b50f6d426e2f9843aa133121c84bc4b52127103421d5091840e0202847c4ff0a250c1e26286cd0d5d0c061838300a11b1bcc13f50878d5e1b3426350818c3e3d4c13d41cd834607327ebc23d1fad41f63dc86fca073077481c4d3b881a34ea83dcd9b1f3541e62c38f029f633ec481150758bae09ea839c72b1f8e3c2c7e4800b1fd941c627f8514a0df17cc2f3845ca0db15ac27f85189c8f126c26b4dcb896a33ca3dbc13d0f6d37066e08e470276372a6e0c13d026e3702835c40d096a341a834c6030cb9419e2cb808f07a5419616a8f54a0c70c841d050618f361bac13c47b780fe1edc07a4ab7956e01fa7e7c613055a3f3a82fc6110c5d417612b82f6a0b7199c31850598c223f3a82bc59f0cb9415616b873720a70bc4827c7170f8535061668d40a09b1bac13d504b895a195a823cf37204541162ca851aa08313fc2a4503d872a017a81cc237039940ce18d837706c140ae07f80fb203712dc21a4f81807a406a370c0431f011ae61f883708d1b02bc05481948d1702a42d7411d878201f619483a8800b06cc0e94003857a080c002811d0006004434640058d723eb4370868b0eda001403e501f891a048a346c2350d19407620b83350bf1288e25583a514451e4e06981370f25406e060805a84ab01a42bc81a3203609540e6501b84a207c47ec8259208540661ad804b0a31405e1f68335075533166628ff6a02b1b943ae47578eae0502809c6050c394036206900b8c3217e2789c6691e25402601f805c9e9b17542eb8f4c9fef12cc2784feb882a127c69584609f0f161c25e8feb0bba17542bd8f870cb93b9e2d48ee69fd712f42c385d31fd53fce301861c9f9713fc7e54ff18c32115a7f5c4bd09213f8e2cd84f90af53f861668597011e08ba7efc34506a600b27eec2d705e53e562ff8f949fab199c1864fd389fe0db42a44fd18c1e3f3e333862e9f9b17ec2358c069f9715942894d8f85ba363a6eac2071ba9) (ReplayFast.packedGroup 6 0x4ae609284a0a53f185c95085f8a5234a4494f52b785aa2d8a95ac1c11e892f3e2358bcea56707042d352b182da117a957c0a705d14ab6147845ca55732ec0f48c0aa55318648924ac1958a119c5604c078bf62edc60352a184e24a82953c28f0bf12b265648aeb08ca2b7a952c0af06e1453e2fd914ea547105494152a184e600b2767c6031d9d09561228254a173180c85c5285a50a47a294fcbc905ba2dfa94ccfdf2403186420c82730bf1317e62f929924014a760478fbc994717fc651529b88ce2d9a606cc0d182230942328c32981b30342348467181d317e62f8c9708ca32ca94cc46908ce315a947d153251e197a94bc2d312594a5602680fea5272f0416e8b76a5230b5c947c2d516e14a360898d04a51730b425e8c32a51312cc8aa528781b2036c2fc528582c2054a279c4b909e54a0e256849e866f105c19b528184d609a45b5527f9f261bf293ec0d702a949ee16a8d80a4f3107425051fb8c3e1bf48fd52778b1a3dea620c3ff07fa310293ac2570f1549ce471846911bd49c64b184691291214622e885108ad45ae8b58056a4df12ec687526d8c6e18e464a526b85ae0bc2934c2af0c5d499e25d84eaa4cb413c32f4f5d85ae3d746c052638f7a197a930c4b7086d497e206925d84d245bc92dc463249e10da35cc843159d141630a85f90a0a1ae21a3c347087549662f08492a21f180c887525788ea33ca92ac25103c9494e7ed8402a4a33cf46bd5221a4421ba2927c0e91e85493608b8152a49711dc67945678ace0c32924c5d5092518ce23e8632a1471a4438890a2a48f17fc33085d71e85491631d863915c9490e91f82f2a483031c0ac523f9a9209ea91ec4f90c1a166c91dc1c90a513f161578fc4a473116c22e83ef09ad48de0a98155008a03fa91ac513009e071a767c6211d9e197a3bec6050efa3442919c55d148548c61cc83c8a45f105c1b48336a12317ec8484a5d84a6094452e4fd58ad23f52916c3eb075948ae12885c6a453105c2fc52278b3a4732912c69f0e4d488e129878aa4433cf4249521f8c7618e4635521d87fe3112513c257144d486e906804902ad48667ef8512a42f094c2e3521586a6145a909c6370c7232ea908c6910f7a198a907c3eb075544be31c8690a1a3167412991cc967b13fc59e508984d23d0a5a4c1c1150518d631a9088968713fc28b4b3d86da4342566c63922dd2a6e54d85910b122b7254dcc610b162b3254aca95167a2a6a59bcb3716862d241cd912ea41b054c0ab80c30129482e2038ed2a41318ec31c8c9a994f18e46534cbd997a1bcc13c85db0bae301a6b6cd6d0c3d481e31d86391905481678d8456a407182c32f50fb8aba153c543408b8972164c04590faa403323c2358c4c9b8b161c6e251ff84a2082a8fec2690c0e0a22606cc0d183d47ee3028b5aa3f3093c1784c0d88d630328fbc977129611944b251f5a3ea119c2358942a3eb2514234895ea3e701ac03883ce976f180c3038605176d2cc61fe83ff166147c62fd8690a3df13e42cd857c969f18ec31c8b4e9f4f2cec1fd8b329467156c2ae8a329d6b17ec7d34b3d8b222cf2432c0a5015606544324e5f89b6138472f4e5d9cba137c75a51ed832a05528f5c06b07a53d0e2ff8f42a3d3054c0ab80c30329479e31d8639194932f63d28cbca3cb0ca41d551e38c063eca8f0c59d20d1477e1cd8f86a3bb47742c4858b15b14776579859118f946fe2c391bea3b7156c31151d98b0e163c5724af18b0e2bc28ebc5630c6546ee2c391baa3ab163c55351d398ea0fec62b51d1a0a6197a8e7c1c104f147366b486fca39712dc8d9c40d236545162c99144a393454c16b9052a38f06bc0e351c581e243b2653c6370c76329a8e1c1c1231145be303916ea33718ec8cd51c18d221c4417b4af18b1e2bc28dfc58f15e523ae2c788eaa37b0ca41d751bb8b1a163c56a51b98c06181c5dc5101a20217442ed8fb2a36f05dc27151b588c6345a35fc5ff0d7e1b1479986410bb609ea8d9c4770869141e30b85070bf146c631c8670a20317ec88051af8bf6301a650c5fb1941445e0bb911690c3118c43051ad81d23e6a880d16f0ce2175c88051aba2de181450b4c798c06181463c51a982ee3f728d3c4a9081e013c025843aa30b17fc8c251a585ae3b928d1c58b0d2146862ff8690a33f19ec30f4cd181e233428cbc6f3232d4676302916ea337101c68c51999e66465e2eb8278a32b05dc89b4f4b9e9610b2368c6d10f31337628d851506b233728c9c6370c0645ba8c8c4151fe13c2630c8f089a3317f468c5061a0c23b1a89dd13b04f9463e23d84eaa31b05dc47f518b88ce45ba8c4c26904f142368468640952b162c2c48a94a30f01ec1df51859a3e19028c1c467230303c489e517f808e024a702c2691c0945f60bb877ea2f70924115517988ce44f67a6913ca26f0b5c89b51778bc210aa7a9cf530c3938160de82789bdf37bc70281391b7545d608b8cc8a2e71bc437987090c8217642155171a13a10aa8b7c5ff180d45b619783e9075545ae0218396a0c309a4830516989fe459e30a85f8a2cb3d4c31151638baa3d228b0c177116d3cee79d849697871c043018bc2a2bf0b2469e515d828e13ba8adc2d722154566836851aa297009c0fe4f83815e452a3becf830ef9455e0b882f2a2ab199432b503fa07e18823c3c6d30f0d)))) (q (q (q (ReplayFast.packedGroup 6 0x1b41418deb1c9204f46e14deb80e201ac03682831bd54e5e1a88fcb0ca2439a9cac4b506aa47aa62dc5fb238111fe23f8c5a9bfb37f4687539386a2439a9c8c0a500ad47b6326864f23d94e3e035806f0c96193c118538d814a016a705c2050406382a771c5971dc535ce2c78d729fe709ac7f9538b81560ba26e3c63d02ee47026e0cfc7264107d66e08dc6815b02b4055807100da1844995862d0c9a07d29c4c40d08e6117266ec59319b94c1e2ce9306a70f00ac0148274a70b164c289509b896a0d5484d8cf0a68b18e42c48690a15342a41184b658052106c5b29345093d4e0e31f8bf6a20f16541ad9106a70308c40628092a6ff140c0e18cf0a6fb0d5468e537b8c72161c8d7526585aa4994941478b8bf6153c3c5537985aa4c54941537782120c5a9bac97726e70ff44ac5371818e07ba9b7c8f1122203c44524d0382be340a9b6c6071b3646229b5c18b09dd4da63438d229dd70f647759320956f02e499083b7156d331e3038cc6a6cf119c4b9531d80724c729b2c26b03d20b1a91dc60d247535b627c859b0a9e35b29b1c63d1dc921ae166886aa2cb03a4811846322c94d8686c849ea4934924679535f8c7619c2987c5950a29063e063818ea55312d41aa84348d034aa4016462985ba181c2ab86290d021bf2314c1c9261d0bfe31482fea6bb08d4424535b8c7e12a432b5359897a41a29abc4a7096604b297cc03d25f14af695e832900294d562068cf3086a013478c53539a2612bc2399249809a10d2827c2dd04da0b0275ec6071ef13a262fe85ff11f536f674493531b793ae62c9851a9d6f035c06d84a09d1712dc21d4e89827a36f234dc0bd0d3539be7448e6f1d3607747414e899d12078c0ef8e749d1339ac0f08e669d0f12f47668f3d2492197267ac63919e9391625a843c9bfb413c7ee4dfb8bfa1a426e4cdc91d123adc2938ebc9b933724743851f1d15372629185211d7136fe6df813b026e37226dfcdbf027a39126e3cdc71b6137b600f805a9bd336d46f681391c01379e6f381391bf5371e6fe81391bd136f66e381371b794d4e09d8e42852f165478941b383b2075414b81b2a6a30b2c0aa534f836214cc0ea534da50e03ea9a5c07b11d94d2623191aea68f09b4161534582ce04aa923c637248d40be8178106a6871acc34753418082071c2ca8512a67f031c0ae81949cbf199427a478d817a1e3272ece5f1cb92c1627f8b04a67b06c40e9403f807e03fa99dc0c70329414e6c0825720a54ce649f897902ee22ea3f4c3790fd14cde194920e851b0144029828c844f0a3499b8051044d133626684eaa213199488446338c2218ca19ac5f30942129419a920ea66f3fb414653358bee17ac22d533391ce119c4714f998b3e153c7cc530b9a720b4498553318832117289ac5fb22694b362ce92cd062609248e6532f84da2fd416986bb1fce0b0a902c6d724094cb602792c899b31ef466c532b8cca12143164f419e82124a755c5270a423aaa539c5870b1a29ca778c60b1de21cda994c15b02554c9e0d981d690bf14dc42f403b876a00ea992c3e320654c8e1ec9032a6430f741908360a63f03747d5531d86360ddc98dc425067d4c5698a8710a1b712a486d51e384d6478a98ccf4720454c5e1699310a62b1bfc988531381e23e6a8d6d1ad08714c4613582c2a61f09b4144530d822e1d4233fc67f0c394c2e124830ea613165484d8518a60f1574128858f239948fe1a88fca836f06dc0fe51098c2248fa279c08f09e515fe334857e9fc7165c8844cf18b2633c205bc0b71fc54b8e25392e2a06f12b481b52ed8b2a4bb2839c63725bd34be2548d2ea05b17ec81643cd80a241ca1e5c3cd0ca20f2a982c0411e9d446688c9022a47f11ec316514981e2408a79acf352045331e663861e9fe748fc9414c4ba292312c2358c8a98f7161c2c68c7a8f731ee47f9511583fa08c2042c085222947b6036806b23d94c0e036807109494c06088906ea5ff04447b0cf6108b94bf608882a6a5534a8495452fb8bee340a97cc0c101294bde280834b0a25000e05b8002a5eb146c28a850106b91f963f2846b0fb90a962fa85e705494b9625692e495570b2c0c58aaaa5e7101c21552f1897613ba977c2d51211104e20784131ebd4bb628181c30a2906e60dc81fca5d7056c7af52e982b2055406b8d64a5cf09cc7af52e59dbe3c1401652298c3248a276dc1e91db5082e0f4820aa5c7132c66452e184d64b4a96fc63d0c72302296ec63b0c7a2fea96dc34b082210ea96cc5d71e914b5e0f387b4a24b185489252d582be4abc0ca4e698c9e05626eace8f1baa39a28f6c0a5015647b2964c071259149e631f9278a5a70b5416152d185720a8a967c2d3161149e6950900aa06f049c93c500b882a402a251c657206e05520fac1f509454b36168875ea46b013c28947b3806a1eca0d6c5f5035a48d2965c1651ebd2de60138b78a00305540ac806d021a035c800804d002a4b26194802ca58f0ea41f5845e979f2f3c5e9846917d12f3e2338bcea1e717ec87952c5875e14041948518a587119c49052c18af207c295fcf6308b94af684f80148ddb1bb413c448b8dfe1e4424582c2a1ff17fc87f52ab87de0dc257ad2ab15e94aee3058cf6a5070b541794f05895a10740938f052167483c2524f05895a4a0c25083ab024e3c12069c0d32165) (ReplayFast.packedGroup 6 0x36b40db828486ff0dac28e83ed1b660fcc6db83f11b620d940668027001607f46d3823f1b5a0bac68d82810ece36721b5c3650042009c00580b127b207521b2cda5047a452c6d342958056007414a838d06e10a56054836a850b08fc6d341cf89be36c41ec82850a3e36e41ca8db50b3e073a142c4df097636c418d83d906e6066c00583630e561ac42dc8db9072a36d40e784c50b46122433c8d9f1efe117a122c07100160fac9e64237871a432a0c0c3f100163dcc9e6410b84824b02050c3cd06c100ee2dc8db8805f4f346d4400b80160dcc1f0400b80160f6c6db810b1b624f4c0178da500160f6c6db816d1b5a05ac6ce828502c236840b38d610336138414a902e8017066c0178da5199a00ec11b8da10142002c6d6816902ca05b46ce8d611b6e137c0c08db51aaa3fb412286af0d6a1adc366840308e211b46c2858d1bf6180c9314181821636c41c583e08017066c01d80a1046e36840178da500a6090c4248697001636740b58db709be060414ac0a705da0bbc1328da8801700bc6d2819b0486002a050c19b005e369403280a11b3e058c0b28d9d001636b211bc19b005e36940ae815b02be36746cf8d611b5a01941219094833702f414a403b8a3a042c6d8802f1b4a00346d0837f071a0e1c1c58db91b5e36d429084e11b760d940858db1005e3694029803b0336212438e86b10e72100c1d98ee9091213542628db68337042c6d8832f005e36941218dad02ca05b46c3403b805e36940298db3274e0c74201873d0e721c7c38e803b047a08dc0cd8da286ff042c6d880af014e37b41b8436580d243846d9410b82160f820e5c3750f75042e1ec810b1b3a058c6cf8065005e3694029815d1b4202f40b48dad04863f247e380af06e60d946c4851d075d042e0068da1017a0f640178da500a6029c1bf8dad02ca367c032810b03963f247e38f7d06c9072e0178da5015e09142d68dba8217042c6da802f1b4a029c0e5437f801a36841ec80bd021636d40178da5014e090c00581cb8a4640f46dc410b852a0de41ec802f1b4a014c66680bd09c2042c3578fb50e5e1ad435b836106ca36242018471001e16347e482370f15042e0178da50216072c1bf43e1814e017a1d7c5af1b750dfe1428dac852b00346d041cb82d205940e58d9c85230a446d642138a6e07520e5cd611fd9066e6d482131b4d00be0538fb7052a00bc0e9802b03b2066c6a68541278236e20cdcff91b62074c00e80a700b64cf46d380671b760f941208373001a072c6d0402f86fe147401785330a6e36ec6d880a7138a36bc140800d1b420f9418d80bd06ea066c1b18dad0e5605947858d61020d00be0e88db9005e4f0a1bfc0a71f5d0d061318da885cb05a4958425d8d5e1cbc1b241cfa64a131c358872a839702f49d0419b848e0f941e687c100ce003c6d383670a3a364a017c0c903aa015c00f802f008636bc6dc837f001a3684064805f03360e2c6d883d906364d3c393872b0d2a1ac41a083b3274e483c1d78db7091242fa0cdcdb9072e15049e0400d801a4f146dc400d833636c49e390d51b6a0f6406389c51b5e4f2c6d28eed20660b943968d9d0cee097414086ab001a368a0cdc38d20cd00360cd81cb03ba4f1a005c051050a002c7e486731fde00440e7400b801600343d7425587c209529ecc53327af36e49eac0a9014e02949e693c2a76f0f641ed93b71b614f4e2218db4a7a301046d181dd1bd636a29e7c38d00bd35361c685371a9a0dc29e6c0c90161354e09a812a86570cac6a942959b560a546ce534f86c614742918da51f5f3ebc0ea50cb8b8a36e26e0c76d017a01541eb8069219636a47768dc11f9143762238db4a19728146bb80bd07ae431c6da87e91b821cf2776c235046e08ec6d38da5269e36ea3b6c37505f736bc021837300b906c60d881a904520f6402a81ff1dda368405e90cb059208c432881590eda0bec6d5476d8362369c0338199004e36b411f812b20861db46cf50cb836206a486e822885cb4f2c6d28237018e015486a89c51b6a36bc18d8dab0d563bd46d1802f033607741ec80bf2646432c3968d9f0cee072c14082851b5a0bf417253cba79636ec29981d5003a3bd29e5ceed279316f46d453c79dda36a29e2ceed278717146d44eed9dda36aa9e0c5b91b754efe14a8daaa77b0f941b24291852236aa9ddc38700c1073603381cca773126c78d53b788aa36da9dac52706360f941b3452b8a5e14aa8fcd1f91a92473a8fbd1f523ed4e6e235895e889322bc4598467117110fe224843f0bf14a5e9779297127d4bbe9778918a5374a449da82d527360b5c94d53b5a526119c5bd82dd17894ece6138c3508ce30f29d8c467164e119c07889dca75f30944f180f116594cce99988eca75b4e744b353ab8c32116a9d4c8e3114203c446c52b9895a4ae26decdbd1bed4e9e1de83b51b654e9600f83708edb3f643b64101808a04029d1c8bf119603c444f53a19aaa0f349cfc01306c14bbe977890aa73b449c483539b85aa0b5c5b55399919e23140bb889ea72b038c0955363884a0ddc4a152b785ae4ada8bbcba317e20b4c61351678c2211dc3164e49819201826f5c0c900bd37a607891771e85370e16a9362907b05dc7ab4839881a459a41ac0f11e851fe62c99394850720e43fc8835107a0e6c1414d979b2e37a2141c07100d6)) (q (ReplayFast.packedGroup 6 0xd1e25a83469f5f199c9c54d0188ea3402665c4a9199514ae0a5852a9f2710349a94f7f82c63dfa245c63d09153e3631b91848bc717f42f1453f86ea14fa7bec2c9222932f62ff8cbc9ebb17f48b94f0580363c1212ac6492001014e02982549e9f18fc805450784e2141a198c327066210ea183c30721613ce60618b2a9e4717ec2ff8b509e43030c8604f0b80963d3a776c0fb01fa01346974ee58962164c1a783c894cf458449d42f58c7a0bd23b8ca670ee134fe69f91b69cd312a49c944fd89fa18d26f6c4b721cd370630790411ede41c26ddc4ff200e15120ddc1d1037536e62b4932a9b6f19a425984f49ad335a430f4db589663ce26d9c0e9249936c627f8cf08cf719ec7bc4daf89664daa6d6c60f1b57158c3164da98b6e0bc26d3c58f0ce1369608b92e29b4734549414da18ac63f3a6cfc58f23fd3676078813e995332a408c8a1a996b16742cf8cb49b1332e42cd8cba9b0f12ac2c983a706920f426c2cc2701e227926bec4d52571084603d8ed9042134de0338d36832b032c0ca4d7988ba03544284d618aa648f207fc04d08663c9407f4d5584d609f26a9d0cd054d353e23b8f509a9b17f466a4d1b8c0e33de2fd8fe899c318f41368790999f18dc7ae4ccd8bfe18dc348876523261c4426e82f282df1ed4969816f1a9d1a0e301826b0b4e212437686e909ba1a0a609c035067e4d0c03f4aeb84d618dc32a925a94cf1c5c94147939de21ef43e186eb0dfe1c5c3c9902290bb182c16b82690bfe18dc34886410cc23d0c37b87110e0e12f467b8793a5061e4c96948499f26334a3e0c46b19a51ec67f192788f5f0d3c75c478ba7563fc40888d788edb3d543de87678dfe1d6492c82c28e5f04ac0988167093d1cb603982031ba91c9e45a86b192c203c448046af87a612ac1d883ca813f11b43a687230e4a1b2c1b0809f02f91a5616982dd182519e63c68f8d0f2919de0aa804502a5196e025804702ad064e05280ab0325168e0f4829a8a8715f479082c08a734d8476e453799c23d5a096c0d7025914ae0618521808a024a28fd33903223962226d29117751106020805c885b18f48d743f18b1a44d21f2c5ff1dc90f56980887c86af0d5c86143cd89fe159490a43af8c9a0f4a1bfc2cd02a50de6301897086d700a400f80fa86cb2bac1fe8ad686c70e2429b8d2a86834d9c4b0432b80e20fac6be418f82b6063a17dc1671ebd0bbe4a7895308ce256215ec40d25510a7e07890470859082610483f504f10a6e2c391ee852b165428c42919e8e1cda122cf03238505be0b7811e839f07a482741cd8b2e4a720cdc5f50bce0a8a0c0c3c1237905fe977929705ae0b7448d412385960c4a050c64d1cd100ee05e885c801f06a4195400d8a6e0732005c00d0a3a05fc050800b1b5100360078db927aa048c6d8800f1b7206046d285232786002e0918db1007636ec0078db91ee600346d0800b046e02c46d9819b07b20dec1f983211b6e0d8c26f8fc70e7a100c6bb81b18086015a0c0c1231b62003c6dc800b03aa05fc0d885c5068105fe00793d6824700ec6dd81811b52028600790ca807700ec007c1cf1b76003c6d8838d0a6200be00f805c801f00bc6ce819b024636a4776817f1b6a0e541ec800f048a4e82007c1231b523bb40178d9d07b2066c0bf8db5072a003c050824586ea1fb46d7417f87b20de40bf800f2741073e09193c882ff0de405041239ee605fc0918dba82ff00346d0800b030208dc6d88dc11b65048e6f58a051b5e00346d0838d1b62073c6e08db7048a36ca017c02f1b52048c0bf82451b6d048e0068da11b6637040918db082ff12ec0178da9140a36bc0068f7302fe002c11b8dbb05220e34225884b065e36d42768d4d06fa299c9e88da4852300bc6d48a051b5e03240068da1039e017a11bc3ed2799048e0178da901924f3a017c02f0016333c0918db11b560e3402f811500ba02a4228828f003e14d2091c1231b5e084e02187b082ff00346d084df09c243746db412387b23bb40068da103360dd418d817f088e36dc26f812282ff0c6c1ba800d1b420f64776819b1b6a1384091cdab00aa00346d0802f00163e146d6836105de1cac7e386971f9205fc0328122839b0a5410941239aa6367a02cc11508821134953402f80b236c41ec802e820f1364201402f805e009c033829a805f066c0178d9d020e03346aa40e181c60394142405980b20db400d805c80b300a402c8371071a36e42dc8dbb030208dc6d44059805e367408380cd07aa0fa46d9806903363552017c00b005e36b408882ea805f03746cf80cd004e0a4414f8fad005e0fcc1f68db71b66407c15e829a805f0a7c7d68291033603746cf80591b4a038406f8021004e333c17d851d0a7214ac6d88db9005e0a6c08380cd00520af40e6812307ba12241d88db2805f002c0f0802e85f716bc148429f833603746cf80591b4a014c0328107276e2122148c19b05210a6e0fe8da6852336ec06e8d9f00b236940298065020e0a444248fc90d623f1c14d8db1276a0bec6c4429b88aa112c6db8db50cb63612148c0df01ba0f9c1f28db71e4636c202cd3bf00b10a1629e85430bf1041e1b2802703a60d940838dbb048e0a42083c365019a009c1b583f107da36c46d9837f03ae0a043b682851b3a041c7869320850b009c1b2837f03ae333c070829f0536) (ReplayFast.packedGroup 6 0x6f4112850f07a2161c4818c1917c243d463e429f8ca6146c19c82cd0b0e240c45b8963053e24a21b1c655059a407c14381050c3210543248653003607143978b0506c617d46a9920f0c560d6475c4363850e132c32a81050b1a105498187b112a60ffc4a04287820a186420a865526060b3432486531992127c51093ab1a0a0cbc143847d1fd63c243808b04850f0a1c20a8655093e04141668cc9144234149d582c909e20d8c15c82a089e3105432a849f059a33245108d05065e4c0c324865309e23c248388701838a4a82278c4150caa127c1668cc9144234141f4832f0c320b243298371209e0ae415244e397864b82142c649050a0aaa143c65519920b2481d4105820a118c21982cd05920a1c4d88a2309c60b4c16a89c322ee03c489e844d08f603f40c89339055e37da271c6550c9e138c0b88701099613c23c9cc8f02ee2802380c4e305920b3499c84e3144626c416482cd08660414143841509121954380817718764c4408b84a109761e4c4524c3b859a26c445286ff0e221c1c3e18da922a51c061358489122a1e4c25d8cc9022e4c5c38087071e661be43e1827b2576454c61bc3e7060d138e16482cd086604141438a2304d626c423184150912195417987110e2a1bac37f870d04f64c4408b92e3094212ec2718c3701e2284c3c989ba986f323c3c98b9a9447288c4784b7f9b46334a511c2c9059a10cc082828708c62dfc511890696ff04145bf847b12092dfe16682c9032223fc16688a3020a26c40bb82c9059a10cc14382d305ce0abc72a49b1859226c447a4a238c160b7432a910f0c4212ec3cd8cc90dfe4c324d8c2c9059a10cc082828708c6105432a89b10592288c4854a4f8ac649a2511c2c9059a10cc0828287149e2dfc23d8c3d2522288a5bfc655149e332408b82cd08660b24082828705ce2dfc61389e5224e4ce4604cf351b392dfe16682c905ba182c3a887070f86197c2cc80fd055e2ddc7174a4f859a10cc07e82c9020a0a1c17384cb055e293c16e8e2716ef447c4994a4f8322309c893903294470b2421982cd275e2dfc13586551992045c88193469363288c4d8918116ed288e30386211f621e6c3cc8d850dfe3b3416e875119ca1cda143c655203e0a1c48d47538c56380a143c2870ea623ca484c9d317e2460c6054753925a08644848925232a229a143c2e708c611ec159828715ee2d9c5b88457843244f2143c8f301fa09a410c8de31c4e0a1c16b8ff91815086645380f11241041621982cd0592293c08282190c9e1954757845702a3161c0a844578522161c6048903232a273a148c58717fd08662c38bc6820b293c1648655059a10cc2c686531e2230ec08282dd182a2c844eb875301e212ec1489022820b293c16482cd08663c4461d82dd04da195417384150c9e2d945118eaf1b5608642f38c3706e241bc0828456986f0b241738dab0b52193c69a82b11d4a167461b421988660b2432a82e71e22293c61d82dd0c9e3abc6d586531d4634d41a782b10a3216a410c8ea51d2215c461b4ea388660b2432a82cd05ce3c445278c3b05ba193c7578dab14462d94136841506e23a8c308845708ba041625d81051de136ae164864f0c2a45146d58ea3856230347514c3b8b0e30ea788c2cd086619545278b7d0912194c169875309761e4c265858718111e4e169826d0f26343a776c58714311d4e20a8cc9093e045c510875308b63be422f81bd065e0fa47888eb78a320e1428a4a4f949e2df62c38902949f0b342198eb70c9e293c5b389af23062dc469a83ff16c5293e16482cd08663adc5be8ba31702270c07881772232095c5274b7d85923bb42c38b7c9ddb0b342198eb705aa09ac20a8655205e42e40bb80f126f20bcc08b87110e1e128437f8ecd09762e7c77682c0a173161c4df502f85aa09ac13d8ff30dd205dc7668fe705860b0408b84a1097626fc776c5710cc53ade32a864f1d5e161c5d84eaf899613aa339c3d70ce530264818cb1143230245dc8c9504d205dc07882d324853906510845a9bb312ec8ba4dcb850a0a9a63fc2c9057131ce20f84151b96430c689901f07820644173817f1c4e39547208dd9019e1eda5f1c61126aa1172222cb3f13ea2f8c60d8c73205e31fa121c243047e39ca219c655059a43341aa834b082a10cc68b8eed0a72483c75b44338b1a43341aa864f0caa0b3422c834b082a1924231843309aa111475785f9272a483c76e4eaf89760d5427f895712b625644aa85a5217110ce32a8ccb059a407c8668355082a10cc8b6846088671954664811705920b342398191219a10cc231864f06aa11642c6861905ce24c4487895b115a256448f895322b63abc09e932ea19b19549c98415201210ea865c2cd0c92441c9a650c194ce25d222cd393082a18448d9924b22ce11dc1ad834b0a723c642b184592556117285fd31920c9425609b9282a0c70b54887504f88c2116c1c483830a2540f658a8b2720ca2d62819d3391bed40be0bb8ff2a03f111c5108cc8a01719541668eb71dd93f5e97184cb22b9339608b8ce48dab4d1c160878f0daa3f5a800c5eb0be217dc0db4ff99f662c72397c72f094904c607181309fdf0fec6334fe98b1e485a5b2c3a716c9082e2c5820a899b129c2664f05804e3c12042c2cb01093ede1ee90629b5f19a46d741cb87b2072a11bc071046d))) (q (q (ReplayFast.packedGroup 6 0xb24017863d0f563f9c0a08c35165e328c988823f028a118c99c8d62828b21e461a89e50bf61a4c3618d17184e4ecc6c28d9d22de379471c81750ce5050601781290bf60b3431e86910ed6038c86c84bb02822d644d691b708c6119c68b8b4c828318f409485fb059a038c25d82c9005e050423193391ac625e20a0c63d005e0b340948f95037a17ec3d58fe7022e4c441688ca303ce09ac07184d5272a4364510841508ba345c0a08a13028a28042338285235505062fd86930d860b3441a87930282316c0398249045104a616680e321b212ec08b80e1059200bc0948a1b19662d7c61e8c0b02ee17fc31e8d630d26118c3618d171b3a325a094c2cd01c6436425d811701c20b24017812885df0b5431b87ab0cc23f9c2eb92d2825318dc1998d1708c60d8c177812916590bbe1778b57135646dc0bb877085df0b5431b85ff05dd0d8e6008bc913a22c6c0bb8362866718dc87f86910ce21eac34987bd1e663f9c361833318022f244e88b1b238a2fba199c22105aa4b649694221a75e408c59640e3859a288408b80e1059200bc20a845b01c611d411082250252089431b8b1b0e022d2a112ca1b16be302c64b863d0449088620a82cd1442116c07184750592064423180e1005e424499c82b901fa4eb46fb41298bfe18dc3d58fe7127a4b8449540e38caa0b345108feb0252105423080e10592038c15c826481c710541668a2108c2195424f916d025219247f58507065e4c0c9ca80e325424004053808d04410a1e05a808084eb26ac84889ac84430b2432a8653044109963248dca84430f4c132932d045104a620a8655093e0b34510846122da0b2416682e7082a195424f8a2108c20fa422d80e10ca604a41c1836d0b620acc1e9822102fe0a1a094c2cd082a0ccc0948655093e2884230832f07d2116c070864908b214d413a937f090d116632a82cd14423fac20a83330252127c230832f2606194c22c444d8e1a2dc422693108e1b1c343a8931718791c366058bc92352274235fd09122de2dca2e7c2d3268d116666e84ff25da4cb42894333882a195424f82cd144211848b68415059a2884230845b08b20e24199445985920b3407082b3082a195424f83b30206288422d8c73090d0bbe3d39310828b0b5416989c281c30b34070813f8c22105497184cb08f63902070c64f0caa0b341778459005e0b24070813f1616268458e8b11162a18dc6fd81770e220bdc12b8a30827f0b24166802f05de0384327865508b2229c0a28bf10bfe0b34327865508b200bc31b86930e1a1904362871705922f045f48177082a3f745b380fd032208646fb813f0b9e045c2318edd13ea12820a2c0e1028a2efc1fe8bc4828b193c07088a70bfe051434987091bd21afc5ee833d1a6a2f4a35fc5ff0c821c5c0bb905d1185051607886bf0c6e176c5f28c0304f605dc7ae83bd0289038632786550ca603822e7d1b71bb243b20b7cc17067a303a070c45902de228c31e872f01c2173c6fd87110f462d0459a83f916b11e8e8c692828b9f18f45a68b4505aa05dc941877f0e221c3c2e485cf0dfe3b347a48dd925a503862b387a3168e2d340708a368f4718f42fe8dfb0e221ef43d18b5524f62d623d1c1771b8e4a0c12b8a3e8e5f2c8459383f91a6a2c7a0b7c45902dd14b64ea846513b905be244826b0bfe18f40b788350a5905be457826b0bfe18f47ca87ab0c823d0c3978ecd1fce1c5c0768727224e182445482d50cbe40d42d2816e8e5f3e540de8b048e0337ec38888a311fe241c21988f48a5b3b84320871709a722bc9d6893312be10ce0bb928286c717fc6b142ef81ce2f0a14fc5f51aa50a1e74b85bd1d4908960788ee0820b17f42ff8a3681cf193c69a402f8c9e00bc69a8287099612ec16684330b1a0b24073810505de1cbc2a68363044a0a7c60a8bd913da05dc3804225982e08945ee429f8a9a0d8c8c189a4820b039c0178287099612ec16681050866163420a865526060b2497684d3053d11162c38c60853f0bbc4d2844518f218843d1870d053e24c2269c6490ca63f2c78483d584e63f7a14fc225236e2f72112c9b120c613c2073c2cd0caa2d9401782870996041430c8433082a0b243248653069e089428c85f507920f4c723808d01ce407c14f40e78bea105498183d510fa115407e80e6844b00bc1a786490caa0b345b2828709a6193c32982250d5d0a7e15c829e86671954324864f0ca60d3c3d7822507a5038616a9052805f00bc14384d5020a186420a82cd0592192432787b114424e54095845d1e9e0ccc95580e10a5a0a9c31682b88f6300bc14384cb09760b3408284330b1a105416486550c9e3b743d889c70c6227d630c8649241e45b4956901c8f63195476e82cd020a00bc20a93030ca62d943d884ff1a560f541ac808d07a5271e0c880fd057247dc4d28e4f1cb204dc71649a5938e275c4d289f7144627d21eac3d524f1288e1358a22978719543298b3f9f021fb41e94a238c06418c7d98bd901e2271a4d8cb0f20c62d02017c287099610cc01784868f7330842d28c228e5f27d4222cc63167e03c4222470196fe13c663a89f7230631921b1cb21161e2d0459f82d50f710a7e7848d52805f00bc166843301fa0a1c32a901f08c6041430c858d082a4c0c16486490c9e194c1b192a124f221f47848d5301ce18ac08b849b053e) (ReplayFast.packedGroup 6 0x1d1438b80e1217603cc13582d510922dfc81a811b0676005e05d801682e7282411089ff01c227420a2c6371356268430191af0c420b543d28ecf0e2e16dc81a40e3819a01d423d8473005e0b340ff80e311fa23cc48282d502321db4260860305aa1f3c5bf82250c423b3c0b9879b0dfe4b4c162826f048215c469b40e381c60884078821909c604644ae40e381c625948f1892081c744f44b7892b1eb609ac08c87431fce4b4a066c47308f60334483896701e244f44c140cd859a26b423d82cd08e600bc50088b1019a115c4e840cd81c2033411040e1a08e3d6a066d1272279005e160819d002d01d6239847b005e0b341648075115211cc59780cd2302309a066c47b187901d616482cd03fe23d449e88a90c6e43fc30189350fae24cc48d8119080e03c42148cd50e861d2c7668f3d1fce1b14379849709324c447ab8cc11aaa0b7c1dd8033016a01d2017c2cd059200bc07080cd099605140b284630c9e1954071893f0c6e43fc3388f33212205d20b2c6550c9e13aa0a2c0cd028a118c327865501c64b8c08b82cd005e059411f8225275a138c10c423f82ca0514231802f047d099645d88a309c6229a11fd101044b42444834165859a03843278655019a038c0a2847925c6288426582c9005e1054112823f0c3234147f582b901fa2884132939502ca0a842a082211c5d08fe07e82e705664a44713822192ca22e40788904828b193c32a8eaf0199038e2398fd71a25033616482cd01c200bc20a8655019a180430c82e701c6088413a863705ea05141b1823f085a49744d7442d95d6424211fc6370bf60b9c7e6823f27264ada1b1c5fb212211ac1b1823f05ae0b5457b4363a726268a0a2c27505920b3401780e1019a186407182210bf618040a2909116162be423182dd0cc2345c25d900a828b18dc20a8655028a49745b042f584ea0b24166802f01c2033430c80e3044218041b1827505920b3401780e1019a1864110861505e90d8e32a8637082a051492e8b6a84eb0b24166802f01c2033430c80e30442180413a8b59028a300a13ac0cd0c320b241668655082a00bc07080e304424a5c13a41458c7a09ac0a2842c86674b3c58e42758bf60b9c13a89ad047e2cba13ac333179609d45c043338bf60b9c11f89d3138609d631e925c847f45f41598d708443088450d8cb316be30f46058bbb02ee17fc11f422192ee4a4431b82e7044209d449e863722fa116213ac9ab22fa2cb2110c2b31add038e06686190c2a180407082c9059a00bc11080e321fe09d4199849f06c6113224fc9e308b3274442e89c0889b18dc2268467180d113666689d8866718dc32a86910f561c447f3833306c6198425d8cc9022e11349888c0708ce2f021b1c63725224a6c60343338c6e1a44388917d08664a4494d86be84eb18dc87f833304ea45f4948929b212109d64d5827508ce269a199cb2d2122119c591422185920b3401780e1019a180430a861901c608845ab82f596aa2c547cc8b008443033430c82c901c20b3401786010c2a038c31b92810442273441a8be88443033430c928105920384166802f0c0218540718637044220d45088a0d137618a44c64221819a186416480e1059a00bc300861501c632346448b9b0c5229e2071c0e316b2284c6018c8f250218f441a40e3844a43fc071863d12122c72071c0e313ca2cbc6688c2681c7038c4d6918b1401038e0bb8c070efe119c8bb40cd85920b3401780e3019a0882142c1e30c3d088611093ad0509088658e8b4d0c7a1c02066c0e30caa105406684a10976038416482cd005e088417a8463267225e42fd92df1ac50bd668b80e9120e0a16874892c847f18f4169877e844312ec50d8cb316be30f460581770bfe09ac31e8d63028b118c9278d1681c7033407082c9005e038c0a2893d044210544958aeb1209088631b8655082a128425d80e105920b34017836305aa08842e485ff1e922d5c69f89aa844318dc4bb86910ed646dc45c41458c6e195420a84a101c20b24166802f21fe19c4799814502eb08845e44145859a00bc07084bb028a24ac87f863705aa484445c90ff02ee16f417a4145a1fe18dc3388f33191a2d5c6009149142104a6799822081c718dc32a8415019a128425d802f0bf6180c34881450592038c0ba812908ce24ca0bac0e30592246c017817501d2345c231909082eb038c16488f504d618dc0178f42828b33648794129859224dc071c0e30caa105406684a1097600bc47982d50ec9038e32a8415019a128425d802f0eca44d416a80e30aba295a071c4150caa0334250802f097617ec31b86910f361d9430187c123160b5407193931241038e16a891c819b0b24166802f082a045c51080e30976436409485fb019a18dc348876b0f7a051417781752326118c89a845d1a2e2f3c1b6823f08ce153c5fe423f8a9e2faa0bad03d134246dc23184671a2e2c420a2c02f025217ec16482cd019a18dc07184bb21b21a443de8175028a40f4848846308ce345c591417593ba424423184671a2e27620a2c0cd025200bc31b860326920b2401780e1059a288407190d90252033425d81450bf618dc34887bd20d2180c20a845d1a2e46bc606846706da1ee20a2c637178a09ac41a9091236a307a0a0d06520624b82066c92d025217ec16680e309aa04ac066849b21b212ec510811701c2)) (q (ReplayFast.packedGroup 6 0x12ec9a39065135a04645a9427584da1ef43df86ff0df20a2436a828a84df181c169826d0ef209ec84086e90de61bac37a8fe70f4a1c448fe902d0a9e1b52132c0170c9e195403a8463093e038c13283250c0e09bc13a8b1d04d242049c9855b17ad09d627584bb05ae3d5483e87bd0dd6156c9c98f9b161909be07180170c9e1954166807508c6127c164816504ca0c94017865321fe09d407e826e864b302c58d91371f3605c437484ef1d9a49ba13ac607194e0b5c199917717f609a42038f9b21021ba4378854d0cda1c2427b9143085509be24f82650592059417382b11c4d09960718075093e005c0178ca7059a03a4689826521fe0b5c305827504de197c3af87bd0f861a4438b85c124d509be16b826f097641542dd907c84df118c32a864f09de09bc0b8877e84eb2c6c13a89d084df118c32a864f09de05c411fc5b3198d005e24f816501c601d401782cd0592005c11f80e91a2609ba11fc0750c9e195423184eb01c6059416482cd005e01d424f801715ee2dc45b4865516e6329c32984bb047e41a4226879b0dd64274192444d96e6180c7bc8a40864b12ec57b85ff0eb21a44248856f16dd08fe3de87bf0dd61d143ce827b04fe1bf42f081bd0a9a146c838833916da10ac2aa8b6727262d8a0a0c5c105e1005e653823f05aa128425d8141002e42fc4e08bab02321134970401785aa050426c80e91a26005a0a0caff133e0acc5834017802e03c42678ba1026e050200bc26b21fe0b544dc87fd0ff627044db860320ca101c07680f30f7a1efc3e187350dd61bfc3ac871704f212449419035064a005a250c2d50c9e19542318ca709de05c425080e91a2643fc47884cf13820cb430192650b661dfa267c0f1173204649bc44a185aa3fcc57f899f160e04647ab85fb0c061aec29b8ecd1fce197c6858571120508fe5d689c3161208fc08c826b20461ba47f3817f058508fe0748d13047d0bd613686eb0dfe09ec9a380e90232344c17a449f82ca0b246b344998b0e37ea226c7050e0e1c2c3e1916309250f3e12b90348677170483e432d85e6345437e42f5990e03c45a942ef85aa3fcc17987110e1e1af47668f55042b2d447ab89aa82e71704840416582e6038c03a8463005e0b3432a864f042a0bbc0b2832d09d612ec45d897112ce0bd4483432d859a4eb20b2c2cd005e01d40718173042a0bbc196822102ca12ec16a8f550f861c5c81a907d0b821d920b2c07508c60592196c17301c60b340178075042a118c32a864f24ce0b5419d82d520461ba43758ecd0e22198c81a85b7248d0bbe30c8463081a3e4c68980e901f6035422d84bb065a0f3c2ff90bf12de113445c811905dd11362c682bd12b10f3e16a833b920a228c15988fc865b241c2318d1301d2195432790230de21b0c45d89711eae05c427a421580ea118c16686550c9208547c98d13089a008407d4215805e0b34327865500ea118c27584bb02e6085448393ad117625c417a8966842b0b34327865500ea118c27584bb221205cc071856305aa0854116889f117e23448a48f4720ad08b616a825720a640d43938901043b3eec388421592c2414c4654173925a23cc07182cd0c9e05cc324865500ea118c88487d5089a051427584cf01fa194c19d8215043a126427a83cf02e2127c2ff8637065a08b43498f4314a6294438485e1274e10aa24fc5630b5d1266017817300ea118c7e086190932127c2fb8f1b08b9127e01781731f82126416484d105d2442430c82ab0ac6364a116c5ff0c6e4174196822c89331864324828f226111368848619081a3e4c6898d3b26aa116c5f1836b070a133c95085348677193c03a8655067617fc31b864f02e6442403a8463059a0b2432a84eb09ea1344267818d255e030c0658229037a09fc379844d065a1902226c61901fa15dc1548d3b10be4e2219dc46309d6133c2d6432d8b8616d471241758bea44720b9cc7f00ea118c32a864f02e6134408984ef266a340a0b9c17300ea118c0ba4173859a1954324865302e5038e32482c90676113419684a10c9e1954166802f00ea118c0718d1301d23e4c24c827b0dd21bcc7f387a509aa141c24f89e28a0f09ec37987a50de21b0c3748f3d0dfa27946178f57023205c427784bb0926175484044d597961bf45e444a184ce09a4135900d16c1127e6168c3d02324c44948920101f512662a6832d0caa0cec329939308821452196c4ff067601d42318d3b065a19546898f931ee6179c206939310fa035422d8459a55641ba22bc5871e85113616482cd0c92195403a84630676038c5968b2f089a156c9c98b1e889b0fc415e8b2081c734ec6898f93081a18440719108867701d4231833b02c910b608c80f118110d8e9769218867700bc16682c9097624d449988a91236101c08c84930eb63ccc8a488f485eb0464203922120450b7e08c84071e824d1a159c1190ed909d60788bee84df2bdc4d780f116cd099658e89d301e22fc211fcb09138603c45d14225985e2cbc6138d8501c105d632a864f09e9046e4ae80f111f901d6166811b09a201d432a86490c9e194c27a8173818e43220a2c21911e5046e03a816481c72f8c9aa845b06d60e1407d83ef01b214d2066c17125e101d626c802f059a11ec23c847300ea0334071814502e6180c310879b0f4a22c445788a70f8e1f1445582650dfe) (q (ReplayFast.packedGroup 6 0x4c407889db080e005c9d880cd04d618f43298141037a05e42a686230f361d1485d8339052a13fc4f0914f13bd05e628d90710a2a0ce44ef84f70c0a178a0a0c2c9059a04c407880172762033442489e4826305e407880170caa03a40989257019a01d42fd81f11de61e6c0a0823d173505063298131019a18f4017865501d2495c0f88f95037a08540bc85fb1de61e6c0788dc7028204646408605050a29da0f8c17901e2005c166865501d204c492b80cd00ea07c40de85a70de61bac3d28711044a08f421993ac847b005c4438a7903be3224114c6050aae187a112c0f11736291c10cc17720b907c6329813103e208562b2907083e305e407880e90262195492b81f10b0e29f42ab8c9083e3195492b80170b0e29f42c381f10e261e7430f8605192107c682e858702ee322a0efc56503e106867368e9903ba39fa0bcc0e9002e0b3432a817908c633cc0d08a1308ce28020d0c0e90caa118c67980cd005e0b3416a81a108ce1a0c4c581df097a27e20efc2d520ca41f43e1871703c640d20d0c603019a0b5400b82cd026209ac03a85fb1376203c4c681a10dfa15342ab81f11419068631e879b0f321bfc3488ecd0582197c2b88a0e82f30334135863d0bf6005c01782cd03fe05e40ef880b14260b543018b7f20c6334c76784c110921e6c3d286ff0d22122c38b82c1034215b481a8235017634da0efc2cd005e005c0668179026201d40bf88191386077c31186210a9a181450b81f18c92194c9768fcb09fe4a620efc2cd019a00bc00b817902fe18f42fd879b0f4a1a4438b9111059a005c164933882f309ac40388091406282c16a8b7f20c6334c25f84e302f21e6c3d280d1023e1bfc38b8fad05824d7481a417f897a418a0b2c5611319054698a82f2828318f46e38f950c82328c12481bd0d8a079c114807317e904c6074861b002e1954098846319e647da098c2cd02620544066826b0c7a01d4074802f0caa192445888a51156050445781650e4e13fc44f8ec90ac21e6c89c8745037a42ec19c829482cb101c2aa914f116d05063e4840d08764b6c835835b115a4a8478488b5028222da098c0e900ea033431e815101e200bc0b281770592005c16681910c361954324817f03be13fc15c8e59090e103496d8839220e04c47218dbd023201ac94f891283bf03a4358906b03470fe44aa417f96fe03a47ac87a50e2e0fe44ad906b09a5059632a86490fba250c48692db20d6103421d894106b64a847848947028225220a8c0cd002e00bc166896911660464271897881c7161c75a40cd805e195406680e901c633cc23a8165081a054421d41658c76248a0a8c91d0ab63ad42c68355123d038e01780e3162618ec00b8b15019a17ec0a886710f3a0ff41ff9013161e2c348a28b1682a30b340a840e3859a033401780e301e2272c31d89870aba3ad42c389ce828316248ce40e38592246c06682cd1392005c5f4817714a61574857905c819b0b34074865508c633cc00b80cd04322c42066c467139a03c458a4075859a01d4453865505920b3403a891b050203a400b8145124a33cc0bb846302fe442a03ac6070bf6005c01782cd059218f41368075019a4ec40a08373235e18849bd858d0f361e643a286f501c60a3407580f101de2c944198b21080e42ec8a28ce1063e13f4594414185920b3400b8075019a4ec4303937b01c603c459383ff163d038e16682c913c1033600b802f05920b3403a863d0c0e03a432a8165235e16340a0840d01c603320a0c281183e30744ec81410449059632a82c90bf6118c67981650f363af452d41658d22161c6114141a52612f415940e38c0e18843cd86ff0502038c0bf934681c7046449a40cd93b2341c4eb407584da181c0ff82d300ea3b1c777879b0f3242c437f86f50d523b0c1448fd9047a068c9bd81f080eb0b4c136863d0c0e03a42fd8017059a19540ff846319e601d437586ff0d223b0c9a380cd198e0bcc76887130e1e1e3c37c86a905123f6411e81a303e215cc336842301c6077c8c488fa81c700bc071811914ed038e166898a819b0b4c03a86ff268e186c09b844880eb0b4c136863d0c0e17ec37b87110f3640b4144828b05e2187c2a785c10f4e1b5200bc02f059a01d4071849f194e005c13280cd01d2344c87f80d30282118c16983330caa193c348816502e213bc25d833b20a9059630382d3047e49920a0c0e91a26034c0a0939d1401050665380e91a2643fc0a082d304da0bd407886f70e221e6c8168a7e82830b4c23186550c9e05044d68b53169a046416f934709761bfc277871122ad050630382d308c6136419986ff1d864d1c0a089a71352101c34882bf0ae6240a0a0c607023204dc9328dfd186e3b42069c0e91a260882066c01701c60994169826d0c9e195403a846302ca127c01782cd0282033413d86e90dd63b3437a8fe70e223b0c9a390e51952182c7f9928f1a1e4aec81a83e70482034a066cb5f16a226ac08c87510e0a1c1c36187c3042a03346874141802e038c132802f0c9e195403a8463194e127c16685fb04de0c940a0827502e2499c17742758c0e0b4c136846309de12ec83287bf0f861e7437c8717205a153c13a43338caa193c38887bd05e60334832414185a626b45a98119268e1c1c37f86410e220502192c60705a6331c30f81710f361e6427786ff1d9a) (ReplayFast.packedGroup 6 0x25dc03a8035125600d403a802f12de0334039811902ee01d40ef803580e603340b28017059a0b2432a864f02f200d407080e70252248432782c9059a005c0b280cd00e619540bc803501c2039c094817702324de44b3412982ee10b40788177032203f46fb80f102ee230c4938d35123a11942ac87532169039e03982cd0c9e19540b28179113e229c11688ba81c300bc16688b10c9e1954166816502f200bc4ae803500e600bc00b82cd02ca033416480f102ee193c32a8179032203f46fb80e701c21194700862b1c0625ac2ac88cc81c303c40bb8bd11fe6314201ac02f002e0b340b28073019a07fc4b4864f0caa05e449288b312be046420380f1085a452437486f11e7a3f9c3618709176a124c9708cc108560f7c1dc8035050e131c3b1868480e703340b28075002e00bc16682c90caa193c32980e1178a30a44ee8c33023205e460f8d35229203c420386e90de23cf43618709176a3304215839900e60ce41e8816e81c3038401782c91269038632a82c900ea03840948c2527260ffc60841298c9e195416482cd02ca03840bc893281c3005c16482cd019a193c0708129123608f469a852c847b0464216914909ba49443744129883e01d400b802f059a0b245e489e3023208f46bd81290eb5038616482cd019a246c88f80e083e33cdc7ad40cd859223d40b2801703e203320bcc17922cd07c60f888be845323dc47f846511f507c612b81f082f3103423b924b23662f8c0bc836b070a4aaa0f8c8f311fe24040bb82f70e1e3b3493d890682f31844206847702f105ce23b82bc82cb01d400b802f02e607c45ab8b5102ca12f45af416580ea05cc0f88b1b02ca00bc5a8811905922cb400b8b5702ee08a43b38d5684532c6c59682d516bd07c600b8075059a00bc0b981650592194c1148bc9185a04640f893af184a08f46bd875b1e661d1c6aa8f5b037a0854606423da51630f20f8c2c900ea05cc1148bc902ca00bc6168119002e30cc30a8c3d047a163460d81f120d508f61648bc90c7a17fc65186930f561c2c7438cd70af230e2114c165005e01d40b9896f1256046400b897702ee077e9bc898282f34d5422d417587fe23fa0b9c64f0ace194c2208b0482cb005c16688b30c9e0b3403a816502e6159c40a81de82e70b341ff88aa82cb0b3403a88b90c9e0b2430a8a4e8263181c840407582ea04c40b9826b0c7a01d400b802f20461ba479e8fe702ca05e41149015210217541bc81191e86327c24b8575196108a62ad817482f3408c37987a502f10596098807502e605d400b82cd0452059480a8a12845304c403a817320461bcc3d2817502f311ac8ed4175826205cc03a802f059a19540ba8179045208f49c988aa847b408c37587110de21b0c219883d18a219549c94229826201d40b9817920461bc43618175005e0b34114883d047908a603a813102ea05e4166917902e609bc81186f30f4a20144f489b703be27f4114898a847b45e481186eb0e2227e42198c8682f300bc16482cd02ea04c40b980750caa05e49c9892e82f345e481186e91fce3cf4135863d1e8630744ec811902f105d6098817304d601d400b802f059a0b2432a81ff02ea303c61489dd10e64e4c08c8c1f080e08f45bd9023085a1ba43788f3d1fce1b0c3848bb509260b0c0a1842b07be0b6c05a8aac847b0b2400b817310ea04c403a81df1862181413582c92102155c52f4175802e04c40b98075005e408c37987a502ea08f408c8c4f111e09bc5d281df193208a4540423d826201d40b990230de61e9400b82cd13d6203c13789bb03be2834114898c82eb04c403a817320461ba47f38017059a4b8411e8175142508f6098807502e6408c3748fe704d6173c00b802f189e223c1bc8ba52102077c87d4175826201d40b990230dd23f9c13592e10de21b0c79e863d002e19547a1814300e6315c9c9817507762ed46474175826201d40b990230dd23f9c9708017059a19549c984f10caa194c1a783d282e705d4098801702e600bc5f9863b00ea19549c98bd30ab60a440bfc5fb20e905d6098801702e600bc5f9863b059a273403a865317d244f45e781750aca2ff452b860505223dea0bac2910bf619c4799874704fe37a40de8ce682e700bc166813100ea05d411e817f08ce2f9c4e4863b02ee08fc5b3860704d2446c0b98f42847f08f4166817500ea04c40bf8467139208fc5f5860514a6155c12b9116847f05d403a8131002e08f40bf846710b2077c5e7417f859a44f44e4817702fd08f60ba813100ea0b248bc8bc0844b0c9c9554175859205d448d41f189fe432a0bac2cd114e04c403a817702ea05fe0bf82f7207e1c442eb904c82ff170c88041758caa11ac9c9891c82834adc5eb4131819a005c01782c900ea23cc47e88ff11ea046487686c30e2a10cc48340cd859a228a03ac075026200bc1668141019a046c4d44141826201d447d40cd802e04c447f80cd0c360b2483f88f502fe241a03ac6490caa0b24166802f002e03a403a81310322495c206843b25b641ac1ad8141050605d20a0d25716022bec1fc8afc826301d4074802f059a0b2432a864902620504206843b27264b6c1ad87db121605d620692a1201a3c2443e81751f2e02bc0b38371251905e616381f102f212520a0c2c90262050449941f18aea308a0bcc4bd184d0506164802f059a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4e23c8743967a0db47fd916a8e6f119c1fe8a6c8e6b245423389108d030d445258a8d0c7217ec320916f04d21bcc231868104f11cbe976871583a60742389c63d0c722962300c5f30c0221f2387c4071ed51bde31c926d08ce32c236acc9308ce32ba2ddcbaf08ce2e722a2c41710a114b616e89928a0f18dc31c8bb883a318547e941418282074226ac5bb045508fe0788f4a839f030c11741418a9a050427f8441261d050626a855b047e00340e784af0daa12442fd840d0282141c92e870f1206167459a450789222a846b98b7489ab156c36a8491039e19a426a8607235e118c2fd855b0daa12443d58ecd047e12bc2838903166a499c8f04507847e156c24886d524bd073e2ad854d047e1bdc26a81cf18ae0ff462441cf8ab6153411f86f70daa073c2838abf158e477c56241cf8ab612442a6823f001a1bdc2fd86d50f563f9c2a281cf17a62f348ef852c89ab156c26a470f892217ec3d5925d1d9a2c7c8a98b348e1b1c3455f8589158d1c362c5859118891c062cb88468def13fc34144cf88e60b4a11fc4ff047e1534519855b09224c3c0de800d0bf615745218a6b20f2462211fc23f0ab61574532423f899e08fc2ad86d5001a12442fd86910e222434939892f04a649ac4a644bf81fa002a11fc4cf08d21b542a6823f09aa1bdc5198e05097d1bde23484910bf63c0a26ac00d246512fe5a190710b0a192c328859306720b2c234849108c617ec32086710de61c1c3a3917101d2486c08b8db51582186c6259365097d08fe267800d0a9a28cc23485fb09aa06f411f86d58b0e163c563423f892208fc3208d1f1365135623484910bf62d0c83883390b0a190433886f30e8e13548b844cf899e06f4006855b0daa1bdc4818b350b16424237bc1bd001a418491944cf8a9a2d0c83885850ab60ce424884ce8dab2a848308a928d7f105428246b18c7a18e4559469586924e12349c0c50a4111162c684448cc7157433146858a9e19ca341c35527091a060de86608cff3d3c28192e48cf712cc3348f308acf21ec8b685668cef161c2c78aee8ce7161c2c68c768cdb18dc31c8cb6842318dc10844cd88f221ec26683aa8c67036c94a400d8aba003431946638a9e28f2330c5170a3617cc79445798aba153c2bc8a8686c716541b146338a9e23420e8c55b14d1003631984ff0c2e3dcc2a6836d208207440068fdf1b764482006c00d0a2d197e2ca85b28c6711042a687ed168518a62e180fa8c0303dc74545cfa1ce11d425485cf08b517569d4858b2051173e0b692388b930e1c14590408b87186497f45c1916a05dc4b945bba2fe08ba2dad2a1201916c62fa85b08b6711043f6851a8b6306b428a41518a0205422d7c0f11a9916b625386568af3119c53d4183a1b60fac29c412583060b2c25681250cee02549a84577882a35f229cc40f095214e22bac40d08ea10e221bc5f90c8e10da2b9c017046115c680484368adb11a447b41df8222077a2b3c4cb232108462c882108ac3169c6a490348aab105c282454598a60ff462245418b8216cc8e4453b897614ea29ec4731a7514ee257847309d514de1668535811e12e40aa453385ba3b347f3873709764d1c08b90da824719a40c5812285a7062c6db414182822dd40a08695177905060a082d3256e2e22283cac30952141a296c49117a22d8c586840f09524972283c49115262b0c207925c89fb1d5c24b418d815202bc0c644f189e20edc1da8dda89e33a9c1de8ddc8907120c0ab44ef9ebe4d4214dc1e90b360a6c3c38fe889430b342504121824208aa271c2531ad1115e134845689ab22ac07888f689a702bc66242f185e2079c1248fe089a3124475a44cf9a3217548d744c78b2e457a25fcbcf17a912862cb808f0461127e2338eb48927181467b44918c7218dc62e448b86b6406421d448784ae19ea241d2eb02b1119613480e9210111662e885d90cfd11362c68eb4889312a4686436187b20d821eac54f07a910ce2ca886a8837132c7f543d58c0a161c2cd8d68826309a409843d1859a023c2cb8232877712bc9c94381895e13aa19dc4fb09f90cce3028607149500162fa85eb0be217dc0028548864b09b41358b00863f06f43d740e581ca483217ac56906a2120c316864b0c9a34ca179c5e70bd2120c66f42efa50e10bc78542df8a0606a428a42dba18a12e432983d2858f16e42e28e9e858728b480184b103f10b0603690fc857f19a4277407b80f6002a159cf5f029d0a461008dd0851b005c119428b801a110212ec25d1fd9077e30c845d20de17bc2fb81de81030f5c1db84031fb60202144cec50875077e9148680801f18fc2fc841d083600b2006cd8b001e06a400685330a764d02006c1df001a0a220efcf6f03be362a144cd8b001e06a429e9340850f00c409e8ab6801f362c27f83930082362c1c381a91ee63dbc1ea8617050e480400742878bda3ff42a242859456094c530428386520d3c1d5427b9cca398c2938e5284eb129c3328eae84df19948c742658c0a35b211fc5ff01e2423211ec5690c6508b684883812269077e2b290de82f30fb41d5416f80de3bea0b2c0650e39054622c8ef8825311a42338ac481cf105422d40e19c16002a066ccb51b1101d67ba81e480e7059c1f58f650052427a01ad2a90be633c2017c11702a1005e1668075006a22e400b8075006a) (ReplayFast.packedGroup 6 0x293e1ff8587188929263038a4309164dec6384a43800a122c5278a491485293e2c68a2907f6292e248916e944b16245124a29966228a2524c58d07f21342514c48b1f4d2506245800512821244531858d1451291e3b68a8894870fec5c24a418c0e3d4c8e14a3f8c0a181c5d74a37838232f2515ca95146d11262248a8294533ad468d8a4908d6290a50ecb5d143a429451a45718b2a08ca245c4af2726122c23184af0b6e19a451482c91a4e17bc2b84a29891616dc3348463000a28a4081c1031a2d28a68dd8ca7145628a2479d13511ad122e2579393095e16dc51e859511e617bc2f6848b00b928f68dd80050cc528de5ae8eb482070dac0814a338b0e1634622846b18e128c62c3858d12ad28a651885fb0d22346c3de8a29172d28c668d8b929457329c2fd8a2b1a361a443de83fb14522e22515cd1b07f62e1a514c53b23c12896897879a9447487c3484a138bf61a44879863918f9109e2138a9b21e6284a510c46712f104866c98120943718642fc845d052600524d1c1fd134515f64d384450afa2e7c648923b14f9284e63283fb1899284623c82d294171b445544a03a72221f2342c68512991c363868469153528062b5851693fb19a42d644cd8cd213324fcc58723a927562c7858d155d23ae2c388ea893b12740e6428593aa0a124fbceb509260d0232ac6e10ca927d6037806b014a3caa32ac6550ca635641e949ed9ab2042411749eb80863bd427a49e992de0e6c4ac49e592ea25cc368891493ab095c4ea49d38b1e274a4f1c3490fb5277e2a98cac93bb2ff43688bfe93b72fac5f686d116cd275e20387908b773ad42dd8cf693ab094455e48ad81d20a22368cebd0da235823fdc3fd11590a263fd828893a709446b449d18b1e163451249ad890626b490d49cd8b1e488a4e4c01d0121245e6df8de70015242e485891687930f4c0228091079202a48a849c781c238224e1c493226a25f24e0d0f3194226de302897c936348c487145bb8c0a181c2dd49af9d6a11ac4bc49ad809226aa4d0c9a1117126ae2418095014e3d7a4d3c9a70b3a44aa4d4c63f2095003e00f802b00e2003c1d649a7a22632523bbc6370eed26962c78ae093474e0411549199d8224624d0c97702ee24f22d6c63f0b5917062e089388def18dc37b498d819a3b9a1c4c5eb0bee116c1c4846091e3191c31f8645002a4af44784987a5560dc44a1c94308b52586102836492a7110c8b68cca8a933c6c4288029240910fe21f8548916b072445a4555a24a15540164945a74e35dc71a4943815e3e3a4a0c3ff07f629c2493c4350ca21462484c90911a5246662383fd18a9245e4a083fd1289242e1ff83fb12a5242646788c9119a477c46b48f3895e3c4a478c3d307590b1e1638ebf0b7a3a7245dc5631fa122de2cb90c88a473ab474285231d650a9e0ea82a685d70c5c188907705d522ce23c8566915718fc2568d26915321f42da489f86b603e422446018ff20d5430047c78da2187a144d09b0ff20d5425a859325b60f4c023828926fe024405483b11e5d129620787c70652129236ac6050c061b52447c603120d221e0db84a090eb0f447f088739a3a07340d5914b2659217e2c68b9290bb4b8484a902290b3163c67b484989ee44fa423cb8308d62e3a41ec99b01e22b7241cc06f00d63c7219ec33d092120669368cf6902b426c1aa937f038a0a22407c06f00d608c2210c4210f211c562b28714901713e42d2923a900f161c8f848058c3615aa3fecf81140a08ca3fdc35508911fa631c91a28fbb161c67b47db8b2641b475c474185ba1d023e3c40f2166436a2dbc7c7122e1f1c00286071276187c3cc87a51d9a1c5c4c0915324d616dc89a47c7800a1f1c2c387d48faf161c89a47d5a26a24623e4d13517451f1e00287c58c72161c68d47c191f6119c47f47b98bf61ec62c3912e8f47144468e47939fea0f42071c63901c51e3e02f8f81201249023c3c6391a351de607c80f710f91dc668e92c90399054627f81508edb17fc9a2427588f609d2132c58704c91c4e05e87128cdf02f433745578b0e155a3b5c41119b918ce2b28b3c83a315940e8442f885e18ca179c56905e51a560148f0484ab191c12a44118a021a521a3c411068d1d9e324864522291d4e2ff8ef28e6f18e477f472f8ac63702396c2490e5902b631f80ac8e270f643f445578aae44d229cc63d1f2904a65648ac1025211ac56d4459926611a4497404d811a01341e94183800a3ad422c9206820714e41d580af0206060a35fc00519ed1a1623489668d0318fc76f86be8cc741cc75a454580520dbc2a245798b3a1e243de930b0b8d0c7e1b68615081a35e467f41d38d564dda0a0c18b09662aac06b935081cb194432285f9250e0392002c5790a9e1574002800d149600340028141228a243c006800507fa2452002c00502824e5c18f40058aba1c4c0024125814e0492002c141063e45142a6854f0aba1a142bc800d1ee617ec3d586d30cc607441b68b3d0e5e00142cc81d3003a009c16f86450a0a105439b8a7114522a2452b8edb1501198e2ae81410a9e1a146ba431f8a9a05042a7855d0d0a15e40068a8d0c72198c340831e8d0b161c546914514e515e62ae854f028215343a988d0863f181c0a0854d0af21d9c830831f0d091d9e2bc91ae8ecb12dc9c9475b82da0baa3abc12725c5)) (q (ReplayFast.packedGroup 6 0x8c22bec3fd195d15562aa82cb147a16547c082328aab28f42ca82c90a6728b411941bb84e206ea286c555005a17dc1b7846089df19141a5835b0a1a16d2232d1bb0cc5106e28a85ed0cad0cce2068cf324920cca1dfd2c500290dfe6898f93081a11cc199c36b0c510bae2b5915900924bd20a0c18b0966050427741dd8222129c20d40e38dfa44d43cd8a9b152a27544e886eb22924acc45040038006001424587d4810b161c3e44003a0e6000c303800514e633da001c0e3000a0ccc00185b705d60efc1bf81dd0b2a02142ec8433271e133c1a88a330c0e329c7bd41dd88c612dc30391bb03ba119467e41dd8c0e17ec7bc879b0f3a1bac8e181dd08d6237a1bfc0e30666000c2db800506fe165404285d908664e3c26783510fd9133e25b82950ef24c221dfc0030666181c00283bf08c6119468b43bf80063cb4071889f0d2a21f4207863f05d616dc16583330c0e001430d861d0f320dfc2ca8433052a4c3c1a8834b0ad600b41df83fd103214cc1ff8c48877f181c30a8d8d045609241df8c7517ba1d0463843bf8b1a35a48e983fb0b3a314a1bfd1bb14821ac47c442eb81c616dc267800283bb4d7c5714003866609a430380e305d616541bf85b7010a07747bc879b0bb219ec001829509ee13fc3a886070bf6119c90489d70fb9000e1bf86070ea20774233846906720dfc07185b705d6165404286071ef2176433d879b0ef61d643948135000a186c2be82151896317c5198c4f18860e6c2ce875f239a0efc905800319c515f607185b705d6165404285d90cf6077423389e483bb0bac0ee829509fe13dc00286070c3a1e8436f879b0ef60dfc2ca80e3059a329c3c384450afa269c0f3917b1ad11e1e00286070c3a1e6c2fd833304d20bac0ee829509ee1e4427f837f080e1e1c63586d118d11f7664d86d119311d4622292071ef5077619c837f05d616540028607194e1d4483892ed0b52075c3ee8445134e35a473881dd1d191f76303861d0f421b7c3cd874521761e1c6348d6118d51e1e30392768ea3165407185b7010a27122ecc5ed052a2714987437f85d6165407182cd0666181c00285fb095a22ac30f879b0f3a1bac37f85d90b6e41cc3c387dd108e408c074837f022e1d4433885870fd1211e5e7821513ba119c4ed481997c22f7436883ff17be08545e647dd8666001407182eb095a0b3445585950b6e1e1c83986070c3e1e6c37f907b01d20dfc08b87dd0ea23dec9bd87e98b1a31f23eed0731ef64dec3e4c58d17c11e1e166830b0efb356411945d981c612b431f85951e2616da175c3330c0e3e2c175861b06664ccc8dd86b122dd0bae07185b7031619a4165861b056a0baa283c46305a5127e1a88a1e889303c41eacf4d214218720d0c5d91d69038e071800507aa11240d08507091616dc002849f0b5a28bc57e8903000a16b43be8a8f260e2c223bec2c90b2a27f457f839b0f0e1df458147878b2a08541fd8afa8b5b03c40bf449f8a0e122c00285fb137e267c4da8985093e264c3388cf70382466224fc5b7059216544fe89b90736127c3be89bc893f165410a83fb136511261ea848b01c611245cd83fd1715122e2c3885e889311241ea800509162c045ae849e891703c48c1817f0c722ec2224c3d5136a0ff44dd43d581c600142fd86070c3e1e741ea844524da19c21eac0050c0e187c3cd86eb06664c4c2248333000a181c30f879b0dd64c4c3ce85fb07aa46c44c743d586660014303861f0f361bac98985b707aa19a43ce82690bf6473c245899b059216542d6935f140d122e002878687ab001430380e307aa111440c43d5800a181c30f879b0dd60ccc98983d50893161c2c689f287ab0ccc00286070c3e1e6c37593130f421b7c13483d5131227bc4f991cf1ac226644f88595042a0ffc4f343d586660014303861f0f361bac989879d0bf646c41fe8a0e8667240c2c380050c0e2d7467b41a1971616343e440e3908e0d4450f848b000a038c51183fd121d038e3038333108e0d4407184631a5e001430f879b0dd60f540d086070c3e1e6c37591c32376491467b43d58c0e0d442318d2f000a240c5a787dc8667038c231884706a2287c24580050666187c3cd8a29143a28d43758351000a11240d0c2950be646b2071c84706a2287c24580050c361fa42ca82950a3617cc2f685e7264e28ac0d082490c461e6c51f83d51282038c1fe8b92928325045c743d596060f544814a3f93ca28fc36883fd12a928fe1fe8956946f038c4814a2b89160014311879b145228745158a35948a1db45264a2b800a122c311879b145228745188acd11a528761fe8a348fd3001450e87e8943f15945a147e9a37617ec311879b143e1fa451b8aa70eda2a8a3f4ca8f0fd2240a50fca1f0fd2293250ec84706a2122c00286070c3a1e6c22486070c3a1e6c8dd8a1d145628dc470c3fd11c106861ca82b5034128762fd8a1d146e2ba43b68ad0943b2cec9a2890288931bac30391bb0bf628747cd8cf701d218ec31c8448945328ec5238a70944b03241194a238bf62e3c51f8bb1144a187a4a0c76d1761211e24580051486250442383fd0b1a44d45d949419486118c514848b128228cc00286070c3e1e6c37585fb1f3603a468b8a22928325042c6860707f612447bd4a438916290c5248b8f07fe2e0a524ca431452292452783ff1495) (ReplayFast.packedGroup 6 0x11a422440f99ee20c4a072c2cb13510256001809509fe0a542ca8215261e005c3fe40e3859a22aa04ac003012a127c0018095147a118c20681b8812b000c04a8059000a46ec0bf91bb0246188c3cd87450342109a044c58d15b1000e071805901fe039409282cd00060d4443284ce8007038c09282cd0b2a0164001861b02520a544fa85e70a0603e408881fd10fa0224118412981c604941668059000603941a9834513ea4a8414f846301fe001430d85a906820ae4151838e824b0394071876501fe051a087c1111aa5039607f80e300b2186c33580e5021e038c07284b7044628f2087c4b70b2a0b342b5841a81cb186c07f8059000a038c33580e5059a22ac09286230f361d1408741258c36317c5199134821f329c2ca8eb50ce61814087833922b1043e22290bb26f6163463540e5a37641cc75a861b0252303407286d509c503fe07184b301fe4e4c09280ff81c612cc02c80030c3603fc0cd846303760b347df8169068a0d4c950810f054718642ca838502420ae415182e505d106ee00291bb20e6270a0cdc0590006186c51e819b02d30a5428182b902d1066e0718a3d059a016430d80ff0966000c1a98fbf0726043e987887d261e179c2ca82b901f204840cd810f05d1020605c808081ff001483980ff24e21a142c381838c0633da07fc00301c6001430d84650b2a45642ca80ff059a12cc792929505d6120a07fc2cd0b2a12cc2b3887b115613a48ac80ff1a4205620bfd27108b21a148689272808b01144d140e3867a060c0718003000a17ec0dd83011a0239a40748ca702fe1a443cd91fa8603118c00287e50666191c25481f3194e33fc0749135135e0dfa0ddc0030c32038c206833d0306118c02c861b000a19cc302861f0f323b345198351124e17d428181d5057206ec15141838702038c180833d00b2186c00286230f3616a423a8a130ce6064415c851f1d62060c72c438181c60c040028e69194e1132180c33d000a0c04311879b1426161c90e8c7086030cf4002858d09a20e0418089c0870318dc4e0433d81c612bc9c9833d01c50dfe0bf8b34867b0dfc00143018c720fe465840f9857203e20ddc2d10375038e00180051462038a0c1c5a5218105a60ea861901f2066c0b482e881c7038c4fb85d10bb618e448190252101038e07184630ace0c02071c1831166038a0c1c1831d6a18ec31c8b4f2246481a180cca719ee180c3028a1716b616b464940e3a1e63ad42e885db0c722d7493680e3047e2862091ceb50ba2038a072c9a708d23162071c61d0f363284509833d24d90166001805901c6048c27f8a1f0aca0f3410a930f0ca219141a283510c2e13fc1658fbf253e4a8421780e524361a044d5412380b2048c1a88ded01c5097e2f987791d15048e0718059000a097c1c0824906021654169867b0bda048a1c0c0e304be1654165877c86030a7c36a8341070228c46b4429f800a41cc5188eb484bf038c02c8005237641cc50889f6828f41cc00291bb13ed03e62f985ed053d038e07c8059028e0d442098463143e038c00283010b2a0a5412f85f30a0610e42908f7c86030c043cd861f0dfa15f207cc14700b20d4450f800501f21e6c249c61f08c31bf44db441380b2051c00283510c461e6c07c8a3d07ab165414a825f0a063df42908d0081f301640a383510602165416480f904550c0683985fb0601051e02c8095028d0e3e75983818b3e166c4c0414781c60e0437b8005028d0e0607180050cc611145be83d523021fec87b436f8b3e2862180d1bb0d210a760029073028d06ee33985870b1a360463e40e380b20eec071809500b1038e00280e30b2a0b244fe8ca7028f28c44e140e3a0e646ec00280e3092625f2091c295071e4c3a07cc2950a0607f204ac633079a3ff202cc05908c6025416991f5096e40246794095824603e430d80948207161c91340f98246016423180030c3603e40a387e51e02040c0dd41f3881a0d2c2e1823283771864206907703e648e426b81111fe20a7427f81bb06de249c1ad802c853b15ac1b8834b0cc108ce1ad834b1151051e07c8123095e19a402c84631d9607cc1c08d7f09e9048e0918147096e0164111c7ed10c1051e091805908c6000c30d840d028e06e627f87ed124d051e20683330ad61944330851525ee0d6c2e18a02824b1fb429e412380b2001430d812301f21654164823300b2001430d91f724e21a143348587259a3ce48ac4123a3ee118c0918daf05a212ec83e868481f301643868005226a1a1202cc5550c36016404ac59522b2097c03040598c3606e42da85550006016409280c51b22025407c9092824b41dc0f98125028e3dfc20992e720a23c2430c8d52828f12dc9a8818704c5049625b82cb060a4d440ac80f71ebd0166765889f06020d2c8ac82231d9607cc0928301081e0d2c34a889f10fa12dc21a8953066e280430b91590c964b6c31f8f0105960164277814709360c4414e846089df4d446bf8cc88603227c950867e80b31a5444f887d081e18fc25b830506024d442778a01086a185c0dd929f00b2254c286849b066d16d630d8a3d037216548ac8f250b6a242a1eac44507aa2df22dac595059612cc0c5867b13fa09540c080151f2248da2bec6050afa31e20dcc555037213fc51e825f00c20a520dcc5550c3628f42ca82c904be45642b58b2b0372))) (q (q (ReplayFast.packedGroup 6 0xef492987b2852b015473d40c18182374a11ac3d71cf908c622a8e3e825b04b4726400f801e069e0648e75200e069a0c4c189080505e60bc868883131cf40bccfc7039502de39281ca801f02dc00741578b8a3a0a05bce8109be086a007ce8102ae39ec0608dd30436018c02a83db030a02cc054800f00761ce420183b3076e0ef41188e7c801f06241ed8185019239d411a8e73001e1cf439d8fc70d0e02dc9908e7c816f05e405b8f9f1ccd05e61d983bd02f20ca473c400f830a02cc05484030b8a0ecc1db8e83001e39f2132c1791d09003e80b817921c214bc0074231a3ca39e20abc157019239d20abc5bd0b8a3a140ab8e828437031c72841cd834e39d20c2c1851d0603242e28e74830b061405487a90313062474241a78b7a3a120c4c0c90b7a39d20c2c3731cf60dd43f68e7882af02a43d4412792be05dc45740d78b523aca043c2210e4e0994814406d8bda16540368513069e3e043248e49034e08ba036c6470b2a01b4043851104360f4a043c6490be217b42f285ef0b2a19141a787fc80db17b47f186490056165403682311aa2281418a406d8c8e165428883d30bda3f8c043805680570b34047802b1a8214d406b806d1dc6038c1c792cb015e23c2036c02b1a820b3429a80d700da12849be8d6480db049c321802b1a820b3429a80d700da023c0ab82a50692361c279901d1f06356a0abc02b1a820b3429a80d705d60f440ab82cd005614d40938643093a06da093c64300563504166853501ae01b42f485eb0bce3f8c093876b052a18941a785050ad5055e8028f5e824f21cc2f38fe300563504166853501ae12840e187708057049c0158029003e1dc2093c08f0b2a3ef409384b923e6055c175908510e9055e0c48185059a165458c89a909ce40dc15290a8824f0bac346808f024e19ac77192d511e1049e0e682f1082212e47e1815705d61a341d8909f024d0bc617587a30f25055e17582a50f25049e175808f09720b34093841d206e055c0b080d90c2234740ca85f90a1e0f42175c2f10f46116425c808f07a210bc39a8d41059a14d406b808f097216541754735859a165418185ef0bca17b42f88767021a1914013929502ad0bc622c808f0b2a4bb41788f7c88b301c40e642f188220b3422c86ab1a82035c29a402f805e03a481186e90dd63f9c38882f10f6900be25c808f059a35040ab8171005d1ca625a88148e1b07046cf46d58c6e4692322c5190c8a17e2070c0e1138d1b4600e88548d6321f49c24681803e3e0402d80a91ee223c233fc61b13c60252307c60f23ad19ce2c7922a8cc319048cb8cf68caf06f43ed46298c1e4082313c1911bed176620684770c22472c930834b130e35e22a1c2dd0a85082e127820a8bab094410545cf8aba274a1fac00522690b3e2c38005244d082e0e0820b07ea4aca00cc019271905360a682ce8b931c5c379870710b90a960e281c300590846451890711b2084447c41238bce17d409182a48b8749e408a45b5818645fa2d9c05500d20f747e443af8c960eba2d6c64b160913562d6900909aa19442d9415582b2055406b803e88bf117422f84151e2d16b632985b2825304a47e5457d8c9e192c1309005215115862b1930e89af00140c1442184ae1582179c59322190b9633484d683f3161c0fc857a857f23b40f4892a80b3118c15f87c108c60afc210873505e6114c00686fd0f361bac30d805926664acc172405988c60afc210873505e6114c00691f50b2a0b9480a927f01d206f402c82150682155c6a090248843118c15f84150c7e1f0421081bd0c0e462437987a50adb001430f44218502181c8fa861b000a02542c9834f228a0ad43e08519068209a427b85e70c3e4c9c3cd86070bf6114c0e486d11cf23514210896288a7232c23388ce857f132c25382be889f114c22781ae87c71a9c39283e30acf4e7c7f6455584a2095c46e452192f225cc82989368a3f22d445244ef80be031c72f44e99ab2289402f44e38c96189c28d44d78b263b5226acd592482017a269d12d1c3d13467c0803f1e1e49f2267c64f0c9a02840ab815b2675131e1aa8eb88007426c00144a58c9a3732251c00d0ebd127e9d6859f0e4d113622684451f410c46168801483eb245c6cb837703e90c3e187831088cb17cc2f68501021d1166976802d038a1daa087c6192542043c016435b8b2a07141ad9158889b165428181c30a3111162f991071d89073e0e784d487973e041e544398c7e12ac263437f8c320dfa217c355099d109e916878a883717ec311879b0dd61d143488a9b152a175489d409788e60af203dc8ed12b203f4110809700f622e2209ccbb15ea32e427c873687f3103c31f91a7238d0f362c78dff24550e3e25c859309450e162fe85ff166d0e061a4835925410c3e853830e81c3002c07082071c310dfe13992fc869b044c0b092fb1a090cf61b583468667192c329831683f30e640fc43018b3e1dda101c0cd1bc23a541018ea080df01bc035822e85e728844b342eba52a0f4a174c5e50cad0b9696189248547408c6d9931082a741248698152853f059c26941b9869a06e2111cd1b174506ee4cd844915b906e616486691dae3e82022c045222906ce31b8670834315b447d419b895212920bfc2f305e905a620685ce828f161c966412987261722092c1350289048e0d982aa81ff) (ReplayFast.packedGroup 6 0x2f401c908a813b024c03e80710002026e0b380b08127023c01d8e7906ea0f640078e51017a0ecc74084df031101f6047803b1cf20dd41ec800f1ca202f41d980c31c220fac1d28e8100fa137c0be8403026a04dc39c8e4d07c6450471f408f807639e401880c31c22023c22184471cf638fc1ec83750f76024678690b0811f003c72880bd1d02137c03e817d026a28b203ec6c700c300ec73c80310e4a1a9c0e581391cf5003e007803b1cf2030c70880611cf6004c05c83bd03960f641ba813502763f1c726873d020e063a030c001025a00c201dc21b0063030c01d8dd3007a01f40188e7907820e1c0304031811e04d40188e4d01863844068803b1ba639fc33c8090811f00ec6e9803d011e3a040188e4d1cfe030c708800101260f0473c837d09b6109423680c31c2203443a7869f0f2a04dc048407d8076374c01e8e7f018638440008e7b0136024c1d983c100fa39e204dc08f1d0239fc73d80c31c2200c472680d10076374c09a8185049639e2047c09b0076374c1e08e79076639fc0618e11011e01f473d40918e663942047c09b0076374c048808d07820f14197808f0a360e3442585310399023e04d803b1ba6024404780011eda1dd40ab8e748123030c7088e7f0076374c04d83c11cf2109401c837d076600c472680d1000200f404881350f2a1a9435983428137026c00f920e8137026c73c83eb018638440188e4d01a200ec6e98e7f0002024c09a87950d3a028c1d68489023d026e01d824b1ba501f603e931c806300c4740809b026a04f204dce7f0076374c0188e8107d6126c08e8e790186384404d8e3f019e1e5434e872526464ee473d409b80623a0424d8f7e81031c7c39e8712806300ec6e98e7f0732030c70884db013602040a48e51013e02f40be86cb0d8e3ed439190b11c7e058c04e8e79078208d41d583e9052a00c204ec0bd09b605f436587230d421b1c038839901863844000837d0f2a002401880b08103026c01d8dd3007a39fc26d84bb0186384451683c1078639e4722842513f613b467c84eb0cca02044ec89ff131638fc12b855d02ca39d4741884b1cf5026e01d8dd31cfe136c1ed80c31c2204d451683b3078239e401c842506fa026c201873d0e3e0d0a04dce7f0076374c09a8399145a0f0473c837d0186384401c83b32006136c1ed8117013a026c05e80bf1ca239d404082171eda38fc7398e67033a0c1c3b984fc813f13740618e1106320ca41978e791cf610941bb809e8077030c70880c100763942060c0c1020239e41f480c31c22004c1de813502763934040817b1c7d030673d80c1008739fc0618e110002016c0218e7919fe4d8a060c373018105968588f0d2649030673d8e7f0186384400980b9026a04ec72680811c7e05940bc8e8109b603020bcc49b07d63c1a0b2c0c31c2213640608e81027b126c7d580290dad030606783d907c609740d387390e9a100c238854f07e102060ad931f1dfa3bdc06e935719f101fe0618e11007704f400940318ec61c941ed84db1cfa0fa41f68e7b1d0a16e49de85250b3e0d8423885a10c3e130c19181651e75004e009807f009e030c708803b019e38fc0688e4d02c600c400085471d06016c77a83730722394473f84e10b7217147428e75046e39f4040826280ff0004733807f03fe081c060407f8186384401880130086000402d8ef50722394473f84e10d9100ee0098001277600ea030c329215a3ba201dc013007639fc030823501863844018807f076605e407a86a50d6e4cdc74084db08d905e60308013065201fc1d98043083e0d741c98e830b72099203fce7b07b2004c01d8e7f00c208d405c80c31c2200c4000807f0d1e1ad4201871309b639441958e8080c3004c000817906e601820bcc013018638440188e7d00022adc9dd8e7a80771b84009ce7900260dd41be8e7b058239fa009ce79018638440098e7f00760b0473d403b82f21eca009c7b30d121a8405c84250f2a004c01d42c18172030c70880310716112c71f8139019e1aa4343869f0f6601fc07a8e790766107c021879e8273030c708844b0271092e125800100920f041948e7f00e22cac1608e8109b60f6c0c08e81018638442448577206e0c1c43e85c31c7d0b061e0933684970f0402483291a960e44485421b8722086a11ac37304370004030417b8186384400090b10d520b043438d231ca102ee05d817a834f033c8438fec830b4c949128794827342c471f412d8716017a080c0012775036e1d983c1046a100a06cc17d0d8e1c943538566818700047dc40c184c639d205bcf811ba502ce07e80fb01b610d2041ca2d116e400a040c1ff010101f605b871a80770ef460940338002271473c844b072a3c7c8638e7b1f02399c73a8dd3040e14fa007cd591ba5000606081a71d02031c72884df07b60614059806300fa100c39d87390e7e1a1c34b800f0cde01fc00080330076399c0848e750496020a007c0c31c22031c728800f014e04d409c812c80fb0ef403e8e788187069c74080c71ca2137c1ed8185016600c409e82f11cf201f4929807e80fb003c05483b3076e01f473e400f89120c541a48e4d001e374c09c821a801f069c00784890692436c7268315026a030c72881371c2203640804349862a04d400780a727290c5610d81a71d020f6c05984df098a1b34367817c85e3)) (q (ReplayFast.packedGroup 6 0x79c1d58031094a16ac019939325d202cc01b80cd044238ca019c04100ae02a42d581090d560a2c01884a51ab20e2c23a92e901fa00cc01bc005010e38c2019c97b019a148a018cd590b6e004e4bd800109e229d40e48b94801f00a4010828b0082001c007861902224a841558d5902120ae401381fd05f23ea45bc400f856a001e23e830d1e2a18443338007001e4cc408882ae801f001c884861108fa0c34325800f20de117c0d88512801f11f48848f150c220bd4186864b000e00fc3278667267e35640508009037a010402b80a5014e21f408a839700660a3c1a78f4f194e0e148dd86711e6624242aa82110a72051413f40098a3614541a981b1014a21f2003c47d061a1934308800f000e039c6648997001e0c343268007082a184423e80e71992037405683690c863c541478f4f0a060022003c00f061a193c32586110cce11f478a800705a2004c22d93351df2106428a851300660d4c1578fff0555004e0098451061a190c308847d1e2a044414785f91ee6140c23e8f15061a0da4308864300133f7c98284e2800f00c41868667000e00248848191001e0db423e830d0cce442472e852080630c34333847d0c96003c78a82e705263be401b4007800e003c186864f0c9a192c333910908fa004c8f68031006f0e1c28940318be63be4281878b1efe196a009c30d0cce11f41578f148013003c186864f0c9a192c333847d1e2a442400480070026144c2f98ef90a063dfc32d80308027001c0de861105ea0414186866708fa329c325800f2212193c3268339069e143c009845b080a106401989ad13a203a43388f330e8e09fc2158b36806720e41b1401386d20c3432786430c96199c308847d1e2a11440094007801e0c34325866708fa3c54884851b000e3adc1a985f300630abc8f6878a80130c343338ca706da442430882f50062184417a8105001e11f478a830d0cce0b9c1498faf08b63be420c8363001100c62d49399032203f4730849f1bf1003e0078041061a003c32586430c9e113c0e381fd13d9004e1a9850f0bf206b4157801190724a82007c30d0c960e1c28d4009917a35cc46240078a063ada000c0070202000473f8007001e39f40618e111cf200e418e837d076a109419f87210d5a00241c68e83000a11ba004c0c31c2239e40078e7d076a000473f842506fa00241e58c3e801300040618cfe8003001c000812c800f001c0048e51026a004c3998dd2800f001c0048e511dee0024728800702ba39ec0078e7d0002351c26c80111ba602e41db8eeb06e60dec02180331d0500465168083078e0b0a003ce7b001e39f419083dd1c7e00c41b390831cf6003c73e832107ba38fc003803106ce004435490ab074613e47db932106e6030c70880cf00aa01a40008d431a8a3a14292856f03de399c01b8659033e00ec15d8e4c8077003c73e80091ca242ac7db848906e60004975801b00b500460088e3e8063030c0488e10800f38fc1d980c31c22033c0078e7d1cf60c8402a80091ca201a400083b7076a374c73c80491e72364479081351c9a00c405f8e7507ee085c10f8e7f1ce6399c003819d0f5900c60618e11019e39ec0048e51001e39f400886a91f6a3e942d9811f091a3a040b08b9107e63a1411d82411cea085c7394011818642c4708400980e2002426f80bd001e39f41ef80c31c220dcc0088e7b006239e401c831d076a100c39e838b0e3e4c6c73f403180220e1c73d401186e601fc6e9800909be02f40078e7d00020c840088e79072239fc1b0872b1f8e1a5c39e803d0f1900460078e7d0642002426f80bd07be0ed4201873d1f8e0d82004c00f1cfa0f5c004807f0076374a004c0c31c223a040048e85000201f473b80bd00a20184121816f02ce393409b80d102d638fc0188e7f00fe138433c8dd301b239e40088e7a80a33a0402a8e7b00a208c2030ce8100123a141f980311cfe030c708800100fe374c0358061026e026c7264061801e39f4034871d0d8e1e32004c0610076002473c807d1cee091c0188e7f002239ec02a800f1cfa01a400080bd09c21a6c3cb86b5007b04d406d8b2a80230e1c7c04009806239fc0078e7d01863844212801100a2002471f803d1ba600ec1da800f1cfa0c740618e1100720cfc38d87210e321a8c1d080f5091204d409b91411c9900f61dc87b68023003c73e806900fa39dc12380c31c22004401d8dd3016a0ee49b49042802300c473f807d1cee02f40078e7d00d2091c18e80c31c22109401c8fc920862e9c350871f1fb21b1c19f83b30772374c01e8a2d25f204d40ff80bb0f2a39d40088d83021639ca03ec07f1ba600c473f8e81001e39f40618e1100fa39ec0498e79076a0204047409380023a0403f8dd300d6211474285b91d060e4c038408f876a4c7203ec00100d605b41f780b080633a04018807180fe02da018c4431cf6003c73e80c31c220dcc2239321012238fa007c00f1ca200c4030c07f1ba500c6047800f1ca200c474084df07b602f41d980610e72100c01dc3731f0100c601d8e7b088600c201dc00f1ca2023c1d980c31c2200ec73c809d1c9a019404f80a3012601f40388001016205b473b8243047239d410b89c903f5028e0618e11001e394404e8e4d00ca024c03e808f076600ec73c80710002347404f80b102da39dc7808242813f0dd41ec831b00aa) (ReplayFast.packedGroup 6 0x20c93f88c28203235407a8083020a06f408088c90b1a32f2080c8d501ea020c083879b0dd60402083c6210c46181c00688c0820b02542638db1006a11d42b5410190760d547228475213103d646a845301ea232404a81bd0b1a235465e808281eb235c2c988d508a6233c1ff88c7228a0d3c4689105097a233425589b111a503be0f88f9a81d7056c5c840398c1600e2073c129042903861a8844c81bb057c1a640db8b22461a06cc4ff0ac103463fc8728819f0cbc1f4909f0edd033630a850c8187161c2bc40c186a207ca05ec53d02d102ee2c78cc2817321848fb40b788ea0c7a05ad24b0c9a459a058c5fb0cc102b62ff8da7038244a2052c00d0df9028e2068d1308e63e4c6d78f1908b5028613491531a1e3e3479383e7207101e612b80928053161c7c4400f805202845ab80a3164e01e454c8903124a36845808325001e2d62014c079153228ec4818b550aa624942d1877b0051028e54c8a3b1206028c5aa855305362492051ca3b01422d5c051855f000e2cca051c903153201e451d80a116ae158c176826104a218e46b583cc80f301e448140a19532240c2c583f516b101e62ce8b5880ef0e6c2c4811920461bbc37486f10dca3cf47f386c31da6125464f81430bba102420581eb03da01e403b857b07ce3e7204fc3890ad501d612881c100ea473a048c2b9054d023e2ff8082810f33c404a4083810e026c4828083011e0242041c09b120a021c1d98355010623dc1ff853d11fd026e043817f02e6026a04ec2571b85021e04e8007117e021c47c858d120e18dc8778904813b021c04dc8f907f623da043c09b000e021a04dc0870136118c11484b109dd026e043809b11ee001e2b480068137021c7448175120e240c2ce85930c6e12c423d91090a9a158c2d488bf1b2a0f3404d9154810f0ecc47d89070c6e2414301808311ee021c8a3879b0932240a04dc01711b1024e320871705ee05c472f409191f20ff447f408f91f216341dd88f7045a241a043c463057a0682041c8f90b2645141a78901011e020c4d8890281071f3c3e8861b06e623e48a2890101061814047861d0f361dec25a84b9095623f43a288fb1eb642ec45180ef01d617ec31d840706761e4448180871a220e7c0d28634811f451448086050106187c3d2871708c6210c3e084b1120e441425d8cf909da22fc47a817120b9020e2ad854f11ee4514480408193d225fa03fc04b0e9101f691a851480e318248e8406b8b2219c2030c959269622e202ccad50b4a2b4a02bc61925a1003e6c785cb001d015634183550ff2097a029c221097d00060e4800080a31504196404f8c0a1f1c294403d801a00f2024c44109d1010e8478b050e5e013c3cf4041a11e0e0c397403d89461bf43d287171b5100ee2ff82448073093c16b91d0806f161c2c78ae880531e24339400f8b1607a4136854280133dcc014803706a63bd41c88387001e001c0d880c9056a0ae430c803b0012192c328865313d60c4c7c2845e806f00a400382b9001e146c32893930f5e411497c8007012a287c4bd86530c96145c28184f7005231ec01b80571f72006c87f8039060a07ec909803d0906033433a87ab08261b9476686090cba12ec95183990af625fa01ec22102e203849948a9d15be267455a8335085a2b9a01cc2b502b20884131831303fa0b8c070812b0b5203346f7899c806f140c28080950152032406381fb07564be40aa80fd044225140708ad68053003c01480370a2e287c86740378052356400787af012a001c1a9839103620324063803321ae00dc3258651066613d41428e6b1d1e25846eb40378a2a41c416f846503ad00ce00b85708053356400787af012a001c0e88029036241141318e6f11a900a64bd80a9019216ac737803714ea0e1c8b684f0801f003c0208057014a21f401c85130ca24e4c325836303ee1ac48dd828b03a202a42d586ab02123564003803d006613d40148605058e1bdc7bd8452806700f4007804100ae029443e80390a2619449c9836303ee1ac48dd828b03a202a42d586ab021235640038463071611e46b2804300530d94101802907fa00ca021c605000a010c00285130ca619440ac849f1c6e149c70b40439b32328201ec00f0082015c052887d0072144c32893930ca6192c1b186b10516074405485ab0d5604246ac81bd000e25ec01e8463000a19b40aa841a807b13d40244039801e010402b80a510fa0d8c05480a70d5604246ac828b03a2001c1b98387069e0d441a28fdf072206ac94a80510d160a0c01c897b000a010c15987271c761c9c71e8e1d1c46014c70b4039a376015c34580a7014a35646e48037056a49e47af90730072181435f4039829e033411080391bde00f2028c0070082015c052800f05720d4494a8fdf035606641c380a90d5604246ac828b03a21a2c141803712f601540068e5b1c62377c7258e930f0a3a6a007c28b03a20104003800f070e0e4401d805100b2015c15b868b006d01660208387072200ec02ac5b712f50146020800f070e0e4401d800700ae042435582b51ee204ba024c341058d010e02c82c6807b154c4c8403b8042009c0ef403984f63aec71e82871bc100de0008eab0a4500ce4ef8a8a8063167c2ce8a8c8053154c53a400f8516003c1bf802903a201040038d5900ae042435580a916f2005c2ca822f0d5e)))) (q (q (q (ReplayFast.packedGroup 6 0x10348b4861902a2027c2188d2703aa0bfc155409f808a02342ca802d805a4562046c441008b0044037900d081a45a430c8d0106a237b402282a9017a048a022c3511bda3404421801100de40342818595002e0112012c01100de40342818595002e02344218d0106a237b40128008811b0044037900d0a02140c2069169005a00641ad810e80df191c9c985ed220e0172016c011081a11dc016835506960d4403786430bda18fc0da8dad237a005450d82931ec501be2ca802d08ee004400b840d201a45a4287880f018100b623b80110c32005c20691b323961bec67f86510c9a191c316900d0da200962858044802317d4139806f220e00448e5847701f633fa008c06f0bea165428c80250a2615340de80110a7a099c206802d096e3a2c05c80e91232188c3cd86eb04fa020a016c06f0bea165428c80250a26441c2a681bd002214f4139826701f633fc23189190c461e6c375814e804b17d4883806f04e634046f680fa802301bc1398271002212d42cb91eb004a425c01680fb065e13ca008c06f002209cc13885f5081a12d42cb91eb004a425c01680fb066e14dc1d3815680df09cc2f88f730465009600b840d0b2e02341ab804b2229004600885f5220d004613985f1004a0044119853c8023165403785f1002221ac0c8406f8bea165401282730be208cc28c801700221c0421985b504e200b497b8d4f1f46032c2728153019a027a012c0110be2005c05580250b2a10cc853806e804b17c400b8011095e349a008c017081a192c01284730a7a19a42738ff1064e0042012c64b002e0094950806f06160572012c64d0c9617c400b80250606037419e9001039d037632692db0c9a192c2f880250606186400b840d029606dc117402584e200940ad864b04e617d42f880170322058c06e814b022a044c0b0815f054203346c540dd8c9a06440ad864b002e10341a3833102b203747908115832a04520b1c64d04e2064432585f10c32005c206816282b709cc1388017061205740ad802c82c74454443852b01d60cc40ac415d90ca064a0adc02504e617c4119864d061246cc15c4159a50a4a348f4415784e60bec9468f5e80b73e04512805a82a7044c14c828f061d053e13c8082812300b443280fa804f044413980270c32024208ad001045d037e2b28742818f31ec0158af0814f070492a40758c2a1512005c00b01e9006e0b18152801705647ea814f001611046ac8deb0066199c308862d1ea2006c05380b300ea0f8408a407581d2184406393a900ea020a063c41902ae33fa053c5f701be4e1c0ae8850803703a433386110c5a006c9d48083016601d62a6826b00e9006e2068cff08ba089422d400b9ea20764308814f1ea2002c0ad81530fda3e0402f805d014e031c00d8851082a132401c81f50a3d058e1b580fd06e24aac206894282bb4a9408a400b8fda056c0054153827e03f2005cdeb1f0240242208e0f0016054c1038e0682b7017c02e80a92749055e2848436829f05640ab8fd5029e0b4c4b981a3128d053e7ea86670596053c2f7835e82b3199c6d641579faa14740ac8157029f0b2c333835f097218fc0a741599faa199c16585ef06be055e169890a82a7002c70a853f1c25053e82d8f510d0217941658549002a0bf40a992be8293408c492414584a2095c55d413f881a35e209ec8a111ba05dc4734127824e24ca09dc213201233fa09cc5a7124903ae0758149031902ce0478925016604961ff80388167001c09b408f826e023c2b49109026d023e09b8665027624a40598593024a039448d808f01c6236a047c92d0b3a023a092c0b3027e04da047c08f125a18dc09c89cc816704ec2588137027a0494240803586aa0a2401a804b0165049609e88a70106248c4948039011e24b431b8921024a101c2c386710b5e1d1c1be92f2827b04ec494808f125a18dc09c802b11b616741e680f4827700e41fd891e827303d409b855f000e00e209bc92d1256047c494412f8bae04b6006861e82571e742b6411f8f72180c0029132816702cc21e403980722522085c1c10a7100ee2c7803a818717fc1f285390c8209240de870725ae08aa01cc0f50186237c096810b121a047c49780391299047e08f854d018604ac46f411f8216243409680f50186237c33987890dd6470c041410b825a042c08f80f50186237c2a68fcf125e020c105891c821703d406188df04a2047c248810b128e158c6d0892f04c235ac4e6410b8186237c07a86730f121dec2d1891c8187161c08f812f0cce0b24041810b055a3f3c6d0854d123a25344a386090ea6030a085c10b025b16744a6410b825a042c4a6412d921a020c07a811f0f7a1efc37587311ac2251c09680d882172434085891c825f197c2a680f5125e095c2c3811f0922158c4a3859b0b8e1e248d08082825b06f42d3891c8257162c07a811f09223f3c041803b1219047e4a58491023e2532094c0350129047e2c384d6823b095c167410b85ba480a050c6370d221ef433886f90daa096c0504107a49619340da40f581ea041c1dd8473057a231c1fd88c8820f042c46a8005020e23ca085c8cb0bfa041c07a91090ac6234400388c707f62324258826f11ae12ec3048300820f161c46940f5919e03d400383ff118d04060bf91cb0182176207ac8d501ea040423182bd012a00140de88d711aa) (ReplayFast.packedGroup 6 0x23e1fd803880e7062c259866926a20a7c0a0402592fe00bc49e8069004a00ac476858b059619a41af8593135217b44b78cf10a32259419c85072335009609b80d3004a23b44bf858b21d2020a012c0d3096200bc49e82c90b2e009407e89fd005e24f445c896f02320a5c8758ce8804b165c017893d0592034c45c80690cd206e4380935b21d625bc08c8ce9004a016a034c0731e6601a2039c1bd00cf019c0414069810625fc2c385ff0366260a033c5a7016501964bf808300c723b405985d511a900be4c1813711aa0b54041826b23f223b40318959005e22e42109053204e06f44bd87110dd636c48a4896480c7163404185ff0139012e2fe86408047008c025856d0046180c3fa404b8096019c3cd806912061e6c04786bd00ca018c2c68073102233040a180e911120344440408f8f3a008c2fd81b30fe901ce015888080d318e42c391f10045019e3cd80730ef6019c0348ce30dd620bc420882123862132039c79b0dfe01ca046c79b0bf6373a039c0731205012e3cd804b011a1e6c0258902811b1e6c37f8073a1ca218a025c6ff0096210487288688097008c034806718de0292011c08d0fb2012c01187cc80971f2c039804b010501ce0e08082809717fc129806300ce08242ed80c6804701cc025806500d2018c0558895102e008c4468bb50ec21b140654023813e023c05588990cca012c04880228157023c3f1807301561e0c383808d00ca019c05b80bd10e102de039809f0cca1fac05587810e1602dc369806500d2125c2e685870f5502ae04f866500e601a403380ab19c602de032806911222ed424a853b111102ae3b08707011a019403380ab017621da055c06900ce338a011c4af0045023e025808f102e2044025807301562022047c08f0fe902ae0348f8680e701cc43480730096205c039809f015602e444c8d2d01d202da05cc07300ca018c44680b90e0a1b0c065ccc1108102e603980d4815701cc0558c050d763f9c06a40ab811a21e2039c04b00d2019c039808f102202ac05c408f80ca01a4033808f180a1b0435d86e51fce338c05dcd0b10c5023e046806500ce213c43b8587019501ce04780728173012c046806500ce1ffc6858800811f01a40338ce30f061c1c047808d019d023e034806719c61e0c38380651a16023c4924073813e09d444b404b8fe20234039804b017602e43e640bb809620a4427806500ce033205cc0b901761f4a066c8331e8a070440e40bb85aa019403382c50e060e7403180ba8173012c417886900ca019c42092b5104102de05b8840809700ac02580cd01720194033887f113224944af858d0c6e342c2fe87a681ab439442040cf909e439441940cd80ca019c436884f0b1a032e6518832817b342c42d40b987fa0194034806710da22144408ce30f061c1c685885280e702f416680b90a9604340fe854b0dce01a40338cfb1aba1da40398d5e817b1994034806300ce02f42a5901119b6357480780731fed02f6046847b017a20cc40d8823251220c4065883709661994925814d09e9032e31e85fd018f018c03380bb0b1e3b6205ec06300ce1f643e687d321ca1c0c1ce80ba817308349444091a1d6152a046c08d0122028e23d800a812302f4409889b0122222c41f85870c7201940318d28812302f440980a3105a226c2c3820d00ca01a40318067107e219c9b28703073a1b743728091041e21242c040a3841a0234334806500d20b244fe889301721c2c0638495111612ec25782e9014502e644d806900ce1e0405c40c7817a204c03280630d86330441f40bd913602f4046866900ca01a403380e3018e33d444940bd905a226c40f883f0b16018c03381c1017a1b8c10740bd80d2019c36980b999c62272046c08d0172227404687e30172224c032806919ae12f444d80690ba502e600587e1017211dc3ef40b9841a002c231806500d2019c5da8f3f0eba0ce437280b9120621042c1908f0fcd02e60348065176a1d8438390e50fa502de67590e4811b027c0058667011a21a431b80b7017211dc42b40b9906201940318d29041a03943ff40b78b1e1634412843910a5023633380b7041a0394041806500c6019c87287050d86330440683fd1946163c04640b7801601a403380b721ca1c0c37284771112338c44640b7801611dc41b40ab9a621c0a04fc83f0bfe227431b806900ce32fc44d4091867201a406d83551105023640184390fed01be0419023016501360a48082809712dc0098011081a11dc308924b001635e402586430be20b9c8b380cf0029012e8e584b724960044206861108ee35e419380f70016008c33291ed1e160364080402d805a004c804402d8056344c009890a8047005c693401386a2004a010c02300420242009c04d0aea004c02584751a5e37b44218011081a0dac81580d5005a3ba4963402da1ce19347e2853d1bda11d469788430059013623a800b0026439c3268011002e0ad40e9404584fe2df2016c2b7032216dc04089a11cad004e873864d002201347e28011016e439c32888430aea37b402286930ae6076c02684751a5e0dac009802d0751004e3498095002501360228ded10860f52022c01721ce19446f688430a65004e1588012805b02a47dc4025896a0132008c06f008a02342ca8017101e004408882330059004600b801100de403402280250a06)) (q (ReplayFast.packedGroup 6 0x16345fc8a8516a2479c791800d0b2a000c166801d18da1eac33885391fce3ccc0de8051185a0ff464e84b31e26062c063809880a302744b8400d95ce32940068bf8803b2fe4001802b15ce3294006c11b16a1000e0968003010624d4028800d003a17fc07a806512ba12bc2408ca700f1019604188b101e243a4059400d8136003c3cd85fb001a1ec4503400d8102003c006879b0bf61ec4641400d801a022c028918100ca118c23481bd007202540178ee50be6179c28092048137000c2db408b92e20de40018b2501162bfc16b84871471022e5be80888103020c02884af06f2020404587f906aa03449bf8445000a03a495484630c461e6c840877b12e225b42ef859d03f1022e04a81bd12a200140664081810202540de8005023202e2040c09700a1016e002812922ca426a028c003126a020c4b488b112e205dc2ff863700b60204028808b022101462ff863700b62fe4558805123062da40088be6811716342c382d51fe6022c1968ae7025631b2045c005194902060bb80810b0a161c5fb826b05aa043437681bd160a25aa040c5ff0c6e05dc08886910e22086452a405185ae18dc0bb805122f9000e0018123004a026c007879b1e461ec2001c12f0102048c01289710c6e026c007879b23b2000c08b40818116048c01289710c6e026c007879d1e4601b40408d09167102060918025011601b404a81bd12e2180c04d800d0101022e04581231e46026c012800f0f361ec464d4003824600944b886030136003404081bd00060252045c12f09b2049409180250136003c3cd8f2301121ec42c7858d0136022c00886b88117048c0458024825f048c01289710c0618dc04d800d16fa33da091c123010602cc4ae88b1194e09ac41a812d8b0e25b2091cd4f0135046e2ea8a848137026c08d8b5117563c8c0918ae70b1e2a148e18f33036625c2091c9710136046c0918c6d0b1a16545a88bab14123c8c0d98731025a03c46428a85194a35844bd923f011d04b604d811b024631b42c6863716a242245d541238136046c5048b510256048c4b8412b81d203c40688c84824718dc04d811b17562d4422b8ca48237020c4b886030c6e026c791811b02461574537812b1a11046e096811b12e201b400286030c6e33dc2c3808a825b046c4b886030c6e001409187f9096a03441aa937f088a03a421a84631942161c04181311751048e04a81bd19ee163459c936d1719046e00289710c6e23942c7809b1e4643e208cc58f0b1a2b3a04dc971001611dc7ea803908c6026c458895d1226046c07a82690c6e4c4c11f90890dde1bc419c85850dbe1c24847842912d617742ac859f2475045e6fd8c82809f13ec027411592be43dc041411386fa00e2088c2d50efd043e0e480010c56385a086d27b0b921f0a085c2d50545008e2ff8ccf004501562b5805482030b2c1af40fb800a119c8c18a3680af0b4402b40f788d24e6a06ec58f0b0e2aca06dcb7d0d210366475866281ab06f434880d396fa169c04240539baa014c1488dd680ff0a2403f8002806f00dc2338dc48007164c6d88087096a000c1aa83c8806b13fc01a879f0a25033e09c8082819b163405c40bf96fa41844fc408d811a003a052c0bf07b60292062c0c505c1032e2c7810a818f0b4415140bb9e8617846a6409f8dd6408c07484b90dfe0b2c1728aab03160f0418882a280db12c403682968113003c3cd800d0bf61a4489a92dc80d728e408e8902801f027c007800d0c46118c04b8129037a027c008800d0dfa01ac54f8089017101ae096888f025a17442fd80bb1b4d003e04f8011001a188c23186fd00d62bb4094858f037a02e4007406b801a188c23580c7013e0044006862308c604b42e886fd0bf60af409480df189206f4565806b1669031e00684610259031609980a4813f0034311812d0c0a1bf4342809f12f901ae05d806a817b469c45440bb9e661e740978278817302c42e885db1fc902861ff895e8047008c05040b780461e5a055c023044d02960118698813f159400440998b2a01b41df40918b5a18a2045cc9b140e460c64140818c3e1e6c375808b04fe22b4040408b8c3e1e6c37585a7139601945f34081800a187c3cd86eb0b4e2fdc3b68bda80f7194406140778aa619ca034ca5d144e2ae2032c0f104fe0de46cd4063812a01860458601010d016e2c781772145014e6ea872d040a39aa01ac615208100be1798094804b00749ba897f010600940158062804b00744bb8025096a00d423a8124804b00744bb806512fe161c012802b26e50096041822121d204da00ec069004a027c0528081005e23b40308091044203f403d80530152026406283ad003a388470681fb0402386a017c069005e24f43f98077095e0b242ca80e1052e17b4883805a80ef008c052896f004a256404f88b912fe020c3f7822100ee04da052c4a70c7e00bc49e8669014a0b2469340a59b4a027c012806112b222e404185ff12fe162431c86410d8a34a40a1896501d2103c23f808e813f00944ac802f127a19a4259818b013e038c34a88ed014a103c055819b1f42023a055c08311da25fc08b80b3057e4d94381839d0e1a2352052c083005e24f4165897f0b1218e44b292370096045c38393650165027e4b7809112ca0094040802f127a25644bf857f09761c3c2e98982812300944ac853d06a2) (ReplayFast.packedGroup 6 0x3d430d80fd056a38cc3939029275a202c9b7403d807a0024007879b0dd60014023805b00ae118c07b84670072033c492804d01be09dc8a48423141a453c507405b801e1e6c01e80470dd617ec3d88bed2052408a02bc00f0f3600f402380050bf6112402b90731dda1a4202bc00f0f3600f4023913d023e40a2023d0730bf6036a01ed073007a011a028d1bf0d21011e007879b0bf623ac348403da0e6003c3cd86eb0bf600ac06a8094805302540de80d2801300a404b8009007a46fc01480f50bf6011c3cd86eb0d22176c31c8af3239e2d72023c005001e124c30f8623228a1744028403d805201b42db800f0f360014035802900da16dc007879b0dd60204004802b0bf63bb45be803d01e201ba01ec7b1192900a6014803d012a06f400480471166023a01ec029094e18fc2db8297012a3da42db84cd009500a604a81bd001203d4653803d0052163402b8f891611015e2c6805680532e5c0148c7c80af00140584047801e1e6c3758b410b4e2f9201ec00f0f3600242fd803d0f6231f201ec58d011100b68ee8088804f166c2e74009804e002400286fd0f361bac07a913501ba2df4959805b202a161c41e4027804e01b404a81bd000a1bf43cd86eb01a644d2013c0050c0618dc67b8009000a1bf43d287170f361bfc3758b7d0b0e01e4013802d00b62174499402d810a025c5f64027800a1bf43d287170012161c03c8b7d0b2a1e6c375860301fe03c48a48039008a42040428bc7228a06f413380170242186c2db80570079002607a802d008e002401c8061000a009c04a81bd023a0fec590927f177d009e04a81bd000a009c1fd8c18804f1bf43d086db00d1002602380610b6e00b404a861b011a16541668061107207140e1807b08f20024288850b004e0a949178417084d02362ca861701cd011e01680f5237643c2016c09b007200b42c7822c805b026c01c81350056011c00286fd0f36136407a861b005a19a4165818b028e2acc481927f013e195a016c003026a001437e87991d9a16dc01691e11576023483280dc805b02742db82810006001437e879b098200b408e82cf0b0e209c5488259049a1d4c062402d813a130400286fd0f4a1c5c415814515760bdc16c802c813b001437e87991d9a180c69c8145233e2aea04dc593069e35640cb40478c7e001437e87991d9a1e6c37580f50b26011c2db867b0136180c69c93070a5a265204dc99b12064acc4e74047808e164c1a78197094e132c971847909da33e40754047894e186c023867f0fb60d6404d85091dbe49e204dc593094e145483885f30bce4c0c0ee876a808f10542c98b790c7e186443d81af265a071c0238196813302640408843009618641fc808a8103210c040409989524e4c0408099012a3da47968695234e12a431f93931152012a04cc095234e3cb431f809900962de47b488a8813302548d3840f09520d443a4843a8117186c08240818022012a02dc5a7037a016a03dc02b0b2a1d5c26592a3054a4534459856a80b7016c04a4037806e02fa03cc98f1432273c1e789e080e70394001406b8bf61a4489a92de80c319a47bb80e300c23e0403940618cd2038c01584b3052e16540358061042a02544c6809880c33ddc07084b303163564030406b890a002a030c2cd25d1012e2208015812a012c0308095009600ac0028039002a03dc06c40158b6e0b2c04a85930cf6062c4fe85ef0bca17b42f8864504aa06042bf875b0029014601c8469134a088a025c095009636c440284c68097001401c804b00a218e4234862309321e6a028c039000a012c02887d714fd014601c8095009616dc0288ba3260e02840368aa480a300e400287c5009716dc04a8005120646e430f879b0dd6012c5cf8a7d23862b7403680a0809700148dc861f0f361bac2db809508d211244df898f238606ec03683ff141d00d62558002805b100405b401d8c2618ba006c28b0069000e00e8935000600341d9805112150036051800c80070034005847b00a2000c01684b90b262cfa016c0511882319a00ec01d0105008e2a88038803b25c401688e5003a008a016c00303fe00b40158950805b239400183b312da00b44a889710b1218e42ff804b02e21dfc16b8078809718e44ae858900961c1c379800300d602ca03cc01d122501ae16682d500f6042a032c2d50185008e2c780231225007600e88e500ca003400184b30c2636e4166878e80cb007447280510072000c0158fef00a2000c0158c4080a3001c006401d92e203d40e084210165003600e800d000616dc002800f0f421b6c032802b012a06f40288c2b150601a612b81e480a325c4032800d000600ac04a81bd003a16dc00787991d9a1e6c3758281000a180c08191e11a7201a42d38051047221bc1708133014901a6006801d00d62c92032c06500d2003400e85b7001e1e6c37585a70f722fda034c065003a01a40068971059e2d245724065801a00745928903152e094c167897080a30034007879b0dd6000c0158095037a014451c85a714a90146006800300560144035897080a3003404a81bd001e1e6c37582790b4e176c2eb927717b500760068971000a1bf43ce801d0bf647640d9401d801a25c4001802b012a06f4002808324fe00344b880050b2a000c00e82cb0cd2062c33d814727050076001802b217a2f6a006c01d18da))) (q (q (ReplayFast.packedGroup 6 0xe400d804d00060004025801b00be13fc00780790c96190c03e8513051610fc00680190701000e000801b002201340018f811e3e07bc9b8810905160024345837f0c9a193c01f8155024a04542694003803601340088003000a00dc00f40058026000c00d90c7009a3e04370906705b600cc0024013803601347c0801100020024326864f0026134403040138036013400880fd0026008c718849f01ad004e02187270025003602280290c960044006401380f637da002cf01011e014c0928ad08003000c00d8d590dc2000401c8005072a435416d890a800b00e46ac80010006018402d4003803601348044001802200e40128059006e016400a801b008a03f4231800519de38c4001800f00f6020c092891501de00040099326804b00e407e8043274601546fb401d80ba020a00dc059004a013c3258f810fda006c220828c8037023c031801d0c6e013c0358f81075e020c2ff91bb0d221b642a685a900fe006c0538030804b0164027806d00dd0076035802500720072037c0c9091e3e04037407f9d62044c754401d824a25e2001c003024d002600e800880f7000c2e040798122002203ac003027901ce049800880df000c2be406d80064212035cf15001101a6001855480c7183c00440618006133a02fc629001101760018b7680b7417c0044059847a002202bc00314cd0156001939880a3000c99c404f8c620022026c47d0011012e3098008808b1844004404380060642020c003126100f600189368077000c49d4035800624fa017c003127100b63158008805318bc004402780062372012c569001100868848008801f158c0044007800e0022005c2d50165001600480031f82189a001c011000600144a7802d07fa257a002c0090b26009415680030022244407a80830bfe001401a863b0076238c02181bd23121bcc320858712c50016004800b004a18ac0108028800741cc041801100060014078803d001e1fec08a400f808a165401e802f001e009c19c8a310081009e0048025055a243c2ca802712aa18340418269080e002c23185e309f2255a007c009008a1654017800b08c6163400780418012165400580250c56020c020851a808b00f4001800501ea020c0228047819602ca022c8e111cd00f60048025000603d4005862b0042199c01e81010012004401282ad01064dbc01d93a8807b000c01e8083008601060de8539016500f600880830b1e161c01e82eb204900f6004800b004a18ac01080110cce04049d4400380120094156803d0b1e161c0018aa70012161400580250c560084041846301de46ec01a80298caa34f2001c009004a0044005862b004216148af84630106161c2c6804101de000c07e8035055a4bb401381d718ee00a453940418012020c0058463008200d47ad874b0de609fc0de804380120094005862b0f5e197a020c009004a0ab45c9403d8012002c23180bb0105009e0048025055a00440218009004a0ab4020800a804b00247ea80090022009c005847b004a00de0928114804b009c00880fd006e007e3f6805f00ba38a4054801f004a0dc471540399f82002201bc8bb0011009e0048037004e061c2b4805e806f41640044027807201840138037121500e6004866705963d9c18b403780123f5416584b90f1d00be004866700e500b605180088053154c08740279faa0022010c0091faa00243248fcf0012199c6f5805f20ce03e200dc05915b10046004802102fe184423b8011081a009c00d813f20361d541a580af1f1e3d82013c4770016004415781068043184423b800b002236b42b184ff00ea192c321864f0cca02d480c85130a2a00841774011801211dc008817f02750046004847700161864008840d221218b405a864b0c86193432785b125ee46cc92480211e120302002d0b7004e028c0024027801211ec169402586ea00e200ac55f0071000e256800280271054001400f8672466a002c0050441002601280058012005400284ff010e06f400990730022185c00787991d9a1e6c37585fb07f2033c001805126b216643198124800b005404c8003002600540028063037a186c013884300a9009e007879b0dd61e742fd80d326bd0016009801500220054002808b002a3cb431f801316f23da405e4005800a009c009802d004e01fc00a4005994e004c007879b0dd60054002808b037a060c01488ad0089009e00980110029004e00a804b0026009c5db80150096210c04a81bd23760132013c0150096210c0278094802b020c01e8027005e00dc2ca8015037a00142c380b8806f165400a81bd000a46e4481861f0f361bac05c936d04fe2e7c24580f1005626fa00ac215002900be01e80270012011c01b84ff005d00de00a8903037a001401b80b8808f18e401384ff007a00240028587023e011c017c02f009f1c540d481d0808f186c62f8eb4804f00f4004800520e6009c02386770b75011e013829d001200142fd802b008e124c3cd87b1142a03ec6554027853a41cc01e8009000a03d4013802b008e124c3cd88071206013c4928bb11f3232c2013cbb700ae009c5798aa71f322aca02bd073176e001442c404f800a124c3cc86f5176e119c8bc918301e603b44df8a1506de41840e48269037e013c0554027804e155c505404d800a33dc05c8b5c808f001424987a10dbe16a44d3803d000a) (ReplayFast.packedGroup 3 0x4704028802b12b6001c0474013810623bc02380f48013004400980f51ece002400384d4802700340098011010625d400a8a31005603f4021902900ae16fc7014015802e165431b80650165004e00886371d1216742c380f5000e005493a400d801a020c05980210022004c020802b00ba43a42c3803a80270ff401e400d8022009c2c780350c6e3a2404186410de603d40e08066800300b40004009808603f400280752752380c6fa800903c637c2004ce031bea0a2c0f08df2800b020c0ff800501ea002412780fd1ece33b40564009800a03d404180350c6e02b2002c01d274640a4041820b0165000e2cd80768003)) (q (ReplayFast.packedGroup 2 0x3610e9034800b0044002400b80221c9a001c003000e165400b80488007002c4778083001603d40e0858f0006020c37782790bb63492001c67d00062602005c0f50b3e0034034800b00e10036004854d0b3e18dc04185ff079a009a004c021001200342c38980801b0044006800900263a2407a825725be) (q (ReplayFast.packedGroup 1 0xbc4be82570002023c4aa802b0166002c0064001800625f431b808301ea00bc12b8009000217fc474858f000a12cc03940118012003c001812512e5) (ReplayFast.packedGroup 0 0x380110012003c04180f50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29318 : (runProg 6 (evenMask 217) (s29318,get4 s29318 0) p29318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h15 h28 h30 h40 h46 h56 h64 h68 h76 h84 h87 h90 h93 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s29318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4071,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1077,(R Z5020 u127 127),Z1077,Z1077⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5570 u93 93),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3018,Z7078,Z3018,Z3018⟩⟩,⟨⟨Z270,(R Z4539 u117 117),Z270,Z270⟩,⟨Z1341,(R Z5165 u84 84),Z1341,Z1341⟩,⟨Z2280,Z5763,Z2280,Z2280⟩,⟨Z3339,(R Z7594 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1643,(R Z5320 u90 90),Z1643,Z1643⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6200,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3593⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R u40 Z1835 40),(R Z5442 u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2744,Z6596,Z2744,Z2744⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4187 u84 84) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,(R (R Z5059 u84 84) u93 93),Z1116,Z1116⟩,⟨Z2138,Z5612,Z2138,Z2138⟩,⟨(R (R Z3094 u28 28) u64 64),Z7122,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4734 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1388,Z5210,Z1388,Z1388⟩,⟨Z2344,(R Z5828 u117 117),Z2344,Z2344⟩,⟨Z3415,Z7732,Z3415,Z3415⟩⟩,⟨⟨(R Z623 u15 15),(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1672 1),(R Z5341 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z6288,Z2620,Z2620⟩,Z3637⟩,⟨⟨(R u1 Z821 1),(R (R Z4938 u90 90) u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1893,Z5471,Z1893,Z1893⟩,⟨(R u56 Z2832 56),Z6886,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4311 u90 90) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1145 7),(R (R Z5088 u84 84) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2219 107),Z5655,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7248 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1469 u30 30),Z5248,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2415,Z5898,Z2415,Z2415⟩,Z3455⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4838 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1735 u50 50),(R (R Z5372 u90 90) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2658,Z6408,Z2658,Z2658⟩,Z3696⟩,⟨⟨Z875,Z4964,Z875,Z875⟩,⟨Z1957,(R Z5511 u93 93),Z1957,Z1957⟩,⟨(R u56 Z2891 56),Z6925,(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3885⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R Z4405 u93 93) u117 117),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5125 u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2241 107),(R Z5713 u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3234 u64 64),Z7460,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4773 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1574 u15 15),(R Z5276 u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u40 Z2472 40),Z6076,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3524⟩,⟨⟨(R u71 Z740 71),(R (R Z4863 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1787 u43 43),(R Z5418 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2686,Z6492,Z2686,Z2686⟩,Z3741⟩,⟨⟨Z977,(R Z4987 u117 117),Z977,Z977⟩,⟨(R u7 Z1993 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z7036,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4091,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1097 u30 30),Z5034,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2100 57),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3029 57),Z7083,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z290,(R Z4575 u117 117),Z290,Z290⟩,⟨(R Z1363 u28 28),(R (R Z5174 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z5769,Z2295,Z2295⟩,⟨Z3375,Z7621,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z515 u12 12) u15 15) u43 43),(R (R (R Z4799 u12 12) u76 76) u93 93),(R (R (R Z515 u12 12) u15 15) u43 43),(R (R (R Z515 u12 12) u15 15) u43 43)⟩,⟨Z1651,(R (R Z5326 u90 90) u127 127),Z1651,Z1651⟩,⟨(R u114 Z2589 114),Z6232,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3610⟩,⟨⟨Z799,(R Z4910 u84 84),Z799,Z799⟩,⟨Z1852,(R Z5453 u127 127),Z1852,Z1852⟩,⟨(R u62 Z2780 62),Z6644,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4203,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,(R Z5066 u84 84),Z1123,Z1123⟩,⟨(R Z2159 u46 46),Z5625,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3116,(R Z7129 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4738 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,(R Z5221 u127 127),Z1392,Z1392⟩,⟨(R u126 Z2380 126),(R Z5837 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,(R Z7747 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z638,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z638,Z638⟩,⟨(R u65 Z1692 65),(R Z5347 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6304,Z2635,Z2635⟩,Z3645⟩,⟨⟨(R u65 Z840 65),(R Z4944 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z5484 u117 117),Z1919,Z1919⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6890,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4340,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z5095 u84 84),Z1182,Z1182⟩,⟨(R u107 Z2223 107),(R Z5662 u127 127),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3199 126),Z7301,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u126 Z1541 126),Z5256,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2427 u15 15) u43 43),Z5918,(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,Z3470⟩,⟨⟨Z680,(R (R (R Z4845 u12 12) u76 76) u117 117),Z680,Z680⟩,⟨(R u114 Z1744 114),(R (R Z5378 u90 90) u117 117),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2663,Z6416,Z2663,Z2663⟩,Z3713⟩,⟨⟨Z926,(R Z4969 u93 93),Z926,Z926⟩,⟨(R Z1971 u104 104),(R Z5519 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2933 57),Z6938,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4419 u93 93) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5133 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z5727,Z2256,Z2256⟩,⟨(R u126 Z3306 126),(R Z7502 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,(R (R Z4779 u12 12) u76 76),Z440,Z440⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5294 u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2499,Z6108,Z2499,Z2499⟩,Z3563⟩,⟨⟨(R u71 Z748 71),(R (R Z4876 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1793 107),(R Z5423 u93 93),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u114 Z2706 114),Z6524,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3757⟩,⟨⟨Z1032,Z4992,Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z5544 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z7061,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4033 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4107 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1102 u30 30),Z5040,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),Z5596,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7097 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z294,(R Z4635 u117 117),Z294,Z294⟩,⟨Z1372,(R Z5195 u90 90),Z1372,Z1372⟩,⟨(R Z2316 u46 46),(R Z5779 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3382,(R Z7643 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4803 u12 12) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1655,(R (R Z5330 u90 90) u93 93),Z1655,Z1655⟩,⟨(R u114 Z2602 114),Z6248,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3615⟩,⟨⟨(R Z807 u76 76),(R Z4919 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u68 Z1859 68),Z5459,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u62 Z2792 62),Z6668,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4259 u90 90) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1127,Z1127⟩,⟨Z2173,Z5633,Z2173,Z2173⟩,⟨(R Z3120 u122 122),(R Z7135 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R Z4743 u12 12) u76 76),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5227 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R (R Z5849 u117 117) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,(R Z7765 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4827 u12 12) u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1700 65),(R Z5352 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z6328,Z2645,Z2645⟩,Z3661⟩,⟨⟨(R u65 Z849 65),Z4953,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u117 117),(R Z5490 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6894,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1195 56),(R (R Z5104 u84 84) u93 93),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2230 107),(R Z5686 u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3207 126),(R Z7413 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨(R u107 Z2434 107),Z6036,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3500⟩,⟨⟨Z700,(R (R Z4851 u12 12) u76 76),Z700,Z700⟩,⟨(R u114 Z1752 114),(R Z5395 u90 90),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u56 Z2672 56),Z6444,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3727⟩,⟨⟨Z958,(R Z4977 u93 93),Z958,Z958⟩,⟨Z1975,(R Z5524 u93 93),Z1975,Z1975⟩,⟨(R u57 Z2938 57),(R Z6949 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z3987 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4439,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5141 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z5734 u117 117),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3319,Z7566,Z3319,Z3319⟩⟩,⟨⟨Z459,(R (R (R Z4784 u12 12) u76 76) u90 90),Z459,Z459⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5308 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u104 104),Z6168,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3569⟩,⟨⟨Z758,(R (R (R Z4882 u12 12) u76 76) u127 127),Z758,Z758⟩,⟨(R Z1814 u67 67),(R Z5429 u93 93),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2723,(R Z6535 u28 28),Z2723,Z2723⟩,Z3764⟩,⟨⟨Z1046,Z5007,Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R (R Z5550 u93 93) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),Z7068,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4120 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,(R (R Z5053 u117 117) u127 127),Z1107,Z1107⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5604 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7107,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z298,(R Z4671 u127 127),Z298,Z298⟩,⟨Z1379,(R Z5201 u90 90),Z1379,Z1379⟩,⟨Z2321,Z5818,Z2321,Z2321⟩,⟨Z3388,(R Z7693 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z609,(R (R (R Z4812 u12 12) u76 76) u127 127),Z609,Z609⟩,⟨Z1659,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1659,Z1659⟩,⟨(R (R u114 Z2611 114) u122 122),Z6264,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3620⟩,⟨⟨Z811,Z4926,Z811,Z811⟩,⟨Z1871,Z5465,Z1871,Z1871⟩,⟨Z2825,Z6711,Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4284 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2186 u122 122),(R Z5648 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7159,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4749 u12 12) u76 76),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5239,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),(R Z5868 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3447,Z7822,Z3447,Z3447⟩⟩,⟨⟨Z654,(R (R Z4833 u12 12) u76 76),Z654,Z654⟩,⟨Z1712,(R Z5365 u90 90),Z1712,Z1712⟩,⟨Z2651,Z6368,Z2651,Z2651⟩,Z3689⟩,⟨⟨(R u65 Z856 65),Z4958,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R (R Z5505 u117 117) u127 127),Z1931,Z1931⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6899,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,Z3880⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R Z4384 u93 93),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u56 Z1201 56),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u107 Z2237 107),(R Z5698 u117 117),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3229,(R Z7449 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1562,(R Z5267 u127 127),Z1562,Z1562⟩,⟨Z2454,Z6052,Z2454,Z2454⟩,Z3509⟩,⟨⟨Z704,(R (R Z4857 u12 12) u76 76),Z704,Z704⟩,⟨(R u114 Z1757 114),(R (R Z5402 u90 90) u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2676,Z6464,Z2676,Z2676⟩,Z3735⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z4981,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5532 u93 93),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z2943 57),(R Z6992 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨Z265,(R Z4467 u127 127),Z265,Z265⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5150 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2273 107),(R Z5746 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3328,(R Z7589 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z484,(R (R (R Z4788 u12 12) u76 76) u90 90),Z484,Z484⟩,⟨Z1633,(R Z5314 u90 90),Z1633,Z1633⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3575⟩,⟨⟨Z778,(R (R (R Z4888 u12 12) u76 76) u127 127),Z778,Z778⟩,⟨(R u40 Z1823 40),Z5435,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2735,Z6576,Z2735,Z2735⟩,Z3801⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5013,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u40 Z2041 40),(R Z5564 u93 93),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7073,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4079,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,Z5029,Z1079,Z1079⟩,⟨(R u40 Z2052 40),(R (R Z5571 u93 93) u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z3019 57),Z7080,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z271,Z4547,Z271,Z271⟩,⟨Z1353,(R (R Z5168 u84 84) u117 117),Z1353,Z1353⟩,⟨Z2282,(R Z5764 u117 117),Z2282,Z2282⟩,⟨Z3341,(R Z7595 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1646,(R Z5322 u90 90),Z1646,Z1646⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6208,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3594⟩,⟨⟨Z787,(R (R (R Z4903 u12 12) u76 76) u127 127),Z787,Z787⟩,⟨Z1846,Z5443,Z1846,Z1846⟩,⟨Z2745,Z6600,Z2745,Z2745⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4191 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1118,(R Z5060 u84 84),Z1118,Z1118⟩,⟨Z2140,(R Z5613 u117 117),Z2140,Z2140⟩,⟨(R (R Z3097 u28 28) u64 64),Z7126,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z4735 u12 12) u76 76) u90 90),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨Z2345,(R Z5831 u127 127),Z2345,Z2345⟩,⟨Z3417,(R Z7737 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z4818 u12 12) u76 76) u93 93),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1674 1),(R Z5342 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,Z6292,Z2623,Z2623⟩,Z3641⟩,⟨⟨(R u1 Z823 1),(R Z4940 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5472 u127 127),Z1894,Z1894⟩,⟨(R u56 Z2834 56),Z6887,(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4313 u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1146 7),(R Z5090 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2220 107),Z5656,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3195 126),(R Z7297 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1470 u30 30),Z5250,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2422 u43 43),Z5902,(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3456⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4839 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1738 u50 50),(R Z5374 u90 90),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2659,(R Z6409 u28 28),Z2659,Z2659⟩,Z3707⟩,⟨⟨(R u114 Z897 114),(R Z4965 u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1959,(R Z5513 u93 93),Z1959,Z1959⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6926,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4407 u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5127 u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2242,Z5715,Z2242,Z2242⟩,⟨(R Z3235 u64 64),Z7472,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4774 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1585,Z5285,Z1585,Z1585⟩,⟨(R (R Z2477 u46 46) u64 64),Z6080,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3527⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R Z5419 u93 93),Z1788,Z1788⟩,⟨(R u114 Z2694 114),Z6500,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3750⟩,⟨⟨Z983,Z4989,Z983,Z983⟩,⟨(R u7 Z1995 7),(R Z5540 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),(R Z7043 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4093,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1098 u30 30),(R Z5035 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2102 57),(R (R Z5586 u93 93) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3031 57),Z7084,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z291,Z4583,Z291,Z291⟩,⟨(R Z1364 u28 28),(R Z5176 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2308,(R Z5770 u117 117),Z2308,Z2308⟩,⟨Z3376,Z7622,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u43 43),(R (R Z4800 u12 12) u76 76),(R (R (R Z518 u12 12) u15 15) u43 43),(R (R (R Z518 u12 12) u15 15) u43 43)⟩,⟨Z1652,(R (R Z5327 u90 90) u93 93),Z1652,Z1652⟩,⟨(R u114 Z2590 114),Z6236,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3611⟩,⟨⟨Z800,(R Z4911 u84 84),Z800,Z800⟩,⟨(R u68 Z1853 68),Z5454,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u62 Z2781 62),Z6648,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4237 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R Z5071 u84 84),Z1124,Z1124⟩,⟨(R Z2161 u46 46),(R Z5628 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3117,(R Z7130 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4739 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,(R Z5222 u93 93),Z1393,Z1393⟩,⟨(R u126 Z2382 126),(R Z5843 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,(R Z7752 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4824 u12 12) u76 76) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1694 65),(R (R Z5348 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,Z6308,Z2640,Z2640⟩,Z3647⟩,⟨⟨(R u65 Z843 65),(R Z4950 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),Z5486,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6891 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4356 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,(R Z5097 u84 84),Z1184,Z1184⟩,⟨(R u107 Z2224 107),(R Z5668 u117 117),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3201 126),Z7303,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1542 126),(R Z5257 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2428 107),Z5930,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3471⟩,⟨⟨Z689,(R (R Z4847 u12 12) u76 76),Z689,Z689⟩,⟨(R u114 Z1746 114),(R Z5380 u90 90),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2665,Z6424,Z2665,Z2665⟩,Z3715⟩,⟨⟨Z938,(R Z4971 u93 93),Z938,Z938⟩,⟨(R Z1972 u104 104),(R (R Z5520 u93 93) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2935 57),Z6939,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4420 u93 93) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5134 u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,(R Z5728 u117 117),Z2259,Z2259⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7512 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z447,(R (R (R Z4780 u12 12) u76 76) u117 117),Z447,Z447⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5296,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2501 u104 104),Z6112,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3564⟩,⟨⟨(R u71 Z749 71),(R (R Z4878 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1796 107),(R Z5424 u93 93),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6525,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3759⟩,⟨⟨Z1038,Z4995,Z1038,Z1038⟩,⟨(R u71 Z2018 71),(R Z5546 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z7062,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4115,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,(R Z5041 u127 127),Z1103,Z1103⟩,⟨(R u121 Z2119 121),(R Z5597 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z7099,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z295,Z4643,Z295,Z295⟩,⟨Z1373,(R Z5196 u90 90),Z1373,Z1373⟩,⟨(R Z2318 u46 46),(R Z5782 u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3384,(R Z7650 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4805 u12 12) u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1656,(R (R Z5332 u90 90) u93 93),Z1656,Z1656⟩,⟨(R (R u114 Z2607 114) u122 122),Z6252,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3616⟩,⟨⟨Z808,Z4922,Z808,Z808⟩,⟨(R u68 Z1860 68),(R Z5460 u117 117),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6672,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4263 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,(R (R Z5076 u84 84) u90 90),Z1128,Z1128⟩,⟨Z2177,Z5636,Z2177,Z2177⟩,⟨(R Z3121 u122 122),(R Z7136 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z334,(R (R Z4744 u12 12) u76 76),Z334,Z334⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5231 u93 93) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2390 126),(R Z5852 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R Z7768 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4828 u12 12) u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1701 65),(R Z5356 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,Z6340,Z2646,Z2646⟩,Z3663⟩,⟨⟨(R u65 Z851 65),Z4954,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z5493 u127 127),Z1924,Z1924⟩,⟨(R u56 Z2879 56),Z6895,(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4379 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 Z1197 56),(R (R Z5105 u84 84) u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2232 107),(R Z5689 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3208 126),Z7421,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,Z5263,Z1554,Z1554⟩,⟨(R u107 Z2438 107),Z6040,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3501⟩,⟨⟨Z701,(R (R Z4852 u12 12) u76 76),Z701,Z701⟩,⟨(R u114 Z1754 114),(R (R Z5396 u90 90) u127 127),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u56 Z2673 56),Z6448,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3729⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z4978 u93 93) u127 127),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R Z1976 u104 104),(R Z5525 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2939 57),(R Z6961 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨Z247,Z4441,Z247,Z247⟩,⟨(R u121 Z1277 121),(R (R Z5144 u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2269 107),Z5736,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3322,(R Z7568 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z460,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),Z460,Z460⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5309 u117 117) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u104 104),Z6172,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3570⟩,⟨⟨Z772,(R (R Z4884 u12 12) u76 76),Z772,Z772⟩,⟨Z1818,(R (R Z5430 u93 93) u127 127),Z1818,Z1818⟩,⟨Z2726,(R Z6536 u28 28),Z2726,Z2726⟩,Z3784⟩,⟨⟨Z1047,(R Z5008 u117 117),Z1047,Z1047⟩,⟨(R u71 Z2023 71),(R Z5559 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z7069,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4127 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R Z5056 u127 127),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z5606,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z7112,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z302 7),(R Z4715 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1384,(R (R Z5204 u90 90) u117 117),Z1384,Z1384⟩,⟨Z2336,(R Z5819 u117 117),Z2336,Z2336⟩,⟨Z3390,(R Z7695 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z618,(R (R (R Z4813 u12 12) u76 76) u93 93),Z618,Z618⟩,⟨(R u1 Z1663 1),(R (R Z5338 u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6268,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3632⟩,⟨⟨(R u1 Z814 1),(R Z4933 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z5466,Z1879,Z1879⟩,⟨(R u56 Z2826 56),Z6712,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4299 u90 90) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u122 122),(R (R Z5649 u117 117) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7161,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1459,(R Z5243 u117 117),Z1459,Z1459⟩,⟨Z2401,(R (R Z5871 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3451,Z7832,Z3451,Z3451⟩⟩,⟨⟨Z657,(R (R (R Z4834 u12 12) u76 76) u117 117),Z657,Z657⟩,⟨Z1714,(R Z5366 u90 90),Z1714,Z1714⟩,⟨Z2652,Z6380,Z2652,Z2652⟩,Z3690⟩,⟨⟨Z859,Z4959,Z859,Z859⟩,⟨Z1934,(R Z5508 u127 127),Z1934,Z1934⟩,⟨(R u56 Z2885 56),Z6900,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3881⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4391 u93 93),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u56 Z1202 56),(R Z5117 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 Z2238 107),(R Z5701 u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3231,(R Z7451 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1564,Z5270,Z1564,Z1564⟩,⟨(R u40 Z2459 40),Z6056,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3512⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u114 Z1758 114),(R (R Z5411 u90 90) u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u56 Z2683 56),Z6468,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3737⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z4983,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5534 u93 93),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z2944 57),(R Z6993 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,Z4472,Z267,Z267⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5152 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2274 107),(R Z5748 u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3333,(R Z7590 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4789 u12 12) u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1637,(R Z5315 u90 90),Z1637,Z1637⟩,⟨(R u57 Z2521 57),Z6188,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3579⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z4896 u12 12) u76 76),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u40 Z1824 40),Z5436,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2740,Z6580,Z2740,Z2740⟩,Z3803⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5014,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z5565 u93 93) u127 127),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7074,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,Z5031,Z1082,Z1082⟩,⟨Z2083,(R (R Z5577 u93 93) u117 117),Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z7081,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z287,(R Z4551 u127 127),Z287,Z287⟩,⟨Z1358,(R Z5170 u84 84),Z1358,Z1358⟩,⟨Z2285,Z5766,Z2285,Z2285⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z493,(R (R (R Z4797 u12 12) u76 76) u90 90),Z493,Z493⟩,⟨Z1649,(R (R Z5323 u90 90) u117 117),Z1649,Z1649⟩,⟨(R u121 Z2547 121),Z6212,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3595⟩,⟨⟨Z788,(R Z4906 u84 84),Z788,Z788⟩,⟨Z1847,Z5447,Z1847,Z1847⟩,⟨Z2772,Z6608,Z2772,Z2772⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4199 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,(R Z5062 u84 84),Z1119,Z1119⟩,⟨Z2151,Z5615,Z2151,Z2151⟩,⟨Z3102,Z7127,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4736 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1390,Z5212,Z1390,Z1390⟩,⟨Z2346,(R Z5833 u117 117),Z2346,Z2346⟩,⟨Z3420,(R Z7740 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z629,(R (R (R Z4819 u12 12) u76 76) u93 93),Z629,Z629⟩,⟨(R u1 Z1678 1),(R Z5344 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2630,Z6296,Z2630,Z2630⟩,Z3642⟩,⟨⟨(R u1 Z828 1),(R Z4941 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1899,Z5481,Z1899,Z1899⟩,⟨Z2836,Z6888,Z2836,Z2836⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4316 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R Z5091 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2221 107),(R Z5659 u117 117),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3197 126),Z7299,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1471 u30 30),Z5251,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2423 u15 15) u43 43),Z5906,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,Z3458⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4842 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u114 Z1741 114),(R Z5375 u90 90),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2660,(R Z6411 u28 28),Z2660,Z2660⟩,Z3708⟩,⟨⟨(R u114 Z909 114),(R Z4966 u93 93),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1960,(R Z5514 u93 93),Z1960,Z1960⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6928,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,(R (R Z3973 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4408 u93 93) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5128 u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2253,(R Z5716 u127 127),Z2253,Z2253⟩,⟨(R u126 Z3302 126),Z7488,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4776 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5288 u117 117),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2484,Z6092,Z2484,Z2484⟩,Z3531⟩,⟨⟨(R u71 Z745 71),(R (R Z4866 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1790 u43 43),(R Z5420 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u114 Z2695 114),Z6508,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3754⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R Z4990 u127 127),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u7 Z1996 7),(R (R Z5541 u93 93) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),Z7049,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4095,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1100 u30 30),Z5037,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5588,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3033 57),Z7089,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z292,(R Z4587 u127 127),Z292,Z292⟩,⟨(R Z1365 u28 28),(R (R Z5183 u84 84) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z5772,Z2310,Z2310⟩,⟨Z3378,Z7632,Z3378,Z3378⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R (R Z4801 u12 12) u76 76),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1653,(R (R Z5328 u90 90) u93 93),Z1653,Z1653⟩,⟨(R u114 Z2592 114),Z6240,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3613⟩,⟨⟨(R Z805 u76 76),(R Z4914 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u68 Z1854 68),Z5456,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6652,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3830⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4247,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1125,(R (R Z5072 u84 84) u127 127),Z1125,Z1125⟩,⟨(R Z2162 u46 46),Z5630,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3118 u122 122),(R Z7133 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4740 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,(R Z5223 u93 93),Z1427,Z1427⟩,⟨(R u126 Z2384 126),Z5845,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,(R Z7753 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z647,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),Z647,Z647⟩,⟨(R u65 Z1695 65),(R Z5350 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z6316,Z2642,Z2642⟩,Z3649⟩,⟨⟨(R u65 Z845 65),(R (R Z4951 u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),(R Z5487 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6892,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4367 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 Z1189 56),(R (R Z5098 u84 84) u117 117),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u107 Z2225 107),(R Z5671 u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3202 126),(R Z7322 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z387,(R (R (R Z4760 u12 12) u76 76) u84 84),Z387,Z387⟩,⟨(R u126 Z1546 126),Z5258,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2429,Z6031,Z2429,Z2429⟩,Z3472⟩,⟨⟨Z690,(R (R (R Z4848 u12 12) u76 76) u127 127),Z690,Z690⟩,⟨Z1749,(R (R Z5381 u90 90) u127 127),Z1749,Z1749⟩,⟨Z2666,Z6428,Z2666,Z2666⟩,Z3725⟩,⟨⟨Z940,(R Z4972 u93 93),Z940,Z940⟩,⟨(R Z1973 u104 104),(R Z5521 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2936 57),Z6940,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4427,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5138 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2264 u12 12) u43 43),Z5730,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3317,(R Z7527 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z450,(R (R Z4782 u12 12) u76 76),Z450,Z450⟩,⟨Z1606,(R Z5297 u127 127),Z1606,Z1606⟩,⟨(R Z2502 u104 104),Z6127,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3566⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1799 107),(R Z5426 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2720,Z6532,Z2720,Z2720⟩,Z3762⟩,⟨⟨Z1041,Z5002,Z1041,Z1041⟩,⟨(R u71 Z2019 71),(R (R Z5547 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),Z7064,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1104,(R Z5047 u117 117),Z1104,Z1104⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5598,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7100,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z296,(R Z4647 u127 127),Z296,Z296⟩,⟨Z1375,(R Z5197 u90 90),Z1375,Z1375⟩,⟨(R Z2319 u46 46),(R (R Z5785 u117 117) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3385,Z7687,Z3385,Z3385⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4806 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1657,(R (R Z5333 u90 90) u93 93),Z1657,Z1657⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6256 u28 28),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3618⟩,⟨⟨(R Z809 u76 76),(R Z4923 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u68 Z1864 68),Z5462,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6700,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4272 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u122 122),(R Z5637 u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3124,Z7146,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4746 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5233 u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2391 126),(R Z5864 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,Z7791,Z3445,Z3445⟩⟩,⟨⟨Z652,(R (R Z4830 u12 12) u76 76),Z652,Z652⟩,⟨(R u65 Z1704 65),(R (R Z5362 u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z6348,Z2647,Z2647⟩,Z3672⟩,⟨⟨(R u65 Z853 65),Z4955,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1925 40),(R Z5499 u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6897,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4380 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1198 56),(R (R Z5107 u84 84) u93 93),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u107 Z2233 107),Z5691,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3209 126),(R Z7444 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1557,(R Z5264 u117 117),Z1557,Z1557⟩,⟨(R u107 Z2440 107),Z6044,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3503⟩,⟨⟨Z702,(R (R Z4854 u12 12) u76 76),Z702,Z702⟩,⟨(R u114 Z1755 114),(R Z5398 u90 90),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2674,Z6452,Z2674,Z2674⟩,Z3732⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z4979,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1977,(R Z5530 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z6972 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨Z259,Z4444,Z259,Z259⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5146 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2270 107),(R Z5737 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3323,(R Z7578 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5312 u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2506 u104 104),Z6176,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3572⟩,⟨⟨Z773,(R (R (R Z4885 u12 12) u76 76) u117 117),Z773,Z773⟩,⟨(R u40 Z1819 40),Z5431,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2729,(R Z6548 u28 28),Z2729,Z2729⟩,Z3787⟩,⟨⟨Z1049,Z5010,Z1049,Z1049⟩,⟨(R Z2024 u104 104),(R Z5561 u93 93),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2962 121),Z7071,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4139 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,(R (R Z5057 u84 84) u90 90),Z1110,Z1110⟩,⟨(R u121 Z2128 121),Z5609,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3092 u64 64),Z7116,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4731 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1386,(R Z5206 u90 90),Z1386,Z1386⟩,⟨Z2339,Z5821,Z2339,Z2339⟩,⟨Z3412,Z7728,Z3412,Z3412⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4814 u12 12) u76 76) u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1666 1),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6272,Z2613,Z2613⟩,Z3633⟩,⟨⟨(R u1 Z817 1),Z4935,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z5468,Z1885,Z1885⟩,⟨(R u56 Z2827 56),Z6884,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4300 u90 90) u117 117),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1141 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u122 122),(R Z5652 u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7172,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1461,Z5245,Z1461,Z1461⟩,⟨Z2404,Z5878,Z2404,Z2404⟩,⟨Z3452,Z7842,Z3452,Z3452⟩⟩,⟨⟨Z663,(R (R Z4836 u12 12) u76 76),Z663,Z663⟩,⟨Z1723,(R (R Z5369 u90 90) u117 117),Z1723,Z1723⟩,⟨Z2655,Z6400,Z2655,Z2655⟩,Z3691⟩,⟨⟨Z864,Z4961,Z864,Z864⟩,⟨(R u40 Z1937 40),(R Z5509 u93 93),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6922 u28 28),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,Z3882⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4392 u93 93),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1203,(R Z5119 u84 84),Z1203,Z1203⟩,⟨(R u107 Z2239 107),(R (R Z5704 u117 117) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3232 u64 64),Z7457,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4771 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1566,(R Z5273 u117 117),Z1566,Z1566⟩,⟨Z2461,Z6060,Z2461,Z2461⟩,Z3519⟩,⟨⟨(R u71 Z736 71),(R (R Z4860 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1760,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1760,Z1760⟩,⟨(R u56 Z2684 56),Z6472,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3738⟩,⟨⟨Z971,Z4984,Z971,Z971⟩,⟨(R u7 Z1990 7),(R Z5535 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6995 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,Z4524,Z268,Z268⟩,⟨(R Z1312 u28 28),(R (R Z5153 u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2276 107),(R (R Z5749 u117 117) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3335,(R Z7591 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4791 u12 12) u76 76) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1638,(R Z5316 u90 90),Z1638,Z1638⟩,⟨(R u57 Z2522 57),Z6192,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3589⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u40 Z1829 40),(R Z5439 u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2741,Z6588,Z2741,Z2741⟩,Z3805⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5016,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5567 u93 93),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7075,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4089,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,(R Z5032 u117 117),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R (R Z5580 u93 93) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z7082,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z289,Z4564,Z289,Z289⟩,⟨Z1360,(R Z5173 u84 84),Z1360,Z1360⟩,⟨(R Z2294 u76 76),(R Z5767 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3373,Z7612,Z3373,Z3373⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1650,(R Z5325 u90 90),Z1650,Z1650⟩,⟨(R u121 Z2548 121),Z6224,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3596⟩,⟨⟨Z798,(R (R Z4907 u84 84) u93 93),Z798,Z798⟩,⟨(R u68 Z1848 68),(R Z5450 u117 117),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6632,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4201,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R Z5065 u84 84),Z1121,Z1121⟩,⟨(R Z2157 u46 46),(R Z5616 u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3115,(R Z7128 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,(R Z5218 u117 117),Z1391,Z1391⟩,⟨(R u126 Z2377 126),(R (R Z5834 u117 117) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,(R Z7742 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z632,(R (R (R Z4821 u12 12) u76 76) u93 93),Z632,Z632⟩,⟨(R u65 Z1689 65),(R Z5345 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6300,Z2632,Z2632⟩,Z3644⟩,⟨⟨(R u1 Z830 1),(R Z4942 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1902,Z5483,Z1902,Z1902⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6889,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z5092 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2222 107),Z5661,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3198 126),Z7300,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1472 u30 30),(R Z5254 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2426 u15 15) u43 43),Z5910,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,Z3469⟩,⟨⟨Z679,(R (R Z4844 u12 12) u76 76),Z679,Z679⟩,⟨Z1743,(R Z5377 u90 90),Z1743,Z1743⟩,⟨Z2661,(R Z6412 u28 28),Z2661,Z2661⟩,Z3710⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4968 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1968,(R (R Z5517 u93 93) u117 117),Z1968,Z1968⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6936 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,(R Z5131 u84 84),Z1235,Z1235⟩,⟨Z2254,Z5725,Z2254,Z2254⟩,⟨(R u126 Z3303 126),(R Z7491 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z436,(R (R Z4777 u12 12) u76 76),Z436,Z436⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5290,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2490,Z6100,Z2490,Z2490⟩,Z3545⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),(R Z5421 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2700,Z6512,Z2700,Z2700⟩,Z3756⟩,⟨⟨Z1023,Z4991,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z5543 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z7060,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4096,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1101 u30 30),(R Z5038 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2115 121),Z5591,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z7096,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z293,Z4624,Z293,Z293⟩,⟨Z1370,(R Z5193 u90 90),Z1370,Z1370⟩,⟨Z2313,(R Z5773 u127 127),Z2313,Z2313⟩,⟨Z3380,(R Z7633 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z531,(R (R Z4802 u12 12) u76 76),Z531,Z531⟩,⟨Z1654,(R (R Z5329 u90 90) u93 93),Z1654,Z1654⟩,⟨(R u114 Z2596 114),Z6244,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3614⟩,⟨⟨(R Z806 u76 76),(R (R Z4917 u84 84) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1858,Z5457,Z1858,Z1858⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6664,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3833⟩⟩,⟨⟨⟨Z35,(R Z4251 u127 127),Z35,Z35⟩,⟨Z1126,(R (R Z5073 u84 84) u90 90),Z1126,Z1126⟩,⟨Z2171,(R Z5631 u127 127),Z2171,Z2171⟩,⟨(R Z3119 u122 122),(R Z7134 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4741 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5224 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z5846 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,(R Z7757 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4826 u12 12) u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1698 65),(R (R Z5351 u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,Z6324,Z2644,Z2644⟩,Z3651⟩,⟨⟨(R u65 Z847 65),(R Z4952 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1922 u117 117),Z5489,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6893,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4371 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R (R Z5101 u84 84) u127 127),Z1193,Z1193⟩,⟨(R u107 Z2226 107),Z5680,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3203 126),(R Z7358 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5260,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u107 Z2432 107),Z6032,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3475⟩,⟨⟨Z699,(R (R Z4849 u12 12) u76 76),Z699,Z699⟩,⟨(R u114 Z1750 114),(R (R Z5393 u90 90) u117 117),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u56 Z2671 56),Z6440,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3726⟩,⟨⟨Z943,(R (R Z4975 u93 93) u117 117),Z943,Z943⟩,⟨(R Z1974 u104 104),(R Z5522 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2937 57),Z6942,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R (R Z3985 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4437,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1253 57),(R Z5140 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z5731 u127 127),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3318,(R Z7529 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z458,(R (R (R Z4783 u12 12) u76 76) u127 127),Z458,Z458⟩,⟨Z1614,(R Z5303 u117 117),Z1614,Z1614⟩,⟨Z2503,(R Z6132 u28 28),Z2503,Z2503⟩,Z3568⟩,⟨⟨Z754,(R (R Z4881 u12 12) u76 76),Z754,Z754⟩,⟨(R u107 Z1805 107),(R (R Z5427 u93 93) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2722,(R Z6533 u28 28),Z2722,Z2722⟩,Z3763⟩,⟨⟨Z1044,Z5005,Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z5549 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2959 121),Z7067,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4041 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4119 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R Z5050 u127 127),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5601,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3059 121),Z7105,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z297,(R Z4659 u117 117),Z297,Z297⟩,⟨Z1376,(R Z5200 u90 90),Z1376,Z1376⟩,⟨(R Z2320 u46 46),(R Z5788 u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,(R Z7688 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z599,(R (R (R Z4809 u12 12) u76 76) u117 117),Z599,Z599⟩,⟨Z1658,(R (R Z5335 u90 90) u93 93),Z1658,Z1658⟩,⟨(R (R u114 Z2610 114) u122 122),Z6260,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3619⟩,⟨⟨(R Z810 u76 76),Z4924,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1865 u104 104),(R Z5463 u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 Z2818 126),Z6708,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4275 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u122 122),(R Z5643 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7156,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5234 u93 93) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2393 126),(R (R Z5865 u117 117) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z7821,Z3446,Z3446⟩⟩,⟨⟨Z653,(R (R Z4831 u12 12) u76 76),Z653,Z653⟩,⟨Z1706,(R Z5363 u90 90),Z1706,Z1706⟩,⟨Z2649,Z6356,Z2649,Z2649⟩,Z3675⟩,⟨⟨(R u65 Z854 65),Z4956,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1928 40),(R Z5502 u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u56 Z2882 56),Z6898,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3879⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R Z4383 u93 93),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u56 Z1200 56),(R (R Z5108 u84 84) u93 93),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2236 107),(R Z5692 u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R Z3210 u122 122) 126),(R Z7447 u28 28),(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1560,Z5266,Z1560,Z1560⟩,⟨(R Z2451 u127 127),Z6048,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3505⟩,⟨⟨Z703,(R (R (R Z4855 u12 12) u76 76) u117 117),Z703,Z703⟩,⟨Z1756,(R Z5401 u90 90),Z1756,Z1756⟩,⟨Z2675,Z6460,Z2675,Z2675⟩,Z3733⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4980,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5531 u93 93) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z2941 57),(R Z6982 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3997 u12 12) u76 76)⟩⟩,⟨⟨⟨Z262,(R Z4455 u117 117),Z262,Z262⟩,⟨Z1296,(R Z5149 u84 84),Z1296,Z1296⟩,⟨(R u107 Z2271 107),(R Z5743 u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3326,(R Z7588 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z473,(R (R (R Z4787 u12 12) u76 76) u90 90),Z473,Z473⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5313 u90 90) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6180,Z2507,Z2507⟩,Z3574⟩,⟨⟨Z774,(R (R Z4887 u12 12) u76 76),Z774,Z774⟩,⟨Z1820,Z5433,Z1820,Z1820⟩,⟨Z2731,(R Z6568 u28 28),Z2731,Z2731⟩,Z3789⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z5011 u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u40 Z2031 40),(R (R Z5562 u93 93) u117 117),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u121 Z2963 121),(R Z7072 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4183 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5058 u84 84),Z1114,Z1114⟩,⟨Z2136,Z5610,Z2136,Z2136⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7118 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1387,(R (R Z5207 u90 90) u127 127),Z1387,Z1387⟩,⟨Z2342,(R Z5822 u127 127),Z2342,Z2342⟩,⟨Z3413,Z7729,Z3413,Z3413⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4815 u12 12) u76 76) u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1669 1),(R Z5340 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2619,Z6284,Z2619,Z2619⟩,Z3635⟩,⟨⟨(R u1 Z819 1),(R Z4937 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1888,(R Z5469 u117 117),Z1888,Z1888⟩,⟨(R u56 Z2830 56),Z6885,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4307 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1143 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2217 107),Z5653,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1464,Z5247,Z1464,Z1464⟩,⟨Z2409,Z5894,Z2409,Z2409⟩,⟨Z3454,Z7851,Z3454,Z3454⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4837 u12 12) u76 76) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1734,(R Z5371 u90 90),Z1734,Z1734⟩,⟨Z2656,Z6404,Z2656,Z2656⟩,Z3692⟩,⟨⟨Z866,(R Z4962 u117 117),Z866,Z866⟩,⟨(R Z1949 u46 46),(R Z5510 u93 93),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 (R u40 Z2890 40) 56),Z6924,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z4393 u93 93),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1222,(R Z5120 u84 84),Z1222,Z1222⟩,⟨(R u107 Z2240 107),(R Z5707 u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3233 u64 64),Z7458,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4772 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1568,Z5275,Z1568,Z1568⟩,⟨(R u40 Z2463 40),Z6068,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3522⟩,⟨⟨(R u71 Z739 71),(R (R Z4861 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R (R Z5417 u90 90) u127 127),Z1765,Z1765⟩,⟨(R u56 Z2685 56),Z6484,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3739⟩,⟨⟨Z974,Z4986,Z974,Z974⟩,⟨(R u7 Z1992 7),(R Z5537 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z6999 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,Z4527,Z269,Z269⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5156 u84 84) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2279,(R Z5752 u127 127),Z2279,Z2279⟩,⟨Z3337,(R Z7593 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4792 u12 12) u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1639,(R Z5319 u90 90),Z1639,Z1639⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6196 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3591⟩,⟨⟨(R Z782 u15 15),(R (R (R Z4899 u12 12) u76 76) u117 117),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u40 Z1830 40),Z5441,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2743,Z6592,Z2743,Z2743⟩,Z3806⟩,⟨⟨Z1076,Z5019,Z1076,Z1076⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R Z5568 u93 93) u117 117),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7076,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4067 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29318 ok29318)
