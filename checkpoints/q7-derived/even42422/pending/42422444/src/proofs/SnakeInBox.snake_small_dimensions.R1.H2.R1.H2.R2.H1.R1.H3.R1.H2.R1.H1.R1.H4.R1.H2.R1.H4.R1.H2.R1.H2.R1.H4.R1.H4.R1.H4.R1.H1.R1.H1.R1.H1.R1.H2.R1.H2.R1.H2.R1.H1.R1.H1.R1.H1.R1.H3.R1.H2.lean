import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 123155771818012) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 134705744773128) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 999900282681540634) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 119852807651339) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 9150611975841031946284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 666607517547266056) (lf 16040714443) (lf 16040714443)) (node (lf 1941725) (lf 8781442903887011250214) (lf 1941725) (lf 1941725))) (node (node (lf 7748434236364146507923) (lf 1026940568519524363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8486484158687564480566) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 8781559980984648679432) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 7453376422963449479230) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305635340) (lf 900822184887795736) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732417495893667069982) (lf 8043735289215570313288) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 195720855199842) (lf 7674566191972782178324) (lf 195720855199842) (lf 195720855199842)) (lf 3391821))) (node (node (node (lf 1204357) (lf 4295163915) (lf 1204357) (lf 1204357)) (node (lf 29140078338053) (lf 1026943870812586012) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206509478091) (lf 909811794976522266) (lf 129206509478091) (lf 129206509478091)) (node (lf 24696963152) (lf 7453250305681208459296) (lf 24696963152) (lf 24696963152))) (node (node (lf 112710479093893) (lf 954863185889493046) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511141) (lf 15032909876) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329751240) (lf 6125039683181291503624) (lf 123159329751240) (lf 123159329751240)) (node (lf 3187075) (lf 8781559997477323096102) (lf 3187075) (lf 3187075))) (node (node (lf 116558702747780) (lf 136354475368568) (lf 116558702747780) (lf 116558702747780)) (node (lf 11437512784544503578662) (lf 1116994970222854202) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8265136760400524181660) (lf 7674512144379207122956) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522857)) (node (node (lf 121506840682637) (lf 981894675969933336) (lf 121506840682637) (lf 121506840682637)) (node (lf 5570617411) (lf 9150639012831959007304) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777123) (lf 7453376399873705295892) (lf 131407277777123) (lf 131407277777123)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 819740897712504843) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 9150404810258172526636) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495239061920104460) (lf 1103496269055787046) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859763) (lf 8781559994178788212768) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 112155286831115) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 1053958868151468084) (lf 4228259887) (lf 4228259887)) (node (lf 1531287650685304852) (lf 7674593206973476683784) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3260681) (lf 936849889374634032) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346057) (lf 1053928081825431576) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515702) (lf 1117015865373425722) (lf 1515702) (lf 1515702)) (node (lf 14967070879) (lf 7453232280287582666764) (lf 14967070879) (lf 14967070879)) (lf 3473717)) (node (node (lf 6375596059) (lf 1117012562409111576) (lf 6375596059) (lf 6375596059)) (node (lf 15369609417) (lf 1053965472334954580) (lf 15369609417) (lf 15369609417)) (node (lf 136904835915977) (lf 7453232285785140805654) (lf 136904835915977) (lf 136904835915977)) (lf 3539301))) (node (node (node (lf 319495) (lf 123156846141484) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 8633977040986658373676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1103492972131467326) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161204) (lf 792723700276658212) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288604689) (lf 1053954470104891403) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 900819985864589366) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 936849886690279432) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162391) (lf 104465953390654) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 119852807651352) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 1035944469373550656) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 5903633724897170210836) (lf 6913040483) (lf 6913040483)) (lf 3375425)) (node (node (lf 35736342732825) (lf 981870486713958428) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027628456416746422278) (lf 9150639028225121796196) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407546245291) (lf 1044946174291296278) (lf 131407546245291) (lf 131407546245291)) (lf 3539313)))) (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 8043681221830785957916) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147913) (lf 765688910319009804) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960527) (lf 7674755346455666966554) (lf 7449960527) (lf 7449960527))) (node (node (lf 614411) (lf 15033524276) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 954863182198259764) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 6124994647185017716744) (lf 1712209) (lf 1712209)) (node (lf 17248936159) (lf 936849888703545382) (lf 17248936159) (lf 17248936159))) (node (node (lf 46732801155093) (lf 1053962166686400523) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 1053965470321688630) (lf 12550856883) (lf 12550856883)) (node (lf 990912328639266970) (lf 1071984263790706696) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211553) (lf 1044946176975650878) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 123157785034776) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325111) (lf 1008926176720928840) (lf 12819325111) (lf 12819325111)) (node (lf 128108474425509) (lf 6493992585651732906004) (lf 128108474425509) (lf 128108474425509)) (lf 3211601))) (node (node (node (lf 1335431) (lf 116553869885451) (lf 1335431) (lf 1335431)) (node (lf 94569074278532) (lf 9150611967044938924060) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206509461699) (lf 1103478676735262756) (lf 129206509461699) (lf 129206509461699)) (node (lf 958563) (lf 909828290536620064) (lf 958563) (lf 958563))) (node (node (lf 918820095354028164) (lf 1035927979182309430) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304007577741) (lf 954873077803057204) (lf 130304007577741) (lf 130304007577741)) (node (lf 1745107) (lf 7453205256490795139080) (lf 1745107) (lf 1745107)) (node (lf 3293443) (lf 828759099868315690) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856673923078) (lf 1053968763756265483) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101717107957927) (lf 8486403096093294919738) (lf 101717107957927) (lf 101717107957927)) (node (lf 192420910841886) (lf 8781316788803793485836) (lf 192420910841886) (lf 192420910841886)) (lf 3260715)) (node (node (lf 8117288054694580748428) (lf 1053952271081603096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1859779) (lf 8486484170782192386124) (lf 1859779) (lf 1859779)) (node (lf 131407277777063) (lf 1044946174157078548) (lf 131407277777063) (lf 131407277777063)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 954848888546885643) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 9150422824656682041388) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832738507) (lf 1103492970789290026) (lf 14832738507) (lf 14832738507)) (node (lf 991349) (lf 1071984265401319456) (lf 991349) (lf 991349))) (node (node (lf 1695879) (lf 119852807749643) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 1035947767908483124) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364884) (lf 828755799051681800) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244301) (lf 7453340386469849055280) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233353) (lf 900814488306286616) (lf 48930482233353) (lf 48930482233353)) (node (lf 16644513974) (lf 954873077803057216) (lf 16644513974) (lf 16644513974)) (node (lf 141302345490641) (lf 7453277316283856453644) (lf 141302345490641) (lf 141302345490641)) (lf 3408183)) (node (node (lf 10805829787) (lf 136354475212824) (lf 10805829787) (lf 10805829787)) (node (lf 15369674957) (lf 1026943874973335642) (lf 15369674957) (lf 15369674957)) (node (lf 128108541542600) (lf 792716003695263766) (lf 128108541542600) (lf 128108541542600)) (lf 3539303))) (node (node (node (lf 1368199) (lf 1035922479140667403) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 1008922876306948140) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 5460866824533992112136) (lf 5302214727) (lf 5302214727)) (node (lf 140754200461544) (lf 127555698196516) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1543675923) (lf 981901273039798283) (lf 1543675923) (lf 1543675923)) (node (lf 4362477615) (lf 7822320307239519846454) (lf 4362477615) (lf 4362477615)) (node (lf 1794139) (lf 7305766411889671651336) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 108863999901766) (lf 3293463) (lf 3293463))) (node (node (lf 6862900449933387776138) (lf 128649974415384) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 1026940568519524416) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7181459491) (lf 675621313871790100) (lf 7181459491) (lf 7181459491)) (lf 3506497)) (node (node (lf 10625612834976808763408) (lf 1116978477548339228) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13893181639) (lf 1103469878763061256) (lf 13893181639) (lf 13893181639)) (node (lf 131407411765419) (lf 828750302701420570) (lf 131407411765419) (lf 131407411765419)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 85771235328024) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 9150503880653881835548) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035209) (lf 1103472078591655956) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943847) (lf 6125057710773940551712) (lf 16040943847) (lf 16040943847))) (node (node (lf 1663115) (lf 126453166161972) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458380) (lf 1116992771199516724) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436416017) (lf 7453160220494521352200) (lf 5436416017) (lf 5436416017)) (node (lf 17181819102) (lf 1071957877524906022) (lf 17181819102) (lf 17181819102))) (node (node (lf 83418980732527781374738436) (lf 125359358771211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 9150611981338590085174) (lf 12550824083) (lf 12550824083)) (node (lf 14832853197) (lf 6051198665889813790732) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 1044949476047454278) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186389) (lf 1116994970222805016) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819292319) (lf 9150566955237920948296) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 7453232284685629177876) (lf 15638241445) (lf 15638241445)) (lf 3424597))) (node (node (node (lf 1597579) (lf 15033491480) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 954857684640104492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634004080183119200394) (lf 134701180977188) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974899) (lf 7453340377673756033056) (lf 974899) (lf 974899))) (node (node (lf 139275) (lf 954865381221548043) (lf 139275) (lf 139275)) (node (lf 8707709976289488486564) (lf 1035937872303685684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794259) (lf 7305649318299359805448) (lf 1794259) (lf 1794259)) (node (lf 3449251) (lf 101166478983210) (lf 3449251) (lf 3449251))) (node (node (lf 12282159251) (lf 819740897712504856) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 1008922877246472250) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 828747003226963980) (lf 1843423) (lf 1843423)) (lf 3391789)) (node (node (lf 8117414157133615890572) (lf 981901273039798296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 1117015866581385292) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 828750302432985110) (lf 127008828350631) (lf 127008828350631)) (lf 3277151))) (node (node (node (lf 11074117765) (lf 1116978478823964700) (lf 11074117765) (lf 11074117765)) (node (lf 3288653833) (lf 123156845559852) (lf 3288653833) (lf 3288653833)) (node (lf 15906513101) (lf 909823889604427824) (lf 15906513101) (lf 15906513101)) (node (lf 2040053) (lf 747687704002871332) (lf 2040053) (lf 2040053))) (node (node (lf 927837191354269830) (lf 125351036977163) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 11879702695) (lf 126458870415412) (lf 11879702695) (lf 11879702695)) (node (lf 14966907031) (lf 828759097586614280) (lf 14966907031) (lf 14966907031)) (node (lf 3211535) (lf 909823887658270768) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 1026915279751708696) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 1035937872303685696) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 141302345375905) (lf 101164465717260) (lf 141302345375905) (lf 141302345375905)) (lf 3440955)) (node (node (lf 10671579287) (lf 7822194192156302082076) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964864194) (lf 8486529214475047567450) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 61030076604459) (lf 999900282413105174) (lf 61030076604459) (lf 61030076604459)) (lf 3457387))) (node (node (node (lf 4899086345) (lf 1116987274916986924) (lf 4899086345) (lf 4899086345)) (node (lf 102816082649251) (lf 8412697176895033917484) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731143) (lf 630578720528236552) (lf 7449731143) (lf 7449731143)) (node (lf 3113076) (lf 1071984265669754916) (lf 3113076) (lf 3113076))) (node (node (lf 10403094675) (lf 123159530078219) (lf 10403094675) (lf 10403094675)) (node (lf 4362477613) (lf 9150485880549023481910) (lf 4362477613) (lf 4362477613)) (node (lf 1558297154224209946) (lf 7674737322161552801800) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162395) (lf 999910180299456586) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539877081226) (lf 918834384642424856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12684992669) (lf 128657893703744) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 6051252713483388846100) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 123156108132508) (lf 8043600157037493141532) (lf 123156108132508) (lf 123156108132508)) (node (lf 8486430125394151096454) (lf 1103478674856214536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458493610) (lf 7453232287984164061210) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 9328558104) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 9150539909450900865052) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979639883) (lf 134705744871444) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 6494001599448057430048) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000833945388945089052676) (lf 136347495333899) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1116994970222805044) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 7305604282303086018568) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105593) (lf 7674755353052736733222) (lf 2105593) (lf 2105593))) (node (node (lf 954848892909928580) (lf 128657893941354) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363716796102272647188) (lf 954865381221597242) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101304989) (lf 828743704692031500) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 127557308186704) (lf 3326247) (lf 3326247))) (node (node (lf 88521223348365) (lf 15032909848) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028256) (lf 1117015866312949832) (lf 175926223028256) (lf 175926223028256)) (node (lf 65428391780423) (lf 909828289731313684) (lf 65428391780423) (lf 65428391780423)) (lf 3178841))) (node (node (node (lf 7158066364012550996100) (lf 136348770959384) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1116987273641361452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1103478676869480486) (lf 1679437) (lf 1679437)) (node (lf 13651122103079349665842) (lf 7674755349754201849888) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 253963) (lf 1035930175722176523) (lf 253963) (lf 253963)) (node (lf 8707709976289488437388) (lf 1117004865827602484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 1044925282630533128) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 909820589123387434) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 954848888546885656) (lf 13745439023113) (lf 13745439023113)) (node (lf 855785096552530086) (lf 9150566947541339553850) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14967070927) (lf 7453205258689818394636) (lf 14967070927) (lf 14967070927)) (lf 3522861)) (node (node (lf 4228128799) (lf 123159932780568) (lf 4228128799) (lf 4228128799)) (node (lf 14295867587) (lf 8486484175180238897236) (lf 14295867587) (lf 14295867587)) (node (lf 1044962122311188646) (lf 1044923084546768918) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3375461))) (node (node (node (lf 1351813) (lf 900814492802809900) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 8043681230626878980140) (lf 1400875) (lf 1400875)) (node (lf 14832738445) (lf 127555160940592) (lf 14832738445) (lf 14832738445)) (node (lf 8121147447) (lf 1044928583044513828) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 123158724673547) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 1117019159478976564) (lf 12819226795) (lf 12819226795)) (node (lf 14899789974) (lf 792708307113869320) (lf 14899789974) (lf 14899789974)) (node (lf 3326223) (lf 936845485422542896) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 4295393304) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559963) (lf 1117004865827602496) (lf 105016045559963) (lf 105016045559963)) (node (lf 9445746397716005126304) (lf 7674755338759085572108) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244351)) (node (node (lf 14966579351) (lf 9150359765465805717532) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964814980) (lf 1053967672163516516) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1630361895557480490) (lf 891795195497594902) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408241))) (node (node (node (lf 109960357789828) (lf 109960491499572) (lf 109960357789828) (lf 109960357789828)) (node (lf 6862972516324592599178) (lf 1035951071141085228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 6124985639985762959368) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 7305703377987562766374) (lf 2105533) (lf 2105533))) (node (node (lf 12013723795) (lf 1053958868151468043) (lf 12013723795) (lf 12013723795)) (node (lf 11879694508) (lf 8634031089679745056822) (lf 11879694508) (lf 11879694508)) (node (lf 121510733373595) (lf 7674755336560062316552) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293467) (lf 127557308973136) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 1026920777309929496) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 1117019159478976576) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442819) (lf 828750302298767380) (lf 15772442819) (lf 15772442819)) (lf 3408201)) (node (node (lf 2617548835) (lf 8412553052910864777244) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 1103492968507588616) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726093) (lf 7453277323980437848090) (lf 15906726093) (lf 15906726093)) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 1026906483658850332) (lf 11476967587) (lf 11476967587)) (node (lf 13490512009) (lf 1103512759717183496) (lf 13490512009) (lf 13490512009)) (node (lf 1067481769849749676) (lf 127555698114586) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 106507) (lf 15032811527) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 9150638997438796218412) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1044916486537379848) (lf 14966972615) (lf 14966972615)) (node (lf 1941693) (lf 855785095410728998) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 1026940571136852058) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 9150566945342316298294) (lf 3691421747) (lf 3691421747)) (node (lf 999920078253867210) (lf 936823495189987336) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490077) (lf 7674755366246876266558) (lf 3490077) (lf 3490077))) (node (node (lf 1279038238836817932) (lf 918836583665713176) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732412989545260630046) (lf 1008922878185996360) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603345245797105700) (lf 720657310145576980) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3457357))) (node (node (node (lf 1335429) (lf 109960223064088) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 1035951070067343388) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1103492969715548186) (lf 120410282221763) (lf 120410282221763)) (node (lf 24696963120) (lf 7453277327278972731424) (lf 24696963120) (lf 24696963120))) (node (node (lf 112711552835717) (lf 981884780365135883) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 125351036977204) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329734856) (lf 6493974564656153624584) (lf 123159329734856) (lf 123159329734856)) (node (lf 3195139) (lf 936839987864404006) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1035953265466703883) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 8043681238323460374586) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 666609716570521612) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 103914386137229) (lf 123158724673560) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630403) (lf 8043735291414593568844) (lf 1630403) (lf 1630403)) (node (lf 128108608643271) (lf 7674755343157132083220) (lf 128108608643271) (lf 128108608643271)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 837755296490422283) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 7379535393577343860780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 182524098199564) (lf 134701315194918) (lf 182524098199564) (lf 182524098199564)) (node (lf 1728691) (lf 936836689329520672) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 116553870213131) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 1117009263874179124) (lf 7449485359) (lf 7449485359)) (node (lf 1531287650886656020) (lf 747672310840082440) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 3326217) (lf 101166881636400) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 1116978477548142616) (lf 18143619751945) (lf 18143619751945)) (node (lf 16644513974) (lf 9150611983537613340730) (lf 16644513974) (lf 16644513974)) (node (lf 1827023) (lf 828755799320117260) (lf 1827023) (lf 1827023)) (lf 3506485)) (node (node (lf 4228112407) (lf 125359358771224) (lf 4228112407) (lf 4228112407)) (node (lf 15369674953) (lf 1117015867118256212) (lf 15369674953) (lf 15369674953)) (node (lf 136904835899593) (lf 747680007421476886) (lf 136904835899593) (lf 136904835899593)) (lf 3359079))) (node (node (node (lf 581639) (lf 123156845395979) (lf 581639) (lf 581639)) (node (lf 90068884532267570048622602) (lf 9150485875051465343020) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 936859781019861066) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264583256) (lf 1044931881579446308) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436088337) (lf 1117004865827602439) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 954863182198341686) (lf 1450033) (lf 1450033)) (node (lf 66526426767385) (lf 101164197281800) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211543) (lf 127556101013566) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 15032811544) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221098) (lf 1053958868151468096) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 7181475939) (lf 6124994653782087483412) (lf 7181475939) (lf 7181475939)) (lf 3408193)) (node (node (lf 35736342700049) (lf 123155771719708) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217785703672605851654) (lf 1103458883646619656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307900137643) (lf 8781559988681230073878) (lf 130307900137643) (lf 130307900137643)) (lf 3359091)))) (node (node (node (node (lf 155655) (lf 9059893259) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 1008916278163341340) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 1103478675124649996) (lf 15638077641) (lf 15638077641)) (node (lf 7449960495) (lf 909811793030365210) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155211) (lf 125351036878859) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 981884780365135924) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523156041) (lf 6493929528659879837704) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248936127) (lf 101166210547750) (lf 17248936127) (lf 17248936127))) (node (node (lf 46732801187861) (lf 1117012562409111563) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 1117015865104990262) (lf 12282388643) (lf 12282388643)) (node (lf 999919527894007962) (lf 5534689831825006821388) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244321) (lf 8781560010671462629438) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638235) (lf 1026922976333217816) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325103) (lf 8412697192288196706376) (lf 12819325103) (lf 12819325103)) (node (lf 15369789605) (lf 7453223277486374420500) (lf 15369789605) (lf 15369789605)) (lf 3244369))) (node (node (node (lf 1597575) (lf 116557561364504) (lf 1597575) (lf 1597575)) (node (lf 125355869642914) (lf 9150638988642703196188) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314800843) (lf 1103490771363348516) (lf 129207314800843) (lf 129207314800843)) (node (lf 958547) (lf 936849888300892192) (lf 958547) (lf 958547))) (node (node (lf 918828891447050372) (lf 102258876825611) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460010125) (lf 981894675969933364) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 7674566185375712411656) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 7453277332776530870314) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 1053968765970890854) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957911) (lf 9150485882748046737466) (lf 101717107957911) (lf 101717107957911)) (node (lf 1576312102422429726) (lf 6272568601973985820684) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3309867)) (node (node (lf 8117414157133615939732) (lf 1117002666804314136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624729795) (lf 9150566957436944203852) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 8781559987581718446100) (lf 128108608413863) (lf 128108608413863)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 954848892238331932) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 900814488306450476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980237) (lf 134702523875376) (lf 13758980237) (lf 13758980237)) (node (lf 958565) (lf 828753601907441700) (lf 958565) (lf 958565))) (node (node (lf 1433759) (lf 119856096297024) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1053962166686400564) (lf 4228243495) (lf 4228243495)) (node (lf 14967005383) (lf 7305676339897124077576) (lf 14967005383) (lf 14967005383)) (node (lf 3260685) (lf 7453376415266868084784) (lf 3260685) (lf 3260685))) (node (node (lf 10330573015638421438472) (lf 954857684640038936) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 2031801) (lf 981894675969933376) (lf 2031801) (lf 2031801)) (node (lf 123710025113761) (lf 1044931879968833548) (lf 123710025113761) (lf 123710025113761)) (lf 3522871)) (node (node (lf 10805829783) (lf 1117018059967332376) (lf 10805829783) (lf 10805829783)) (node (lf 14295867525) (lf 1035951074228093018) (lf 14295867525) (lf 14295867525)) (node (lf 136355080093896) (lf 909828289865531414) (lf 136355080093896) (lf 136355080093896)) (lf 3359083))) (node (node (node (lf 1630343) (lf 1035922481624170540) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 8486457131592242069548) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 5534653800828964536328) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410180968632) (lf 7453340379872779288612) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1812111379) (lf 981901276328181844) (lf 1812111379) (lf 1812111379)) (node (lf 4362477613) (lf 8043681236124437119030) (lf 4362477613) (lf 4362477613)) (node (lf 52232909840411) (lf 7453340364479616499720) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 127556637884486) (lf 3326231) (lf 3326231))) (node (node (lf 8043492070650799079562) (lf 136347495333912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 1035947767908483136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504023779) (lf 5903651739295679725588) (lf 15504023779) (lf 15504023779)) (lf 3522881)) (node (node (lf 123705863954589) (lf 6863008536317934354460) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503794375) (lf 1103472077786349576) (lf 15503794375) (lf 15503794375)) (node (lf 129207851638955) (lf 7453205266386399789082) (lf 129207851638955) (lf 129207851638955)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 94567060045848) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 8043735265026314502172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249747592) (lf 1103473178103300116) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407411994831) (lf 6493992592248802672672) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1155085) (lf 128651921014836) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 102258876825652) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396576851988690042896) (lf 7674521149379438624776) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17181819070) (lf 7453340380972290916390) (lf 17181819070) (lf 17181819070))) (node (node (lf 117108525670547) (lf 125359359090788) (lf 117108525670547) (lf 117108525670547)) (node (lf 837769598262853778) (lf 8634112154473037873206) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832853149) (lf 6124985642184786214924) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 127556637098054) (lf 3227943) (lf 3227943))) (node (node (lf 121506572230805) (lf 109955995140120) (lf 121506572230805) (lf 121506572230805)) (node (lf 860289795624386718) (lf 1026943873765376072) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15906676901) (lf 7453250299084138692628) (lf 15906676901) (lf 15906676901)) (lf 3473749))) (node (node (node (lf 1335443) (lf 15033524248) (lf 1335443) (lf 1335443)) (node (lf 125355869642884) (lf 981879282806980652) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478226456714) (lf 134705745002532) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811091) (lf 7453376406470775062560) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 981886979388424203) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 1117002666804314164) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 7453223270889304653832) (lf 1728707) (lf 1728707)) (node (lf 3482023) (lf 127555698245674) (lf 3482023) (lf 3482023))) (node (node (lf 12282224791) (lf 85766202163224) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 9150539925943575281722) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321375) (lf 7453178237092054122508) (lf 15101321375) (lf 15101321375)) (lf 3440941)) (node (node (lf 1302559) (lf 123159530078232) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 9150611993433217990732) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 7453205264187376533526) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 1155205) (lf 94561490010123) (lf 1155205) (lf 1155205)) (node (lf 3288637449) (lf 1026915279751872556) (lf 3288637449) (lf 3288637449)) (node (lf 14027432077) (lf 1103492971191943216) (lf 14027432077) (lf 14027432077)) (node (lf 2007269) (lf 1044926384021225508) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 136347495432203) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 128657893703732) (lf 12819243183) (lf 12819243183)) (node (lf 14899888326) (lf 7305703361494888349704) (lf 14899888326) (lf 14899888326)) (node (lf 3244303) (lf 8191264192615101841456) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 1053936877918584856) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 1053952271081603136) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214564942032) (lf 127555697999884) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506491)) (node (node (lf 12819095707) (lf 1008900885000323100) (lf 12819095707) (lf 12819095707)) (node (lf 954875284611940484) (lf 9150612001129799385178) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 1630363545429098570) (lf 127555698081814) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3285391))) (node (node (node (lf 4899151881) (lf 4295393291) (lf 4899151881) (lf 4899151881)) (node (lf 129204361715875) (lf 8486484153190006341676) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449862223) (lf 5534689829625983565832) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 828755801064947750) (lf 2105589) (lf 2105589))) (node (node (lf 12013707411) (lf 123159530528852) (lf 12013707411) (lf 12013707411)) (node (lf 4362477585) (lf 1008918478931460150) (lf 4362477585) (lf 4362477585)) (node (lf 1558295504352788506) (lf 891787498916200456) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 127556906319946) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 954863182198259736) (lf 1286173) (lf 1286173)) (node (lf 103916332482716) (lf 136354475212864) (lf 103916332482716) (lf 103916332482716)) (node (lf 15772475619) (lf 6125039689778361270292) (lf 15772475619) (lf 15772475619)) (lf 3227975)) (node (node (lf 15033704606) (lf 8412535038512355262492) (lf 15033704606) (lf 15033704606)) (node (lf 1646665) (lf 134702523547656) (lf 1646665) (lf 1646665)) (node (lf 1062978719843958954) (lf 6494019610548032061466) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064886702104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557138469) (lf 1008926173768138780) (lf 3557138469) (lf 3557138469)) (node (lf 99740291179273090748661770) (lf 1103478675795738646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 828753601639006240) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 136348770959412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 109955995140148) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322191048) (lf 7453178234893030866952) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105569) (lf 909818390100131878) (lf 2105569) (lf 2105569))) (node (node (lf 116558702747794) (lf 128657893703691) (lf 116558702747794) (lf 116558702747794)) (node (lf 1387172460461588500) (lf 981886979388473402) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832804045) (lf 7010429357724455305228) (lf 14832804045) (lf 14832804045)) (lf 3408169)) (node (node (lf 103914654638229) (lf 128649974513688) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926222913568) (lf 8634103157169387765832) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 936849887495585812) (lf 61029808136231) (lf 61029808136231)) (lf 3227993))) (node (node (node (lf 1089541) (lf 774704900767711243) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 7379517379178834346028) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921869) (lf 134702523793446) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 909815091565248544) (lf 2007251) (lf 2007251))) (node (node (lf 385035) (lf 1035930178205564986) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 981901273039798324) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 828753600028393480) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 1044946175633473578) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346069) (lf 981870486713761816) (lf 48929945346069) (lf 48929945346069)) (node (lf 855785096552530070) (lf 1026943872825851962) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1827035) (lf 7453223273088327909388) (lf 1827035) (lf 1827035)) (lf 3375413)) (node (node (lf 6375612447) (lf 1026940568519524376) (lf 6375612447) (lf 6375612447)) (node (lf 15369609411) (lf 9150566961834990714964) (lf 15369609411) (lf 15369609411)) (node (lf 1071983720075411622) (lf 7453223278585886048278) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391845))) (node (node (node (lf 1105927) (lf 918828887084204043) (lf 1105927) (lf 1105927)) (node (lf 32438613270563) (lf 1008916279237083180) (lf 32438613270563) (lf 32438613270563)) (node (lf 15906480269) (lf 134705745100848) (lf 15906480269) (lf 15906480269)) (node (lf 7986798647) (lf 828759099465662500) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 123158725222472) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 1117021358502264884) (lf 16040452267) (lf 16040452267)) (node (lf 122059885166742) (lf 1044931879700398088) (lf 122059885166742) (lf 122059885166742)) (node (lf 3178773) (lf 999895880608448560) (lf 3178773) (lf 3178773))) (node (node (lf 102815008792731) (lf 109955995041816) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 981901273039798336) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214564843680) (lf 909804096448970764) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3277119)) (node (node (lf 14966841503) (lf 819740897712701468) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276964864132) (lf 1117018066946818148) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 13355938164155175485482) (lf 7674755344256643710998) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441009))) (node (node (node (lf 109960357789828) (lf 112155286732811) (lf 109960357789828) (lf 109960357789828)) (node (lf 8633859947400709554314) (lf 1053965469650599980) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 6493920521460625080328) (lf 16040730831) (lf 16040730831)) (node (lf 2007277) (lf 7453277330577507614758) (lf 2007277) (lf 2007277))) (node (node (lf 14161207443) (lf 1117009263874179083) (lf 14161207443) (lf 14161207443)) (node (lf 11879694508) (lf 9150539923744552026166) (lf 11879694508) (lf 11879694508)) (node (lf 122610245066955) (lf 909801897425715208) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 130854232637528) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 1035927976698888216) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 1117021358502264896) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442787) (lf 7010483405318030360596) (lf 15772442787) (lf 15772442787)) (lf 3162443)) (node (node (lf 2885984291) (lf 9150422815860589019164) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 1103496267042521096) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 909828290133966874) (lf 15906726061) (lf 15906726061)) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 1116978477548437532) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035271) (lf 666609718516678668) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 7453340374375221149722) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 15033491508) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 837769590141796404) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 5903633718300100444168) (lf 16040714439) (lf 16040714439)) (node (lf 1810621) (lf 891813892429758502) (lf 1810621) (lf 1810621))) (node (node (lf 29139004497941) (lf 1035947767908483083) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 1026943872557416502) (lf 3959857203) (lf 3959857203)) (node (lf 999920078253867162) (lf 1044949471886704648) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522845) (lf 909831584239665214) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305586188) (lf 954865381221548056) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911309487) (lf 8412670170690432434248) (lf 105015911309487) (lf 105015911309487)) (node (lf 195720855199780) (lf 1044923084412551188) (lf 195720855199780) (lf 195720855199780)) (lf 3490125))) (node (node (node (lf 1597573) (lf 112155286503435) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1117015863360159772) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206375243971) (lf 101165808132128) (lf 129206375243971) (lf 129206375243971)) (node (lf 202317522141232) (lf 1044931881311010848) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 112711552966797) (lf 123157517230134) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 126450682822708) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 828750301493461000) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 999890383050309670) (lf 3252619) (lf 3252619))) (node (node (lf 84022336846697872777953286) (lf 1053967664244621323) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 1008916280176607290) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 192420910940238) (lf 8191020978444014092300) (lf 192420910940238) (lf 192420910940238)) (lf 3195179)) (node (node (lf 121506572181645) (lf 1026930672914726936) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 1008922878454431820) (lf 1663171) (lf 1663171)) (node (lf 128108608643239) (lf 909808494495481876) (lf 128108608643239) (lf 128108608643239)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 85766202163211) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1008908582655574060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 182524299550732) (lf 134705745018918) (lf 182524299550732) (lf 182524299550732)) (node (lf 134155586912434) (lf 1044949473497317408) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1302663) (lf 116557561364544) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 123159932780596) (lf 3154468903) (lf 3154468903)) (node (lf 14295916693) (lf 1044926382142177288) (lf 14295916693) (lf 14295916693)) (node (lf 3178765) (lf 127555698294832) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233365) (lf 94561490010136) (lf 48930482233365) (lf 48930482233365)) (node (lf 16644513974) (lf 9150639005135377612858) (lf 16644513974) (lf 16644513974)) (node (lf 1826975) (lf 7453250294686092181516) (lf 1826975) (lf 1826975)) (lf 3522869)) (node (node (lf 6375596055) (lf 126458870415384) (lf 6375596055) (lf 6375596055)) (node (lf 14295834757) (lf 9150611997831264501844) (lf 14295834757) (lf 14295834757)) (node (lf 1117020816129425608) (lf 7453250300183650320406) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408231))) (node (node (node (lf 1122439) (lf 123156846174252) (lf 1122439) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 8043699245025388494892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 127557308424272) (lf 6376005711) (lf 6376005711)) (node (lf 206716307144792) (lf 909828290805055524) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5436219409) (lf 1117004865827602443) (lf 5436219409) (lf 5436219409)) (node (lf 4362477615) (lf 981884780365217846) (lf 4362477615) (lf 4362477615)) (node (lf 1549287205720621080) (lf 127555697967112) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3227927) (lf 909835988728627270) (lf 3227927) (lf 3227927))) (node (node (lf 120407194820755) (lf 125351036878872) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221082) (lf 1117009263874179136) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181492323) (lf 828744804740546580) (lf 7181492323) (lf 7181492323)) (lf 3440961)) (node (node (lf 87045020344130017658339344) (lf 1026906483658752028) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736546106405347334) (lf 1103463281693196296) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407411962059) (lf 936831191771381782) (lf 131407411962059) (lf 131407411962059)) (lf 3424627)))) (node (node (node (node (lf 548871) (lf 85770966892568) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 8412616103305648078876) (lf 15235080355) (lf 15235080355)) (node (lf 14027399305) (lf 1103490769752735756) (lf 14027399305) (lf 14027399305)) (node (lf 7449927727) (lf 8191264180520473935898) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269899) (lf 125353654517812) (lf 1269899) (lf 1269899)) (node (lf 11068262641749675245580) (lf 123157516566580) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465229) (lf 828744803935240200) (lf 5436465229) (lf 5436465229)) (node (lf 17248805055) (lf 999900283486847014) (lf 17248805055) (lf 17248805055))) (node (node (lf 46732801122309) (lf 1117012563684425818) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388627) (lf 8486529194683838267446) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 5682263784414951669772) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 909835982286176326) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682651) (lf 1035930175722176536) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325087) (lf 8486484168583169130568) (lf 12819325087) (lf 12819325087)) (node (lf 15906709733) (lf 6494001592850987663380) (lf 15906709733) (lf 15906709733)) (lf 3342673))) (node (node (node (lf 1204363) (lf 119852807421963) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 94562295382060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 1103492970386636836) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 101165807894560) (lf 974947) (lf 974947))) (node (node (lf 918828892453707914) (lf 900822189384204346) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130303739076749) (lf 123158724673588) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 720650713075810312) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 1044931881982099498) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 1117021358502264843) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 1008918479199895610) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321435) (lf 7453160222693544607756) (lf 15101321435) (lf 15101321435)) (lf 3326251)) (node (node (lf 8117414157133615939724) (lf 123158993141784) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161600707) (lf 1035951073288568908) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 828747003898052630) (lf 131407143526599) (lf 131407143526599)) (lf 3162463))) (node (node (node (lf 1122437) (lf 981870486713761803) (lf 1122437) (lf 1122437)) (node (lf 3288653861) (lf 954857684640202796) (lf 3288653861) (lf 3288653861)) (node (lf 121509793849485) (lf 1103486374122078256) (lf 121509793849485) (lf 121509793849485)) (node (lf 958549) (lf 7305658340891777351716) (lf 958549) (lf 958549))) (node (node (lf 1695903) (lf 15033491520) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1117012562409111604) (lf 7449600047) (lf 7449600047)) (node (lf 14967005335) (lf 7453250292487068925960) (lf 14967005335) (lf 14967005335)) (node (lf 3293453) (lf 1044943977012838448) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 981879282806915096) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 123158724673600) (lf 1531963) (lf 1531963)) (node (lf 141302345490593) (lf 909828289194442764) (lf 141302345490593) (lf 141302345490593)) (lf 3359035)) (node (node (lf 12819112095) (lf 1117021358502264856) (lf 12819112095) (lf 12819112095)) (node (lf 15369609349) (lf 1053965472737607770) (lf 15369609349) (lf 15369609349)) (node (lf 136355080077512) (lf 936849887629803542) (lf 136355080077512) (lf 136355080077512)) (lf 3391851))) (node (node (node (lf 1122313) (lf 1053936877918584843) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 9150539918246993887276) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 7305541231908302716936) (lf 7449731147) (lf 7449731147)) (node (lf 140754200461496) (lf 7674755351953225105444) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1812127763) (lf 123159530078215) (lf 1812127763) (lf 1812127763)) (node (lf 3288702993) (lf 1008916279908171830) (lf 3288702993) (lf 3288702993)) (node (lf 1558297154224275530) (lf 855758701897170952) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408153) (lf 936859785516154954) (lf 3408153) (lf 3408153))) (node (node (lf 8043618172539944263818) (lf 100059853537304) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107373) (lf 1117012562409111616) (lf 12685107373) (lf 12685107373)) (node (lf 15772459235) (lf 828747003763834900) (lf 15772459235) (lf 15772459235)) (lf 3547567)) (node (node (lf 10805821596) (lf 7379517370382741323804) (lf 10805821596) (lf 10805821596)) (node (lf 15503777987) (lf 1103473177297993736) (lf 15503777987) (lf 15503777987)) (node (lf 1071986469458690250) (lf 7453223280784909303834) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 94560952975371) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1008922875233206300) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1103478675661520916) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 7453223284083444187168) (lf 16040943823) (lf 16040943823))) (node (node (lf 42334217805837) (lf 128649974415371) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 900822184887795764) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085573325) (lf 675614716802023432) (lf 123709085573325) (lf 123709085573325)) (node (lf 17181687998) (lf 7453376409769309945894) (lf 17181687998) (lf 17181687998))) (node (node (lf 117108525670533) (lf 126458870685798) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387172460461703204) (lf 9150639002936354357302) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305045) (lf 6272559594774731063308) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 127556905533514) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186381) (lf 116553870213144) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356162593) (lf 1035951073020133448) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041039229092) (lf 828759098391920660) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490133))) (node (node (node (lf 1597587) (lf 125353386082328) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 123156845461548) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 1103512761596231716) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811059) (lf 7674737335355692335136) (lf 811059) (lf 811059))) (node (node (lf 385041) (lf 123157785665594) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 981896874993221684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 7674584199774221926408) (lf 1728659) (lf 1728659)) (node (lf 3514795) (lf 7453340383171314171946) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 900805692213133336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 1008926175781404730) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321423) (lf 6272613637970259607564) (lf 15101321423) (lf 15101321423)) (lf 3457325)) (node (node (lf 2214846491) (lf 1026937269984591896) (lf 2214846491) (lf 2214846491)) (node (lf 14295834819) (lf 1008926177526235220) (lf 14295834819) (lf 14295834819)) (node (lf 1071984270166999238) (lf 7674566193072293806102) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3342687))) (node (node (node (lf 11074183301) (lf 837764092583575563) (lf 11074183301) (lf 11074183301)) (node (lf 162730942447652) (lf 1116987273641459756) (lf 162730942447652) (lf 162730942447652)) (node (lf 121510062301325) (lf 1103496269726875696) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007253) (lf 6494019616045590200356) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 123158724673543) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 136354475212852) (lf 16040468655) (lf 16040468655)) (node (lf 14899888278) (lf 7453277314084833198088) (lf 14899888278) (lf 14899888278)) (node (lf 3260687) (lf 1044946176036126768) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 1116987273641295896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814563866) (lf 1117002666804314176) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1013431976714698912) (lf 7453340366678639755276) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522875)) (node (node (lf 14966579355) (lf 8412490002516081475612) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878649868420) (lf 9150639022727563657306) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 1630363545429098538) (lf 7453340372176197894166) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 109955995041799) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 9150566939844758159404) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448523) (lf 5903624711100845686792) (lf 14027448523) (lf 14027448523)) (node (lf 2105581) (lf 7453250308979743342630) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 1026937269984591883) (lf 14161191059) (lf 14161191059)) (node (lf 532529) (lf 9150503894947532996662) (lf 532529) (lf 532529)) (node (lf 122610379350219) (lf 8191246156226359771144) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244315) (lf 114361558040656) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 981884780365135896) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 1035953265466703936) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 6272613642368306118676) (lf 15504007363) (lf 15504007363)) (lf 3260743)) (node (node (lf 15033704604) (lf 9150404801462079504412) (lf 15033704604) (lf 15033704604)) (node (lf 48933703852103) (lf 1103486371437723656) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071985919098699946) (lf 828755800259641370) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 102263909990424) (lf 1106053) (lf 1106053)) (node (lf 6778363941) (lf 8412697168098940895260) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385855918090) (lf 1103492969447112726) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1076488969238724782) (lf 7453232291282698944544) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81000834017453136196747268) (lf 100059853537291) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460059277) (lf 116553870213172) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912791199944) (lf 693629115311538184) (lf 114912791199944) (lf 114912791199944)) (node (lf 17249018081) (lf 8191264187117543702566) (lf 17249018081) (lf 17249018081))) (node (node (lf 116558232961156) (lf 136354475335800) (lf 116558232961156) (lf 116558232961156)) (node (lf 1499191) (lf 123157785083962) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 7305577262904345001996) (lf 14832803997) (lf 14832803997)) (lf 3424553)) (node (node (lf 121506840682645) (lf 136347495432216) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 9150611991234194735176) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 101165002588180) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277145))) (node (node (node (lf 872488965) (lf 85765396856843) (lf 872488965) (lf 872488965)) (node (lf 127005338427555) (lf 8043600165833586163756) (lf 127005338427555) (lf 127005338427555)) (node (lf 182524299550794) (lf 1103490771497566246) (lf 182524299550794) (lf 182524299550794)) (node (lf 2007219) (lf 8191264183819008819232) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 1116994970222805003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 123159530078260) (lf 3288719403) (lf 3288719403)) (node (lf 1531287650886656082) (lf 7305658325498614562824) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 3211529) (lf 127554758049834) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 123155771523096) (lf 18143619768329) (lf 18143619768329)) (node (lf 828762948696850582) (lf 1035951072080609338) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14967070879) (lf 1044925282898968588) (lf 14967070879) (lf 14967070879)) (lf 3391797)) (node (node (lf 2080595991) (lf 1035947767908483096) (lf 2080595991) (lf 2080595991)) (node (lf 15369674947) (lf 1026943874570682452) (lf 15369674947) (lf 15369674947)) (node (lf 136904835916005) (lf 738672808166719510) (lf 136904835916005) (lf 136904835916005)) (lf 3424613))) (node (node (node (lf 73735) (lf 954857684640038923) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 8412616112101741101100) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 1103512762401538096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2039929) (lf 7305703376888051138596) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 1117002668079775816) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 7379535399074901999670) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 891813890416492552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195157) (lf 1071984266475061296) (lf 3195157) (lf 3195157))) (node (node (lf 120407194837147) (lf 112155286732824) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 123159530078272) (lf 105015911276699) (lf 105015911276699)) (node (lf 1153045214430625952) (lf 1044946173620207628) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3309887)) (node (node (lf 8191210140627843104918) (lf 85766202359836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 1117019166458445926) (lf 1630279) (lf 1630279)) (node (lf 131407546245347) (lf 909809594007109654) (lf 131407546245347) (lf 131407546245347)) (lf 3457393))) (node (node (node (lf 109960357789828) (lf 116553870114827) (lf 109960357789828) (lf 109960357789828)) (node (lf 8633913991695816810634) (lf 1117015864433901612) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893198023) (lf 828743704423596040) (lf 13893198023) (lf 13893198023)) (node (lf 2007261) (lf 792724799788285990) (lf 2007261) (lf 2007261))) (node (node (lf 12013756563) (lf 123159932780551) (lf 12013756563) (lf 12013756563)) (node (lf 1450158) (lf 1008926175512969270) (lf 1450158) (lf 1450158)) (node (lf 122610245066907) (lf 8191264170624869285896) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 127558248497246) (lf 3391773) (lf 3391773))) (node (node (lf 10477894764999764770828) (lf 1053942375476805656) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 96111964126363120197550110) (lf 1008918480139419720) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8634112179769926238370) (lf 7305631310497920057364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195211)) (node (node (lf 2886000675) (lf 900805692213428252) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061658451976) (lf 134699301928968) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 15906676941) (lf 936849887898239002) (lf 15906676941) (lf 15906676941)) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 7822320292945868685340) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614601) (lf 1103463281961631756) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960551) (lf 7453376403172240179226) (lf 7449960551) (lf 7449960551))) (node (node (lf 352267) (lf 15032811531) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 900819985864507444) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 6051207670890045292552) (lf 16040845519) (lf 16040845519)) (node (lf 1153055660864929980) (lf 909828290939273254) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 46731190542357) (lf 1035947770391609434) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 1035951071812173878) (lf 3959873587) (lf 3959873587)) (node (lf 999920078253801626) (lf 127552476348424) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178785) (lf 8191264200311683235902) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397525) (lf 981886979388424216) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309471) (lf 9150539933640156676168) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241507) (lf 6125057704176870785044) (lf 15638241507) (lf 15638241507)) (lf 3178833))) (node (node (node (lf 1204359) (lf 116557292929048) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 8486529180390187106332) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314784459) (lf 1103473179177041956) (lf 129207314784459) (lf 129207314784459)) (node (lf 24696717360) (lf 855785095008075808) (lf 24696717360) (lf 24696717360))) (node (node (lf 774704907278172292) (lf 123157516566539) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915728511117) (lf 136347495432244) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 7305631303900850290696) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 127554489614374) (lf 3260675) (lf 3260675))) (node (node (lf 10256524826167014998022) (lf 1117018059967332363) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015777091763) (lf 8412616119798322495546) (lf 105015777091763) (lf 105015777091763)) (node (lf 1576312102422429726) (lf 1044916486805815308) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3244331)) (node (node (lf 6936696433977169445004) (lf 1035937872303685656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1728707) (lf 9150539935839179931724) (lf 1728707) (lf 1728707)) (node (lf 131407277777095) (lf 8191264177221939052564) (lf 131407277777095) (lf 131407277777095)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 954848891969896476) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 8486340038001930223660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027432139) (lf 909820591069544490) (lf 14027432139) (lf 14027432139)) (node (lf 2007157) (lf 127554086961184) (lf 2007157) (lf 2007157))) (node (node (lf 1433735) (lf 119855827861568) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 1026940568519524404) (lf 4228243499) (lf 4228243499)) (node (lf 14832803989) (lf 6494019600652427411464) (lf 14832803989) (lf 14832803989)) (node (lf 3195149) (lf 1071957878195994672) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 94562295316504) (lf 48929945329673) (lf 48929945329673)) (node (lf 16644513974) (lf 918844280247222336) (lf 16644513974) (lf 16644513974)) (node (lf 123710025212113) (lf 1044928581433901068) (lf 123710025212113) (lf 123710025212113)) (lf 3359031)) (node (node (lf 6375858207) (lf 128657893703704) (lf 6375858207) (lf 6375858207)) (node (lf 15369576581) (lf 9150639019429028773972) (lf 15369576581) (lf 15369576581)) (node (lf 136355080093924) (lf 7453277321781414592534) (lf 136355080093924) (lf 136355080093924)) (lf 3424615))) (node (node (node (lf 1237127) (lf 1026915279751708683) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 1008918478260371500) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 16443572312) (lf 7449747535) (lf 7449747535)) (node (lf 141303956185273) (lf 101166076330020) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1204243) (lf 981901276059746388) (lf 1204243) (lf 1204243)) (node (lf 401455) (lf 1116992771199598646) (lf 401455) (lf 401455)) (node (lf 1549304248486395928) (lf 1071957875511640072) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3277079) (lf 936857586492899398) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 126450682724376) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844155546) (lf 123159932780608) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 7181459523) (lf 7453160227091591118868) (lf 7181459523) (lf 7181459523)) (lf 3473729)) (node (node (lf 10625473221738958618640) (lf 1053928081825628188) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027736546106338197510) (lf 1103464381204840456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962027) (lf 127553415872534) (lf 131407411962027) (lf 131407411962027)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 85763786211339) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 9150485866255372320796) (lf 12013887651) (lf 12013887651)) (node (lf 15638012041) (lf 1103492968776024076) (lf 15638012041) (lf 15638012041)) (node (lf 13503516619794991923246) (lf 1044946174559731738) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1400971) (lf 126450682724363) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458404) (lf 1035927976698888244) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436448841) (lf 7305586267904576503816) (lf 5436448841) (lf 5436448841)) (node (lf 16040845503) (lf 127555698212902) (lf 16040845503) (lf 16040845503))) (node (node (lf 83417800140907063963435012) (lf 125359359058020) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 8634103147273783115830) (lf 12550824099) (lf 12550824099)) (node (lf 14832853205) (lf 5903624713299868942348) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 8781560015069509140550) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 1053944574500093976) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292335) (lf 8634058121173113978952) (lf 12819292335) (lf 12819292335)) (node (lf 130307766132901) (lf 828753600833699860) (lf 130307766132901) (lf 130307766132901)) (lf 3391829))) (node (node (node (lf 1335435) (lf 119856096296984) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 900814488306352172) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 1103496268921569316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 127555698163744) (lf 974931) (lf 974931))) (node (node (lf 7527046286980775231620) (lf 954865384644313146) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 1026930672914726964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 828752500516749320) (lf 14295916691) (lf 14295916691)) (node (lf 3416479) (lf 909828291207708714) (lf 3416479) (lf 3416479))) (node (node (lf 10671546515) (lf 774704900767711256) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091735) (lf 9150503897146556252218) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321435) (lf 6272586616372495335436) (lf 15101321435) (lf 15101321435)) (lf 3375405)) (node (node (lf 8117414155484147122316) (lf 1117004865827602456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 1053965471798083660) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 7453178242589612261398) (lf 131407143526567) (lf 131407143526567)) (lf 3211615))) (node (node (node (lf 10000375941) (lf 1116978477548142603) (lf 10000375941) (lf 10000375941)) (node (lf 2617548809) (lf 981879282807078956) (lf 2617548809) (lf 2617548809)) (node (lf 14832771277) (lf 1103490772168654896) (lf 14832771277) (lf 14832771277)) (node (lf 958517) (lf 7453232293481722200100) (lf 958517) (lf 958517))) (node (node (lf 1695919) (lf 15032909835) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 125359358771252) (lf 11879702699) (lf 11879702699)) (node (lf 14161600663) (lf 765686709349597192) (lf 14161600663) (lf 14161600663)) (node (lf 3162383) (lf 7674755358550294872112) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 123156845395992) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 1026930672914726976) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890896033) (lf 936849886958714892) (lf 123709890896033) (lf 123709890896033)) (lf 3391803)) (node (node (lf 14966595743) (lf 774704901304713244) (lf 14966595743) (lf 14966595743)) (node (lf 15369674885) (lf 1117015867520909402) (lf 15369674885) (lf 15369674885)) (node (lf 1925227) (lf 101165136805910) (lf 1925227) (lf 1925227)) (lf 3441003))) (node (node (node (lf 1677860873) (lf 1116987273641295883) (lf 1677860873) (lf 1677860873)) (node (lf 129205167038635) (lf 1008926174841880620) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 7453115184498247565320) (lf 6375989319) (lf 6375989319)) (node (lf 136905574121656) (lf 936838888352776228) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10134659219) (lf 123159530496084) (lf 10134659219) (lf 10134659219)) (node (lf 401453) (lf 8633977046484216512566) (lf 401453) (lf 401453)) (node (lf 1558297154224275482) (lf 7453376393276635529224) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490073) (lf 111063023157322) (lf 3490073) (lf 3490073))) (node (node (lf 8043618171440365453450) (lf 900819985864507416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 125359358771264) (lf 12685107357) (lf 12685107357)) (node (lf 15369789635) (lf 7453178241490100633620) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 123156108132508) (lf 7822239228152575868956) (lf 123156108132508) (lf 123156108132508)) (node (lf 15503843527) (lf 1103475376321282056) (lf 15503843527) (lf 15503843527)) (node (lf 1071986469458690218) (lf 828753601236353050) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 9060122648) (lf 548883) (lf 548883)) (node (lf 3557072931) (lf 8412670146501176623132) (lf 3557072931) (lf 3557072931)) (node (lf 58829979623499) (lf 1103492969312894996) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943791) (lf 738678305724858400) (lf 16040943791) (lf 16040943791))) (node (node (lf 80999653353768227677749252) (lf 128652189450292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 123157785034804) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 1044917586049024008) (lf 123709085573321) (lf 123709085573321)) (node (lf 15973728446) (lf 1044943976341749798) (lf 15973728446) (lf 15973728446))) (node (node (lf 85771907383428) (lf 126458870415371) (lf 85771907383428) (lf 85771907383428)) (node (lf 1387172460461703188) (lf 900822184887844922) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305037) (lf 6493920523659648335884) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 1071967769371279434) (lf 3309863) (lf 3309863))) (node (node (lf 121506572230797) (lf 119852807749656) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028272) (lf 1053965471529648200) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 7453277320681902964756) (lf 1892455) (lf 1892455)) (lf 3539285))) (node (node (node (lf 1597603) (lf 128649974185995) (lf 1597603) (lf 1597603)) (node (lf 6912663591) (lf 1035922479140732972) (lf 6912663591) (lf 6912663591)) (node (lf 8634058124478159274122) (lf 792724801734443046) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 891800693055733792) (lf 679987) (lf 679987))) (node (node (lf 647185) (lf 1026922976333217803) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 123158993141812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 738665111585325064) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 7674755355251759988778) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768341) (lf 918820090991050776) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 8412697184591615311930) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321375) (lf 828750301761896460) (lf 15101321375) (lf 15101321375)) (lf 3506477)) (node (node (lf 2214846487) (lf 1117009263874179096) (lf 2214846487) (lf 2214846487)) (node (lf 15369576643) (lf 8412697198885266473044) (lf 15369576643) (lf 15369576643)) (node (lf 1071984270166999206) (lf 720658409657204758) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3514795))) (node (node (node (lf 1220741) (lf 94562295316491) (lf 1220741) (lf 1220741)) (node (lf 162730942431240) (lf 7822320301741961707564) (lf 162730942431240) (lf 162730942431240)) (node (lf 130306155323533) (lf 134701986283568) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 7453250307880231714852) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 123158725189704) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1117018059967332404) (lf 11745452199) (lf 11745452199)) (node (lf 14094483606) (lf 7674638242969750470664) (lf 14094483606) (lf 14094483606)) (node (lf 3293455) (lf 8781560002974881234992) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 100059182432280) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 123158993141824) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214564941984) (lf 7453376395475658784780) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211583)) (node (node (lf 12819095703) (lf 8486276978811053899804) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276696379524) (lf 1035953273654001764) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 1630363545428901930) (lf 7453376400973216923670) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3375473))) (node (node (node (lf 9195012228) (lf 109955995041803) (lf 9195012228) (lf 9195012228)) (node (lf 129205167022243) (lf 1026943871886327852) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448519) (lf 6051198663690790535176) (lf 14027448519) (lf 14027448519)) (node (lf 2105565) (lf 828759099599880230) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 1035944469373550603) (lf 10403111059) (lf 10403111059)) (node (lf 11879694508) (lf 1008922876978036790) (lf 11879694508) (lf 11879694508)) (node (lf 122610379350171) (lf 1044943974328483848) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 999913478834339920) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 123157516566552) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 1117018059967332416) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 6493974571253223391252) (lf 15504007331) (lf 15504007331)) (lf 3342663)) (node (node (lf 1335331) (lf 1008908581581832220) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 1103490769484300296) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726117) (lf 7453250302382673575962) (lf 15906726117) (lf 15906726117)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 9060220952) (lf 1138821) (lf 1138821)) (node (lf 6778429477) (lf 9150566931048665137180) (lf 6778429477) (lf 6778429477)) (node (lf 120410416455883) (lf 1103475377529241626) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449747505) (lf 747685504979615776) (lf 7449747505) (lf 7449747505))) (node (node (lf 95118293049477) (lf 954863182198259723) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 119852807749684) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329751244) (lf 6051252706886319079432) (lf 123159329751244) (lf 123159329751244)) (node (lf 3162371) (lf 1044946175365038118) (lf 3162371) (lf 3162371))) (node (node (lf 954848892909928580) (lf 136354475212811) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 1035930175722225722) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 7453151215494289850380) (lf 14832738461) (lf 14832738461)) (lf 3457321)) (node (node (lf 103914654638221) (lf 954873077803057176) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033746499) (lf 9150620998433449492552) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012120989734) (lf 7453340371076686266388) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342681))) (node (node (node (lf 1409359877) (lf 85771235524636) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 1008906383632285740) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 1103492970520854566) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859795) (lf 1044946174962384928) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 1116994971498381370) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 1026937269984591924) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623764) (lf 7453232278088559411208) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227913) (lf 909828291610361904) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233367) (lf 1026906483658555416) (lf 48930482233367) (lf 48930482233367)) (node (lf 855784546461073558) (lf 1053965470590124090) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14967070927) (lf 828753600296828940) (lf 14967070927) (lf 14967070927)) (lf 3424565)) (node (node (lf 4228112411) (lf 1053962166686400536) (lf 4228112411) (lf 4228112411)) (node (lf 14295867593) (lf 1035951073825439828) (lf 14295867593) (lf 14295867593)) (node (lf 128108608659657) (lf 828753600967917590) (lf 128108608659657) (lf 128108608659657)) (lf 3457381))) (node (node (node (lf 188423) (lf 981879282806915079) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 8486403088396713525292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 16443572408) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 7453277329477995986980) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957257) (lf 1026932871938015243) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 7822257256844736544822) (lf 16040452263) (lf 16040452263)) (node (lf 48933972287513) (lf 909828288926007304) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227925) (lf 909831590682116158) (lf 3227925) (lf 3227925))) (node (node (lf 102814874558611) (lf 116553870114840) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 1026937269984591936) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 8781559983183671934988) (lf 1859683) (lf 1859683)) (lf 3350935)) (node (node (lf 1318945) (lf 900805692213329948) (lf 1318945) (lf 1318945)) (node (lf 43435608825923) (lf 1117021365481701482) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407546245323) (lf 8191264178321450680342) (lf 131407546245323) (lf 131407546245323)) (lf 3482023))) (node (node (node (lf 13422895238) (lf 116557561364532) (lf 13422895238) (lf 13422895238)) (node (lf 8633913990596238000266) (lf 8486529189186280128556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972619) (lf 7453151213295266594824) (lf 14966972619) (lf 14966972619)) (node (lf 2007229) (lf 1044931881713664038) (lf 2007229) (lf 2007229))) (node (node (lf 14161240211) (lf 123159932780555) (lf 14161240211) (lf 14161240211)) (node (lf 1450156) (lf 8412697182392592056374) (lf 1450156) (lf 1450156)) (node (lf 122610245001371) (lf 1044946173351772168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 130857454469230) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305635348) (lf 1116992771199516696) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732417495893935505438) (lf 9150503904843137646664) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1876069) (lf 7453205263087864905748) (lf 1876069) (lf 1876069)) (lf 3375437)) (node (node (lf 3422871587) (lf 954848888547180572) (lf 3422871587) (lf 3422871587)) (node (lf 14027399367) (lf 1103503963624030216) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 101165405241370) (lf 15906676909) (lf 15906676909)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p32473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3c0fe82650e4e1f9c3728251192203b409550a184a2333284fc1411d714276749909b9d9242661288ceaa12f37c464d82511bf142568158264a1270db41b3502ba0561bda3aec31f1b8e094464847598f661d72389c7130fce1d62848cebf211f094466f46f18fee1bc2846c0e9026e0492845c0f10071422610f8f32a10f072c0685085806e0f62841c201045d42061f584d68dab02f436a87d30f62149a7e9cfd304c93ce60478f38a0ff011c7b6507d8daa02f283dc04b1ed941e60b98154a09b0184826407b881201ea83bc47701a141d623c80d0a0e73fd404d5071826a008403b506f85aa0bf2836c39503c941ae3b786baa0d3017404486ad20b1419e0b981eca0cb03b40de8fe6a05b40b40f4477d8ff21df2831c08f059e0342219c091086510de0488436a0bf06fc042905ea0c3033c17c505f81da0c7c7f3505d84ca00540aa505b807a026a82cc46100ba0e7c1fb83e2a0af0a8c7f246a980ba01040fd86a904c91b6636c80bca0ab017409e8126a05f04f481746cf8d9e02f2350c05d00ea1a8435d475b8fa61d6a829c0cb05f9414614182f6a09f0a8c17f504d81da06f4043834f063e055481b8feb0de9412e3d9872a9fb3023c7ec5045837e0214822504984060ad2823c0ef20151dde3af8776a08b0df40aa875d0f661be27facff50179410e028829b2083080c114503f8da202f27eac34f017a3f540aa503da03a0e6a7f1c2011fc540ee02e80d3012e01d481cc6bf0d9140de076812484bf0d3c12f5035810e097a819c2550e3e1fc2818c2eb07351d3e3ff874ea05f017406d81b703ca0494816cfeb0e1540ae3e98728a0530984813c097204b1cac3d986cca0470a8c17b502185a20bf280fc08b05463fea80ec7ed0ec91aa6395801b0f661aa280dc6610ffb19c43f587ff0ff940663a0871f8fbe1c7a80bc0c51fdd198e32484a709c2198a7e5cfcb0e4d1e8e3ff87a2a02b18142db50139fd61c9a808c2f5072d1fb63f787ec8daf1b5c05e478f8ffe1e3a3a6c64f060a0c5a35cc3970d721d32807c3050629403623d80d0a003193c800500b80ce075c1978134a0030c148004fd3817a3f4c39247238fee1c8a804c7e70e25401e38586bf8fce1afa802c31d1fcd400e02f81269fcf017c7f35001862a3ec41a94fff90121d327dbc64f062a3edc3304ffd80923d6a363c7f90d8d3cf631c86711e7a1f8a7fdc051014d3fe63fc87249fef06d40bb80bd01323fd636787f70d893fce0458047014d1ab63bb80bd0d5a1b62369c6d301791dce3f387729fe3012c7b34fef809201da7f6c09108ea03427f4cfe901793fae3f386e49fd31b547c281249fcf02f436986a58d4a1b940954fe580a208a27e2c08b03323f12370c7f70dc13f3e02f8fce9f8f02f47e386ba9fc70b74034832d04853f863e986f69fbf06f40924fdd85ba0cf2350c6a10dc2049a7edc7f90de53f6610182808edf1fdc3b74fd7817a1b4c352877307c13f563798fd38ff21b427e8c70703cd05b6046816c9f9f03b47e6c0bd0da63f2e35286e5024d3dd607781348dcf1b9c3e987148dbb1fe436e4233811e08ca38bc0911ee91aae35587169f93011c03b47cd8ffe1f32119c2d904f908ae1158023046505c604680f702e13f1e3fb86ce9f8b013c05347dd8c461ace35987dc9f870b4c17e4fc1804a00dc1144fbf809a3d3a3fdc7fb0ce11d2e04681708d6f1adc3a54fb19f621d32336c6550cd93ef6105820d0c891ad632885c10cd1198e25f87950cc61ad43f94fbb8cae197a7dcc15102fd3ede3f5873d8ffe1cf2358c7ed0d621d941cb4fb585c60e5a3b0cf7700711ae635c87609f671d843a3c8090e8d1cfe39f83990d621d927d8c8090e753ebe18b8f798ce23de439f4fad87323eae3b186af8d5e1ff43384fa9860608dc19047e58fca18e23c8c7ef0f211e863d088090df53e9e07e86448ddf1ad43774fa58f521edc3a94fa390121e827d0c7a110121fa27cfc6ff1f3b1fbc39f4f9b806600d42be4f9984220b6c13d4f9785b209e27cac2d704f53e4e010803507a53e46102820306d13e3e07981169eab0eac7aa4f8d812211f41d584369f1703bc08b4f89822e00cc1174f8786da0da267bc3f519ed000600480050002118c1fa83e1024e1dd47c2c7d30dcd3e0e1f88f818b4619127bfc0c3019200e27bec64b0b0a3dee33887bd1ef31fbc4004f77840a081c3224f7588fe10da7b9c1cb03d93dc624380d09edf18fc26a4f6d80ca01da3d6c7f70f593dae07781189ed303140f84f6780ca104403d4f658ca219b27b1c54b1ec311e42504f5f85fa3d7606581f09eb7019403d4f5980ca103c03d4f5789261dbc3fb87869eab024423e842e8a9315442a786868a8f15242a386869ea7073c0f64f4d81220e947a64f5188ee01ac1ff83a307e13d2e23b8f4a9e9f019420680789e9b111c23a842e9e97101c2504f498ce20e5c3fe87ff0ec53d1e28f83710d0d3d1628f86869e87105c7a0c4ed1e7f19c43d08f3d90121fea79dc5e11e730b6c13e4f37841209e279ac4170bad3cce32486610b063cc63f587bb8ffe1eea797c28f1e5b19c439a87df10053cae20b84f29e53125c0684f2781fe05aa257c6490cb2198a256c4ad095e00e2792c2f10c4d3c8e183837706a13c8610482d704953c7e178828e9e3b08dc12a465f8c92197a78dc48f1761) (ReplayFast.packedGroup 6 0x161632585848b03192c2c045838c96160a3e3c0671fdd1ef63f787e48f6f1fbc3e3471d8fde1c723cdc7ef0f791e063ff87808e631ffc39846fd8ffe1bf23bdc7e70f351b7e3f386de8d9f1fdc367469f8fee1a7a3b6c7f70ef51dae3b6876a8eab1db43aa47458eda1d1239cc76d0e711c863b687208e0b1db438247a98f6e1ea23cac7b70f291e163db87848e071edc38147d18fbe1f423c1c7df0f051efe3ef87be8c73202431c47cb90121f2a3e1c8090f851d7e3af87d48f6b1d7c3da479f8ebe1e7a3c6c75f0f191ec63e987b08f3b1f4c3ce470d8fa61c32351c7f90d4519c640386709003201433847e3900619c2353c8010ce118e63f1863880371a9c00d46a38d46006a34fc69f00353e3e1a781bf058e0df27a7c0ed00be3f7a79dc055022d3cde0da90cc9e4f193c8074f21839a07b23d9c08f1f311cae0478f948e4b023c7cb46f980aa3e3a217c091085d02be04580ae8157022c05545958ca61652121c069048510c60488430886b024421a424b80d2092a123c069048d09160348244849301a41244281811e0a0213cc08f04f109ee047827a84fb023c13e46f3811e3cda13fc08f04fd19a632886688993195426446d1811e3cea1f8c06b07e104d6033813480ff019403f40a9811602a2053c08b014d02b604580ac8cd71944335466f8ca219ba0b7c08d1e4d05ae046816a82d302340b44127811a05ba05ec0691e4101f634d868680ef049c03b8e931d92381475a8061057e02140fe86f91c6206d407086f31aaa0a1c0bb82610e4a1cac3fc87b30da21b3405e8097007600f403e8cea8df33ad40fe8e05010a3b2415f90a31b3e1bcc6aa80d7050e010c0bc90288de7429484d4079828e3c1203bc12700ee1bcc7a78df919aa39ec7558d49010a06fc165834f03fa034c13287250e561fe43d987090df201e40d48e2302ee433a869c14903cd3d3e86990d51e9e42840fe825121770b0465490bb18dd3d3e04282c11cea32fc70e8d41069e03740bb803d050e3d3a869d0c921a643568608df0a1a7428c0e582c100ce06fc1a790cb026a0b040fe80e7212a0944868cc7f02f231ba865c0871a82364414380eb02f2098c8158154a147072c7bac0671ee91bce03b81270de637e466a8e7b1d5602140df834f059607f413287250e561fe43d987090df2432c71190cd1b2e03bc06d90a302e6433e0f381491da1433604280eb02ea0552865c067039604d407390bc8de701dc37990c9a14239d2863c57900713ae60a48eb8a18b114c24e50b9828e3ae283cc7410e6b1f7c39a46f380ee42e43799079218142ae0a48e0aa0f307f404382c1069e099439287f90eae09440df82c1215632a2379c087058237c470e81bf069e0e5486287f90de61c941328ffb002a41e2862c75706fd430e0a1817520ba079285cc077024e42e40fe81cb0582019c09a80e7217a43061288c9aa17f115c2a450bda0ce425285cc1271be2072c03390b902691bde0e5808703da05cc0aa86f70fa61ca41758262a173039c1a781bf010e0b040f6817302aa1bdc3e9872905de098a80bc1471d3501de093806700ee37e473d8eab010a06fc1a782cb03fa099439587b30df242946a480790352388c0bb909501d6405c6cb41a980ce072c09a4079810a039c077815502f2365a03bc12700f201dc85c9026834f06a434281a6a173012c1268e56a02f405c09a50718c020ac203bc06720e2429485c824d1bda012c03b50bb81ae0a1c0bb90b4a1730b040fe90b900ce093409a901700ee42dc025909501d6362a85cc0e701de425485bd0b702ee05d468f50b79a7205e46bf50b5810e0d3c132872b0f661b3484a8005012d41c603381cb20e1427614382851a75425604381bf069e42540aa4079858239d46f88087037e0d3c03c8e1d01c242946a0828702ee098c39587b30d9a1be484e505d810e1c3438487d30ff21ca4379905ca14b011c813c06700ed01e60438067039604d4019802d0042039c0778d9100f2350406b8287008605e47a7d02704c501e603380791ee6021c0b981550dee1f4c394826504c607ec1418e4f01560f041184127824e429474990b31d9101f6032807d1e9e100c78184631e0142ce12690a7a0f639aa852d0a71bf239ec7558dc7010a06fc1a780ed00c20b2c0fe831f2149429e83f875d214e42c6126907b1cad429e81b83411b95427604b800502a940de7e5824d1fcb3db40258dec9f970c7c0e181fd010e0184160834f214d1d7616080651cea37c46e08d41010e06fc1a780ed050e098c39587b30df205540bc8fef1b211b960df8061063e40da352c05f1f95049e84e86a50eba39ec73a8cbf1be23704043834f037e03b47f2815502e601741608ffb0e4e1f9c37281269ff7021c045826504c607ec1418ffb1c9d3f961a7808705821bdc3e9872904ca098c0fb81fb05063f9472750af81da06fc02e834f058242b609586e90eb20e0a855c39506fd42a60428173033205540758d66a147013c08b475d86824242352d09d0d4a1d7473d8e75197e37c46e08d410582021c1a781bf01da0a1c13187270fce1b9402e8127824e425e0a08e9a8d4b425c84e8085037e428c73d8e75197e37046a082c1069e017407682870d4a098a851c1bf010a018416590a31d56371c1a781fd214f03b4852c2650d4b1a9439350a3859601840df80852142)) (q (ReplayFast.packedGroup 6 0xe4c1708690a1bb436c6488ec9865e3b2286dc13b19f542fe05490bf03e143463f289530a9207ca22bc4570155433e2fd82b0856734e485b82b31afd430e0de80ed2005425663790d118fe0ace0218096855f0acc34182aea0d307347f7502fa0fe32a27cac229040e17ca6ebc3a308020f5a3c3c78709251f9602882ab033e029a34fc5f90d0d163e17080d084b7376c7a88dd6800f01dc8348e1d212a32fc74380070286430a003d095197e3a1c07080071a82433c1438177007a411c04b8dc10d9203b43f24007a12a32fc74f8e8704a6393c0708c3f057a0144003828305d6096c6c890471b8208ac076858f014e05cc0d181a5205e1a1c18e905e84b701740da808702ea03ac01f8f9503ca096c38587070d3e1afc36f839d00ea04441f984bb21af16441eb40079c9e001c86b50d99f4613b286bc051036a3f44391826103ee42d62c8822e800f3a1c0b981751b22411c6e080ed1d3642d435d90d7000e098439387e59fd61f9286bd0d700ea0fec74c50d780a2114c05447f78fee1be408b858921ab03d43225095857a038483f8d41050e05dc84c9094a19f03846a0828702ee06d46c88043219b025c36590cb8e1a079a861cd91027a411c6e050bb87460f5285ac0ed0dc21f92859c453015542be1fd8e9aa15b0e8c1eb509b8bf60ad284cc04503f6409604b902504c11a963528260a0d30af403b90691a820a1c06b9099197e426c74350a19fd6400a84dcd41007a073484d90471b820d0418e8e9b02823d3c37186c720ce025a84dcd41007a36440bc80970d923fac1a0831d065e370409c8f4ea1333e0c6c881790086025c362872304c207ec84ad07b1c9d41a603b81cd20d23fbc6c88e87212a393c028831d187e0cbc193907f1b8232fc09c80dd007e3d3c74f8f850d8201d41f98e9b07f63a64846859108a60f5284ac25320fe32fa846c3a920ef0e9c322495380a20ab405585f912a60bc44cd507383821b3a834c077187e41fc65f82531c9e3a1c74f9073033e0684834845b80a20ab422d80aaa0e701440e680a7015207c415682ab0a2e41a6343905f8cce0d0a82ac6991ec93b2680580f906d20e4c17083818d3614c4348437d8dc2400a03bc077063a0df41c08ec91bf23aac163834f037e07f4822c2650e521d6c1c1500f8d0e0a0c2c7822a9f97015437c8f8b067d3e0e0248f6c8eaf05e437b438186fa40ec7e5837d057e1d5c03b831d03fa403c394875b1f060e047024f8386fa01dc18e81fd057e1d5c8078251049a1ca43ad8fcb20aa3e0c71490451dbd415685d8cea9f0741547c190a6a0b7012c7ac4f8381ae0a1c7c78f83072a05cc85b8e3f1c2a01243fb834b0b863d6a82acd391aaa41161ca8f8ea01f098480782871a653f2e1be8fcb207709341288e5720f6333281bc4a7097940a638a8f8502553f2e1be875700ee0c747e59029049a09446f6907b193540a60fe82bf201e1ca43ad824d04a240a48538ceaa053094412681fd1f1e0bac179902918de32cc7c1817321a23cee0778f3aa0533dcc7b6817300963e0c69d4fcb86fa1d5c03b831d1f9638146d7903721813f2e0fe82bf201e1c9c7f582511f9642cc6754fcb84a209340df8fcb0eba32427e5d07b1f9636ea807c26504c20d3c1438d548eaf0df403b831d20fe1d5c7648df91d56314c66a82c7069e07f413287270e523fac7f0824f1d7e397c76a8051201e388c79b8d972052371c077811d022e0d2c28e81a30cce1a1c2c782ad045540a609e8f4ea01f0c7475581fd1d920b1c6fc900f03963fbc6cb80eb2179403e0df8eab069e0b1c0fe82650e4e3fac3ae8dc68eaf41fc1be875721413fee25090bf09393fbe0cc81ec8eaf0df483f80771fde42640fe82bf063a09446548c9b072a0d3c7c782651ff21d5a1c0cdeb072a06e41c04fefa13207f415f831d1fde072c1288c9b03da066485e80eb18fd3fde0a38e0a9fdf07f415f8251193632441a781bf01da3f7e13287271f333fac09546f781d6200a1bec077063a37c47498e751cf60d3c16381bf06fa3504865828701ae098c393872920963fac3ad86cd1f1e0e5470e86f7197e00f404b81730eba37040778f3b04a6393a3aec0ed02551bde6a080d71cea0a1c6f8875d20f63dcc727817303f63e0a1becdf11d2606fc73a82c7069e39ec03b831d20fe32fc37b8e1d072a0df43ab8ff904ca005482281731ff51bde6f890af1b82072c0f686f70332364237bcdf1215e37040e581ed1be203ac8578dc1037e0b1c1a781730dee41127cbc1c721593e560da90c29f1307047e74f83858e42d267bc08320e5202606a8ff6900f01ac7c146a9810e1aa2402c46920d1200e163909484bf021c12f452b88e614aa3ffc2cb20bd1fe6041903a8fef01547c447ef836e423203dc06b00f51f9e03590768fcb06dc82a47df8106416a3eac05504511f4e1fd8cf680eb017403a4155810a055204dc08301350276041809c84c3021c1304157810a055a0acc08502b10f8e03183e2812f020c04b441b8112106a1f0c06307c10f9e03183e687cb018c1f2423980c208e2095c05f025504a602f8128824b017c092441d8112107204cc08301310c663278318862f193c18b431b8c9e0c6a261c64d0985130632684c0897f193425f43158c9e0c52132c08704c9198632486608ccb192433244bd8c9a12f2131c08704c5) (ReplayFast.packedGroup 6 0x261e82981ec829f152c0f84119800e3f0c6f88e75029e387474982c7023239ec65f80db069e06d4354d05d03cd053e08c80071cea37c476581991b22371c0758ed1100504660038fc3000e05cc6f88ecb1c3a05d46c8804f014e0aa41538283015239ec65f80db036a407c7278e9f008239d40fd808b00ba02147498367058e0d3c12f87271ff21afc81f807508be0fcc75086a901ce03b40a78dc100ce034408c898703b2146c28346a987e6117c73a86a9073a0f7c74a83f10b4e40962f8898e9d43117c61f82d51d42119c2398e991d3a151c2504ecb9cf632fc0038e751be230fc7af8e9901be371c80f8e4f03f60b1c1a782650e4e1afc7654f5f9ebe0bfc2a8854f054e0aa43434ecba03e393c02080751d9642bc74c500f83b60e4a7b8c51b0d0d3b561a782c70de21c8c767801504c93b460fb81fb20ae393a767c34f037e0552765c3f3187e0bf417f80cf054e3fea73dcdf1000e41fc7c18d911a8239d483d8e4f03f6388e3ab8dc79f863a4a6cbc2d303b641d2179c1db05e501de2b985f2800f01dc0038ebe99ab165c1f8400780ee001c75746a586661912179c2e11ee10bb62b685f2800f01dc6fd800703fa0afc179828704c2412c06b808700c201dc17681b502ee417c36b8f150076337c7df8eed08c63b94350c4031eb50bce03b8d4d000e01dc83f908e80ef01dc17986a51cf637e47558d49058a07f43508e2302ee03543fb8e5f1b2e335478a82830456164476a4d979a9239ec1628df91c4605dc06a87f720f6397a3fbc28921311a867558df91a923b2c66a86a11b2e07f41628c53049e397c76a805506961fdc3338173033606748078f148d431a840a38ed08d430b140fe81791e2a0a0c030824f1cbe3b5462986a11b8e0cbc0d48033004203ec07c822d0b121912350c17901d602140de8ed1007a034c85086c90da6026422f84390d423b3c205849c8d430fec3504f15807a034c8124ecb9d560b146a4907b1e42397c0b98289213203647df8ece8d4b0bcc03b80071d961a9486082bf1bee34cc0fe8f15204f3e0c6b74f1581c205ec021903a8d4b09443524de1860a0d426d4d00b0042409a352c6a521623332352c6a520b600ec78a90b92122010c7ad8da9208e103c6f04da9881e36a278ad05b027e33ec09f803b1eb6103c78a505b83fa0afc82f905b212334b48238d1f1ab705146ad505b857e07f482f813f1ab51a960fe81b501c20afc126905b0d4a42e484a828702ee4244130509580763d646ae46a5857e07f4126905b000a06d484a90c9050e1a92864c03b036a357469d8ff11ab23d6c2048d5b0002355a85fc51b0991416e82f8c6f1aba416c69d50b998de3244021904718fd42560708c6f050e05dc84a8260a0bf03840bb903b850e4092765c007057e0bcc03b8ecb1bee34cc6f5828701ae430483d8f211bda05cc84c4ecb800e0bb481d4cffa172364a3f2c6bb0dc2430a003cdf1000e39d2179c07720fe0bcc73d8df91d5633543f28e231d9633fc767824f1cbe3b5402884530b22102c1ea9005806e08ba76bc73d0ec60e5a765c143027a365c8238dc699ff036c0da8ecb1b8e411c6cb803f02ea33fc03a90cb0d813b2e16281fd01da093c72f8ed50b2208ac14186a49a033ddc11747e59bf2021475582c503fa314c0e6858f20d2371c6cb81bd01da04e401f8d01049e397c76a80510fca42fc0b9902b069a102c7fd80cf08ee11ec1c98ecb1dae0c742cd90030dce08e2769c47709353406162806101163b3c06f8d0100ea1aec3678ed308c601ac7654d019d9e33fe1fd8ed085e741fc17990c88b1f07340f981ed033e3b22179d07f00ee0af486d81fd0b1e09341288cb3193633fc02882ed01c20bcc8238c91200a0bbc1308d011936411c648805117f21c9c7f58f4f063a417c15580a702e64252155c2ad05561a1a802c1a508aa02a2179cc7f05e60af464d8c7f02ea038484a9004a1d70e8c1e94953806e0f522c7d0db03fa018415e808720fe022c03b8251193633e417681b501ca163c4a950dd829204f46ee4da582923692800d001021d436e0038df09da7119486d81db1da5436e22f846701a20b8476b4fd18d9e3f42868cf91045142760b981169a0304fc67d458f88be1194231846719fa33bc68081db00d6163a84ac1b52123432c394502f86fa1b6a7ccc45f1b4611942338da71b56076c2c74e3f863a0e4a179c14519f50bb60038077049a094417682f31952385482d8e3e85e7094412681fd057a0bcc7c19091205e411c1a0826119220c7439381bd01da3e62179c2bd205e098482586cd212a039406b82f318de34ec7f88d5ca12b42547b6907b1e4200ec8758d3aa05f0a1c84e907b18dd0bce67c907b1cd90bb6128902f04a2073417982ed20fe07b40f98199033e437463f499ba1b632424a9c6d720964012179d07f21210bb60e6825105da3fbc4a942ed839a0bcc17680e520fe07b40f9899b128e2fe467c819f0bf615224a9c251049a254a802c2ef04c1254e0e682bd010e41fc0f681f317f232cc63f819f034243444a980eb1d9233e43438c910a9a1a740de8cfd0692119480250efa08e34b40a08d5aa1db1ec429450eb82e6025a71dc1471c7540ae0aa902b04c943a67bb8230a1cb4394873c139028e3772872cd6721c705046d250e1890a0e8c1f843458d361a1c3288344a1bf))) (q (q (ReplayFast.packedGroup 6 0x2146248061000e093c72b8ebb209e35146c980550df2122c3728dc501de3cec08e851d1f9606b41508cd49f973cec02a80ef023a14740cd834b0cce12a43438f77054a1f52245c03d0dc63e1436386c120fa026403a845f08720fcc245849d1d6d1be60b98fcb0df2381e19f83409b27395c8278d451bee06fc6c981791c0e1b946e28df71cae413c6a28d9302f241447108ecf007a4332828c1cb20ba07b2703c03d0dc61b1c70380969f9705cc0bb8f731c413e560028ccd1c1b01347b64e058bf60bfa002c0071f8600121efc40107e10e768288f148093019c0eb80d0800b012408c82c503fa001c0028e0520ce0e740d981b9038e37ac70683df1a6600f403a8f950d57152c0f9439d80920014003811920ce38141ce86aa9f2b38241fd8e0a9e0316442e646ab9c1e093c6f68d33058a07f43559061058a07f479d8daf063e3c041308e07850633562c8822a8d5737ac69982c503fa35bc0bd8f94873b38146fd824f1bda34cc01e82c503fa3f2c1ce807507bf1aec3918ecf04c10e76699803d058a07f46b7839d1b5e41847b9439d87e60b140fe808700c20c7c07481250dc61ba47c286a30d5641f41ce83df0472117c66a8e06a0cf093c8278dec967f1a6c298869484b740e404c40058092046416281fd000e093c00281bf1da22cfc7358f73209e05cc7ca8d54800b012408c824f058a07f4003800504b639ac76f8d552076367c7e5c3411f9641860b98f94a07705e47cacf151d9f0a0c17f425b800e0464024824f000a0b140fe834f04ca1c9c3948feb1fc21c34372825b1d9e4184833903b1f2a079c7144f9580aa03bc79d811d0682147419581ad06d61a0c1508f95131d419e0b98f3b1a7605dc70a50619a5a36cc82fc17703cd3b3e85b8ecf01d6079c6bf425b82320b140fe834f04ca1c9c7f586e50e521d6c80486bf000e0124127800520be096c6eecea12145096e6e58d2d007a0d0403a831d1bba08e41fd83f90b2e096a82fd0270396415c7b9905d83e6146482dc1af05420bfa7f7cfef1a99415e69d87571b15409e69687571acd00160028c17a09e39aa002c2c503fa021c030834f04ca1c9c3948ff90d7e3fac7f0870d207e1b948138005182e413c81dc1e71c293fee0ec8134982f05cc80f8e1502ea362c02780a705520a9c1b3898f05fa0b542f8400580ce117c04581cb01a20b547b98173033e3b3c00280eb00ea0fcc0cc845f182e36ac2338ffb1b45409e8278dbaa04b17e42f94ff39f660e5a7f7c7571b3101260038fc300913f966488cdf208e3c3c63f834d01d640aa7c4c1d7208e3c3c63f834d04ca1ca47f08f37195207cc0f68f4f86de3b2271cd0671c713d2e2378f888d531aa481f4f0f83ae0b4c19783929e1706d40de8db29d9741fc6964e39839a0b4c16281fd037a03b4815834d07260c747a786e30d530bdc7fc828304c1012608c82c50092381464d8e391bd641fc69986a91b5e3b2c0bd87c71add1aa618f907f1a6638e46f581b90d513c063938feb025138e61628e3902e641fc6998ecb8fee3f9271cd07f1a6638e47b98dae9c730c7c0e186a9a04e0b140fe80e9024a1b8c7fc826105123f92024c119058a012471c8ed11d961aa416287f7214e0b143fb81fd0eae413478087c720f6362a780d07b1b753b2e04982c503fa05dc85b8ca91c620d3c13287271fd61b943e38db29c730b140fe8d571c7233ac1a781bf0eae41341328c7f19221ca4851875b1d430c741c14e39858a1fdc71c90a69d3f0b5417c4e3983fa1d5c83d8f831b15355e16281fd02e605e46ab8ceb069e09943938feb0dca3dcc6484d579aae3e0c6cf4d57858a07f41a782650e4e3fac3728f731f06359a024c119058a012471c8ed11aae1aa66758ca9069e1aa271cc049023207f471c8ceb18de200c82680eb192231fc73dc1cb1fdd38e60248d57823207f483f8d55100641340758d2d0f8e347a22ac80301d63662024c00702320b140fe808700c205cc0248d571da238e45fc8ceb18de32a41a7808b1d4205d413282a7055231fc3938ff906ce013c7f5903f01521b9422f8c9100ce03440ec8cfd08ca33e422a86870d36262271cc2c503fa41fc7658d549aaf01240b98119058a07f404380611aae33ac637834f037e022c13287271ff23fac81f86e508be32446afc067210d355e08c82c503fa41fc6aa834f04ca1c9c7f586e51ee634b259fc1bf037a3752024c1730232001c16a8e95009233ac637834f1d421cb615382a906ce4092024ced105aa0b140fe808700c21cb459f8d551abe42dc1a7804904ca3fe481f84711aae101c7ad4b3f9da20b540b980871fe63a7c14182a705523d2c13083670be23fe481f8b3f069e3c2c2388f008e5b0b5416281fd00c21cb473d8d588e5b05cc16281fd1fe60a0c13087271fd61cb471c4ed1837e06d47184e399e0638e437281751bb61f1c6d14ecba16e0d3c3e382651a5a1c9c7f586e49d4305cc7f980a71952013c0ba8c7e9d3f011c7ad849901513a5606581ec8e5b0b547f9804705063d6c054826107e610e4396878d0806124c23384631e1d39ee0438d551abe0d3c0df84671fa504660038fc30231371e16486d2823339ec65f8e751d2604646a080d31b8e00f46f88ed50d7601d43628099012e0a0c8578e9907e610e400390610939371e6f881191a82001c0b981771c3a) (ReplayFast.packedGroup 6 0x3b4394875b20de0b146ee8ddb08ce378a03ccfc30df211540e582a900f20b140fe80611dbe0d3c0df86e504ca117c3948fe10b1e31fc7f746f980f21be40e681ed03e6305c87246f983fa01842c787e703da07cc37c854f011633523f3c1cb039e439c16280611b3e359c67c8da68df3163c0f681f30fce05cc2a586f91b3e369c6d081bf08de1b922c7c0cb05aa07b40f981730a96163c37cc0eb028e200c782458f9b3e36ac6d381bf08e61b9203ccfc300f111561548dca80f301e40fe8edf1fde07f416280791dbe0d3c13287291fc206fc15484550196072c4cd90a9203d115603c8edf03fa07b40b98454855304e46cc407980f20b4c0e681ed03e6146466a8079039a07cc16981ed0d3614642c7819f0df230741544079858a07f403c8cbf1b3e40ec6aa4cbf8df2409c0e58f7303e605cc28c905b197d1be609c90e280f30b140fe80610df2408c4cd807885531a1c15482fa93370b140fe8061069e06fc372826508be1ca47f0899b18fe072c0e78cfd9bb611946ef4c7f811607b406880672151266e09c824f1b151be606582d50df201e603c8d9e8df306fc37290bd01d6368c2338daa8077046416281fd000a001c4cd803b193632a41598c9b0d9a0b140da81fd069e101c1328c910e521d6c37c4c6f8a3a1a1a37cc2c501de0bf40658ea102691b367e18cea880f07f4162834f04ca1ca43ad80ed063e200c0f08f8e856732a40da8c7f0df204dc7f286f680770464162800700760acc7c186cc85673e0c83d82c503fa0acc83d80651f923db403f90b7003e101c65f8d411b52365c26c403b800e001408c8f830075303e76f8eed1dca118c372403b858a00ec366d07b1bd635bc6f6907f1a6605ec3fb403ba0f60b140fe806100760ace83f90b71b2100ee83d8065010e3f247b690b7003e00ec65f8d4105a636a417b8f0b050609847fc904b207e1b347cc82b3012e04dc696499b82320b140028007181e266c7c18c9b17f231bc1628061039a072c0e78ceb192233f467cc34f196703b418f8f9693370b140fe8cb3193631fc4cd81730dee07340f9854b19f633f409d81c11fc9266e7b9899a99670b1483d8d5d20f60b140fe8d58985b41fc79d4c0f800e046416281fd00c2303c7c18c9b17f233e46168c6f83da07cc0b98199033a066c63787f71966337c152c34b0d3a1a1c15282fe9b2335343fb8e649aaf14c42a94c0f800e04640028c0f19be001c0028119181e37ec00380050232303c6c8907f1e760b4c0e68d569b2341fc7908f3a981f0b146078c9b20f6357683f89871bda34cc0b987f6981f303c16281fd00c2357463f8c2d03da05cc37b8f8913351aa623286a8985b06cc0e681cf19d630b467e4d5da0f6356683f8fc3130e05cc65f8d419aaa1fdc7354cbf9006415c07587f71a3d303e0fe8cf91c12368c83f8fc31ab21d5c7814119800a046465f8c0f1c3a052474d4d3b86560eb61d783ad0c89303e08c8cbf187e00140038d3b01be034c74c8d41202e36447e281990552303a69dce87000e001408c8cbf202e364402e8df11a76350401e8dc102e6385474990471ab9385676a86c51d9e025a6e0cf731abb425c6e04d3b987e3f140cc906905520a9c1518f5303da07d474985491c9e3a740d98e9903f630b623286e4982f3d3c787472d810e0b1c7ea41199f060462372c087058e0d3c7e94119800e41ec7278d911be207ec83f8e231a8100160038119000a1b943968ccd01b6037c0698e211d6e3514624824f1cae407c028845720251cb600286e520fe351406c8eb700fe104475d46e5800a0464003872d01a61b948338d32981f0a9c2a481f48dcb001439680d301b602d408c8007182e34e461686e51aaa35340e690471c7234b2372cc0f03fa0d3c13287271fd61b94696824f1a7635747e58d4c985b347c0758c2d1f863552616c1fd069e200c13281730e4e3fac3728f73204d305e002872d01be036c08c8007182e093c70a8fc503320a8c6168f5f1cd9305e0038fc3182d38568278e149b7742341e94c17800a1cb406d811903fa02cc05a8007182e38c46bf834f01d640ac0b9901f049e385260bc72d0232001405a8007049e41340758c1703fa0d3c13287271fd61b944018173203e3dcc6dd504da09e362a809c19f0a920bf417f80cf014a127a75ac47707e11cb6002872d1c1f326c83f8d3301b2382403f84111c1d1cb60038fc30e59381608e851d0359115e15484569aaf07cc28c8cd5835e263e1b882f68e5b00146ab898f0e5a3e0c63780d519511cb6003907f19d60d3c17e82ff05aa1cb24c7cd57000e046400280b519aa263a6c9cf8319bd263e05a8f8317f233ac6378d93069e03647b981cb19f2066c0f983670a9238144c74cd58126066466a4d57823207f400280b51aae1bdc75a907f1f2b3e5407588031aaa03547184f959afe035468f4f3b9dbe07f47f74eb5823207f40038005016a355c37b8eb520fe261c0e581f30a323c260d7837105fd1bde67586f718fd3ad605a8d9320fe01fc75a80d91e763c0c2088f089e7707f482690269d6b35548268d2c9aaf355c85b907f0df1355e0b98d5719ab07f47b98d9320fe355466a8d2c9b2707f46758c9119ab0d3c372901304c91be663f8175195100160038fc3000913b616982fa8917129c2764005800a3abc0028df71d6a06fc08c82cb1f2a)) (q (ReplayFast.packedGroup 6 0x3a6674c8348895f1ff42574eaf85e23d224cdc99b0ba93a863118e9d8d661fc274cc1cd1d3111561cf846907f211541f04e9b9a4605046854e9983e61a74749c3411ec91fde03584d88edb12143484265807a10ec04c415380aa047200cc2d30725003623685d10592036421d80990d8a1c8c3b6841b083a003400c87f702a60992736c4a71e8539ae04782d901a139967c68f551caf17e42f74e4f8a761d2a720c0e901da343271ec53109a938ee07e874a9c73017c7e64e3380b242d2718c0e902f2388e0de90a10dea0552710c0590071387634d86909c2b15d43224e0f857a07ec14282609bb711f46ed4e0b83a60d7c16c83929c133e743b24deb8a3e02940d841218ac2160a08dc1210042046a6f1c64b1001377e2e186689bbb19343f14ddb87560fc26eac7050305372e18c8dc18c6a160a6aec48f130e357421f43db8c9e1f8a1e8c3d1004a0f6a6d9c7e31b5f1acc3134dab80a6112c1d283d29b530c0c3a283149b4f1e544004da58a1e12ac2644da38f1e1eec2c08633097936860418087197d367e3fd87cb0bad364e3f187d10bb1364625484c89b171d447ce874c9aff09bc7c34d6f8ada17b26b3c511084e140a6acc5131ab135763e5877e9ab3058c2824d4d8ae200e2696c7950fe6197a494c791097d248e17a8626922f18b42c048f78ae215bc01c46478c8e1a6c48b48b98c921aba447c16310d312c4282464791ee22e43d587550f4e1f4439a87a9111e24a44c389230c8e17fc6a6886891ef22e43d489170a2a23dc3268800911f22e43d387ab0eaa1cd43d486471a9a17ec43446478106021c3238687111e34b4434488f810a021c1b6888e9a9b22e43d387351a83020c0438d2d85de0a4267fc36d0d0d33e680e8398999b07ac0684cbf85e20a42482c2e10c3922e648b8cbf199a241445c88f70c9a245c29786910c0a33e267ec10b030533e635787d90c4212242a94ceb85c21a5266ac7d10fc522e648b852f095614142818655010a020c04386950d220dd40e982e1090218742f285df0bd21914343835d01fa22e40b48355032a1d546048670999b245c65f8085011213c42798523094a134c7a88552997f0214044850d0a2a241440188f699670dd41cc4ca99ffe1bea648c26f0bdd31fe382867098c3086c1494c2d8c9e1fec1828fff06ad308e29d8694983b09bc1b146478c8e2002447c8b9111e305e1828356981f080c13d49878112021c4c3499b8fda1f3a4c7c7fd0cbd261e2b185d89007129c27947f7811211b436747e7811603423adc02104511d5e28885088e4f014c05446f780aa08ba366c6c70ee1156e0e790748aab05ec04b45398ca608ba239c5730bd911568358074880f011c054439d81ee06a21bfc539069f12c428142ed83a203dc0b442b389fa05ba154c55b0cee1552152c04d1eb1078e0e88134833b070c18f8124825703c40e4818702d100ee2fb82ec800f05a40b680ff0a0500160038005007639d47068ccd02563ae4710412b9d5e38346668c490256093c72b8ebb1f96427c6e2412b9c1a33fc6664079839e0aa201dc005007601bc03c4119839607ca03cc03b00f2046464d8deb00ca03547e48d32823301e401d8119000a001c0958d9301660b140fe8f831952078c1528c91208e067467542a59f06101c366412b858a07f415980651f9242dc7e18f9480f301e40958d9280f304ac6fd812b02320014003807903960d3c0f681f30a320dfc15281ae86ff0b4c4c7434f985a337a152d07f19bd04ae01d80b302320b140fe8e0f02560a9485190471f060c741ce8cea854b001c08c82c503fa04ac0e58f7303e605cc28c82a50dee41fc78442a59b523e22095c03b016604640fe8005000e04ac7c18c911f8603b4152412b869e359c0958fc30eae37521a7c0ed06fe200c7e1834e86ff05cc4c3434f9b3e04ec78242a5858a07f4675834f063e3f7a095cecb192101e67778d990276372a01dc005007601e409590ab1bd504ae0038fc3000e001408c803b00f20a9409590531da20dfc0778135063a11cc0a484551e0911ce76881fd00c238c471e86e508e61c9a1bfc37f21ba0d3c16280611b6632cc71e412b80f2001c0028119025600ea394c57b218d04ae76881fd00c204ac268872902923c1478686e508e241bc78b47299da207f40308e311c661b942388727a0de390237cc31f070504ae768837f21ba04aa354c5ad0c8904ae0fe82c5069e09943938feb025636ca22ac2c503fa0e761a7904486ff38c409e8dd4854b0a940a18e3a85530b5406842a59b4a35fa0cec34f04ca1ca43ad837e80f300ec08c82c5000a001c03c8ff71ade06740e58daf0282382a0cecdfb184607b40f98173033206740cd82a51a661fdc6f64079800e3f0c003807920a607cc2a585510d2901e60038005023200ec03c82c503fa0aa40e681ed033211541ce458f8afa19121cec1cd03da05cc169839d1a99115603c81cd05a60b140f68173033207f41ce90ee85530aa42c781b30396073c22a8ede8b1f07b40b98edf03fa01840df86e5100603b47768c0f1b9611942688ef085530b140fe8061010e0aa406581b30396073c22a8f030d523c1a22ac2c503fa01841a786e504ca1c9c7f58cfd025703b418f812a85530b140f681f302e606640ce819b055231841528d4085530b140fe8061069e06fc372880304ca) (q (ReplayFast.packedGroup 6 0x1fda8a8c4510939453e015801d07ae17f41e9514da27e207c48e88ef09ba452e8a586649e2718c418b4f119e220fec789514b8fd61e3c26151498eea1dcc7c286d3001e400a8a3c56b0b29336e31f84d6998b336c6624809810a20228a2c5610b0139be1278e6ea2831cf418d51378a36364288ec3f32235435e015801d21ad387e2c8911c9bb30d741894dbd884e17b2356c6ad07cd36d639e83149b0b087c793473f8e7e1d326b1c6bb0ede0f82366c6cd013132262ff868690470d0482a481f9b0a32246da912f018e00740148dbd1046207c2e182fd045e358c17a91369b7b03140f9801d0052387c1278dbd045e170c46b4d85991236d4063806900ca00740148cc30d3219a446b85c305fa3612644cdb5191203140f98dd9106203140f98065195a019c64a8027003a04dc8a08c809bb320c4035806707ee376409e8e369b6b32246da88852286122403580650826170c4875143843e3df289dc2f5073544e6035806900ca32f4726ce4d04a639e2723c3031bcb087c6f24e17849a093c66c4de5824236e682e83149b6b20c489f913a991332244184d8599b208bc1268cb6991303140f9806700ca009c00e8c891bca36d46c2813f028a45046394d859b6a019c0328027003a32ac6429139027645046c24db580ce05040a48db5227236e26f2ce171bca390c89c8e469bcb019c09e8de52272379a70bc0651a0644e46834c89818a07cc0638065003a00a41178c89228636f4127824d05fa33626dec06700ca36f465b813d1c2d450e06281f319120074014822f018e019c0328027228644fc08e82fd228a31dc09d8c86a28b09440a38d88a287031c0338065004e0074127824d227e047417e8c8b027631ea644c01d004e387c8a08c889c3f01a403380651986370c09e8e1ea28344fc08e5139819244e26b1c81700d20074014822f106a087c7284c8980d2019c03291411912051c6b1514180d201940a0813b18f144fe0358067227b12a426b513b91de137c46b51398b86128289bc24f1cc13b6e17e8edaa26b229411b8914991b338c09f8c8ca26704dc6464d65a26604f40a18d64a26735e409c8db0a05340a411c4cdb849a336a6f5c3711bd544c60748e38a25f1a64334512d818e0bf2895c5130d0d44a681c874ca24f01a4033838906120cfa892c6990cd9448e0398ca4a24309441278e5aa23f15ac2dc511d803a00a4117511b8192128288cc6c10eea0fdc1f0800900e9445e31f864304254456184911386da0d92888c0471eb5443e7bf83f0a21b12141f8510b8ae617d2884c6130ae616d2883c44b220b0e9421744fd89fa1d2a881cfbd04853d161b78f448ebb06f43ae51018312029a87fc4b30766191287ec2c504713d46288841f06fd33e667c86649c7b154c3fb8f288d5312042f283b308610cce2988381167e1a6c8268faf1c7a154c85183330952195426986a91ea143be66690eea1f71f8c3e885d2a1f31f443d34a178f961cea4dad0f9136a24fc0848a16936b041408589b4a1f325944f28107157d43de0348245005e034287ac7eb0f761602879c4a90c89372e2e486688f271e4c25f86330c6e160c82e83168f271e4c3cb87bf0e8a372a878c5630b0140ee3178631207543be28c8558a1cf12c42818ddb09b543963188660a1c7073473550dd8d061a0486dc1ad0356013c05550cd8ada09a42f74445812a1f8c3c18444a197181c2b285d2a1930dc430080a50569431e1db83c7007101de048808f00ed430610a90458c9e411285ece731d0e174474850b98f361f6a85bc56b216b0fac2dc50b18c921ff2857c65b0aca3cf2855c3750d2542a610e8584a14f0dd478b509f891e188284cc61d0d21425e048808d0a26141a71ec4a91c7941a6048808f0076022c018801f0bf241a284ac08b005a007c046811d035d424628f845ca11f35e46b681771a3140ae286902aa10f1cf43a6506b86ea2cfa834c45d09320f5a833c6050d25418632c8f32a0bb1efc3a0505b8606041418b505786060c5a828c7450fea413e32c86609f6f0c0c7db504d8a2a36426eacdd50ce122a632c8657115141167bc8f26a0570244046852f0a0d21fe181884b862e193c7bc483f894e12fa415c091011a143c8154811902220fc40c810b105520fe083810510fd2046408883f0212212a81dc4bf062e40e63a287969c0b022c016801f011a38140d3502b89561422813c01f005e08a2811cf790629407605f802d0269405e29184ee9fef0bf41574fef8b4219127f2c7e30d6618823eec7dd0fc53f7e3f187bf0b013f5615a80c105f93f4e2b586449f9b007c017822e99ab33542ea4fcb8fc61acc312450b812202342854fc986ea1a527e2c6b70fe93ebe29885569f33128422e4f97860a3eba3efc03d00ea40e43ef4f9586ee3eb27c7c0c105f13e2635987e2925324a435344bd9b4e12f27afc649131d3d6632c8f4e9ea71d143fa86609e9f192480d450b896214ec2854f3b85ae08241224f3185a23c2a790c05301553c5e12e8f0f8ff63ffc1a84f0d841e08443224f0b84020912784c0ab06e202a21efc3a307bd3c1e2cd83e49e0b10c421b851110d13c0e044846b0d9d3bc614c80aa9ddf07340684ee5839e034276fc2cf05f13b5623b849c9da3080c13c4ecf894e13ba765c5851e6219823fbc0670fed3ae62b185829d6f39ac068808d06d1) (ReplayFast.packedGroup 6 0x20c04388810bc621ec67887a70f06110430f8cef0fa233b2677c64b19de2002678c881110e1a0433a8085011213cc27884a50a46154c1ff84d299df178c43d808901061e1422145e39102178c1df887c8bc7021404488030f4e1f442f180850112200c3d387830106110a676c88b1e6a17dc44a45e390f617f42fc888b130e22522f0c5e10bc622522f0cced0f9e1e6c2f088530bfe43c44454ced930e222c2ff88530bc319d4041808710e60a442f087350ece42ac1cb45e38112021c2fd85f705fe214c445822b043a39542f18e5e8bc3022404180870c0a33b442982910e5e1f2c2eb88950bc2177c17f8eaa99db17fc2fd888b112a261c3e687d90c4533a610e812099b30b441244ccf806600841174ccb8652091a663c201048d32761d68eb4993315b42fb8594992f189c74e866499271aec03a4c8f89020b6c2f4861c991707f487e4c87896214ec2694c718a7621a2636c69b0d2931ae7798eff0ba23aca5f3c51509911f4e5f38d050fa6341a5f3d15b1e21279685c862289fb03fc27e4047808e3d9a116c203045923be2558504908f191484688318aee00e2409c5a722191cae104872a901b03fc280874a833b3934128819c901703dc80546f98bf215e421285ec8dbf1b7c4e7821f13a91b7e10d821d13c907be077832b0269019613782b080b73ef41688244804f195c2b090f50cc10076033806900b6009c8a6801d07f2370c89682511b910076033806502060fcc64a83f51926325c8a88847225a31ac645801d0fee019c0328c9517ce152c2a38c851c3e05140bd8c87101a0a2c1b8881281cb13fc0b5405b81ca016c8b08531004e0fe406380691d4a094476d40e587e60324250805b004e0fdc1fc83f322ba44fc0348ea321ae39ba00ec3f3005600740f7913f07a5016e8a680e500b507be89b881f11de137448e40e58276019c03584d90a6220c202dd14d004e040c1f9806500b6118c2348d030df233ea02dc0e500ca45340f7880b195a01a4661805b063e33b40db806900ca330c0748fc319b20afc0708e3880b7202c0db806501d20fcc02d86df1fd2038c06a8d03108e31c2473c29905f11b7e034806519860afc8968cd883df1b7c0f783f31e6e22be34d8d5683df03140f940e580ca453409b8cad018a03940f9419f8c860cfa072c3f31e6e009c032914d020604dc65681ef1a0603140f6819f01ca36448a740e580ca2ff40728686833f05cc231806900ca330c07480c7018a016c014819f03160dc41b78c71193a09e404180d9037a333c162872d20ca38fc676484781924312413c1b70fdf03a480142fb838a400a0f7c2fb2235009e013806b225a07bc766806b00d239e41278e1f1cb907be013806b00d207bc1288e968df300ac00e86e9888e3d346d283d283df44b470f81ee8dbf447417dc54b0fed0a9e0cf8686853b14bc3a541efa2b201ac89c819d849e3972013c06b00ca45340138cf2813b05ec06a8098804f01940358067191e0fcc062802b003a04ec0ce84bb07a60bec013809d0a2e07ba013c06500d6019c647813b018a009c66588311932454c26c409da29e01940358bf7013a1a1c7b480e58a9a1fda04ec06500d6019c64780e900d232f4062802722ae400c3748759013a32640b49155069a33a416586f8813b01940358067191e03a480186e30d8e00ac00e83d3087201a465e8085013a31b46d58453014e33bc678829d054e11846698cc701ca3f3a04ec0431c6205e404e834d05060dca17dc3f3033a12ec015801d00d601941e98439229e019c647813b01d2040c06381730a3e1b7c63680430fde209c64c81af037a0dc480186e30d8e026406b82fa8fdf01940358c6d0206329c0d880d50fdd209e032806b17ee062c3439161018a01ac0328cf50a9a07ca36fc3f3005600741e9806900d6019465e8067191e36ac22980a519de33c40448461225a334c15f80e51c7206dc0de8ca7220232620cec06500d6019c647813b020603140139175033a31b436f8c9902d6065c6c888268dbf01940358067191e04ec0819175033a31b45fb801d0dbe02a40538ccb108e1164300806b00ce136489b88e702a222bc1b686870a9a3da2423d137108d332e032806b00ce323c09d8ca702ea203236fc06500d6019c647813b0206209c36dc51d1b210676032806b00ce323c074819d193206f48179172833b010c032806b00ce323c0748069197a031c062802702d61d2c0b981110db61b7c37086c9033a400c67480b306be025c6658283050e0bee17d8cd2a2eb01ac0338da509b214b44775173808605e40885155818a009c8aa515780ca01ac0338c8f018a009c0e181bd19d232648aac18b06b205a279bc02b003a14548ab47ef80ca01ac0338c8f036e03a40348cbd018e031402d915503ce1c2c3848feb1fb61fbc0ce831d19d20e4c1a683591e6e32628aac06b00ca05ec63680c500d60194013801d02e605d48aa80a6998f0afc1628cc681370a2c04d51718fe219928b7c5270f6a1baa8b6c76b072d45ae3fa8664a2d30dbc0b551678e8a0c6a8b2d0030dd61ed429451638c86136a8b0c5230fed457e1fb8ef49dcf0fec773515d80ca456c8ae83f51a09456e1fc915aa2bb0194683515b87ee3c628a8c0c922a1456617182512271455e28b83d2a2ab32641b68168a2a714b40b54f539ea6415a8a6d14d0a62))))) (q (q (q (ReplayFast.packedGroup 6 0x192492c9022a4d718c47a7525186964942934cf8d09a53c1e3278b0b17ba495c7838bdea4cf0c0c3278a7d24cb086c811526389be2e62930c2ef1b65497e177828ea4bb0c0c32c8320a4b719042b891dca4b3086c5345257979e129c5e1525595aa2ab426e8abca4a72bdc26e8aec9f33022c04880c31f3149461c485e300d21cac927d23106c536be6d787f0a49b023401791dca49722244429234a493138c55652478866491623f848123e9490e2b286070ba949065628ab71e562b4a91fc36f24520d940e681aaa47b1924726523b86ca0d9c0479230a47302340478366a27f0f3c1de836f246e12a48fd913f246948de05f81f31c0948d61b79231007248ce0af91dca42f485c5e75231861e0c4401c522f811a022c0d7522d8ae2084a915c1f3035945d67c6843322ea136a914c1f30355489e1788396a44b0b6c349522386120e248ef833ea44319d4349521f8ff63e8c795521d8c860e2419d4431874a10c28fdc65323f5485e3278bb1242e2e6290dc3bf094148662de866ea42f1f8c20b8783242b123c21e521384360c52908c14d04b218a2907c6530bfa3d12906cf770451482e0859166a4130c241c48364a40f0964902c30907120d8a901c21b2349463e32c918ea403195c80d51ff8c0a188a8fec039061e211a8fdc30f0ae219128fcc28b063547de1d28434a3eb1a643484f338952134a6dacf330fd618d46da51f38c6236e28f8c04f014d434e8698664a3df040c6c851ed820636928f5c64f18fd47a682e8120a3cf088c8c151e584363c728f1c5770c894786039814aa3bf1cac1b151db8c7e476a8eec36906ca0b6413d51db847e16ea8ecc64106c5475e1848e22a3ab015c1ea51d386120e141b14da98c9e36a28e8c651061219128e7cf9d2349473632786ae8d631ac433051cb86120daa8d6c2e3235947261d884d29ef73dec87844bf821212fa8dfc745237d471e3268f3ea38b077c15451c3894e12f28e0cf9d237f18c418a51bd821239728ddc223230946e618083688f27137c3c951b7871a1a528dac7c30fd10d6663883590d2932ce0ef8cb2951f195c54751b38cae2b426a6c595079a35327dac3751f6946c682e831aa35f140432244bd8c9a12f28d3cb0b234e29f249ac10912693826704831aa35b077c1cd51ab83c2258a8d4c6570cc1469e11191a586060c52678c51306de33c28b3d1670ce1468e30285b4a34318ec3434da99b5219c28cfc10b1cb9467602880a8a0770c0c8ca4319a0ba0c6272ed03b1cb9466e4008f79062e1e548ccc6370981465e32b8f52a32b085418a4407880e0ae28c9c21f024146461c48694a31f193c4c7518d861238528c5c3ab08fa10c28c4c60521f5461e7c3836303a605aa8c2c56323073dec2c150fb8ac643ea8c0c1e1138545fe869865ea2fb2e4c27189c29f433e84279508b812213241d2908aa2f700d421b51798c92192c56b51778d321a528bac0cd026945ce1678280a2c300d4012811ca2bb042418b515b8ca21a74343503da07a197a331c1090cc545663e587d6a2af0ecc21b515187121a5a7d8cfb11bc13e5e3278f9699eb120416d91508c5333d4314862b0bb2455687c84f299eb1fec6c98fa319e943968728356a2a73cfc40150ab8c0a42aa8a8c281006e10da8a7c4dd172d45360e8913981ee05aa72ec65f0fd61cf43c78e5ca23b1abc35387eb1f3a3c4e7898660a23715847ef51199b4e13023e7c65b0f9d44062b185e0a1fb3e7418d50f58aca364a86bc13509b5434e8a087eaa19b00e418890c5896a1912834c4b50262136a6d1cda30fd541960858109126540be09884b502013f3e02c822e9f5f415c7b4ce0907353d9e7ce87a49e6f00941174f1187d6321a783c303215d3b6e06581f29d57305c7d88f268f9f1ef43e74ea58c9219345614e9d8392034274bc109021624f273cc2cf05f939563258e549cdf082416b82809cbf03c408f4e5d897e18dc18b4e558ac6364a6eac64d02163752726c7fd0cc91cb60df872c8dcb06fc3724e3f81be4462718c0db21a514a62328528900b037c40240658bf6019204dc0450135388e32a90f29c3f11c47834dc985a63bba6e1c69b1f5d35be0768e228aab010c2aa425f858e097a295c1c70a551fe601e87f899e7144c6794ccb8416332a072c1d501c90276021809c9abb17ec8664d578a2e41a2447c513111d078e07b81e2829f073c0a74d078bee35ba27ec1d509f9341634e8f648567075415947b38bce1eca67dc6990d251bce16b86f299eb18cc2794cf382c6141a678c16319df1414676c64306d123860428087182d1dfe24382db01a111063bf844090f721ec6d0477f8efe193c04480830fc6237e3c18442912b19d4348488784460a4a433c5bd0cd1216e10082428eff193c04180870efe17fc2fe885b10ce21b6796829090cf0bc4460477f8efe193c041808711be18044338f2d05220bc4468477f910e21b42fd86010efe2382443c0870106088c149887b8e7221de327867090db216c2fc886d0eff261c2b187cf0f3617822f1c3090671178610f858288831784677844110ee022404185ff0bf6180444588951aba21ea220c5e1088221ec3008cee8883178c678888b0bc2022404184410efe1f2c4c388950bf633ba2f1c8870912178c340867519d933c62f085ff19df0bbc4294ced8a5a154a2f1c5e10112) (ReplayFast.packedGroup 6 0x15d44184bd997b248cc1b7924d09de195428e88850952364408a8847004e2b425ecca7915a92dc68938e230caa0dbc92692050db6084408a908d2469263e1c491de8cc7016487444ef931e006c5b88bbd159e2f64324836f111e2f242538f13160a0e249049205029a09644e184ef0c5a198a789c01b0c92086453b4b71931e006c53c8bda931f41848d3864b131e28d435786a70fd63e747898109129d263e83091a7111e192c1b78b7123762b4c111898f09c2271a8ddc5630c961abc35387eb0f3646ec56284a72506413c5464b7196e20dd493c51bb84463ae25b8c64b16e246ec5505061978229a48d3836f16ba2af4111906115ee481412c92511e3d469e4478a79179e495c9458a7917be0dbc56a85630c961a9c7ce91a725074824902814d04b213be40087fb0f521f2c27792830ba94a2e53c864b07122b547bc91a6a51319042da4de38f52378a943c21f234945c63df9170a50b150c34850618ac64182941c5230c0a1a5a81cd03909814a06579873aa1b343643dc527f860649f68f7884a8f2704243c951df8612477c2f149e585ea279475c527b8f821eec3b587d91e7f3cfc1cb523386de00cc91952798c963aba337c3410cdd49de081884aa2bb0c0c8ae51cf8446473a936c14d0355499e1ba8eaea4cb0bd4311525b8ec640c282ec21f20b9494675c87390f8121b6178886ca0bb469482e8eb8a483193c7a14db99b723ae2911c64f044637063538f9d0f36370418a521791aa0e5a907d0b90c4d47fe3578f3d86ea1f6479e51e585b633ea8dec5650cb6181c8dcc2370b39468e34c8cfb231f121c34a5185804600cc08e514f8c963dea21ec417087944fe3268f7aa207042443f4a798d32194453c8e92a1eb192c8dd50b58c96461281bc1ab035a408e027811c9f930b7c8814d2d80b208a200dc88f003504362e1912e803704349078699003523563598766821b44fc46a810d15a62b1455b8abd094e19346964fbb89be2ab2696ca350d322a841788d2c9e871abc3ec82f11e923cfe1ba8f3da3fe33ea783c6050a4647d26b7c2f5192d34b63578f430ec6148c7e4839699db18141ba8cfa975f0bd45254bad88fe10ca5bec2ef0c452d5e17887dc95e73e8c2774a6780a606ba478c301232923b6178862291ab0434897865314f21a64907864f0b8616f447686af0e3623c446a86af0fb236cc311848f0c0e2e52478ca6715e623c48f28bac94f31a641b787d786120e249119205232233ec3d992708f871f0c3eb48f185de299a476ca7b175e0bbc2e18db3091e2e5a46ac2ef05ea294231cc109109515a6084831a8acf16fc2db415589621912086c88f0037006c562801b15aa494400d913f1d4a055408643258ad60c920aad13f06de2af42538ad3156e105c40087fb1e861ea43e585232482053492d92090ad218e42b38ad080374944086801b02aa193c53a86a71f3a23549018b0291ab193c53a87e30e6a0dbc9028b6d04b22352312c2df048512f61f5841282ab44fc0aa8bdf094e193c40087a906de2ec493b8f43029a148c90485671e0d055689f8bc28037006c89f8bb5137213848de401ba4a204340aa8625094e193c1b788010ff61ea43e584bd082e3d0c7958523029a496c90485690c72006c2b38a788ad318b432c86570ba62c1c30285bf064b0fac2da401b8c9e20043d484a71e5602140a68f430a46105c3538f9d0ff61d1c1b78173069a198c6b7863911da0c0c79e831510960c942b4822100c2006a476c567160d18e62b290f50c7209648dc44bd8c9e1a9c7ce87e30e6a299c25e8a6706de481412c8b5711ab086c78f46258c9e2ebc40087e30d4e1ea439a86b30fda18948278b088f7b13bc3c2c5230d29189653d84a706de4824902814d04b2200c277852316e20bc48a882910c0a10ec3124567a4b616fc1f585b909a61cac67644bda4062bca221c3eb234509ee2b585bf21690866181926482ab44fc327836f02e60d3447888ed14d22f045d2841710021a9c3c287a91f3a055457b83030cb20c5c18a82210432006c3198d930512110a00dcf430f7a3cac0e0856701d6006a0aad209240a053412c926c821b043489f827b24aa2a3456a8abd02aa2b12086c27b24a20d340b9913f021a34b20aac65902a9043690b864f0ce21d1440087a9097a13748a7925316fa2e2452d88d511b2105c1818659094e200c42583151e863cf4075810d043207042b3801a9a5b44fc3278bc315ee196480d41559a5a40da00dc1551fc2006a25ec64f10021e548c7903715f909ee9289023227e4954752830906de4824902814d04f6148c55e8ecf159a1ff425e4ecf9e7e3b3a25ecfbb097a499c5645023a4a2408c89f864f06de48240a688010f5249da13dd15105b609ea93bcbb124ae2f3c7958bdea4eb02ac0d75217a42e2f7a908d211240909ee13d9273804600dc1e95023a046193c9378e4ca04744fc8115271899a1912936cba5176a2f0420b8628a4cf12947e9c6531fa5263e3388745062a18c44c7488f8a76223a928c3c124a249b456a5251a4a20dbc904926d24cd498e93189c8a4df137492cc4e11345266e4cd8660a4a30dbc2fe851f1f32058c1e683bb24a244fc92c926d24ce49548e18acca4cf499c585526da4b20dbc28f85fd1f320f341dd9251227e49ac7ac9252a4d719347265259a27e2f0c55e9023a4d6)) (q (ReplayFast.packedGroup 6 0x4c3e1fa8492923317dc48c4757884e1d5a986c2df04913e7e7cf8fb89e27143c6384db59b6a18b47894db59b6a1982842c059210a08c2985c53b261311fc21753078c8613523d7c94f09c229a2293c52702ae3f6c3d75305885a140a934c4b509ad08861108f268e2f1c5c93453038d3a19a294fc53b253d4c0610a82b880cf019c91d80f700714bfe2cd8eea8ab7156c23b84d284eb09d4133801a854f068415352db8c020bfa89ac5ab07bd449e01f80eb02ea036c0ab92db00e94226234839f07c13b8607581b502ad3b3613e8279042217b2740c1bb1c61247607b80e4923315b42f748ef8a1e23ba3bcc78f0ef12456745831f1dc11e161ba8784921f15cc06448d79f3e05fa45ac36f06c9229620a85ec86a7042c82b4321860a0d4a183c30706412216258853b09b5207e320833c818f32ec2cd8cdc80570c1c1bb8320803b2454442801d11ae207c48e80c70b7e243c10f802b1232158c75c90890f8219643a288a51e4e449c45a402b922a18440154c1d86da3072063c91500d601a406385b8922b3a0448e8915003a235c442810d121e158410f85e10f821d1479388b5224e46944524e81922a324632b8f4e919b032413791d8819317ec648402b80d201ac01585bb018f01ac0338cda8057233417a806b00d2019c48a802b226a207c48e86570cc21fd43b5839706ea0cfc32184d6805700ac40f891c8057245406382fd00d2233417a8e810c0e246476680c9005619742e385cb1a0e1fdc29d83c1085d3b3603580691dba3b342cd8e7e8b6716cc92c4e3f88c638fa413c137104d4626289918899eb17a467a406586da019204dc0d701354bf62028ed48aab03542aa4ceb8d3233aa6b2c50d1ac9479e28991e6a5b317fc96c51798c9e45e2850c13b21413fa602f8fe89d93075c764514980be45227b4cf690e9947e635786a70ec63e748fc839aa5f7192c35743338a2a0cca97cc375202133ae6758690a5ef186c3494daf85ea36bc33052f585ea3d22979c10b0e994bc602b83d2a5df3ee4976cf9f0e994bae34982db092a0d9c07e816aa5d32cfc973c3751f594b9696382f8a4570234045922aa5c704c426b92b509a94b86098833ca5bf4a8c862524d811a022c05f924ca5bb190c19d437f8a260dfa46dc83309c6236a96dcfdb0d79494625384c086ff4944284837f03aa0342929d25316154b662b882250b294b5e0e4874aa5ab0c343a552d3839a069a968c03902be48ea899cce31cce093c745428f84ba0a3a6b2c52d10d131f66b28ca5226631f250bc25d2556285c2ea52cf84b23782966c08d011e0da2915c0bf24554afe04892bea5970d2c19c52c9a54605528f3c16123cd4b1e16782d50bdd4a9e2b6859500b24a9a962c20304fd4b0e1028d2ca583074c3a5475b80661d6a95fc3a5007136de217847f09b135a659284dd1661325621d8808990332546c18c81027a35a264ac139192a050c6db4139826e04e465652bd85b20a0256dcadb147109862e88260a5770ec421752b999c63b0c1288e8a9d4b193c75252b785ba091295ac48307e14ace0ae8504a5634a8c322528d807e01d2890c0e9036e38e2657d28d195e448472552af860a3c5a956c21b04a94aae10d8f2681f703ec3224eb19d86399c1428eb0a5530cac26b4adb9532097456d52a78ada17cc8208594a5470c2c95150b380a642ca952c0cd07e14a7e2589250a51b4a7c94652a3861a00e2950c4790935496616f8244970749645c15277a4ee48a2931d26317854a7e129824d19754a766728ec504a23a3a94dc4b5061a191294cc51d095a00e408984c8a52f0294848529589a64a4e3218338a5232dcc5ae84dd16994a3e7708ec3072a38b2946ce7722423342945c31321194a0e02b811ca4ff14648ad50d581e6435293cc0cd03e549de0e781aaa4a3144c281524d83e6069a0eec13303b9492e32280f909ad48d617a848f1b6548ce11b8bdca3cf12e428251bb8266136a8a0d1410fb133be1b8856d0bf609bc2f791bb02c6144c677868f06cd46ee2b685fb04de17bc2f9848123ce10bc015809106e246ea912c64f0fb947ce17a8aa6a3cf15b42fd826f0bde41bc86451df8a3201f28ddc61701a20e340ad836692bf257c2718aa894af295c26e84e11291295e52b84e312950c6600d85190666006c28c836f0a622cfc3fb838d0716425418c51a789ae3fec269518982c6142218cc69b0a320c642a9855d0a6a333287cc01b21d30e2459f50518c0a0e0253cc69d0a6229e459f4b71882e2bce3259189070129ee10e89e494f314646828e990aad28fe57987fa90cb1a7435a44af86de0e340ad8364892b0e2c912836286331254068401b8632006c53c8bdb095e0c247ac8b0489df147426444af8632006c2778acf095e147493f4861a1f23caa257cb7116090c6653c8a3f06020c2418c8ad317be29ec584822320a20c5218cca3f06220c3c180864309de14748d384af0992040c08a90e906322184432894f0072138c1da8a5aa1d313bc51f86430a3a12bc2648115234e0c3c4b1924b09c60ed455644af895e13bc28e90e9147d12be51f91a7061212bc54651a794f22b5487a8a7c895f192c257431984460c6475c5175975a45d2874c3010c8649dc26450618ba643e42784bd98c96479a51fc4ef17b214748308b7124fe28fa830d22317b13c4e8f985829063) (q (ReplayFast.packedGroup 6 0x34629dbc40300fd3fc612682511a4e3444634861f1fe23482218c44708614ed627f8f8ca7671dcc1f253b198d20fe469153af8c3e34a274cc1e31a1a06d40df8d0f1d32346a9d6c2a51a4d4eae6c58320a4df0a8c85952638802204a847d26317072e0c9378f8789c626ca6d8c4e1177934de69b908e994b38b465281411b6135860a0814702923582518c36d1f0d27465b28a0502162a9a4e7c7af14f9252e951833a925f24bc4a589d10212273a4a5c105020e28c2497c94b125e042c4a252b38a264aca9d4cbfd17f1420e3299082a74706649d153a7836e04a29d2c05907b11f7e06987dea747013c08f4bfd80a6194c32a8bfca6d3015c08f4bfd874a4da25f2cbfd10222f929d0c34b06754e7e328834318bd452671c9149273b005c1f0539b9cd23a3c1278ce49f0f3e1c0e98362a73303f40b44faf820a3eba224c44909ea4cba8ccc10b2332212a9cbc10b10954e560f088010e0605fa9c9c08b011e426a9c8c6770cf248aa87dc64b21f53d1e3008f469f4b3e94279510b8122023c885538f8ee642229c6c5fd07823e629c5c30925994e26047808d06123e1a9c3c85b228d4e16047808d0712472a849c08f011a424a632c57318c935362fe8d4c88bb376c75a845ca70700dc01a8312a70315ac9b2416786da059c135924e82cf00e40b3923aa6ff15b401a826f0622032401d8f870902059c217537d811e024401d537b84de0db49bcc0a9056d4dde1b08644a6eb14ec34853738c921f724b9c6530caa375c627495792ae25cc0858930a6e305cc36641ff81be037462a41f983f207fc18a4fb78cb23eda9b7cf5915194db6567821d1469401602c900507ad46e610f821b14ed1f2632986510b8d1ade35b87c8906b10142e648178ede1e62408c811028e19441a58c5f054a2fca408c8110ca225ac3299143139520464088835102e46e44b148358b6e20443298835138646e633e8b3f070222bc6e182e1237240329b5c13309a93d5e7ab9088a6d3112c1ec536788a61c9a366c0d9211210ec36653638d8e02629afca2502162f0a956c4dd177946e631d81cf039613528aac96b0446272a4e2c4e1138944e650c810913d12046081867d0cfe19549178810a0c3418420b8f350c664552830c41720c13b5e2fd8eb98ae617ba4e3c65b2371266e2b28607133526b680c92ac933314ec89c47b98ae618442f7444388860d049af45d58caa0dc463744438886270c4d6896326be17544e3861113320d2c17a8cfb06ea3b5c9b145d58886270c9af85631d721ee43e087cb0e8a3c9c4c4838926ce481412c85d50c0a33ec1a55367a6be0db44a7899906960bc493d536387124d8a9afd35f20aa27229b2c2d70b754d8610e8eb8a6bf258c22185b7138540561118db49adf09ac7c34c658c2216d24a9c02312a502be02780ae935b087c4b1483380ae36422dbc21f1b69110e6b78443225e2722221c443078235bc2b585fd079226cc8a3821524de19943f8871f0d664d8412a8623046a4052221c833139226b42db8d6f0ad6192435787d90886188a4d6c9ad1346123c2db935f0c4d20ce6b7912e8b6f16dc4d1856b003a20cc6b7865305de253c2ff92d9228e431c02c83b7042a258c419801d18ca1fac39e90cd26c73c9c4c44c65a25e2724827929b12ed16de6b789ad07e6123c2518c651f1216da78cc5ff0b2916de1f984a3135a123c6b7856b0ca61884302935d1e3219149ae856b1ade16dc77c832906914d7634c88669e3327249ae8f189adf4d842de89c90b7e4d8c33287f10d66268c6b789ad243b123c3134d6f933235bc2de89c9106616fc9b186650fea1dac3f5873d12c60d2c1cb8375095226cc9b28ec3060a0c0c17f898912ee0f342f1836d243a08fc1dd80669adf16f44e4856b0b7e4d8c33287f50ed61fac39e86530c8a0c046b789ad26c226644b19365079226ca9b2d2130736253c18b81df020637ac74b4d6f8b7a27242df93631346123c6b78998a6c7268c93789b3079226b4247935f0c4e4d8617a8998a6bf1acc1ed8962a5bf4b7c01c4079890e01e29aec4dd095226ca9adc61123e9483e907858499e7109c67953598a8a1a5273fc48708fe11ca729c6110b6d331625892ba860f08dc1834cb99ca6331465c4e539ca609441278e629ca7394c1298e7ea6af017406e82bd20f900a601b802f0052008c1b7924ea6ab19542878686a6a7143428c816aa6a30144055534f9b224d3602b8f8aa1b3129c2b18581082e43629a5c057209946be8d78368a68717ec137836706c6190407e80e50be534de9a593431a6d4d2e0bd8d36a69306e407186d8a31f463c30e534785b60a02015c65b046e00aa35ccf2306ee1ae29a2c64d0d5d34de69b81751a614d0e0bc8de8991b086c10e8ad68083010403a413d991a052409e8dcea6833ef4122533f8066045a99ec03d012d4cee86a8116a6733ddc37b533781da055a99acf0d04f14cce23f84ff2209001e0e9835f000d4cc6274932f88fe4412996c4e902d54cae7868724a6531e742725327873e11a41f15325807a01d2991c0cd093910c623a8430a64314542ae528b80424a2a98fc1d502d14c7604380851a5d4a2e01a83d4a05b00dc01a928a824b06dc8168124a6370dc42fd927ea6331a742ae531781c6079a98ac56b0b7a165216bc20905ae090a989d229039606aa988c4a909a9) (ReplayFast.packedGroup 6 0x11fc772420d841a352c69e82851a8d14ae0ea874a8a530c2496a44838ae615b42e244718af241da1f3c601093904f609e8ca487c70a3483c8314875f181448c439d85ea45b21a2c5fb04de17ca18fc42720490afe2fc860100350a861b7865518dd0a5e3268ece84c3180494b425f85c23bba11ec44b23ed08361068ead0512398a106c28b050e3962096c1d325a5049602992be80f70a6476f406b88963c82034c47508e1004e03580131a264eb4687401380d6004c16f8d29278601a42058d2680d3349c60380691a3a16ac75a83af20ee332c68c4069a75a31a4034801305be34a403582531a22348c68c4069802601ac11e93ad18d2094c7198d10802701a403583e7275a31a402e801300f634847f68d1f0112049468e8469073e094c6028d111a3234a47858fe310b60cc416185971a36342c0e186ac824b01ec6908069002611dc06880311a4e16ac2028eb480f7349c035807b0b524eba03dc1251a3a01ac1718013278a09141ce90f680d7345c693807b04be34840358d1305a204962d5820c80d7097c6908d1700f601ac00982a1024a119c2308d291a3e0b5404880d0824b345c092906f1a51049668b8e9b052e3454162825f1a4204b49d68c6900ba098404386d32012322c36c87b5054201ec0358013024a347c04880d105a6346c18f8d0b09a214a469241259a2e3a6c14b8d15058a097c690812d275a31a402e8261010e1b643af812484c30a5c68c8d171f860982150c2971a2a07f416293ad18d2346412f8d21025a345c03d805d019e117c241847d090a349468f8d2905420afc0e28d0a8543021c36b904b1c410a5e9d68c69049e0a5a12fcd170026349c03d847707c6344c03590631a2a07f420284a11d32301469492fd1d360bf417f92db05a60a0c68d82a10e221c547fc87b1018a097c68f8d0d1bb634a42d18ed71cca4ed4274852b1a490a8617f93ad18d2093c6458d11063a0a841a28d1887c70b442d590f680f701ec6938fe9277e0f8c68f847188164ee21f1cd1d1fd2301469484711d360e7c3ff83e30ee23fe417e82ff059e0a0c68a81fd01893fa668e8d2108c64eb463483f7025a4efc74d805d1fd2345417e8d1905a6346c13093b327913fa60098fd7a25a418a74dcd2720de34a48108d130b3634742cb93bf07bd0a5e68b8d11059e0a5a710c2f905060312038c07110250e7669484811a3e121c69293bd073e0224031812d08be082468a82bd1fae0e740e281c7279d083671084851a4e08341f24e21802643da691c47105860f9c7f48d15010e388469183f91fc6331c68d83311a163a6c0e191489fd33cec7104c058c0a12246028fe49e070e8c9314e99893a145c2504e4183763c0a710cff11a25387e2f493469a1f094463447ff87e601fc9d8479f8b5e1912307c5e70c890fa624085e51e090afe0e38e99065e346a106c20d1a46082401191351a52345423e83e91a3e17d42e882bf1eb631a215fc3fb07022e5a14ec30b23b6478a130cd1b038e349468d81c31a1606fc68680f70372343c0098e991ee60cac0f9818b06c60a7207dc30d01f506ce16a900c8253036c0a48074824b174430740c58592098203dd0211a2501c6012807a8027348c0388d131c42348400984651a4a076c68d81d91a160c7c0e78d0f03aa3904096813f02520492009ce211a4206cc15f8d0f0026346c0eb81d303b6342c7208d25018a400c37587b50a51004e7108d21025a004c3cf82bf1a1e01c4689806103660b2c83e870d02524f5c0f4412981960e54094479f9c42348409680711a26021405d8d0d03a2074c68590291a350afe7108d21025a01c468981b3275a072c0e481cd18d2342c6868e411a360214165831f27a63fa2096c0df27a9004e2cb80131a3a03341ef8d26802701c468980131a16075c68d82cb0366074468680851c4234840e58d0f01c60764692806108c643b483e40139a463884690846300e2344c0098d0f275a07240e68c691a1a346c06f87fe8027388469083f508c601c468980610366038c09f812d0dd63fac3bb879f07c2387c27380130da60afc9b94e21a7a2349a096c13f00e2344c9d3812d1c414f469e893c118d14f460388d130196094409453c79e1a0a029dcc4470939388618f8d1a87cf03749ea412d8366075c0e9812d1a150f962d58244825b39048014071a75a31a49e98070818b04fc6914071819631a40388f0b27a101c66938c6900ba06cc06585a90b5634a468e847100e2342c0eb81d10396346c6868d0f059a021406d903f1ff2031412182d703ee345412f828305de0be468b40c5818a02fc603823f278e0cd40968e211a2101c669385a91a5216ac68e847118d201c463480cb04860804688825302530bf468b40719a3a34a42cb81b3063a04a4375877707ca0f9c0388013002e3fa416682c92772346a9ecc6eb0eee0f929ebd3d327ab4eb463453d39a463a6c0a481cb1a1d4f46688825320a6345a14bc29705f14ee69dc8d14a053070c02f831f00221b4c7f39009002a08e2008c00f002240a2373c2390dce1d729e7cd0b066e346a1cec1c5038206ec6858d0d073a343a2d8c5b10c894f36204807ea79706e416086cea793021c16386d2a78f093c68c83311a2538868468e20a78b187c68b53c38c3e34829e0c41100fd4efe06782fca77b0fd469153bb88e20f929dcc2d7065a)))) (q (q (ReplayFast.packedGroup 6 0x87c79387410e3e0bd412b51c9843e41128dbc64f25e946c64ee8a050cd216f48a18a0298e70e8c3b683f0980f301c639911d8c9244728c3c3a32569301e0a78963029e0db454b916f029e40a4639864915422b140f08c06a2df053c1b889e29b8718442394c7386e2053c6e18c730e2b2af438a8962a2db4a8c01c857b1c4533e667c899498e7040c6395169a2862ef2761c5bf228d399e7338ec3049a3a2a8a4c5cb1931370e081814f06e21a1474b8dc31b2226ca6e1c14f06e23a5c0818105142a31ce3428d90829f053c1b686850cf214c434a8dc3039a1dc2299c53326d504fe09f8c72829f0dc43428679029e14c42ab91290266073498393a0829f0dc433c867f0d0a053a843d0870ec5053e2988553029e155a89cc207045d101608d934b022d053e0a78e07260e136489481cd080944d601a8025023d44b695a8cda9d6b450c5af4e078aae072c8944405a60634141d684051d6a16ac7034dc182a2042c6e04fdda5b2431a56fc15125021d32542cf552576135a4a5c0c12546252a4f5ca8513d6042c56f4dd780b216446eb4961810a13ac23586d492973f744a547118e2226c408589609fcf11b47f3512983da155a4f3c695115e279c6e14f9f8e9a07847cf5127a25220fa46bc74d03c2235a88cd1192272041c0828ac2a23326dc4a1810b12d518e61828638a1ef19343278a9c9b730c1410f8db8a0c7042c7cb502986e20db48149062a0d30c34863502989621a1433f86790a764dd4638869520520e3c281848105da179483484daa0c70db434286790a76418c6384dc1a5da3702876c1e113ed42862008594a06712c429d9032a0d316b430e50638d2a074c3b8505fa69e135a163c2cb058e39ca825c4b1206721a417684d4a05312c429d8c710d2a19140e993989d9f18f432193c68edb150c3b64e59836a3b3a685cd171cb10fa60da8d0a87670ecc1f4502186da4d0a807c08726ad1aae0e786aa9ca715cc729500d81a64c92770c1751dc132ce34d8cb2a01306640544bb9830e2ee27f8c083263905c60e881709fd30e2c9754fe381d242827dec36f25a10dfe258837e9d930eac8e4413b90163b2209cc13b02713da62a091b69e670c2c8f14f2da2de1fba777c6490c9e2b32769c3ff1da51d8602a87609d9f035482f4ead850e4cf2750c053074a112c1ea4e9b88ea4ee274cc1d31cd5303e16d85e9181d0b7608a81131061092616e82489ccb19243534e638c92245e3f186af0f7e1fac48b86609b47368c3324ad383de19b2449c89315a5396600d86011e8938f634c86b49c670acc26b4213847e084a710c51700f928fe0a88a3e912714c44494c899d421982565c10324d9224e34d889295830fac79949698c0233fa44bc6531911224e34a8897112625a42ab85530d22279e23d825e92d325a428a851913ce2b04083850d1596129c32691189c33192c88d4e11893a154a6e0c10b02fd36f623d84a09a970ce409a4d4786fe10ac0688d3d8a7a4aca694c0951e5a0a52693c64b0c9a2e12692c5730aee0a02691c4d701de469a690c2770425347e28c855c8bc3087c8d885e09a3b0cec19e82dd2681092e16e824a90c3105c43085d29253193449441ef8952364402b83d507520e8c26984d703b207bc7114d1b8c0a4dd268ccfbd24b1345e2fc8f449a2b085478e4d138a7612c46b3494785ea251a688c64f1b81343e0db81e69a1b051498b4d0b8286449a67cc105021227fa665c5a9261932ce29a8ca58c321a42093c169024e07542814ca380ae45841eb4ca185ba403a64fc033006e49cc6a683d6902f11bc1f0881709c91dc686f8694816f1dc435e83e1016e01d263fc475085d31be02a8051035d07c605f81f098d30db4137937f19de461a603cc7f1f713016078816a977303c40e4816a8153013c0544ba98be60adc2409106974717e46de4b6b806e09e413f82db0df12c065808b6b1946093c70c4b6b84a609346504b019c26327c1288e10938b0d7c27e49078bf609bc1b682b691d7193c7a448c7958e28cc6748ac890b7198417a9032809316d456285b50092196457e86571796216c34b865d069623ac19d84cd1fa6231a475c5b50092196457e8b671372216c17a86970a8a1a4c33c86770c6218b4184830d0a522cd44658a1b24ee040c18b8f690e821d140ef87bf0fea40dc2f086651792138c1e18b88919707840828f68918f16dc5e4485b8b6a2d9c1ba87ff8c924bd22dac049070106ae1b881aa8aeb15d41f685b48887138c22142e1a42e188a024c2e1009218145b386490ab31f8c3599264809319642ac804915d614c459f83eb09b2134c0eb84b50269012630d86190ab214c41998b3f00922e044d0864909c23932024c3eb20d2136419b900b00920bf400f88eb105e3db427092b88f63122415445598ab2145c28a86050c923f942478ba309ba48f22acc6190c3619642ac8ae5167e0e4446588c701a118868b483628ab3181445784890c421f843b58b3f1966370a170c7b10c0a195c32c8649120e2c045e5869b0a620ccc59f8bb906ea0b845b5861d08f61ed45c684dd0ffe15640ef8cf88fff145c7f2848f17511ed659f83910a621a6c71e82a90a3207b23d8c6570c9218445e58b3f06ea4bd45b5475f806a009408b4715820e04244f147118e22284c0828aba8e23041c08489e08db327145df46ad8122) (ReplayFast.packedGroup 6 0x2e4c48b8b9894130e0452e8b9d1412184470c8b9e94bb0d44693869b0a62464472684e11eb225ba51fc729019128266938d828e7f0784082873e915b16b426d4583803a033499190ee86a30d4429d88ad1a4e0d442c1852f26b63dec5cb48ad86a214bc5c948758fda413a2c1c5831732349c45645838a5e0d422acc281268e0b64349435186a20d565c2914315510d461a883d11a4e48041aa855917162d2c5558a5904462d5c3f190f50c0a2e3c2fc85828ab3129c2ac88751496488c54d48758ce21d147a18d85145d1e1e2fc8dc28ab32d3c52e8aaf27b62d5c18287fb082a18147ff8cfb06ea2e6c9ee8de086ab194434c8f4706aa2aac8318a0886ab194434c8f4727be10e4693855902a2129c3f187fb147e1acc7d18fff0a46200c8fa91770c0a0dd47f2862306420d5415e8a9b10ea1e1c7d645598ca23d1c2ac53df969e2abc50689a503c237029eec2590bf217c2900cb2721f7450c54a48ada11e39322acd14313bd0d461a885591709160e39a87bf1e3e160c12c855f0bdd15665c385b715510d4669383510ab222b46c1cf7b17412ca630080a5056d22b669389170ab32d3c2ac860521f50d461a88b9119222e34308838117110d462538d2707a24f8445685f90ce21d546c19201173e15cc6e186110bde105412c8f410a461a5c1ba8b2906a1480669389169b07165c9008d8296530c1455948ad965622b4594861127be3932456c01d115a195c7af8d690a2e4f749ef53e1a1f618147f28b930912145c45750fb87022e4a86cd14311253c1e20b90d91e0e43ea9efc3811ad14f7629889e6a7b72d5c7838f40a7b315cc30885f4a5db14c44f38380a3b30db49764d6784de47641a24cf399e60d7c3ab4cf38bf2109c34785f0800f359c679863f000d4f5e17a927aa6b71a64334935b0b914f561b7912a800f1444213831f000e141a982c5cb0b2940ae00e84b9260a00e2297c50d0a5d38763228729803a1ca2297c01d0a5e40ac4f38e1ca7a714ec80c53d18c22243a70ec52f1c39235681888d511d90ebe12c83aea79f184434853c58a7645da6acc5fb0d0d33c600e8cf11ab209ac25c48958ae6184444a85eea5af4b5c0d84cd7865a0b5a660c24d17d932d66608cb5049a335a9e1c21b20894ef62fd85ee9b1b363463d824f1b114ee632a851500f94ed627b8694a767170c98153b18c0e23b29d7c46307c14eb6274842ea74f13a40ab53998bfe17529b6c6570c0e32229abc371014a180415c534f86e217fc93f5343816601d299ec69b0d251f963f2900c9ea7087c2b0927b0b05373e32c8f52922b06ec0f347f7922a373a00ec7f70a62007299ac573264b18442dd4cc384a6330a98ec64309724bf613b836894cf015c53352ed8bf609bc6bf83670c7a190434392898d1603227e4c6410c8616e47e4928897372e6c78b8a5ca5d717b42f982db26691f0e8de87c30c4547ee32991fb21993f162b882010b290c1e1bb83071f8a46a28dcd1b926d94b7e0a88c2ca5b7174475f4e9d811a3a722a9c6730cfa154a969c0950025451e9698d91226e1a048a383d4a5ab053c15c52d387ae0f4c2fe91469a67020c0448d32a5a313ec23f92baa5734f6480152b386da0d8a94bc4d719b6190c93652818c9619345e2527d810e020c0448d44a4db41dc96f4f4b810a3d2a931c69b25ed482e32284b9897212dc01c51e9878608ba703c50d0d3a12c42968e0709a9279e34d89e688b31164393499b8cae266a8b7c345090203228b4c051045d44b62fd857b04da17ba839c36d04de426a310c64f24150dae310836a8eff023c3bf4e41810a41ca3c3c46101c639043c3512783a60d749cc4f718caa3dc282fd12d1edd14f626e8a5a82cb059429e8868a05301341ec5019896213527f9c1d702693b0617f8ec09f77406412b4e9784de24626c1cab316562e7c603c21f23d2361246bc48122091ef61c792f68dfb32641e085ca829f053c603837111ae28940a78c072052235c37e836d16821a143de8bb717851ef65e781510cf212ec979873b1f463ffc3de4bb7860a49f2465c2f5119528068a18bb691af40a40a783710cf21a141b691691f72280437e88d7166a286c5da92f30e7a1d8c4dc8b3d83c244ea46bc6790d0a3ee446b8b3d13ee2cc408581f5023626240f08e971676377c59284df1b053a5e2b085e091af19e446b8a151d2e24f489384df1416377c8a18a2091af05447dd88d7020a26ca46bc8d71365280637e9169180e053c814837106da1a1433c8b1d16ce28045b98fb916ba3eee979810b094e40e237ec14f154219e4342836d06e245a49318fb9029e40a437e916e9f733ee4334471592c63eec55e46fd952e258c17a81e107361d8c37e87149f7312a46c8905f24da1d7c20092b48e2b078456287151f7100ae1bb8ff3005549b62549280a4c7053c6038ad4a3630f2492a5169980e053c8b491b115a9495e0ea816ca36346c40a78c0722d20db47cb8b408f7b0c841ba8bcf24ae1ef28d8c14f180e45a48d886850206042c6c88bc2a2d346c40a786850cf2498c93686690b7a3e5c081810b1b2245a2940d34f09a949b633c86690b7a498c0a7836d22862cea931c14f242e19e44338acea42f2a8432591ff85ea478e8ff92f4a3b7450c5b451b1980e053c1b8836d0cf246c44fb89e3144a1ad4505893d00e6476c4338a20a3b7)) (q (ReplayFast.packedGroup 6 0x2bbc57c8b0927fa0f0c5898027161d206e91e8f59114225e44bb881b0c923d3c3f1862d0fa20e0453c852f0c0a145c4ba85d3082e25c24bccf59114248f44bc8f4f0cae25ec1998443078625ba8d5c103223925e67ac88a1229e25e2450cf59247a138445091ab15c627bc4bb81e10c924ba28d5d23d09c63d649588f590666453c58248a1a47a13847ac91ab12ee22849f451aba47a3d6427191ab25630ccc1e18aeca35748f428e8f5909c60ccc5828aed27ea009c583518180362cc20a5c1050636094c0a551738ad6388a832d3571cf22ca267cc2b722e60ae25c2d06519f1277e10f821d1459151653c80c31209150e2a28542926b2e1449a89dea12f46ac4f145838196160a5b7ca2123022dba2adc0cf0ab53ab62b592b099e3425c67843078cae0c1a64fc0d31d5902ee0178c9e802302ec008523981c648e26a6c3bb1a990c962df8324a63b131498e4d6786da359a951c69b254534ce0428d32a503192494051f98c9e47e25d4cba90bdd1ed606187b48ab7030c2ad4fe981963fa2293c1c10a4d351e2588d46993f008c64f401181720042987c0e127954a9e2fd937aa473118c9874f298bee4a9a29ec53d14f9059e8498166969348e4794453d8a7a29a24cac99509c213744c94995932a138c5a454038bfa1652a00c3eb0952469a9ffc645211a131497853f3806a0fb49f94b9f871a0e2c5cf53fd8a2a4fd285bd0b70c4a0c929fdc6750cf20ac29fcc2a30155241659f890507013f260af803883af075c34a4b0d8cb2195c586463d8c7a3f22547c659151d25de4bb84e115ed36c66d889c2a7ef14749fac3eb0952348c6c850d7a4da12c48f390d6a7e712cc8d353f189c228529f7c303272d4fb62b584a926960ef483a49a58caa26929f5c6530bfa38829f4c51914f14f9e8358eae8a5314a419f53e586e2225a9f1c91900764f8630a842e85a33cec16853df83b20cfa83bc03911ee41da9eec4cd067d439e29d850f21cd4f6e25a92e2a49f0ef4927434f8a760d3a9adc4b90a054c7607a9282a627162c84542d1848a0b44158524f8ad60f3c92752eda5c6045a299c4a90a654b5e329856d25354b2612292591ab94b0e7048e22a57f19049618594a56315bc82f4f9b9f364352951c3910a6e1a5294cc3b51c994a5e25484daa4db12c469e4ecd9d9a17c2931c6550956191290fc151243d493e32a84ad1f79490e1c780d0870f013c15c4385870a0e1c068523b8c860cd426d5231829e0ada6cbc8331b2d45a61589169056948be27084dd12b516e631f84cf0b71482e0ed80d0a19b04c486649e78d36279a8c7c23f0b71442630d861901a143d61f58c64919b0db446650398966211a7efc4a720721d325c5c371169f029428f81ac8c27184c884847d08e52cf615a8f7722d12c9e786827e955f453419f4a0d8c963f7a505c14f1ee116868c7869286a317e47b8406786a2019c505869920aa44bc1a085c907121a4c2d091d6941743d45c98e631731019e0338b4f22862a6a4d2c4a9108d019e87a8067134a282c97d8763167a2e2a4f3c9e70d2126965938b4f141a26944658aaea35b184434b50fb819a07b22a1c54301a132962a18ca4a1774b5c0d74bb7a5824d643a5445da45e034215fc2152359019e1a88bb700ce0dbc32a90f5003648dc15f84a9226e0f2c08983b90e52381c32242bf80360d4428e86551b2242ec0898115061242348344067976e0dbc1a8851d21ea48dc15f9209240a057c13580671b2204541dc803880cf2edc1b7838906120d4491b851d0caa36440f7833b022a423403342bf976e43d41a8836f246e43ec05282bf0a3a19546c884a90226045469183a31b4e117287dc351217714742548d91022a42ec6914bb7976e43ec8e4920aa2b30974303924322b223b2905d0f515592b4e28e8ad2a05b40b41ea4bb786a214745938bb7155d48061c792628f0f109c3c351ad9bd646b49ab51fd9e7208cc34b4b2986e22ca2096c771025a1a528fdc2fd056145b60f19312a1eb0ccc1a850ef8a76148249acb851269438e2e68c66803b007498e477f803a1dfa74ec01d1d39433600e9296a18f007490544b9803a12e24f3c01d13cd422e00e926ca0eb00748fd5069803a45b23b0c01d0ec1252e00e894a9fbb00747ee5063803a41a216ec01d05b9351e00e8d469d33007474c46ad803a1ab264fc01d193d20c600e8830908f00744234fed803a3fb2092c01d024906ce00e81b284bf007412f4167803a059a7dec01d256123de00e88f69ef700748664f29803a493a2adc01d0ab501e600e80789dcb00747de437f803a0dfa75bc01d257d39ae00e92c89c9b007494c4e09803a4a8a703c01d2461372600e923a9b4f00748fe4d4d803a35326cbc01d2115361600e90c69b0700748714d27803a3b92666c01d1cd52e7e00e8eb6973b00746e447e7803a1f9a5cdc01d19990bce00e82f2941300746cb4917803a41d2068c01d01a11f3600e8f288073007401c44ad803a12b21aac7cd0f890d461a883548f63088c704903086a31ec45a687b1122e0d4450489931a4e369c4fe81070982129c7038b4a8f631ec45cd914315592e6e3d88b92971f145c53c4b8ba286256a3d8cd270f612e16085810712b51ec62988b3f07020dd43028fad1fca077c3d84a79803a4bb252ec1e10735282634c8531232229e248bcd271412) (q (ReplayFast.packedGroup 6 0x43ca2cdd1b31e9d0cee9be92d72175055619d801d0cba166c0a785ff19324df42b692d714464b5c2b6937d0ca614ec25881550616361496184d294475094a0a433b8676166e76b92da86770074329865d0bee32649be856d015a288c0fa811b1f2610041e383b706963824322833b07220e24a0e85ed1232203479d8d3727e2166a19dc33b196204cca0e4cb18bda4b4434b4a238ada17dc32e8f93231a0bfc1a5852f28123cec657419d833a288c658452982e214a28c6c40f0b2943ce25483bd25c642ee1e783bd19bd3ce628e8021022a42ea593d0d526d10e9e93983d3074e0e8c8c68e6f268e16ea107c56b0ca6493c1078212853b0ef470490f284270c2c109427fa07200e432183ed09b5083e119872b04fe3ce4593820f053a133c19f527189523644419875f25d94526958874a9f2719748a441d7a4e20cea00ecf5903ae007428e9439151a47bc88e401d903600740eb941f0bee0dc42b6942526fa326432994310cba3e4aa0fc01d193219741a18ec728523e4e7639432896f0f1c1db8ee4803b50dc64c8f5903ae197400e8f930cba507c929401d8a2615b49be865306de058c25b8a671c0e0072a1cc81b286f075ca1ac51926fa29e2a19d3250b9550c66c28401285d50661b89418a83f10046434f938ada194ca0f8f92a833194c8ef5133891e2ab2733c5ff0571075e32e881b1cce075c1a18c990782053c1528ec707924fac847913297530db41378ba883af206c73392a703ae206c64c94190802399c2b6937d0ca650241368d85285f12d492554238d0a0ae2a0cc81b1cce4a9c0eb881b1cce5064953d2a700a6241aa0fcc99081e0d0c76391329f2749cc7c9831302a9506664c865d0b9617dc2b694189ccf206ca178c991d8e399c3298e2d096214eca1191ad06b6507a733c81b286250bc1e48c9905fe3b1c32e83430b7e18441c094331ccd50c6a17881b19323b1c992c56d285a4c92a17d431285d50ce7ac9252a863206c64c865d06863b1ca14542f8cba452440d423b9e7608ec8fd542d8b4e3d54683542b84d64de2557caaf222550a664c840f05fe32baa13c50d0a093cb60e28f2ca84b09b45d452dba84a48f266dc5fb25b5168e2d18cdaa1334264394542599221b6276bc53108f63b5a931d29324c60cfa886c0c121330bf49c94ff7811e022c0608ff69df700bc018857c9dd3032c1c885a09daf1a6c84c82a89c5b184448c4dffa6fa50726a8c9c1082e26ba669cddb221a17c2456c63f115a1a5a65ec16f229a1352511c19d197a0934669459b83ea3a2c7168d511df63ba46ff81770b36288a5f0c2f51dad2ece5d98bd3082e2f82a11c5730c22394c7c085baa8432d645bd841716d9163e7bb858e9c17225470591aca83f225499591aca83b185c30a80d0a1af4a7c29d90d6a8373c5c8558cd4a7f301449fc54198c222c1c6e18f550b75505e3b88f4ea7e34fc449e4355882e0d5276bc2ef14a92c1e30882d71dae2c1a8dec25910c3105401d47cd8aca05444304355a1960d548de455d8f9a15723abc4270a221d5c283863f0d122e8aa0acd850b95504e1778c8898ff126463f45378d36184476b93cf267a09a429b54118c0e33520eec0d10a860e440ee540f894e3d0284cd0fb1d2a4262a06c4810d21502e2bc83d49da317cc2f686171da150269f183a500754f869f085f2a1af462c86b45378a6e0e4aa03cf3904661a4a819d0331339501696084fd0d2d4f4e2f785f10af210ba931c4b5099a402c34a522182da074c0ea8694a06726441bb897e8a1720ac93144238a16108a650c62d12d92c1e2b986110de622542f78ca124411dc632b8659160d075e29d903327a619dc0eb8770803b058c00e864493a707844e95183a3062892931c72924c530161b493c718094f2e5d08b7f082e2e429e3c36303a60da2961cddb21c217b2956ceaf13391fde205855c8a134b0c2ab44b782c6144c25b842d0a1104f609e87f696d715e45b59024a51f41ec77c4b9397264ab45ed504b8a5a412a78dcf1b1731460e0f08b7292db192c8c147f7a51e1fdc4b6537b8b5217ba942c615250938060e28e00a04b109481252e9884a00ea96dc077236917462e890bc9dcf3b9c26a4831906216ea961c47909391c5e7c691a7006a1c5a8bad175006a10d2958c1d509b124167c08d2288f70e0423d8904a36b15cc81cd0c5207200e28afcddb221a341a63cc5731c4531de63b824d18f1431e52b8a6d09be2552773c0cd1ee90f5e01a83d699c73b9c6714ec785ae332c48c4e519ca232ea73ece8b028236fa671cee922be338a728ce8507ee3a2270bc2db04f1330e2f785f101221ca265bccc31c2e32dc1288e60998739f46618e509d53015c1eb42899c9634fc1448e728ba33aa412885d09d533aa496d8ec6a16f11dc2504ee79dce33841fa8cdc9dcf0fe47734fd58792128a7b8c5fd1ee13be66728ef907ee3baa1fec07307f91de616a861c867b4adc19e43fd891e0ff2261c71b04ad0ff608383fd0ef2130a673c513112d337e47b92c2999346d43304b139c2a20c47de4b0fa6ae2ca416793c688470d3c638842302c200e2584cf59160a450c5464af9811e022c7ea4aef820644da4bec08f01160ada4bdd111197525e62df90b692eb15ac863497186ee40422e8ccdf19ce174466448a181be01d240dd23d10363d644be84e309c2) (ReplayFast.packedGroup 6 0x7ca832c59120c946de9ce906484c309841e084a08e774bcc39d8fa31ffe200c8de8c1697bb144c0b191d895b32b645ee4b79842a3cba56ccad920d646dc5bc432186e2193c3fd8fad0ce23ffc0ef8320a43f129490f519b8c9a466a190c7450641497e326867090c3096443084f29db3086c92f4ea38c9e335431a884a9a7712a495884d48aa7036c7e844b38d3a0aa42a9912f22ee41542598d3b065e136269dc69d0aa60aa489784b309a6136425a81a89a073a8c76c82511a052bee4fa810b15f512ce4098f65006a12cc26a81cb1a7604d2a29c4ff2611482e23c920aa7b7192c9ed545195420bc451a533f80464cfa6e3c0871b8d38d671a945119560fd4656545187ee0fe47214e359c6a329c1fd8e36a89f13ac293544d85de3cba646d44b191a087c51c544b991a2a02a24c3bb0039511e3248fb0995332a467e51bf86de4fac1c49205079a3b9413b826b003541de32990769dcb0eec7724fb18ce246fc7a74ba99f621d3218fc5ff0ada33bc1378ba9063e4a9aa21d3bf0ef1481ea2185a0935b480c17589ac8f1f1cf43c79206a88b16f498153998d324e62a21ccef19cd51061778237135a480a903c3170c6e12fa147c2eb051d3ebe0f08fae9337206c903899a91b73cdc46d5413873a1f821d3d413074e2df2a01c2ef051d41e6a01801c851f086c14790792555294e17a82ef14a550fe0cd8372a73b089c112803880b7190402d497792ee2c2a9a0ce6b0269467602c8f21233a08940aa463d85be4d043cf85a9065218f24efc9df1546086c52953518b7a3c628b3c05900a633e2265c4cb100d41d66bf8641068928c625483bd079e41d2003c653000e15b413783cd19e6381c6bf8a3102de1912784c64f22cd35861f58d22990b13347bb42ad80a23c249a882ad0a8d32061ae8e3a85f71b843b7846f273a0bea4a3c2ef128d04fe0e681cf22ed04e66408d61027e04e40a28c84827f358409f8c74a87b0bbc526543b84d20adaa1ccfc305614f660d893d9035d0f5e01083d6a86f43fc2175435a4f21282a19c2d319f550c6124930d19f550a62e28e2e99bb01740318cdca2ab45544aa52af9d0a11bc7464e498c9e4aba335c5bd0cd538967228e490c3e3892a12c26b0425252e1e383b71296361273cc2b71cf20ae26a6d2d90072089c6a645459c12151401c494b82624b744a58244895b0f3c256541f87b61f643c188a4a7b307240f953358ca21a647a3502f861a40ba985c75b1b09395e2b28cd4912b184499a8e57112a4f641f6930a974715b45d14f899f122df2a06c64d0c9e2aa29bdc5730de64dea9f8c3bb079a38229edc64d0c9e2afa9e3cb21051e2dea9bcc36d2411380610a8e00a6cb29b408589d8a6b739e49ab52ed843e42d2971c21f1125087610f821d1465251610e821f12894b860a88acca5bb0c3497052db8266073c96e84daa5a343fc21a5299878a4a62961c51d14cd4ac60989068a49f42fc1ea5249861248bc1b6849507121682921c57920bd48ee7869378a45f0c241c48c1ca34349244b1402984d600a28c4d0b51125178e1c485e2a2f709b45944425884a00e2700cb2926ae09a417e47578bf2147c1b78757234246223abc1630ead055628991e702a937468bd874a8d5b1ab4a064dad9ba238046d64dd1837a07046e8521581e24a0a8d9cf370ec146262139188a357258c2708abc9e6f00dc79b4acba83a2332190c74d15960c828a5d14b1dc92e7e0f18135062222d22f8c2231e5d028e2fc836d04de241c0518cf30116381c5a493c7173e507421085f080cb0854032514b84ee2d226b3c5730c221ee41f593649aaf355c5c7426784ce0342487c605121d001e21383451ace18fc0034d21861e3482812d025229646ac00e8e632366447408289c2a367398c00e8a20a35746ac826514ba296398c00e8acea2970ccc812c01d1cc626d488e90248a6b1a6c29a4fb5829e0dca29ad2a3283a1a44349853524853eae3248faa80cb30747da8064a0c715cc7de502b89d23d5229bd3d10a6d257e917895ea04b2afc4b284e1229534862bd8d20a04300d49ed47b5892e1ed2109c577042533ce2bc902492c307044b0415582aa40aa003ccf3000d1c460b987109f270c2c83147b5819e1ed202dc05b067d39a65478f4e99cf408434a4ca18c220e0252bcb0d1e9d263e308933c91b70d148b7842e90571814466445d99423d3a1d3c6310fb21cf4909429da70643fa0aac08d0122141a00ec155041e3fdc2b5801d0ca60e9c1e7829c874f05542b5820f0bfe3b0c00e865308ba0e9c2ff8ec30c22370c6ae8dab029e0bf415c43a7829e49cc67c8053074e0f4c15883a305fa41bc12085ba8f5f0dc4673445d82aa083c2ff8ec3003a194c184836d1b76014c15b82b904ce0bf2107c15508ba0f0c00e856b0676475c91e820f0666236a255c653105612ac799924e88bb055452b8ec30d061a0433a85bf193200742b586530cba0bfc1a58e691d8a263ca038eb3050a48f43d7929b194a4804951853122524a0c22e4a57a47a19748478a57132a0e04178860526e53b5e2d5923a9a3b0dbc9024a239d6e4d6a0aaca230786055496d4a239a3a055400e8a23247934760aa865d211e48f22a2c1311a3905560aa85191dae151211dc23b05a13b5ea1a8154914b427c90a8605114905560aa801d247a0f0c1998a2391b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8400b900285a73a2470d82fb1d1a015c74580bb07e632ec169849705f234fa24bc0e3001a022c8f880a90872112c743808908c2124c3c587890d7e1df409480410012392c20d901f053642f473b82f31a7a3a0a169ccbb1d12386c17d8e8d01760fcc006817304ca34fc0c78def036a4c5c3858feb092e0b4a132c0e3001a00f480686bd0d821b1c386809904ca396421c8fa6892f05cc65d82fb1d1a3a24006818f1bde06d498b870d09a238fc74242fb857a0bec6df845f81de4a0a1ebc00d1d021c3471f841c85f73a2474580bb07ae0bec65d43d78246148c1eb80ba85f70fcc00682fb083b3a14202c4011d1d0bee06f81c500020bec64943d78806136217cc2bd001a397c607893c82b3173474740bb85f202ec74282bd001a3a2c7fe8cbb07f20f5c21c81591f0a1074744846308be037c70d84050eee1b0c80693a31a7d101621c80bb1d0a015c15e800d21120f8474380091b5601d469f86bd080a1b1c6f78099218605cc7b58dbe88bf118c1fc92390f161dcc35f83e1001204a220ec00d08a6111c69f812b1d0d0f5e05d8e8507f20af400692f1074a3a1c09590891a7e1dd48048727031e1c3470d81731bde3a040da8e8d262e4a8474442f981760af461d80f501de0f5c756924a82b31b0400683f91c7e403474484531a7d02ee02b82bd187642b41d183d30872125c6f780bb26d200cc07380f301de36fc0ac856b218905660de83a3001a376c1f892b521c2457c74380cf08be3a3486184eb0dc63f6c3be8159083a0d3414090bc81770af402b83a307a642b428f938d057a015c85683a307a6098405d875b1ffa0af402b90ad05f2161c9cd42f99876435205dc2bd00ae42b41d183d300723d6c1308499195e02ec7258e8b05f2033c1ef92190a7a086c92a44999bae3a3a24bc2bd24291016078818726d10af600682bd1d123a2c20289a307f63ff465d4405857a3a3c2008e8507e63a2c74484bb001a103c65d93291c7d0b4e8618dbe857b0af41698475093d0b4e16983f3057a3b4c7428e8b09763a1c2028e8d08f2127a202c39f001a205a169c4a3057b0af4742847724350af61e483bf1d16019c0e5ce8f07f20a9465d419ba18637ba095c3f902330e7c2348d632019003674a8e1b0e5a32ec73e81cb03e63a5470d800d1d121cb465d8e7d1d16051c6c7811901de10140cd8c3b0a924a0c2a785510a9612a4228855b1c21046674a8e1b0e5a32ec73e8e8b028e363c85180ef039600347448119092e04ac15e808d030e0e140b442bd973e39dc74a8e1b0e5a32ec73e81cb001a3a2408c84970256333473982bd0a963a341698d3f01a601746f78d6512c23a1c1d28c7e825700347448e951c3604642a58e8d09322e7c73b872d197639f474581471b1e428c07781cb05a634fc069805d1d06352c9499295058204aa5cfce951c361cb465d8e7d0396003474481190932125c7eb8fc3001a3a2474a8e1b0a963a343968cbb1cfa3a2c0a38d8f214603bc0e582d31a7e034c02e8e831a964a4c94a82c7025704aca138f551bde258474341199d2a386c3968cbb023239f2396c00d0d5b3a24208c07f0673104474742d39d2a386c83f82d2801b003483f800d1d2a386c169c3391b1e39ec169400d9c1a0034169ce7d197507b621d8f56801b3a5470d81cb001a04d47ba80211b1e07b474581470d4232ea0f6cd3f1d2a386c0e5800d1eea363c02181e31bde05e47fa8135005a01e401080d909123a1403181ed1d0e1b341f98f5b1ca107b674a8e1b03963dd46c7804303c637bc0bc813501ce00cc1698e83037e1cb473982cf1c3e2e7c0f642d3839604d401682d3173a046434d86ac801b003474746c985aa12046af400d801a363c1528339a37a32ea006d2dd1fea34fc02b8e8f054a3e2c19c808d011e02446f78e731d0e427465d803d01b21224132800d0d923a443b98f031d0a39448444f8b997600f402b8489074a0e8c7438e851ca24dc47c5433980ae3f0c19c4ff59a7e383465d803d1fea05cc74583fb236643ec74751b3874a0e8c74386cd1d0943ee7fa8e0d19763a2c0a38d8f1cfa03bc1fd81731a7e00f48d984011d0a1b34743931d012230ec87d51b39876476475484c5195e3f367e691b2a3b316446574ff59c1a32ec7458e7d028e4d346c7407988ce119474880791d193a5674a8cbb1fea36fc09b8f831b1d3fd67fa8d8f028a3a2a7face950f8e32ea70fc08304f2387c1418e91012e0b347fa51bd828e3a2a095ce8b1cfa051c0f18d8f061204aa69ec14900ba06e49878d3ca36f118474350fb8ec232ba832c4d11b7d3e9e6f793331d0d303e0bb8dee845b08b473947df87f23a3c7818e8481371f7c04d8283050e392c6078e729d2b052474546259f8a189269ec70701ba0bd40f44c1998321a1a685c6510d32342a554c65d0db2281e788908e8eaf1d5c00d499fa5b2170c939413f827e07ca1acc6791f6a14ec1ac4935926a267c50381051551040687d8e951d3a357c0804b4f8aca504219cce09067112e66ff861c84c309846f58371169e03c425c8b290792054a25cc2611bd60dc45a780f1011a4d6c1dd939c84c3098425c8d3d0ca615b486a4d3d87760f349be939d22f600e225cc3bb06e2147c05281af04c24df4329856d236e03fc7d342618bfe506428f938d24f209841dd8437079a419496c84b91a7a) (ReplayFast.packedGroup 6 0x6a411e8f5511ae15b4896942f024906a674680011b1e003461d84e924da479c79688f7268236fa0cdc44b074a514c638932e8333055c2258053074a11d47a68431081636941ec8c99093e0ab48ce41598002363c0bd81ac82af112c39386db1b5504ae1fa8e8a81eb0fcc095807f01e904ae1f983a502563d5427c81571d363a220abc48907e600041f08d91009a0f4a095c3f3088e01fc1f0409d810600046c7800d01d2071471c87ef05761b8c74e86c7013a386a07accbb01ea0fcc095844707c104ae6ed83a51eaa359447788691da60f4c1e886811d12016498a801d1e3503d61f98e8b07f63a247a6844709fe359495040e58002363c0bc80eb0d761af437886c702ae00046c78179038206fc7468e8308fe360c5ce82fa81c3209c6df40a98002363c0ba8e8b015232ec059c3a5009a103437440a98002363c0da8d0d1d1202a47408e8d09a23d3474284e907f20fa2054c1b50002363c0758dbf1fc61bd400b815681370384836407981d24592020c475012200046c780430082386c0e48e9d057601e405981c7038a3a0c6df82d904be2e7407b8e731cee0a1c04d809702e605a41c281a8813739cc00086c50e460e947a68431088e36942e789191c1e4e947254079810611d4048800100f2034c06b8cbb1cee06cc7eb83a51e9a10c42238da5123240a203cc46f00c6005c36a4041810611bc03180011b1e00340dd80d502f63f440f382bb0e163fb47f581d10fde36fa01ec0011b1e05e40008d8f01d611bc293801789d23d32004c0011b1e00340ec81cf03aa36fc70d8def02ea343a000c0170002003402b800908b2131c28b850d1a7e00f4742807900823a1c7a6844911ae3a2474682a9255e3a4406c8bb91ed637bc6d68dbf1e9603b430692b880f300f474281cb1d1500f600484c7002e00f49b4404185a6005c00484591a7e3a2c006812a8013010474480091d0a3a2c7df8cbb07f201047448fbf1976005c9b38d3f00ae003480686bb0d821b843ce80790976047c07780f1033636fa03cce8b001a1392020c0091d0a3a2c00b800d07ea01043c586bf00f23a1c04d8d3f201a0b4a04dc44b015101060048e850082026c74583f508c6122402b8017001a3e0c65d80df01ea124c69f8439201a4bc41ec86c108261e742c8902509cd026e00b913480f33a2c1fa938e80833a1474583f508c6005c02083a507723a1c3938d3f01b207b2020c4c509763a1474583f508c6000400684e50f321dec3b7878b21123a1c269852d08fe4c2488384391a7e0364249400980120be465d4009807a005c00080091d120ffc682936901320f240ac4009801234fc01e8057002e0004020843908763a1c048847d1d6e3d54747840107be4da44a993ed209501060068e8b07f64034361878d0d821c3435e86c701a6005c249846508ce11847468e911d0e0394048809b1bde39dc72c80791c3500267458017001a47c40549367089610e47448e8708c20be465d80df07f603d43c587890d7e1df402080751c96002480f829b08364a7478185d0807b003407380ef01e236fc6f781bd007a34fc20290030dd61e3407a811d80fe32ea07ac01726ce3a240548e8b01be0fec0db403d81de36fc0788def0746003401e83f308061f9465d403d81de36fc0788def037a03d407980e71d16003461d90031f0a1b047fe8cbb201a0fec7448e8f08ee201a00bc03d1a7e066470d818f1bde06d40b98001002e114c04c811d04cb3efc65d411d9d0a003406d81e70e161c3435f811d1c9601040d1c3f91d1504768598453187649bc14d82ad1cee39cc957900e802f00f469f81991c36063c6f781b5010a05cc0068e8901c6079c385870f0d7e1e3408e8e8500c6118c7e880171976394402081b705ce392c9fc8e76802f3a2408e8e8508c600f469f81991c3600340b980e31d160fd400b411d823a4edc65d411d807a34fc0cc8e1b031e37bc0da8001001a05cc74480e303ce1c3c3c6870b0d7e068c28c806d023a0104725845b22b606dc9fc929d08023c020dbc439089646dc249411d836e3a2201ec1731f0632ec08e8e1b007a3a240db81ad81a6003480682650d823a343868914807b06b46f78191023a386c7c18cbb00023a2c04680d302e6003401e80991d0a0fe480686bd0d821b1c38681e71d0206e47468e8308f23a6450482fb9ce6327c73b409987fe3b5201ec03d01a630ec21c84510132151c3658e8d0e1a3a020d6c11d1c363e0c65d803d01a6024c000851902e600340a68e59035a1c2c38486790d7e1b1c806809907e610e42848d1e823b3e0c65d803d00ae05cc000800d030e37bc17d8dbf01de428c6b2837d1d123e2c1f0825b087210ec7438091086a4cbc69d811c87c33a240db8cba86fb034c02e800d0a963d347468e8b1d0e04ac4b084eb1d0a0aec417847717350bee00681bd05f6152c74690c30dc63f6c99b84e909d63d3474342fb81da06f4006837d1d1232ec00686bb201a06de1fd8e8a802f005c3e38dbe802f06dc68780170e0d0be602b86a085a73e0c65d42bd9eaa134a12dd00d01a6096a05dc2bb01a1000605d800108163a3a000ce8901760af422f8dbf0002118c20e400185a6015c15e82f91d0a00040de8def030e397a17cc405017500067458e8901760fcc0068001002e1aec7c188a119750b4e05d82d3081e3a3a00bc76f0dc2)) (q (ReplayFast.packedGroup 6 0x1c2c0f381e902e605d417480a708b237bc73b8299054603dc8a68a23222e140a034c2bb002a010469f82c911ce39ca02fc41d07e600540208d3f00123a2407181bb002e3a1c006839f275e1dd43b9870d0f16025c98b40478002363c4138feb0e1602d415d80090376003402f81e8802b00240dd80011b1e003400a80711b7e209c7f5870b008e0aec05a8068808f00240388dbf0002363c074804707e6005c743846b037602240068e3901b60472038c0151f7e32ec0388def011a074474580db00ba005c743800908d606ec044800d01b202ec2a940719976036c0008d8f00ba005400b8e87001211ac0dd8089001a13ac7708fe10de241f438382bb00d3079402fc2e505fa39da023ce8b002a00240dd80011b1e0994021c03f0252401c71840158002363c0b9817b26ce34fa004c0171d0e00046c78e8d1d160024234846d1d0a3a4400a8043197600fc09486bb0dc213440704043802e3a1c00484610d59005674583f30fbe32ec0388e8e80133a2c0218e9100121f7c65d8015008201d469f401580863a4474580090fbe0992004c0431d22005474181b91d163a3400b8e87011200046c78047197600fc06d812901521b04163870d00121dfa023c0431d2200547418e8d00d2017c02382c1058e39dc829877e80bf3a340318e8500be4192023ce8d00863a4424380151d0606e400b8e87011200046c7800d207e1b3c363870700f234fc045804702ea37bc0ea80d105aa39dc1ca81e8808f06e400b8e87011240fc36386cf0e0e01e469f800d262e011c7444079837200046c7800d02f6155404d82831d3e39da021c0151d0606e474580171d0e02240008d8f059a01e469f804301aa010404c82650153017405440998002363c03c8d3f01aa005474182cd03723a2c74680171d0e02240d08cbb00ba0fe43698e851fc6419203cce8b00f2026403a8cba81330fec1fc8e891d0a114c04c4079802a3a0c16681b91d16005c74380890002363c03c8cbb00ba00fc06d80a99f8e04a203cc0151d060b347468c3b00f23a1403180a91d1211e4859936708a610341b883e70a8e126a054c1b9002e3a1c044800d01c64d247e8878d012f05cc0db872680f3100c888406981c603547448d3f008f011c747401580d2099474681db00d211e46668e731d16005c74380890002363c00680db002a0fe43ef8e851d22134416491211b7d005606d80011b1e00fc74681db00d211e46668e731d1604a435e86c7002a34fc0bd8097193e0a0c2768e76802b1af436e86bb0e461afc06d80011b1e00fc02e81db08f233347398375002e3a1c006808b21664d9c179920b14120a0c0b98e91217a0aec73b80c51b8e098c7078015036a4002034ce8b1d1a005c74380011b1e3a2402080e31a7e022c1798e9100d232ec01f83fb02521aec361861f00a61c8c3c68e77036e02ac77893f9050639cc72581fb018901a6747840f008201a203ac3f3222101a68888d3e808300046c7817b001500f69e68e8e802f005c0928d3e802f00046c780171c3605ec020800b1d1a00f46f784ff1e9900f600b8e1b0002363c0bd800b01d606d405487091e9a3f6c9d340179d1602440008d8f001a01a465d80751d0a0fe4806803d1bde05e40728017001500f60348415007a3a3427f8f4d082a01a401e8e8d09fe01d40e7800b02e605bc48e84d680eb1054034803d1d1a073c65d8091000201d46f784ff0d56002c0b9816f02d603f40804075875600046c7817901ea055a034d3b700fe0ce474280011b1e0034744800b02e605e46f78f731b7e38cc7468463038a01e2020c415007a00046c7817b0166002a01eccbb01a63a2c74380011b1e32ec01f805d001a00f474483fb00ea1aec360879d00821eb43b784651d0e003423e84811d0a3a449dd8599275e139c30686610a4a0e847208fa080833a2c01e8e8919760fec232800d0002363c01f80750d861e342498439220a13a465d8e8b1d120fec0008d8f001a00fc03a86bb0f5a1194292403d888e01a474d929d27360ffc9fc8e851a7e010401e8dee81b300046c7803f001a11d423b8e8708aa3a12005ce0d00164a740058e771c1a32ec0cd8059001a16441f087f905060a1c116400b9c1a0f847068199050632ec0cd80590002363c08880eb1bde02340748dbf0016039c74480d90086003412d900d087210ec35f8e87074a3adca2982031d1a39cc23281591c361b242768e911d06071c6e3419b9d1e0a940d48199997600341f087f882233a240008d8f008600347458199074a066c7068cbb04b640343fc84390d7a0a0c36e8111097606b40d48059210a0f4c2c88412835b00046c78043001a3a2474581990336383465d900d0d7a1b7408884bb0ff20a0c12d8439231606a402c90850b1606b473b8287208239ca0d6c5f725c906a61418093195e3b7c144419b87ea03d474241999d163a240008d8f00860034743843b033232ec0cd81a187e601fa0cdc00d0002363c0218e891d163a1c21d819919761b349db8e8483330fec12d4157812200046c78043001a403412d84391eaa514c27480e51bdd0496225872700021b6c61d800103323a240ab8e8b08961c9c0b983a51e42014c1ec85ff024a068428984491c3608f446b8e8d07ae15b448c8cbb20864632092c00100a6112c1d283d91876066474480910e4e3c840cd8e8d08ca) (q (ReplayFast.packedGroup 6 0x42c8cd412986560d1a092cd51139904764e08bbb09be2e4208cc0590b2904461848aae82032bec54840f58d0a0d8c1b3831126a503b64489045117503ae0a8873a81d309c48e94075928a01d2073c2610bfa194c7a2869b0ead03961f592692801038e08381051511038632e86fd0039037e1e0801c81bb15b41a28225044e4dfc216803881b305341ba911481ab013c078818f022d034e11b8008818b4c0c43285c327b647fc9ed8aa322362a92061ce191c7a2b4205dc6571992167205bc02f011e007c04882310bf617ca05accc50579026655e864f16ba4bd404c8b5d0d320dd434980b38c0a02ae17a922481530fec9074099978602a45e18649013229a40558bc101662cc41b68389241248140a682591e9e48f4400862d0c5e195c3d48cd50c0a2aa434b9017176902ce55e80b317863d3c91e8657177e02d4192908e816b2f0c0558bc10c921f8c3df9101177902ce0558bc11786192404c8a690c0a2af47a7923d0fc6411431686570fa2085466a85d304b2053c5548bb526e6105c1719071174902ae5e180b30c2202aa059cbc301662cc455e80b50b6e2ef205ac0b52182007205acd07082a246412c856d0ca6026453488f304c22e8c37c83cd142a2ed470481510c8a305c2528fa4816702649178a68815732445df409981322d72054cf5915ed029e3278218813302645e082f1157a450c5de809b8c9e086c7c483af1e5d026604c809a813b0bc412e864926e61fec3388f2f1e9e3eac6d986090c163ffc3e587390c5a18c481885d905220d5c0228c948137173c1419181142a26cc0f090310ec61abc3278abc81330a3c55e40978c0e0bd43e14069843e0bd497d84c280bf01c4034845d00bd01c64ef82f500e101e60308a7880e3017c4ef8fab072e0dd459f91b880d3017c17f8a5300d201c42e6807904560d2c72d89df00ea0e6c3b1876523721cf43f680610cc218c42078cd1028e0c5c4468a7880f301c42e6806914a608ac17f834b1cb601d40a4840f19a101d64a8821b12c901c652982ff06963b12034d23d00bd018628b85192049017e17f822b17c232341a58e5a80bb34448c4404796e62f7c53e8b41051e2b5200ac0471c1a4a7400a92dd1fba0bfa00ac04700120c74706808d011e020404580911aa633947598ef31c06034c162801500be374c77f81bd01da3f9a00ace0d008e09ec02e8009011e3acc1628ce50116354c069808d1c060244779806100be005426889611df9017e06180c1017e011c13d84b880bb02449be80c3011e24ac94e877918d5011e01e8e0d07e60804023859707d625e418e8cdd00ba0234047808b0122354c6728eb31de63bac70180d3264e11a43ba87731f0a1d746e983371dc606fc9e4405d8ca6011c2b5803d040225e494d8d84808f00f46638f0b018208044a5403d807a3b0c89783c1003a011c19286811c1a186453c8041893e12f201ec05d1c1a00f4329804109620bfc65c8d1900bd010630293750a7619d434b859505fe15c495b8cb8807b017417f912f07820074034860500ba383465c80410d260924196803c808344bc1e0801d008e19d47e2834b008101a602e912f078200740238c991c1a194c0348cb900be4c3416f92590c3a008c01980370ae23f1410580cd090e1ed466f86450cea1a043418be10d2a46445db832d03e64c7481b91191b2901a602e82fe80bf3b7468482531ce101768978e0d0bfe4b640a78f190ad60b441a5939a808f023c04580470bfe48c2023c08b011e3e3c10688708083252c123403f829e399a01ecbe11d89005e01680332199005697f8efe801b44bc1a5400b95f23822004c001080a002a000c00900023a2400a8cbb001a3a2c1fd89a28013002c7478f03070100060058477093a30ec005803d1a7e11dc00b8e871d1e3c0c748846d0012386c0008d8f0872113c228803f1b7e13442678e8d0a0612842a480411bde062c8a6404181d605e4a27403f801600f469f8477002e3a1c7478f031d2211b401f80411d1900fe00a8cbb01a600046c7803f001a071404e87ef1bde1b8c0bc9362807b114c76a4015807a002e00584111d0a32ec0d180011b1e00fc005804702e6005c7438e85073e018c0048e1b0112003461d8119211202dc69f87770dba06243618def251a03ac06e86a3021e39dc10b90131c96014422b400b80160fcc03f8e508017011c0b9800b1a7e3a2400a805f01be017202fc0171d0e3a1484487770d86011c0b9800b1a7e00540008d8f001a4a3402ed0a51975011e0048e1b1ee600567068dbf1d0a005c74380011b1e003465d803f008e005484440479976068c742404180123d8c70d40158eea1ddc7c286c326861fba004c015008234fc02f800900ba25ea004c009002a3a2407180171d0e11ac0dd80890002363c00680470da640fc7e88ff902e605d46f78079002a3a2407180171d0e002423581bb011200046c7800d074601a48988dbe80d300540208d3f00a6029c141808b01ee4534176803902ce0d341af81f7206a39ca023c015008234fc029805f01160024291800118760aec0238dbf00e201e403a8e91058601a473b4079802a3a24742812b002e3a1c1cf8773002a4ebc74440758746438478184850b5a0344267864526d604bc8a38e07040a0c4a038c015008234fc029808b00123a2407181bb0a46005c0008d8f001a) (ReplayFast.packedGroup 6 0xf24130908f073a26521cfc9ab004e019ca23911d042a068449a439d9292193c9f3439b9b2219dc336438589ba368a1bec51927c90cf610a81a0867301d482243378cea39e206ed37d01b9005e010801685f7332c31242f981fa3762179c5fb28750ba62b98894839b073496d42e78ae6490a172c577231d0b4e2b5935085a3074c64042c9878643ca163c56d28150b0e3298974817f02fc2c142bfa64a394a15ec0ff28090aee1f990c6855b144421142a98216129c0a88adf0f0a4eaa151cd0700bd0a4632884a9269642347868e4c851f4d7403342899b2219dc334428786de4b347e491dc84c72d541788a6284b70dbc1b142318c9e1a9c10d90fc845b0bd40b34175a4662c2a061c17515a2030c34c8867159e485c061c17515a2030c4498287156e2a8404e8ad51036453c567856b003a098c10a87f105ea1c7c35982550c4e188c11a91330c0a159a061c287154205d4568809d0bf6030c11681c10f7209641188ad50c92409433886af042a1d543f58f23151a098c22e8ace84632a840ba8ad126ba096c56792fb0ec508b60ba8ad127a20272061c0c315aa08b40ba8ad1046216fc7318ace846308b40ba90f515a1030e061822d845a02643268287156e2a8491a8aac845b02742fd8287156e2a840ba8ad10baa08c456783c319de2ab40e082f5243a1f843b58971151a1a641168ad4846302742fd85d505120a3c34c8287156e44cc04e837115aa46841188c970c5a0b8c9808eca851f0a1c55b8289226602742fd817515a2024c1478ad52342370c33284150fd61e0421f428f813a17ec34c85d485130274444817515a218448969298850f02743008aa105122b5434c82f514160a1a144c289077e46ac91e4289a34248f2116d0b104c505d61168e19159e05d455b828907922b5432b92551ebd0a2670c8acf02ea2adc5508597013a1a6417a8261050e146c7dc4287813219349a28f3d1e9105d670c8acf045a2ab4550848f050e2b5417a8aad091e027431387e10d661dac6ee8099273205d2143caa10cae36ba116c0c319222b52061c0c3050d02a634c9248813b2a841168aad28a228d40548ad1013a2b5434c927b19d20a22116c3f3045a1c54147422d8152027456a869907e608b4411833b1b950a3e04c809d15aa1a643268aa1146a1abc8e187d9158a346c47642899bbe2b3a054c09d15aa4d7414485c101522ab2144c09d225e2b52054cacf28a20bfc8dc822b1cc202a451a8acf2372095c38d87bb21510a1e0868ace845b2a841438a3511260a24568856527621f6c3db89c7045a2a32144c893146a0a1c53d8acf013a2b542de82ff05de31647c442879126027456a8a350c0a181c568869926ba1a4c567837526c21f041ce8aa0845b224c04e8ad5146a456411681c084e30d0c06942658cc21fac3f887310d66083e78f83af11d902762cd865d00be02742fb87b904b228d4324945116f2197406f820f0792026492a926a813b28d4449826500360704441809d154109969b78a350ad6197432482650d5e48f43ec8aa111da475c302832524a9099632489e31126070435386710fda1d541328151158a192412e8f4f0c5a18c46c9941b082a19dc1a7426584ba4392131c8890ad6194c32e86652536098c00e939d076e110c5564263878246c212fc24d0175096e30892f919f508c68d091710b0108b600d8a35071233ec302909711a908669c18470842f0acc9bb40dd81ba0c7a106c9b7238627020fdc3bb1a9907b69df849c83973eec79341c585de086c7dd92128383072c5a081c50382043459d41cb963a072c08181ed03f6083410a801d1cc62cea106d447152d07ee0e281fb07822cea0fdcfab152e40546da82bf148907b654b864f038a27dc0858099077e409410a8fb083cf47047a741cba23a2a5a0e2c1cb03ce026459281c5148a0bbc4c4807304ae1c6c39e8569152d071658e81cb038a2c9417a898900e6095c390871f0fc21d9c52e89f704c2487459641cb952e07b40e2821b148a098458e8b2503ce026432681ca83db2a5c0f38099164a07b426f898883db079c04c89f702162c940fd81ed131201fc0398c8283db27dc0f68b41038a079c04c810b03f6086c522820d1b3a199c0a788970a222cd441f87970ed6262458e90ed227508360f38099164a2cb41fe898883f7079c08d41ed83ce02646b4919f152d07a68e687ea83cf2c740e28a970c9e2c941e481cba46a2cb20e2cb3b0383450c54b41bf8e7a4a1a0dec34b067906ee4aa8a39021229b20dbcb8513b906d610f8bd2836721fc58541ada83a28fa0d4c1051449068e327802683430f2400e41898696178a013c963031206840138964834303144b581a1225d00061a09431046e00020d0c95d018a25ac2e1895b03420dd44ac94130331068659f896283371a648e883890612498a062c963167e0dd43ff8958804f03144b5881912c62e3c01341678ce236cc3b584890736077c98c40c592c6059c97d87eb235232844b34027804e259c4ae886512b6192c91a8958804f0314013896a818b066c4ad83330189066e4ac895d228a1eec3ec8199891e248a0c4c819171d05e628b896882eb425c89d416782ce181444985630c923f944b6816b8912085403088ae82cf0e044b14159a58e0bf20abc6530ada0c7c1e6822504de4ba47bd412f89b24c1c2d38c9c8257)))) (q (q (ReplayFast.packedGroup 6 0x2dc93c8d26816f053c05b81d6839b1a04117897c816f053c005904d0a2a225c18684a90caa3f347fb400b829e12a433a80b70a9a134c1d1800a816f053c05b81d71c1102de05b83a3039a07ca05bc30d0616053c0eb80b70071075e91b81f0816f0c2c018867703ea4a6418683b9217607ba00fc1d706160c3405b8eb703ae1904185830d003e02dc2fd814f095219542f685f3011e00e426383a31ab21a2426941338122109205bc01f00aa17ec027814f070e0ae200fcda5003e075c18480b706fe19041e783cb209a17ec0a78f550bda181402c83c500a63c0c81282b905123c6c17191791f95007e05b8059016e014c00f404da7c217ba00fc0b70796075c184837f204a0e6c826814f05e6007c25483c5009a2e6426984d702660cac48b8ce286ff007c0a7809f1e7201641798d46816f41340eb830d061619042fd814f095202dc4be80391d6e0e8c2f98269078e14741bf840324ee46ec9144403861a0c2429591bb0e950f1e0eb830b061a053c2fd80b712fa00e41d1839b0c823adc2f683b50772413481281f5173208241e3439b89524aa41cd43c79b7a3d6c71a40b783ae19041e3937d016d0f1e0eb830b061a42ec11742e787224d620ebc1d7209a388c2bc856d0af631e42fd814f095213bc85f8d910cee0b9c0988fcf12fa409401c83c503ea15b42518dcb0412120c1e342e783ae12a482684ef03ea388c2fd814f0caa135c1738403001a0f1409c8e1d270a25f410a823a878f3c6c722436b807248dc08b41d79c46075c1b5856d0bf6053c25486551f9a25f470e804f070f0bcc17e436b829e12a432a93931c3a04541b541d79c46044c2b681d686d717ec9c9875f0ec20e1c08b423b834608ce822802683af00340eb41bd9fa605a2006c131096a4204006865102d100360989269080200b401084b5006a04c48408033001a151202dc4b502621354298805a82d304c41868033037a4e8202dc169004200cc02d91e90235016e02d8169026249a4200811b077e4094897820880b705a4098926908020ffc08d8131006612d4840830d00b644bc0de405b8caa07d494d8131096a42040199269061a0cfc02d85b31c4908268c189c882d300d40b48ea903af4a2c098830d0caa49a425a851b24e23e0400684b5061a16c496e41698ca604c4186811b07923ab49ff40ed8ca64fc49894041a5824a7c0b440158782043400a93851242010400e82151e9e195c076403d8cee19e46374015821a00541e383b70ca600f42b88e6b03ad00f61e383b71c12194c01e908a83af04341e083c3078e0edc7048233003a3a94338874510021e5422f86530ae21914252836b041211740eb4209821a053c2ff823b2595075e32983c7076e38242b88645046608240eb8e6f27ba47f20ebc3c1003a0f0c119810d05fe075c1a5845a86d700cc22f83c1078e0edc7048233041200a42308465240a0dac33c8ee888cb043439592ca88c3053c2ff942a805300a400d445f878e0edc704865307d616fc2b582e52071117608184c115861d345994209878e0edc70483c1021a194c2b68e6b21164f8c10492ca84670f1c1db8e09021a0f0c75283c10ca60dd422e8e6b211608cc9f1820304da00745f0845e846711841c4865308ba0f1c1db8e0921160dd408683c31d4a0f04119814f0bfe0894158801d04b21fec7ff8b731e9247cc231cde1038108ce1c48653078e0edc22e8e6b078247dc2308e0921160dd408683c31d4a08cc231801d245a2f841968f4928423afa231c38906ea04341e18ea5042a11945f0846288cb511c06144618ca6117494d83b706ea0434230939d05fd118e3f18f490e6a4f1c52a446185c60f0c75283c1003a117e7a48b7288bb162c01e41d7a11e00540eb803d8b0e00f20ebd08f002a0f1c1db8e09211e194c7528041007a16341a592cb03ae1a5434b86790c0a3e2411d89ce802b16441a580148083194c1f585bf0782005c1db83c705ca38347bf804088b7367475881ba88a30b5c66c82b087e30fc422844598ae64fcc89b8c790a3620cc99f90d51c0e0c4a071c95701c627bc08489da88ab190c07c938308aa469a22bc4a909ae461c26a43f18ebe046c1f892b509523b9a22ad2a502691146202811a828b32dc0a28410889f03e48624153999e054a21fc4510945108e8a08b7c883b386456c441b869632ba209c5e70c3910466c68c7704a609446c3440f85aa50ca206c2ef175d10162548d2287fb253c4e98a5087d304248cd43e79e4e07021f0c15f19e6345c39485f916921a2c2f743d78ac22f620d1c1a307c200040e087e30d660f5c4c19051213d0f5e1eb81c087c30f4c0e08865131a4ecc70c898a87bf0dc46ac43d39322009c1e985b713150f4e4c8802707a60f7c00e821503cd0f7e3f6866507920f044c284dd00010f5e40e8b8e87a739944c8439f8c9210e4353801d1f3a40ea1cecce921722df2000c02700020e720b3c215288d00060b3806726ba269c18e800082cf264c0b3894905e2009c1cf89a90136019a0b3c96f004e0e7c4d485fb00ce48bc4c0830502ce212c4d1934f277224d20b3c68513260bd4013864f02ce268a1d7c64f11d6411433882e3042a1d5496782b0873f019c1d7899305ea0e7c2de89a70c0e188c3ec91cd004d0ebe897839e8743087c013439f804e0e761cf89ab00ce48f4a238215003a) (ReplayFast.packedGroup 6 0x195410c84a907e2493c22b856d08aa388a05ec2e30042195400580190146086401885fb066600b430887b9221631e42b9912d04b20a6401c844f01fa4354029c34903ea3d6c63e8d37034624cc35c893080430f2c01680310032002c051802300420c4c32a84a90c8a15b48bc833300a60b8c05e8059204902f678d8db280a700b400580a30032195401884a9004600841898645090617ec0a780530096101a029c0530032002c051802300420c4c63c8031029e426c05e83492539028e00c826f27a217ec199802d0016053c2548655024e146c1a88d13014633cc7bb80591692334c7cc8e4d0d1a04d494b4127803209bc2fd814f024e17540a08d7f06ce190494441418032049c44780370666002c0a7851d2456056c0a082f915950506093815f0032053c199851d245617ec2ea84a90caa387404f8059066d04d6137914d1afe0d9c188838d0269049e32a84a900324a9c7bb81270a1e3c4c6cb834e824f0064137802d029e12a405a867709923014a0491d50c820e941a240b584de17ec9428ce727a60e343478cbd016a41d2046cb3d056100c682a800b0681006600588230016206c00584a90caa006401890d7111e0f2c5878f77055900c600c851d066600b400584a9069200c493c9435011a3c6c8ba833509de428c072cffd1b9a33840a08ef4811b18040529091077210da018c03100320ccc016808d0946049c13080e4811b00640058349066600b4254808d1e3645d47768bdf179e105c5d84127866600b42548655094637ac9ab811307721d82072c333005a12a417180e51ec242dc26940e580320ccc016808d1e3645e46d9408d801612a430080a50e2e4242018c0190a3a0ccc0a7922a80330ccc016800b069207d410480e500160d2419981f5041200c40e6808d005a12a432a851b0c020ee413f80190072049c1e48f771e1a3a8491840198772146c0f18333041207d42548655006603f41e486450afa05b47a88165110a14ec1a788070b5a22b421880191c4905b692b816d03a622b213fc3b9011a0ccc0fa82091c0e09fc078913684ff19542548645134a23dca1441cd86660732018c031066608240fa800b0692073601683cb01c900c6199820903ea002c1a4802d029e195401881cd0c824cec13f8e070772039213fc33300160d240e68f13041207d46f4802d1af209fc888837707360414819838713390e6e9708a98870f30947d643778692250c4fa8a0513f631f41bb80f91fe6389a13fcc251a6e27d45028f9513f500c60fa80310116081c69b8850839b12a47898333041207d40058349005a09fc0e683c92851073610481f5069245d40e68e2927963d6c891427f805a0ccc005834903ea0824072851b0caa0ccc1a481f5041212a46c889051c5d03962518f1b1c5500b600584a90caa0efc1e183c504fe4fdca0093fd1ac24fd40728ac1006600b46d28677089e03e422491b50d6a157c40d9179069207d410487e31c521efc2c08bb28617412415c427f8616398c185827f08390c2e13f83c3001612a452b8ad713962c44181884b020604142778a2884ff002c2548e930cee364469184010cdd081e017802d06d5075e7aa8db6839b0d240fa881b024a08247144037806e007a02dce6314ad007e2fd857b003d013e2fd822f040e007e136804c801b00e47038d6e8017002c02c84a90caa0c2c680800b8616002c00f84a90caa013c006810300b6044c1e283b5039a075c01c83331e1a347413f41d79df619120e6c04f00b612a41e2800d0226002c32a8ff7108d016e027800d00b620cc0f7405b809e131c006c3bf0616002c00f814f095219546c883b51c4613bc34083c5001a25f44d281d6809f0e1c027904d039a016c28d851d03ea4094104834b1c5d016e25484c9009f016c0278601061612a400586551c2a475202dc05b009e180418581cd0b8a0ccc03384a31ffa1f4a02dc65500160c2c0278601075a4752027c30b039a002c00f814f095219541cd805b004600940278cf923ae15f41e385b10696207a02dc39b00b50f1e1cd913c80b7053c4be800b0952135c26a83a3256a12a432a8e2316260b7402d439b829e25f4185800b095219540988057211a0f5401c8f0d165207ba1c3c30b039a173219ac34f024a3bb20e6c1cd061717fc005814f0952388c7e9858b12fa0b220e6c333001612a432a81cd106636440f7908d224a4ce47fb8e4d1e1a2ca48ea830b0cea19a420084d7208e4acc081827e8617053c0e6865505e71a64343427f818607c67cb81c083df016c08b41cd8016007c0a784a90caa1a0433b851b0a3a143c263866d0cd2388c84681d71e661ad40e69167249d075e2be858f004648ea0e6cf810b4a168c00b900b022102de5d68433090207c2005c0b706160c34005808b00720e8c25481cd09ae0cac82a41cd816e0c2c186800b011600e485d8333076a0e8c88883b90696128c2e68ef900cd002e25480b706160c3400580390746135c1958335003e0c241da81d7029e3cdc03f8cf90cea19b42e6939a8017075c185830d016e002c0a78e05022e07346c841d7861a053c2ff8af9217502de1858309003e02da005c30b0612007c00580b7829e20cc340916680170ccc76d800b016e49e400f84a90caa075c0f741f186160c3401c83ed0aea3b5c41841ef861a0c2c32086910d2a1874352827e83af)) (q (ReplayFast.packedGroup 6 0x7cc69c40ff8112020c09b40f180060284220836f0ca2065c17940a18172000c1848085011222d40508d331bf60cb4821907f078d028607f8003061202c41b78651014206bc0d3851f24f250da050c10f0ca2000c18490ff0162015400d80b904ee020401c88b501fe028491f86771eca0cbc078410f81fe000c0af902e81ff0154001801b017209dc05880ff0faa09d402080890106043c699835f1772355469c8137872a0bfc6a4410f810a02240c782f720fe37e464d82531bd903fe02a8003003602e413b83090ca2020487f85eb21aa015c01c40f18ca243fc0eb40b99a3a000a058c00306de0502020c05510ae021c439864f04365132007c85711560214043887304363aaa001c0550ca21a6402092450006003c8bb91f519d60ecc0588013053a3c1404280870bbe4b946f988cf05e2218a009c391002502c62f4940680270204068400f80820154001800f1fe2491429d9106801f491434c94070bd233ec0ed8ccc8007010434c80550ca2000ca0385e923ea33ec4e2932a800701040c692450d32015432881730162003c00180b9010a020c0438c09088203fc27f81d509fa05c42958e3b1ba250dc3228d2b01e2147c34f85e50026062c67d8d3506ea209c09b86e31fd61b74385810f03ca3abc616885481ff491434c86510106021c8bb91f519d6074c3028393101a350c40583271a5619142af85e51ba244ac0c8818b002634d409b8815034620dc50b802680831a6402a8651008203fc0c980550d32021404480871bee501c16c81d908823b320ecc089010a021c6fb805503261c941018ded04221bcc6f88699280e1b4497281948327015434c80850112021c67d81931bee1bcca038e170da21ecc6f8820325ca37b40cac24d1bf1064e02a8041031b1a6432880ff832a065c1a740418d3219440448083010e35146999407008245dc67d84fd0da21ecc9754041810602240438d451a661c940e980330081015632880890106021c14f82a700aa06340c98d451a6645dc8fa8ceb25820b4401980ff0c1e0a020c9d245031a0154153829f032607641b88ff106a20d7417e90c886bb0ddc7f8435181960b5484d8dd083b306348fa4193831a01541538cf523e90636153829f031a03340ea81cf03b234cc5c58a84831b0a9c02a829f0ca202140418087266a06345d69309006a43fc10c852b1a5e34c467a832719f5063632880890106021c6a28d330e9638ec27e80330c8a00c434c839b0ab215b448840559a160a9c14f865100aa4914923943704de06341ae8ff0831b241c67788cd0d52236a02ac29f0106015400982a70112021c6a28d3306be09bc69983710ca202140448083010e1a648bb8cfb0a4618142208687031a34e40c9882d104a418441b41938112020c6ad405580aa0a7c699819306e2194422082f280ab0a9c14f835108fe0dac4838cef0852015402743518866241c01b8cef0ded0a9e1b881418ca21a640a0429f86e2194434c8141070a1a641a880a506e219440428089010e0a9c1cd851d0baa356414f92471bed0e6e042808707360f144598c2d11010f1604280891bc6200a1cdc085010e22c4616887c854f0e1434c808501120a9c45b89011116238422087530baa1ea440188f4854f0e1434c8351014a19440428089273217fc4cf82a707364d7496483c5053632642e182a51b560f1e64d8df1049e37b21e2c99f073615b42ff8651010200ec02693bd21fe491430b81dd27050e6e34c80850112021c92385591bed0e1634c8351013e02941b88651010202140448087070e0e6c9238df718420a6c1c282d30c8e2d3c48d4385810219441a8869907360dc404f8387010a02240438385120218a4492439b813e0dc47b493d519e20a7c29f8367071603421c2c08106e2027c1c38699014a02140448087248e37dc14f85d507090e1e6bf826f06220d9c1c681ac870b192c0428089010e1fec72a8fa311f2200c484437f9156238443943518d320d421bbc1711eaa19448b184db286e0334406436b9d9210d21a8c19706e219441a7c4410d0d0cd604093e885f3020c043886c858f02140418cfd0306041e0838026855b471c401427f90061e8467e41e399fa22620e6c887239e1cca0d9c8e1113105b66c588e082cb16a492c4141888244aa09ac099026a15fc1c28066826b19742bf881b282e049e6b385fb00bd045614180d58cba017a05ec57f00bd028e18d9045132204245994021804e1d340d1401f8366030a00cc02d0016053c32a8333003217ec05182190042147405e801f03c603549ec837f014a0a6416387b921ce013206ac01f029e0084199851d003217ec91586550016028c10c84a9022a044c06a836b0ec209b4918401f829e0084199851d003248ac32a800b0146086425492c31e26049c089836b0ec245ec00f41278a3a0ccc09a40bd829e0084199851d003248ac32a800b0146086405e812725863c4c01b8039022604d68b692772621049e05e814f00420ccc28e80192456195400580a3043200b41bf82c7205a388c07e8313273a09b486740bd80421954254935704c20f2c68040218032049c63c8021001600b40188655014608640a780bd27261844896803901fa3c4c09a85fb08e611647aa41358bf61ee43088c6527021732093c0a300320084005802d024d02f6010800b0146006401680bd024f) (q (ReplayFast.packedGroup 6 0x1fac29790e906660102008c0a10006206c33086650cae191c009808500220c2400180b7002a244205bcb8322e645f2042c65d1e22281c255917c8023000c40d86610cae191c32e8085010e02dc07382130196004407f80f10006206c05c8673021d03fe04480871f1a0f9475d40118006206c3308657063a022404380ff02e202e4339810f1f1a37140088e7481ff02140448083010e34bc11e8df68197000c40d86610cae191c0428089010e032c067838f0c36090429480ff1bed039e001881b1cde039c09080cb071e14a2090c1711cde0a04767803325820cfa073ce6f016e000c33086570c8e039c13e8d2502423e3467a85ba824302140448d331bda37c414c819481cf000c33086570c8e021404480cf059e186c07f8ded1bf209346f840b78006206c33086570c8e02dc07382031cde4b147ec9347257a0a6c06580cf0a5234cc07fcf8d22ae16ea073c0031036198432b86470102022404380e70ce603fc0b8810f07da3e3475d927d0b46169c02882bd1f79043e0b88017229103fe001865d010a021c078c34b1be9039e00186610cae191c04280890106021c65280b9183e34bc6fb82ab1f8210da05cc0030cc2195c3238ca50112021c0b88bb701fa49a401a84b51f1a0fac62488071d7502de00980031036198432b86470cca197433b867d0f7a3f6405b8171176e4884934929b0a3a0fac2b58b92816f19f4001881b0cc2195c3238081010a022404180871a5e37dc028844d016e4b42009c0031036198432b8647167e4804659801280831e8c3a780850112010407388e10171039e3d1874f1162238402040b9900622ca020c08501120102050c7eb00f322e4001404190fa200c440400f8236195499d400790e6010442b80030106021c80a88d1000e1fac3988c60800f001c00783090006197433286610cae0e243238b3f22e60054948400f8082003a02ac21500f101060208845000e021404188731baa002c461404181024fa4467400790e6227400180850112020c043800710ae010446888750dfe1ccc3a887a505260dfc10a801d0342230c67e8803108a039c4644007913a000c40d808100aa234405088750ea20dfc003839f118102860018085010e33bc13088ab0172007202ace630005010604180870399000e050800310420104082887280830284042808303061c0439a80030082350442b40038082000c4298003014201040428083102a0784082817d0e061da489d400381420214041800303021c0c3b490308007000c10d81210141000e1758083010e0a3402a887b0005015639a87672061000e05082eb0106021c14687370e061cbc7d180550006021404481df01861a7429788811006060c07f887c81430104001883b108a0284424864d05f102c610d83e28143000c02a80a1109a143c34c844106b24d52050c003108a0104058883a8083015401880410186010407880a1013223fc0428089010609fa050c64f01e2000c0428089109a454c424404180aa1a64078865100060204042808901061104050851519fe279c291810f0f5613c44268881116623840b6875302061c0c0c081df0081043e22080a100aa1a64328851519fe03c4001808501061c143aa837f021e238441e818102430784013410f810a020c42181810306077c07f40a180aa1a64078800301020214044808701421bfc38086fb1f3a1f447d18fff021e200c27884f310fa148c31988e123ea22c43028b8f016a176c47c410f81e2000c426888111d2238408588b320ae43a445140a181e2000c0428083021e0284426888119fa23a2087c003010a020c422887319fa230a050c003010a020c0508181058e078441440a1907a212440780a1021221040b690e9108503fe081804081e303c429780c281e314bc07880ff010a020c08787430e0633f404c91ed0305043e297905706a647b404c40f181e2015429781c1114e0e249e240ff81e20154328800310861a641b680ff0882210467f920909ee464207fc30300aa1a649e2853b26ea19a41ba90190c0a321c09183dd0b4e191c32d823706461adc2cf40f1800603c441e816d01fe2124084880e81ff000c07880ff107903c6078852f018603fe8f6816c81e30214041852f0186026465488e081730854755405580aa14bc48f40b18106021c0788cbe80ab000c42780850106242c02a891f0306040c058904d11f502c6001884f010a020c0f1805591a602140448083010e1c0437d87351f4632fc401805510dd010628a932117ce4d9c7a68557056634ca001c0030082242c46980b110de02e4078c72f1f46021404482f90c5613ca020c52f008102e600180b110de368446940b1808214bc00180b911ca0224041890b0162237c3d340b98172000c02088d3014a098449380f1121602c43d287a70f361f443598987125a241c10a812124ca243c32340f1814a02040b18b8b1a663fc40f5841f04cd02e60018041117a06cc3a987a9016214bc48540b180060214044880300ab006447d4041923e000e19a80b111fe000c34c8041010a022422082a10172193c02a9153113d02e60428089055a21f202ac0030d32015422082a10172029c42e40b98c9e021404491528143021404488031ece4572020c0550006006c05c80a106be01042f48cfa808302e400180a106be056c02080550112020c0788d5501fe) (ReplayFast.packedGroup 6 0x511a05bc6610c6219244498eaf1e2e2a4a00ac6650cba005405b8122802b14f400a805e80ab199433086570cba01540a08ad1002a02dc29e41418cc2195c2978b3f070243a434d804906ea18140b6814114d6291c43582a927d2275a0a0c6490ce24dcc75794470eaa0a146f08b1e80ab198432b862d0c92050459f837502da01545ba8eaf14fd05b633086570c9228dc7578aa480ab40546da886b00a905065068bd6826f2e0c00a91ab228636c2097c22b2049049632a8662818b0e9c0f386050e660312091c0c305de192434d81231f560e5c1ba906716ad048e32487fd0cc246a43188aa5194243a459f8893214e2a4a090c099167e0dd45b28ea51d5d043e2d4869281ff194c593400380063f42078c0030dad039e10d8ab2818b031448c40dd9ffe3e8c0a88861182d032e6638450817326e40f08b668147074c0ea9176813b19446828b3f0a620e04981832f025e12ca034c0690afe02745008aba813b027405c8069014644fc1f489bf233626e4388931b127502e604e82f5013a030c93d90f1228a224c6508ac88147022493d821d0b0902760348a9f0afe0214500821f0f26265a034c01900d208746884069804e01a4043c333018501a6199808500e601a45b340858146021404380c707822e2405185b503d21982043c08501622f242db80a2810b021c5c8809d014602148a18bd30786450c5e980b9042a2eec8228b3919de188450f40b98172032c1e180dc81972eec0858a1f029e032c06ed14317a5032e2fd8653019502e68a18f9717a60c7c59c4085810e2e4404e80a317aa02e45e980dd16da0bd44f2905d2202181c3e0876b0e421d1489d90110372021206ec08701462e440da80b997aa2db477780b915b22d3c12c80dd16720db490280971605037677786710e8a17fc32980dd143e4bcc1e18bba81bb0dc4065d1df179d02e62ff890d0b7e0f0c76192d91776085417a8621208a23ac50f8b3906ea12da04ec0871dde02e453a8b6d013a2f3c933933c813b29d45b68605013a1f6447640b9817202dc05140c782ce0072062c2591db102e65278089009229bc3588c890d3642aa05bc21b288d02c62da8f4e8147021c5668eef0092406a050cacd018a2b3455d84e10cca1fac04eceef0d5d021e043809d021a2b1c89785c11c322b2204ec087013a450c050810d179241541a08903167e4fa48748375143a1cfc59b40a18d32043435a89bb137a0bd47a9409d810e04348ed4087810e0d0404e408796962aac0438b81134204240508b3f171102865558375071240448438b22813b2bac03386990cd62e34a1880d281130bbc17a8a4e810f006434c8087146629641e186b514e229cc8c993d7149d021e04383331711021e34c83c30d6a0bbc0448333010d0226463927b153d021e1778087179233a493d8b66810f450c5e8408584aa3c9c0fc82cb07061c4c11c4083853a10ba040c1090f1d010ea0a8f1880830854070403b9d6a2a72010c52f17b5004628c909514f1001e3a28877004d00064ce80010022272a000c0270c9e00ec00086a71f3a001c010803b000217fc329836d1c422722003c26107924462000c03b0bfe00044e68007004e193c41c89af024a1a9c3fd86710d5e3e743e5876b0fb2432c56c82f5202248741ba89ab1d860f0c10a822501463c2425b9118807700044e6802712aa00eca0181a28077255417880270c9e00ec33892ad1e123cbc3b587390e8a0dd412c9031052a0c540bd80808077086c013400180022b6401d8e19139500ee013864f0d5e1f64338876b00860f4c17a90110136188c1ba882b12a9000602080270c9e26bc35787d90022272c01d85bf0332000201dc0070082010c1e980270c9e26bc33887390022272c01d86af0fb21a9c7ce88391932085418a91a505ea4874180897f135631a4172930a807715cca168f55193200ec1a2821504b23c7c4aa4081928601e6180825a8087009c02191c91395010e0038041135e2704013856d0bee01e44db80eb046608547ef8ddd24be470c3c186b30ed622944d58ec3076e4634850834b15b2013417a901122763cec912837b0086031a03cc0410bee15b44d78027078600048e6941e8083009c02081a3208a01e44a180410346001c4e08027010208246e092ef15de26da040c041034601e44a180071382009c34d808105520dcc8aa8f71136d020602081a30d36001c4e080791286009c1548019136d01e603c8e01008208ea03cc0410346009c03c9155208901e64aa82f10a3e001c013864f07920f041068db3211e12244574041804e20e400889cb02ae25545f0809a8023450c01340078a5e2722001c003000e004403c87630fd6198432b864700820a0c040839706ea263c04e800300f21fac3308041010218c404180870161020600382f10083010400180790fd6198432b86470022328406191431221010604280110bee194c00180790fd6010433086570c8e15cc0408e2d1b8609b404485bf1f260f0408c8613058650da044c00300f21fac33086570c8e02240088ca111b10226008800300f21fac33086570c8e18441c0800300f21fac33286610cae110c3234085800601e43f586610cae191c0088ca110c5010603c87eb0006413c03c87eb0022000c33086570c8e3284453401381ba31a2008c011002602240438e548027000c40d891b0026))))) (q (q (q (ReplayFast.packedGroup 6 0x23747e984ad170e042c75140d58ca61814303869715b215ac10b40cf96aa019c32782f101ce18846948b8707922dfa05dcb550176098c7d780008177019c1b68303272e2e1c2ff93b91731022e32d90111f663ea201fc03f00d5016e1b68495240d00fe02d80990106016c731808b0cba00dc01f80bb0686033c4f98a2714060c1c11b89ad01a627e44ea8249048e082c60e40cf82162c148cb8bd68177020c02d80bb038200443f5873d0106016c731808b006e4bcc51040bb8cba48bc02f4083807e014e0708215288e02ea01fc03700b6197404186530ad601ac308910b1c5a341c067808b016a4e041d5803f04ee3dec05b82151f6e494c07190d2807f020c03586111c5a02d49c080cf007e00dc02d865d0de60bfc1a180530e4a09e48d68f5d09a201fc847813c80a7008c1018f5b083500fe05a806b0c2244b4041856b01e23a5c0678037011638b412c865d00b603fc683910b0ca6086466d8039060203e407e80d5042a4094225803f05c6014a06ac65d062a3edc3a2925322d5033e30883248117016c061408380b6020c033818d2479020e32e806b016a049a035c0b51035013e18792fc806f02d401b804b06de206c32e805f0ca64df4035804f079a0f8413b835f1dc9013e40d865d00be013c1b783cd0cba017c40d8ec726fa15b432990d11a4251247bd406b816a206c01b804b0cba017c9be836f003a3f043ad806b0a26058c7c88c6f007101ae05a805b006e012c32e805f1036013c76382bf282d013e2fb937d0ada194c1b78c9902324afc794875b2082330c1b491af0c2a0f84882404b86de206c2e781730cba0a0c2fd8cef17ba09bc9e8803d20e60adc79885c706864e7c57c8f37199e3acc6a98009058a07f478a8ce50096013c1f0800c807b0dbc045809f070e057c0ad81ac806f02d402d8135006e144c01e806b1e9e206c5868e0b18e101ae29d8036807b00dc32e80b5103615b42fb806b007a109c3c38ed10df900f601b80b5103615b42fb806b003a3b442158653007a33147bb403d8eb61f54114831300a2191427d8501007a04b2035c81b04c203c400e82250a76055201bc0cf016a206c0418261006e01ac12182bf00b6505a067c05b016a2c22041c65d00be02d491e8f4f1036016c32e86590ee2494c583827a80d702d440d80cf0c2e065406a86530ada246468382d904e6020c349851f079a19e409990d5096a191407e806b035d035605a881b0c2e03540cac0cf0bf644b41348d5d27a63f3c594419388c6030a0c7d385237d063626e8f8682cf146484a405b80b602d4858881b1942198445493e880b7016c32e8167031a43a41b993eb00bd063640d8d5702cf059c05a881b1e9e3284547416782ce409202dc0b5031a206c29b805a831b206c29b8f591cd2206c29b80e1042a19247bc937d1e4e0c6c18a89eb060200520c5c51907bd060e0d480c2830327a47cb89fa82fb43ac88f4171a08201320b5c3e70185055e3408a78828308541074137a24e4ed206fc39127be1a5205dc6490d4e1fb40088a8f0cc10186030856b06124e2432980f1211500ee01d804116ca02d6858801080831a640208b610d6a00ec04e8098808300ec05d8605153a01045268c9116ca33ec1c493c31631010605d8a9d0c0e2d8c05a8b5f0b2e00ec9178b1901be2d9400887eb0e7a010479340df81762a7401d860716c648bc58c8305016a2d7c302891904b243dc67d83751e1d00562b680148177037c5b2865701be2d9405d86350aca2d8c01d80110fd61cf454e80b516be165c8ca80e081bf02d45af85970076037c52680a901324ecc0b840df953a00ec5be821b08461f645c287310e7a3b6495582591a3a2c6205dc0bb191250f401d80110fd61cf454e824d1e4e2c64917836d13362d8a05aca9d007602d45b281e9002102d654e803b016a181467d8389028102d601d8597073a055c0548a4c807702d45af816b16ca2b8c01d813716c102d606f817d02d62d9401d8b6115c61a6454e9441149a02649a78181264614bc59f853108f602d486f418182d62d9406f853109660e020bec8c5171e02620b5cae3153a0c0c06f803b16c219740b5417b86de452a01dc03b16ca2b8c32c86610fd21d1c3f5874f0e7a206c54e830302f60dd492e823505d209646f08b1927a2484c526417b931e026201dd35d0075037e06f8b65021a05ea06fc17b01be08545718fb7153905ee0bd8b651cc62d7a0bdc17b1c7a2d820bdcb5f15c6391c54e4137826e2a720b8c8c527d214bc5ad8b190d322a744ff811b170a48840a88d6d02db02741a0416b9bca2d7c2cb8b650b9646a43f5873d062a085483c8c990abe2d8c303825f26d9055e54e8141980e2c6209bc5610cb606fc3a487c51f5233b44e34123909618dc4944061844a509200ac36d0ca609bc8b7834502ae46bca1b401180220ccc0618011002a005e0b381a0802b004400580d48023199409b814119421a6c29892a3002a053c008912900c2085409181410cca257c0138893002e138485a8abe8283199433086570db2198432b8649167e0dd409192f5154903c611380b7879a007200bc3eb002a053c32985ff01be005c1db8af9273901563ac80f0802b192402a8015167e14c41c08ca106ea181405b81231fca3eac5168489238a0e6205bcb3f06ea43a405b8123870218143248fe502d6) (ReplayFast.packedGroup 6 0x1140f091e080f3015405080450e2201541f9803f16da04745dd81e101021bb48f0404580aa278450f84e300f2011472e8a1280f3010402a8a1f0092138c32f87eb0e7a2784826934b020607bc82b89f080ab010468283f302d901065b380410382286c06188cb13710106020805500f201a45e4407996ce030c03c91a524060854537831f05a62f3404b8bca80f32d9c17a87410e7a1acc3b18f3e80ab015457e404180aa2bf40418bcf008201e4061408380aa206c5e7407980f2020a02ac02b071201541848b67179e286c67d91770c0a02940498a6e814b02e446a4093a6f24acc08880a90b5e085a02ac03f00160d345378b67010a00443fa876b0fe21acc18e8f2511da40c4913846709220b340dc838311fa0152045c02b02f1019e9be92d7079e41a2022c1050212284a020ce63007e010428d8333159e47bc6e74041807e006409740318ada15bc2b883cf050d00ae022907b0056204401880450082194c33f86510cf630c4646907f057100ae0228f830cf6010433f8067057200c432986510055019e83f804581aa024c03380450082194c33f86510cf6022c11582b501ae02945fd8bed17e62fbc60085cd07e6165c3288347063a322c38c87770c3e300c2d380b4814b19ec020867f0ca608ac8b48023056a3cdc66786510caa07fc1288c41188a173405281531826051c62140a587e631142cb86530caa375c5fe93a5187a30fc0529059023e1ddc06d8c1281af035433d80410cfe194c033808b045645a401182b51e6e333c0498597008a194432a8c5517e207fc62d85cd07e625cc5fe93a518ae314c05280d720b2047c3bb8c1501b71b0c94640d78082194c32a814702a6305206ac0d50406016429c40d580ce022a05acbf7264e4ea2045c08b01aa02d45f540d584a63302045c04117e2022c614409380ce010432986510b8e300462d82511889019e02086530ca2019c2e38f3b1802316c06d80410ca619fc33d820101a9019e0338045012630042d48c030c3e2fea049c067012616a406b80da8127019c02280d70126094c61740938c3e094c61a40678b2e0114020867f0cf6316c62a8bf10b5616a46278c5d01ae019c605809305620b5c6258cd70662313460d82cd0386201407140938082035c0708c2880cf010406b8c290ca619fc32886550cf6024c15c806681c72ff462940d780b2420a05ac251184d022e1278c38808b022c05a80450816035a070c6530ca201c206bc04101c1011602286510ca630042e380b50c762f94840904717e502d604586530ca217346008c3318ce02d407840458116011406b840b1865035e07180410ce6035c5f88c01049a043c5f640d7808a0104205825318b50116073808b0ca6194400b80eb21c6022c02086530caa03c45f88bf517ee0b0403183d1088e114c21c8bf917c611a402280d7051633dc0dc81c717d23d8c5ff40f1802e0104329867f0ca2195433d83f9189e0f4422982b9181a0a2c15d40eb97d630ac1fc8c3081cf039c32986511069039e63380b58cfa19fc339867b016a015c4088c1881c7022c02087c91802038662d80db84a630ca06ad169045502d6329865507fe42b2045c0590082194c33f86550cf608ac79b853907b2114c18540419f86010433992f705f9019e01f8c8c8083194c32885c70ca20d2c62f40318caa00fa015cc8d1821005e020864f0056005c01891ff16a1010600b804100562ac4a2280668083019c0158b9526ba005a018c28f002d00ae018802b002e02745a64031802e0bd48f1864f010e5032015c017008200c404580b50116010400b80670b2e50c420682ff046e025c0158c371e8621645308a430ada28c4033408b802e2a1c57092411475010600b940d0082022c5708f431475022e020940d002e02d40458f43145d022e05a8237135a022c1ba8b3f14b502d606a8a9a8083005c0338699008209841be87af010a02d46778aed01b62d1c1aa8b5281b7025c5cb40b580ce005c34c804106fa2bb45a682f500560702020c597002e036c05a8a9b00824fbc4fe40b5a81a005c03386990b2e02d432882f50056038c04580e106ea33ec0e08cff06da481c02d82db1fd204dc1b340e380ce0bd40158097152a224c353831f0e3a3452070d06b0115036ea06801700ce1a645438ae115d227b417a8aed0a5e02141548add06da3fa47a48375240d0306060937d0b41000e06d8143000502d605a80c3016a21e40ab40b58d061a0433a80670bee225c05a8a4b16a60384a018b1681c302d400b80670bee1a0c33a8681112e038406a8ae081c31a0c33a86510fad03560538a4a816b005c3278f430d0619d43408067112e005c05a8a3b013a296a05ac0a70d021a0c00b80670cea225c2fb8a61012e4d7452f4079867a3eda00bc06700f202d400b40c58436031205dc333007d005e03c80bb150e005c01f40cf803200fa05dcf5900f32acc03380bb141e01e42ff83710ca6477c5cc407984c6298c10d80bb141e2d543278671208a3abc797874516560dd412c8079062902ee05d8067019e2e845cc852f172203ac1998b86819f2e6405d8305272e2e1c033884b02060f245bf864f0a5e2f9c90f8b908177193c59580bb15e2033c531836d245e48145d0825901aa2d3c56c40d582e62cac03380bb15e2033c531937907120db4902922f1742035413582590612)) (q (ReplayFast.packedGroup 6 0x2b620d7c01115b506b600893648353004478d41a180222f820ccc0112231065e00889d0832b00448f9418d8022226a0c5c011124106160088b2082ff00445b9417d80222e9a0bdc01115e905e60088ab882e300445ac416f80222ec20b6c01111c505ae0088a1082bf00445124159802227620aac011154d052e0088a9882870044548414180222b0a09ec01115cd04de0088a6c8233004453e411580222952088c011161503b60088b2e81c3004452440cf80222cca05bc011117d02960088a40813b00445024095802227ea035c0111471019e00889e880a7004450c404180222f7c02090e900a501861c4933d25461a6c297830922260454088816f016e1682020c01111260104515864f162a01845e38f7906a50186008833317bd014e0088bdf00222d1419980110a5e000c34d8893008228ac1548bc68083014c34d806106fa0102030c01116f62a0c03083751126193c7574061967e014e0088bde8083004486c8020807f023c7264037a3ce000a019c30900990046067801100d61974029805e80230044020401d809a45bc1a292bb06da0d1413780a4802301ac650806b0bee4df4019845f002e00443f587a325ae0c742b98597003a326408c90bb031a00dc1dd81fb01da038404a8f29208207dc11f84a50b72000c20a8de71d7a3a9c27982c50dcd00de01b809d065205f200ec03f003a016401f801d00d617dc019857300c204f409b817080c3007410a80110fd61cf4030816a807f01ac0198067007d04f67e0944880cf0ee403341378b12409c7e08094826b002c02f412f8bf60564158410591de000a010c13500022b5c0108a29020a2ddc0f0813d0042000456b8a29020a04ba09ac13506ea2cfc5ed413595ae008451480011622416c39e876316ee07841cc402180be2f6c0a08b43004204d4001800115ae1a6c045801917662f1409b91030a464644588414197b60ccc0a0413d8c9e3eb48f5837502fe06140a691f9222a2a0209acb7715ae45e4289888f0a7631c45a1814d026a04f48228c2d06ea085412c8c230d2e41bc9fd4141a50241ac56b8b770a3204f61908b771d5e2a0209bcbc52502503a09acad728964112099c64f0ff504be7cb8b42804300845bb4065807a241a010cad722f22f6c0108333167e1a6c0018bc506ea3abc54080fb145219c49cb82a90c421dac1808065168504b6411912f20aa14c459f8381065e3c0c26c4127881e0bf208fc941127e24e47838936823b034466691e4822b0db47f4410f8d02508a07ec52f000500ae015920c81f700ac0c540f980563e6a046c02b011903c601583de81d700ac31e40e78056132a071c02b19090386015906281b700ac6ac40d9805643fa06bc02b23bd035601580fa818f00ac71040c580564baa05dc02b211502e60158d16816f00ac3cf40b580563fba058c02b1f7901f6015807c815300ac7bd40a5805646ba050c02b1e8d02760158dba812b00ac735409380564352044c02b1b4d02160158f44810700ac1d6408180563dda034c02b0d0d0136015864480270c240094023804600942be404b80564aa43224033807e0064020881b00d2012c2fb856d077a0f3c040803304060814285804c81030f3c114406987920102025c041034200fa020ce63022a02ec01f801914ed00de00b84a321d64a3a001c04b000600dc5b340038006208c0208037018501561de83cf1c11012e41180028083000c0348823006e2f240258a6f000601049cc809907d226e2025d241000500de04283f3013a000e001806b00a9000e02a804b000600dc572904f0fd61cf402a8041153e480c527826119de007410a8088806f01540258003008200dc0d08215010219647db826510b628cc11a823704c20afc56440818056010402a8037034208542fb8a8b03ce1ccc3ed820f147a0dc48ef8afc80970154731800300be2bfc02a904f0fea1dac5b4804b12e22cda025c04100960152001c04100060dc48868083010214d45e440818082000c02a80110fd61cf41308cef003a08540408089953e3c9c58d408185ea0154008804104c21fc4359808901022ad2044c0c700a9000e02a80110fea1dac3f8871f0fd61cf4020808900be4df42fb8093149e28cc89d839706ea000c04a8215193202dc37e944927e205ec9bd92ca812b28cc18d825702862532001c05500221fd43b58a4f072e44ec0dc885f0fe21acc38f87eb0e7a01040b9801d14ca085431386230636095c24682cd0005024e02f805500221fc435987eb0e62025404981410039024e02a80110fea1dac0448095072e0dd40498040812b017c02a80c5153d024e02f937d00221fc435987eb0e62083c47682150c0a02dca24891927e205ec37992ca810715fc02f80cf00a9020690e808480f30d0c7604055979e010448693e8808b123c00b4041808a009c4cb804100aa00043278079136214541164079808a009c095893a80ab02c40204045808a0212024c1e11f5a03649ca404580f2006402a804901062f4c0228b6d03c2020408287b114e9020e0158055009201040228b6d03c2020408280790a2a0f245d58f9723d62ce40c2809514ea17fc34d8cfe80930114040810500f201242718e630106078481e865f0fd61fcc39e86ef0295020e0248b69067a45fa040c0790102040c826804081030154566804909c62a7c32f87f30dde) (q (ReplayFast.packedGroup 6 0x4e72032c1c1002714540ea8077010a004c044809700c9004e340856d007e03fc04e819702e2061400980ad25a60452009c56d002603249e882fb027a09c40d94089810a01dc28a81d50112025e752803f0ce21d1404b801d0153025408580ce803b15b400e88f1063d025e75286a70f2215b44258301003a49440674089810a01dc28a8ea50ce21d1433b80890d2a0dd4757803f0cee056409b80e106a646440524089807e075428a85231e821054683860516ae05640958136810b145403ccea5040901de28a8ea5040a1454752803f0d0a1a0403b809d00f24f9c0ac4079875e0dd4059933c80ef075428a8ea50d0a05443fd8c2d208a037412c821500ca01a62b6812e809f122c278815100a500fe28c851d0132030c1f48000807b0114313403783d6056c86e40358bee00c601b800306de035c00d8031082a00f401f8ea5009e181401a404f80f206ca01ac11916ae05fa018c035000600f4032803f06de035c75280310036173c40087a909e60534027836706d2092c32080050bde18543458085074a4eb201ac003007a01941b780d71d4a006c7a088010a461ea4279814d00ee01a401a85790bda181403d8089077606a47f2408984ee023c6c2407b8006017a034c03d1d4a000c032836f1e82148c40087a909e60534047806906b6381c34a867714cd01e6683802102320f5c061406986de035c01e800300ca3a9440087a909e605341b28f410a4601dc00d80690cee1a443028119034205fa034c0690d160a8a03bc03f00060dbc06b801b04ee09d40478c8f0bd61a5c348838d06b619dc06c8079275a299c03b40798842034203bcf7f012649d2032c4a7037d00fe001805f00060dbc06b801b0f7209dc13a86111b8600c49c0803f00f24e1c729403f8756006c2b98077079a02a201ec00306de035c00d803d0f72370c001801b0ae60dbc91b851d1c4612a4188836114ce0e94044403d86de035c0018119007a0dbc06b803103665104088403d86de035c0614031807a0c240018e230abe00c45068020807b0dbc06b8003007a454400d836f27160c24257941c807b0dbc06b8ea5000600f4034920902c6347412c814d0036148c344803f031e008414b81370076050417885f0807f0e2404b8297006604dc0a0856d2446008201ec00306de48240b1814d0cee14748c88523052e06fa01bc16303b2080a001c003004200dc976805a806f000c141836f02e601042fd93d100ca48bc137803d0196171c1a180091d66354c16281fd1e2a41ec6724029882e193c35388010ff63e743d487cb0ba63cd4319863504b23cac18a814d042a50e41b3400d890207ba001c36f00b633bc001800d005200dc1848d1d22a212bc12c803f221206ca01fc6050c9e395c0204037868600dc1b780290bfe016c677804100f603349df82b105720964135809f007e02ec0d940d38946034a01fc2610bfe44247619381074600fc87540bb8c9e2d3a03dc03706de17fc05d807b057102ee2ff8003001a00dc05d8cef04c207bc1b7802901ae027c24f80d102b60e346e483b701a706a41068eec80f70dbc2ff80370006003405d91fb01ae016c171807b03120dd4069418991d605fa069c3370d2902ee1b780d704ea0e2c15882d50d2d00de1b785ff01ae016c01b827523a6034a01bc227044a0dbc01485ff01ae016c01b856b01a60c2405d40d3842a36a40884037844a33bc020805b036609140c4834301a604f430380aa805317fc57c400d86de17fc06b923706de17fc29180d700b6193c677804104c200340b78e6d013100361b785ff01ae33bc2ea83cf077a1a340148e4c80070dbc0b181d9112e000c0ef81e30d1a424c1338366800707640b1836f03ce00dc00180910762299c00641e782c607640f34043a73a010a109d143004108460228178841f11fc0f7420d9dee13ac6fe420b888a0462104c3c31fa908160aa86af0ec6081406192f918d9081629880c28407039c0e18002802f0fd400b420187ee005a0ffc3f9002d01ce039801683f7137c00b41f987f6005a0fbc4e90a4107be274843283d313a43a540038a0a000a0f3c507000505760ae800283cb10b400141e38a82000a0efc53f0005076e27a800282c7058c00141d98a26000a0ebc50f00050756286800281cf12c400140838106039a030d22f00c1074e02b81ee823b023c08e4015a6fa00520a1c2db082504fe096813e81eb04b468540c7811e0a4204bc63f1961016e1b6805b018e030a02dc0c302f2074c020852f0006105c02d8af30041016e02d86050702030a02dc5ff00b61f2c061836d27723a943fd405b80b606cc2ff817903a601041b680c30a5e035c03e93b91966000c219806102aa065475284171e6a0d0c97a82591d7e0dd482980f480b7074c020805b0286025c0aa405b8b2e0e24184805b0d36030a0e9c36d0bf607540e98ea483ab48bc0a193d103661a9c38e81d5063e08540ca8f1c83ab06cc70c802083a74ee406141a19d4a2d5a03cc5bf094606a40d08078803f007c00880c2839b21fc0bd41c7818607048dc9044838714ec00141bf824204da0ddc87f0149031e30080c682c30584001401180224d7a010c011004105d60088174830300440c04121802204820c1c01103050406008810080030044000401f8022007a0dcc011037506d60088208808f004402341b38022) (ReplayFast.packedGroup 6 0x450c10a83db0d6605bc01085ff05ea00f40558ec3003900360048003069a011c001800d00223e5c00581b88023003407e869b0082000c12e864f07b647346168e490ce21cd43e8876306ea1d148338f350bae05b40b8841906f232fc8188221101100360aa80fd008205e420b8003069a06bc035869b280e0044623800d041e1a42008cd9f21563aba004c0150186084c00a80c300063e5c0818013031600240328011006a00040f98639039e072408280988023005400180c31f2e002c0084013802a030c004801300120054001817f0186193c3fd8fff1f2e040c8228215003e06cc2fd8679075e0dd400183051bca02ac01086051a0e4cc434b401f8006030c182834d0bf6184475c825904d2064c1ab92df06ea05340a7815f235a1a4c01f81ab039e39fc3f38336802b0024034869b0012004e141800b029e013c06d40098012063406180bd0042004c53c40098012046410d90450005002600193c3022a414405540038006003c00180ed0296038400481b304360bbc3278d110042026c02b8f888013052c070821b05de193c0048611006e246412c8f2e8013052c070864f0ce21d14909863505de1f8c10d8735052a1f4402080090876174c82881c08013052c070864f24c1000e0048041000603b40c281c10296193c07e84170ff61f8c3e586b3219606cc34d814b22860bd4010803d0bfe3b0c1be83c3042a025431080ce8007002c001805b0082005407e801f00220db490282590712016c751860503861a5a00fc015000603f400f401580820054014841702dd00a6014836d24224de2014c003003d007630381b2802b000c02d804100c200542ff802116e200b40e64015800601841b6804100fa005402d836d070218140144015806605ea004c00900b64f440d9864f0fc619c43df8745003a464c01040098016052c32780090d4e1e4406784a703821a6c07d80a90981002607e85fb002a00dc917836d27a2032c1a18175001100de01091430295005607e81c126fa15b400a834527a24dfc18781e5008500d61b881ab036205840ae8dff013e341c89681e50071006e01a8003003500c66568cab002e329a00cd077045d003e005800f006a006c1b7816702ae00c2007c0790032003c874800b024200448cd40338a2e011200cc01900aa01e2016c17d021605aa00cc0790016040405381ac801f002c03c81ad037643a408c400b8066002c00c805e801700cc005834700660004016800f209a0f240d484a31b3600dc67081471de900de016807e801f006400785930b16164495f8e22801f003c1e48033000200b400583490666128c0d480e4801f00cc005800f0792017400c8031006a3dd401b801a80bb03bc1e78116801f0f2401983cf00ba45cc094800f001603bc33c802d006601c40c88f751ff6101405f81052056034a038c00f0016053c8518103005a00cc17680af066608240d4807b030237f40bb8e2a80bb00cc005800f0d064074077802d11ee4c12007c3c9079e002c80e80ef098e23dc7ba800b21460744007801921b5015e303804080ab193c7bc831b20ae086c052402d80660f0c010802d00e23df2019c823001701540058033078616f481084a9079e0ef42c38cdf005e443c0259054801700cc02a800b09524c0c33482890cea19dc33c92bf077a20cc1038fd30591015602a83cf0065015601984a900ba413402b924d00aa06f485d4057806601741e4904d00ae07d40da8001094606a40c18d8080bb00cc254805d01e63f4c0b4805d80660cec08b800b21f200cc08183bd19be06347cb80b680af0f0c019c00b095200cc34086770a2a075c28d81350cda02148dc896d00ba157c02b804c810b00cc28a851d03ea002c254812516de0bfc52991b91c25015e3208309009640ac06240338066015c199891280af002c09a80890d3a341429993031b22074c08980570952021c04240898186002c6c88333020646e478440878c820b741d487290afa031c0438089287e1fdc2e44089a606002c93f85c9077e180a043c64106de0da40748363030e157409d905e80670ccc6c881d30066030a042c04d00960e8c7044033941a18d46c88103026a12a42af8033062e1d043df8563011219b43348087010a012c04780911e0617d2044c4a9141a157c0198563026a36449c88085010f4b8c2c240858226015c00584a920d21ca45b583a5076a031433a8ad280f706a42518d4e80f3021c03c4035806a01ea022cea5040a075418e8ea5007e0c0c042802100ca01140208171032e00ec20b84a7011206cc2b58cb301fe07bc1a18d98811315943e790ca810b3a946d487e304461efc02790f1008101166d48215007e3a94338874520ae1f8c35987fb0f961a040328041010a05f420b90cb03663b0c0228922810b0c0c3f187830216129c0b590af036601de76180450879013e0329179004200fc3538791009e05648cc8136809f00fc3f187bf02663e8c02791450365013e33b86811b864f3c9e884150a46076c027848b019d0196009817f002601940614069840a00647524065807e004c032864f02be01a41e181a9041605ba034c01300ca19dc03486910d2a18141ba82e105e20462034c03f002643ba032c013007e1a140328305218201a412c8c2d02be4e5c04c815103ad0196009856d26fa00fc00c81f700ca4dfc18f834503ca)))) (q (q (ReplayFast.packedGroup 5 0x10402f805d0712013c68e9285028600da02ec0610012007c02e406180be002c004801f02a600d4020811b0022040c2fd837101e2069408782b7277e09640308143006e0dd40618ba903810186005811b008a017c01a80f103b24584004801f02a6069408793bf275a17ec2f686050016046c02f803501e2002400f8153034a043c17193db0fb9017e0058009003e054c01a804122c24614017857d01f2013c811855900be00a4157405f805e002400f80350082002c8c291610afa013c02ec011038d00260058009004100be00d8021065a00dc16f8165005e150c01e40578036070c073805c807700d417340158036016401a8081002a08bc030858b076e01340588327018100ae0088051093e0114015401580360cb407580368007046c141805f0006005401d82ff05e2015c0358069001d015e02b807300fe31ea035c22b0dbe3622034c1e1268a496a01dc05f0462030a00ac02700be08c2001c05f000608c401340038076017c141811b00ca004410d831b0e861e540018073002a12fc31b81c4800707d400f822b05fe35c40018d8880cb0044061405f80ca0bac02f805480cf0bfc0d18d2d004e046c20893c3125d012602981e900924cb2032cb85036e041c01d40618066447a02fc64d001d00c601881f9040238da009c05f002632da02fcd03033a07fc65a405d807a0c9c026403f8b4e00fc01b83ef064e020a004cca30b0e0022000c11d0001016e08f800080af4ecc0004055a3c60002029c0a30001013e0cd8000809303d40004047827e0002022d3350001010e8d1800080831ad4000403fa3ea000201ed177000100e66e58000806f33ec00040358d320002019c5bd000100b62e180008053049c0004021a25e000200fc10d000100760a481471b01006e82a8000802f002c802401583f60262009c017033900460968000801f00040968098801b053c06d400981264a0a001c2ef07f900060058079001a1a6c00180010116003a000c0090332003407e80010022193c31c8095030a2cfc0f092e68023033c01d8f9f00a50026006869b0002000c05081bf00061a6c05080090c9e18e407093e70309003600080990022006c00640118022000404c81090c9e048c8818977001e057c024817e8023000404c800d821207c2004c0b90631000e00680090082004407e801300422dc40018db902f1004e34d800306fa004c0bc8f97001600b2009c69b06fa03f40018041082e004c0d98cb303de005410285ff0fc643043c18076802b193c75281950786314410881ed18c5004e07e84170006181c86587d107b61f8c033862b0f9900460618003208a05fc00680090082) (ReplayFast.packedGroup 4 0x6c029804f065e03dc727803c80070044061801b00060cbc0028011009e002c006800f038204247ef40058036000c197804f006a009c0d1800b001e00341548004801b070c7b78056800b009c327893305ea0152001c043006e000c0a18023009e00f498f82db011e00440fa81dc8007006c01b803d009e00440fa8009005e008401a8005000600b4005806503860164026804b0656204c0128f5b0272003c0d182a91279000e005800d006e510c01085c9000a006c027803d0006019400881f5001200bc010803503863ed402c804d0096023419584090c0204e400781a30552016a02cc4cd033d003601e8005006a002c00185fb001a11242f94003800600440fa8009005e0bfc115892f07fa35dc6b9824d1ae1008e017830d01aa0cfa002c021006a00142c38038800b00bc0058065006e002400f80050046510c7b6913900ba1042002c01f009e3ed40178641067e04c40058037004215ec30b85dd054a001403391fb00b24262002c021006e179401e800b0022013c152802f0c820cfc17685cf000a0194268855f03ea002402e805f0bc22dba02fcd7d1ad635cc6ba8d7b18ea018c23481fd00de1b9202ed1431369013e0178021006a0c241c49191009e037c0218037067e18fc05a8143239634744cc4009805e00d4005811b0012)) (q (ReplayFast.packedGroup 3 0x13c0d18001042a3c9c0028006800300440028027009e068c3278001003e3de479383a113850006001800b06e201140178011006a00e425185ff0076004c158876d0001002e010800b005a408401780030012008401a800b005a161c02b800d18e6004a006c011286a128c8598049034d002e027800503460ce40134005808e000c0028e0d001500160018e0d00120044926802f0272001401481a7028a006c197803d0656014409880e30031002e00d800d001200bc09c800b065e00f40148b0109a2016400a8030801b006c004802f00424f04014813916020cbc0028043007a069c266802a8017390c00e8caa800b) (q (ReplayFast.packedGroup 2 0x160008035008201fa001c001006a010403f8029000600440008035008200bc00280070026128c21f845325a9001e0108001006600d40208016800b006c01a8001008200fc01040038036013c0d18027006a00040208021006600bc17f8947045601d40e58e6100da07fc01f819c800300a47068005004e) (ReplayFast.packedGroup 1 0x1b0682002400180050002011c09c400180360004010832f065600dc01e84cd0169)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32473 : (runProg 6 (evenMask 217) (s32473,get4 s32473 0) p32473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h48 h52 h54 h56 h61 h64 h72 h76 h84 h90 h96 h98 h107 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R (R Z4984 u48 48) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1847 98),(R Z6022 u52 52),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u126 Z2818 126),(R Z7359 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z194,(R Z4283 u90 90),Z194,Z194⟩,⟨Z1075,Z5301,Z1075,Z1075⟩,⟨(R u71 Z2019 71),(R Z6744 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3207 126),Z7587,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z436,Z4627,Z436,Z436⟩,⟨Z1235,Z5483,Z1235,Z1235⟩,⟨Z2339,Z6873,Z2339,Z2339⟩,⟨Z3455,Z7776,Z3455,Z3455⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4814 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1578 u63 63),Z5664,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2581 u34 34) u52 52) u54 54),Z7077,(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R (R Z2581 u34 34) u52 52) u54 54)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z3999 u76 76) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z881,(R Z5036 u48 48),Z881,Z881⟩,⟨Z1900,Z6269,Z1900,Z1900⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7428,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z291,Z4332,Z291,Z291⟩,⟨Z1113,(R (R (R Z5345 u48 48) u90 90) u96 96),Z1113,Z1113⟩,⟨(R (R Z2081 u72 72) u120 120),Z6780,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3318,Z7622,Z3318,Z3318⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4668 u48 48),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1363 u28 28),(R Z5519 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2396,Z6896,Z2396,Z2396⟩,Z3515⟩,⟨⟨Z693,(R Z4841 u76 76),Z693,Z693⟩,⟨(R u1 Z1674 1),Z5703,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2640,Z7152,Z2640,Z2640⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4063,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,Z5220,Z961,Z961⟩,⟨(R (R Z1948 u46 46) u54 54),Z6430,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7478,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4427 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R Z5378 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u34 34) u46 46),Z6813,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z3355,(R Z7692 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z555,(R Z4747 u76 76),Z555,Z555⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5570 u48 48),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u127 Z2443 127),Z6965,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3568⟩,⟨⟨(R u7 Z720 7),(R Z4881 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1750 98),(R Z5770 u48 48),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2700,Z7221,Z2700,Z2700⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4226 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z5254,Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6578,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7518 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4539,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5431 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,(R Z6843 u28 28),Z2258,Z2258⟩,⟨Z3422,(R (R Z7737 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z632,(R (R Z4791 u76 76) u90 90),Z632,Z632⟩,⟨Z1490,(R Z5612 u96 96),Z1490,Z1490⟩,⟨(R u57 Z2509 57),Z7038,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3614⟩,⟨⟨Z770,(R Z4944 u90 90),Z770,Z770⟩,⟨(R Z1787 u43 43),Z5858,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2749,(R Z7281 u52 52),Z2749,Z2749⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4994,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1854,Z6053,Z1854,Z1854⟩,⟨(R u56 Z2828 56),Z7383,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4288 u48 48) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z5317 u90 90),Z1082,Z1082⟩,⟨Z2030,Z6751,Z2030,Z2030⟩,⟨(R u127 Z3245 127),(R Z7592 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z456,Z4635,Z456,Z456⟩,⟨(R u121 Z1274 121),(R Z5490 u48 48),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2346 u125 125),(R Z6883 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3470,(R Z7785 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z680,(R (R Z4819 u48 48) u76 76),Z680,Z680⟩,⟨(R u127 Z1592 127),(R Z5680 u48 48),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2590,Z7084,Z2590,Z2590⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4011 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5045,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1909,Z6358,Z1909,Z1909⟩,⟨(R u57 Z2935 57),(R Z7447 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z295 u72 72),Z4352,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1118,(R Z5353 u90 90),Z1118,Z1118⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6787,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3325,(R Z7633 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z518 u43 43),Z4695,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1369,Z5527,Z1369,Z1369⟩,⟨(R (R (R Z2426 u43 43) u48 48) u63 63),Z6900,(R (R (R Z2426 u43 43) u48 48) u63 63),(R (R (R Z2426 u43 43) u48 48) u63 63)⟩,Z3522⟩,⟨⟨Z700,(R Z4845 u76 76),Z700,Z700⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5727,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2646,(R Z7161 u52 52),Z2646,Z2646⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4083,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),Z5233,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u98 Z1955 98),Z6470,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7488 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4439 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5392 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2185 u108 108),(R Z6819 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3375,Z7699,Z3375,Z3375⟩⟩,⟨⟨Z564,(R Z4772 u76 76),Z564,Z564⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5588 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2488,Z6986,Z2488,Z2488⟩,Z3574⟩,⟨⟨(R u71 Z733 71),(R (R Z4887 u48 48) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1755 98),(R Z5817 u48 48),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7244 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4235,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R Z5270 u48 48),Z1053,Z1053⟩,⟨(R u7 Z1990 7),Z6713,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3118 u108 108) u123 123),(R (R Z7529 u28 28) u52 52),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u1 Z389 1),Z4559,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1191 56),Z5444,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2295,Z6849,Z2295,Z2295⟩,⟨Z3428,(R (R Z7750 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z646,(R (R Z4795 u76 76) u90 90),Z646,Z646⟩,⟨(R Z1498 u125 125),(R Z5626 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2525 57),(R Z7049 u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3618⟩,⟨⟨(R Z783 u48 48),(R Z4950 u90 90),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u107 Z1796 107),Z5970,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2761,(R Z7297 u28 28),Z2761,Z2761⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3976 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5010,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1863,Z6114,Z1863,Z1863⟩,⟨(R u127 Z2862 127),Z7398,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4296 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5325 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u56 Z2049 56),Z6758,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7596 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z462,(R Z4651 u48 48),Z462,Z462⟩,⟨(R u121 Z1280 121),Z5497,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2382 126),Z6887,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,(R Z7825 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z684,(R Z4824 u76 76),Z684,Z684⟩,⟨(R u127 Z1598 127),Z5685,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u98 Z2602 98),Z7101,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4022 u48 48) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z915 u90 90),(R Z5198 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1920,(R Z6386 u108 108),Z1920,Z1920⟩,⟨(R u57 Z2941 57),Z7455,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4383,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1124,(R Z5358 u90 90),Z1124,Z1124⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6799,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3333,(R (R Z7648 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u107 Z535 107),(R Z4736 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1375,(R Z5544 u48 48),Z1375,Z1375⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6922 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3528⟩,⟨⟨Z704,(R Z4860 u76 76),Z704,Z704⟩,⟨(R u65 Z1703 65),(R Z5736 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z7192 u28 28),Z2655,Z2655⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z976 20),(R (R Z5240 u48 48) u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u98 Z1962 98),Z6509,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7497 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4447 u96 96),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u71 Z1161 71),(R (R Z5398 u48 48) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2233 107),(R Z6829 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3384,(R Z7719 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z609,(R Z4778 u76 76),Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5593 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2500,(R (R Z6997 u28 28) u108 108),Z2500,Z2500⟩,Z3593⟩,⟨⟨(R u71 Z742 71),Z4927,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1759 98),Z5823,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2735,(R Z7254 u28 28),Z2735,Z2735⟩,Z3806⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4248,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1060,Z5286,Z1060,Z1060⟩,⟨(R u7 Z1996 7),(R Z6727 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7566 u52 52),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4563 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1197 56),Z5452,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6864,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3441,(R Z7756 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z651,(R Z4802 u76 76),Z651,Z651⟩,⟨(R u126 Z1546 126),(R (R Z5634 u48 48) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),Z7068,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨(R (R Z808 u72 72) u96 96),Z4958,(R (R Z808 u72 72) u96 96),(R (R Z808 u72 72) u96 96)⟩,⟨Z1814,Z5986,Z1814,Z1814⟩,⟨(R Z2769 u125 125),Z7326,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3988 u76 76) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z869,Z5019,Z869,Z869⟩,⟨Z1885,(R Z6162 u52 52),Z1885,Z1885⟩,⟨(R u127 Z2868 127),Z7412,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z269,(R Z4307 u90 90),Z269,Z269⟩,⟨Z1105,(R Z5338 u90 90),Z1105,Z1105⟩,⟨Z2067,Z6772,Z2067,Z2067⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7618,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4658 u48 48),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1312 u28 28),(R Z5511 u96 96),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2390 126),(R Z6891 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3506,(R (R Z7844 u52 52) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z689,(R (R (R Z4831 u48 48) u76 76) u96 96),Z689,Z689⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5691 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2630,(R Z7131 u28 28),Z2630,Z2630⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4044 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z5206 u90 90),Z943,Z943⟩,⟨Z1924,Z6406,Z1924,Z1924⟩,⟨(R (R u57 Z2948 57) u61 61),Z7474,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4403,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1128,(R Z5371 u90 90),Z1128,Z1128⟩,⟨(R u121 Z2128 121),(R Z6804 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,(R Z7674 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z548,(R Z4741 u76 76),Z548,Z548⟩,⟨(R Z1389 u123 123),Z5564,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u107 Z2438 107),Z6940,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3534⟩,⟨⟨(R u7 Z713 7),(R (R Z4876 u48 48) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1743 98),Z5763,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2663 u123 123),(R Z7200 u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3775⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4208,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1023,Z5250,Z1023,Z1023⟩,⟨(R u98 Z1968 98),(R Z6525 u52 52),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u57 Z3022 57),(R Z7510 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4487 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z5410 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6835 u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3390,(R Z7723 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z625,(R (R (R Z4786 u76 76) u90 90) u96 96),Z625,Z625⟩,⟨Z1476,(R Z5606 u96 96),Z1476,Z1476⟩,⟨Z2504,Z7022,Z2504,Z2504⟩,Z3609⟩,⟨⟨(R u71 Z749 71),Z4935,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1763 98),(R Z5839 u48 48),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7274 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4268 u90 90),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1070,(R Z5293 u48 48),Z1070,Z1070⟩,⟨(R u71 Z2012 71),Z6735,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),Z7581,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4575,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z5469,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2330,Z6869,Z2330,Z2330⟩,⟨Z3447,(R (R Z7761 u28 28) u52 52),Z3447,Z3447⟩⟩,⟨⟨Z657,(R Z4807 u76 76),Z657,Z657⟩,⟨Z1555,(R Z5645 u96 96),Z1555,Z1555⟩,⟨(R u121 Z2550 121),(R Z7072 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3653⟩,⟨⟨(R u1 Z814 1),Z4973,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z6006,Z1827,Z1827⟩,⟨(R u126 Z2806 126),Z7347,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z4985 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1848 98),Z6026,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2821 u120 120),(R (R Z7360 u28 28) u52 52),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4285 u48 48) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5308,Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z6746 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3208 126),(R Z7588 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,Z4628,Z440,Z440⟩,⟨(R u57 Z1239 57),Z5486,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2342 u125 125),(R Z6874 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3456,Z7782,Z3456,Z3456⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4815 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1579 u63 63),(R Z5665 u48 48),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7078 u108 108),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4002 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R Z5037 u48 48),Z882,Z882⟩,⟨Z1902,Z6270,Z1902,Z1902⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7438,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z292,Z4339,Z292,Z292⟩,⟨Z1114,(R (R Z5346 u90 90) u96 96),Z1114,Z1114⟩,⟨(R (R Z2082 u72 72) u120 120),Z6782,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3319,(R Z7623 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z493,Z4675,Z493,Z493⟩,⟨(R Z1364 u28 28),Z5524,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R Z6897 u108 108),Z2401,Z2401⟩,Z3517⟩,⟨⟨Z695,(R (R Z4842 u48 48) u76 76),Z695,Z695⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5709,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2642,Z7158,Z2642,Z2642⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4067,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z5223,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z6434 u108 108),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z7479 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4431 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5380 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z6814 u108 108),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3359,(R (R Z7693 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z557,(R Z4749 u76 76),Z557,Z557⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5575,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6972 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3569⟩,⟨⟨(R u7 Z722 7),(R (R Z4883 u48 48) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1752 98),(R Z5772 u48 48),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2706,(R Z7223 u108 108),Z2706,Z2706⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4227 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,Z5256,Z1047,Z1047⟩,⟨(R u7 Z1984 7),Z6653,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7520 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4545,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R Z5433 u96 96),Z1182,Z1182⟩,⟨Z2262,(R (R Z6844 u28 28) u108 108),Z2262,Z2262⟩,⟨Z3424,(R (R Z7739 u28 28) u52 52),Z3424,Z3424⟩⟩,⟨⟨Z635,(R (R (R Z4792 u48 48) u76 76) u90 90),Z635,Z635⟩,⟨(R Z1495 u125 125),(R Z5613 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2512 57),Z7040,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3615⟩,⟨⟨Z775,(R (R Z4945 u48 48) u90 90),Z775,Z775⟩,⟨Z1788,Z5954,Z1788,Z1788⟩,⟨Z2755,Z7282,Z2755,Z2755⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3895 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R Z4995 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1856 98),Z6058,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u56 Z2829 56),(R Z7384 u108 108),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z5319 u90 90),Z1088,Z1088⟩,⟨Z2031,Z6753,Z2031,Z2031⟩,⟨(R u127 Z3246 127),(R (R Z7593 u28 28) u108 108),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z459,Z4643,Z459,Z459⟩,⟨(R u121 Z1276 121),(R Z5492 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2347 u125 125),Z6884,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3471,Z7786,Z3471,Z3471⟩⟩,⟨⟨Z681,(R Z4820 u76 76),Z681,Z681⟩,⟨(R u127 Z1594 127),Z5681,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u98 Z2596 98),Z7089,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4012 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5052,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1911,Z6374,Z1911,Z1911⟩,⟨(R u57 Z2936 57),(R Z7448 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4371 u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1119,(R Z5355 u90 90),Z1119,Z1119⟩,⟨(R u121 Z2115 121),Z6788,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z7637,Z3326,Z3326⟩⟩,⟨⟨(R Z519 u43 43),Z4696,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1370,Z5530,Z1370,Z1370⟩,⟨(R (R Z2427 u43 43) u63 63),Z6905,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3524⟩,⟨⟨Z701,(R Z4847 u76 76),Z701,Z701⟩,⟨(R u65 Z1698 65),Z5730,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7162,Z2649,Z2649⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z5235 u96 96),Z969,Z969⟩,⟨(R u98 Z1957 98),(R Z6494 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4440 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5393 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2226 107),Z6822,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3376,Z7712,Z3376,Z3376⟩⟩,⟨⟨(R Z572 u28 28),(R Z4774 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z5590 u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2489,(R Z6990 u52 52),Z2489,Z2489⟩,Z3579⟩,⟨⟨(R u71 Z736 71),(R Z4892 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1756 98),(R Z5818 u48 48),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7251 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4236,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,Z5272,Z1054,Z1054⟩,⟨(R u7 Z1992 7),Z6714,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u123 123),Z7533,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u1 Z392 1),Z4560,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1193 20),Z5446,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2310,Z6850,Z2310,Z2310⟩,⟨Z3430,(R (R Z7752 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨Z647,(R (R Z4797 u76 76) u90 90),Z647,Z647⟩,⟨(R Z1499 u125 125),(R Z5627 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2535 121),Z7053,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩,⟨⟨Z788,Z4952,Z788,Z788⟩,⟨(R u107 Z1799 107),Z5974,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2764,Z7301,Z2764,Z2764⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3982 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,Z5013,Z859,Z859⟩,⟨(R Z1869 u108 108),Z6118,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2863,Z7400,Z2863,Z2863⟩⟩,⟨⟨Z247,(R Z4298 u90 90),Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5327 u90 90) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2052 u48 48),Z6759,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7599,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z473,(R Z4652 u48 48),Z473,Z473⟩,⟨(R Z1282 u90 90),Z5499,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2384 126),Z6888,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,(R (R Z7828 u52 52) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z685,(R (R Z4826 u76 76) u96 96),Z685,Z685⟩,⟨(R Z1600 u96 96),(R Z5687 u48 48),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u98 Z2605 98),Z7112,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4024 u48 48) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5200 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1921,(R Z6394 u52 52),Z1921,Z1921⟩,⟨(R u57 Z2945 57),Z7468,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4391,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,(R Z5361 u90 90),Z1125,Z1125⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6800,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3335,(R (R Z7650 u28 28) u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4738 u76 76) u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1379,Z5549,Z1379,Z1379⟩,⟨(R u107 Z2434 107),Z6926,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3530⟩,⟨⟨Z705,(R (R Z4861 u48 48) u76 76),Z705,Z705⟩,⟨(R u65 Z1704 65),Z5741,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z7196,Z2658,Z2658⟩,Z3756⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4191 u90 90),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u20 Z982 20),(R Z5241 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u98 Z1963 98),Z6510,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7499 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4463 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R Z5399 u48 48) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6832,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3385,Z7720,Z3385,Z3385⟩⟩,⟨⟨Z615,(R Z4780 u76 76),Z615,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5594 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2501 u108 108),(R (R Z6999 u28 28) u52 52),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3595⟩,⟨⟨(R u71 Z745 71),(R Z4930 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1760 98),Z5826,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7255 u28 28) u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4263 u90 90) u96 96),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1062,Z5287,Z1062,Z1062⟩,⟨(R u7 Z1997 7),Z6731,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),(R Z7568 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4564 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1199 20),(R Z5457 u48 48),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6865 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,(R (R Z7757 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨Z652,(R Z4803 u76 76),Z652,Z652⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5636 u48 48) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u121 Z2544 121),Z7069,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3645⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u96 96),Z4960,(R (R (R Z809 u72 72) u76 76) u96 96),(R (R (R Z809 u72 72) u76 76) u96 96)⟩,⟨Z1818,(R Z5990 u28 28),Z1818,Z1818⟩,⟨(R Z2770 u125 125),Z7332,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3992 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z875 20),(R Z5029 u48 48),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1894,Z6190,Z1894,Z1894⟩,⟨(R u127 Z2869 127),(R Z7413 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z270,(R Z4308 u90 90),Z270,Z270⟩,⟨Z1108,(R (R Z5340 u90 90) u96 96),Z1108,Z1108⟩,⟨(R Z2078 u72 72),Z6773,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7619 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4659 u48 48),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5513 u96 96),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2391 126),Z6892,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3509⟩,⟨⟨Z690,(R (R Z4834 u76 76) u96 96),Z690,Z690⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5694,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z7132 u28 28),Z2632,Z2632⟩,Z3727⟩⟩,⟨⟨⟨Z35,Z4055,Z35,Z35⟩,⟨Z954,Z5210,Z954,Z954⟩,⟨Z1928,(R Z6410 u28 28),Z1928,Z1928⟩,⟨(R u121 Z2952 121),(R Z7475 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4404,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R Z5374 u90 90),Z1129,Z1129⟩,⟨Z2136,(R Z6808 u28 28),Z2136,Z2136⟩,⟨Z3351,(R Z7676 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z550,(R Z4743 u76 76),Z550,Z550⟩,⟨(R Z1390 u123 123),(R Z5566 u48 48),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6953,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3563⟩,⟨⟨(R u7 Z714 7),(R Z4877 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1744 98),Z5766,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2665 u123 123),Z7209,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3776⟩⟩,⟨⟨⟨Z88,Z4211,Z88,Z88⟩,⟨Z1028,(R Z5251 u48 48),Z1028,Z1028⟩,⟨(R u98 Z1969 98),(R Z6526 u52 52),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u57 Z3033 57),(R Z7512 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4488 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5413 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6837 u52 52),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3412,(R Z7727 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z628,(R (R Z4787 u76 76) u90 90),Z628,Z628⟩,⟨Z1484,(R Z5609 u96 96),Z1484,Z1484⟩,⟨(R Z2505 u108 108),(R Z7023 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3610⟩,⟨⟨(R u71 Z751 71),(R Z4937 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1764 98),(R Z5841 u48 48),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R Z2745 u61 61),Z7278,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4271 u90 90),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1072,(R Z5294 u48 48),Z1072,Z1072⟩,⟨(R u71 Z2013 71),Z6737,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3204 126),Z7582,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4583,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),Z5471,(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨Z2332,(R Z6870 u108 108),Z2332,Z2332⟩,⟨Z3451,(R (R Z7765 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z663,(R Z4808 u76 76),Z663,Z663⟩,⟨Z1556,(R Z5648 u96 96),Z1556,Z1556⟩,⟨(R u121 Z2551 121),Z7073,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3661⟩,⟨⟨(R u1 Z817 1),Z4977,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,Z6010,Z1836,Z1836⟩,⟨(R u126 Z2807 126),(R Z7356 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4989 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1850,Z6029,Z1850,Z1850⟩,⟨Z2825,Z7364,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4286 u48 48) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5313 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z6749,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3209 126),(R Z7590 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z452,Z4631,Z452,Z452⟩,⟨(R u57 Z1242 57),(R Z5488 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2344 u125 125),(R Z6876 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3458,(R Z7783 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4816 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1590,Z5666,Z1590,Z1590⟩,⟨(R (R (R Z2586 u34 34) u52 52) u54 54),(R Z7080 u52 52),(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R (R Z2586 u34 34) u52 52) u54 54)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4007 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z5040 u48 48),Z897,Z897⟩,⟨Z1903,(R Z6309 u28 28),Z1903,Z1903⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7442 u52 52),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z293,(R Z4342 u48 48),Z293,Z293⟩,⟨Z1115,(R (R Z5347 u90 90) u96 96),Z1115,Z1115⟩,⟨Z2083,(R Z6783 u28 28),Z2083,Z2083⟩,⟨Z3322,(R Z7627 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z514,Z4679,Z514,Z514⟩,⟨(R Z1365 u28 28),(R Z5525 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2422 u43 43) u48 48) u63 63),Z6898,(R (R (R Z2422 u43 43) u48 48) u63 63),(R (R (R Z2422 u43 43) u48 48) u63 63)⟩,Z3519⟩,⟨⟨Z696,(R Z4843 u76 76),Z696,Z696⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5710 u48 48),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2643,(R Z7159 u108 108),Z2643,Z2643⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4071 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z5228 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z6442 u52 52),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7481 u52 52),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4432 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R Z5390 u48 48) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u98 Z2171 98),(R Z6816 u52 52),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3372,(R (R Z7695 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨Z559,(R (R Z4768 u76 76) u90 90),Z559,Z559⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5582,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6976,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3570⟩,⟨⟨(R u7 Z723 7),(R (R Z4884 u48 48) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1753 98),Z5777,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2713 u120 120),Z7232,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4228 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,Z5260,Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R Z6681 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7525 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4547,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u20 Z1187 20),(R Z5435 u96 96),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2264 u43 43) u48 48),(R (R Z6846 u28 28) u52 52),(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,⟨Z3425,(R Z7748 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z638,(R (R Z4793 u76 76) u90 90),Z638,Z638⟩,⟨(R Z1496 u125 125),(R Z5615 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2518 57),(R Z7043 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3616⟩,⟨⟨Z779,(R Z4946 u90 90),Z779,Z779⟩,⟨(R Z1790 u43 43),Z5958,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2757,(R Z7283 u108 108),Z2757,Z2757⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3974 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),Z4996,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1857 98),Z6074,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 Z2832 56),Z7385,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4292 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5320 u48 48) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 Z2033 56),(R Z6754 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u127 Z3247 127),(R Z7594 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z460,Z4644,Z460,Z460⟩,⟨(R u121 Z1277 121),Z5494,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),Z6885,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R Z7819 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z682,(R Z4821 u76 76),Z682,Z682⟩,⟨(R u127 Z1595 127),Z5682,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u98 Z2598 98),Z7096,(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4019 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R (R Z5195 u90 90) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1914,Z6378,Z1914,Z1914⟩,⟨(R u57 Z2939 57),(R (R Z7449 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z297 u72 72),Z4376,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1121,(R (R Z5356 u48 48) u90 90),Z1121,Z1121⟩,⟨(R u121 Z2117 121),(R Z6789 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,(R Z7641 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z531,Z4715,Z531,Z531⟩,⟨Z1372,(R Z5535 u48 48),Z1372,Z1372⟩,⟨(R u107 Z2428 107),Z6911,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3525⟩,⟨⟨Z702,(R (R Z4852 u48 48) u76 76),Z702,Z702⟩,⟨(R u65 Z1700 65),(R Z5733 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,(R Z7178 u28 28),Z2651,Z2651⟩,Z3750⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4091,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u20 Z971 20),(R Z5237 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1959,Z6498,Z1959,Z1959⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7494,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4442 u48 48) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5395 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2228 107),Z6823,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3378,(R Z7716 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z4776 u76 76),Z599,Z599⟩,⟨Z1447,(R (R Z5591 u48 48) u96 96),Z1447,Z1447⟩,⟨Z2490,(R Z6995 u28 28),Z2490,Z2490⟩,Z3589⟩,⟨⟨(R u71 Z739 71),(R Z4899 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1757 98),(R Z5819 u48 48),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7252 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3803⟩⟩,⟨⟨⟨Z141,Z4239,Z141,Z141⟩,⟨Z1056,Z5275,Z1056,Z1056⟩,⟨(R u7 Z1993 7),Z6724,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3120 u108 108) u123 123),Z7552,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4561 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1194 20),(R Z5447 u48 48),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6852 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3433,(R Z7754 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z649,(R (R Z4800 u76 76) u96 96),Z649,Z649⟩,⟨(R u126 Z1535 126),(R Z5630 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2538 121),(R Z7058 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u96 96),Z4954,(R (R (R Z805 u72 72) u76 76) u96 96),(R (R (R Z805 u72 72) u76 76) u96 96)⟩,⟨(R u107 Z1805 107),Z5978,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2766 u125 125),Z7314,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3983 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z5014 u48 48),Z864,Z864⟩,⟨Z1871,Z6126,Z1871,Z1871⟩,⟨(R u127 Z2865 127),Z7405,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z267,(R Z4299 u90 90),Z267,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5328 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2058,(R Z6760 u108 108),Z2058,Z2058⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7612,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z484,(R Z4654 u48 48),Z484,Z484⟩,⟨(R (R Z1310 u28 28) u30 30),Z5504,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2386 126),Z6889,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,(R (R Z7838 u52 52) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z686,(R (R Z4828 u76 76) u96 96),Z686,Z686⟩,⟨Z1614,(R Z5688 u48 48),Z1614,Z1614⟩,⟨Z2608,(R Z7118 u28 28),Z2608,Z2608⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4026 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R (R Z5201 u48 48) u90 90),Z917,Z917⟩,⟨Z1922,Z6398,Z1922,Z1922⟩,⟨(R u57 Z2946 57),Z7469,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4394 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,(R Z5365 u90 90),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6801,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3337,Z7654,Z3337,Z3337⟩⟩,⟨⟨(R Z540 u76 76),(R Z4739 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1381,(R Z5559 u48 48),Z1381,Z1381⟩,⟨(R u127 Z2435 127),Z6934,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3531⟩,⟨⟨(R u7 Z707 7),(R Z4862 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1740 98),(R Z5761 u48 48),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2660 u123 123),Z7197,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4199,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5245 u96 96),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1965,Z6514,Z1965,Z1965⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7501,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4485 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R Z5401 u48 48) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6833,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3386,(R Z7721 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z620,(R Z4782 u76 76),Z620,Z620⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5596 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2502 u108 108),Z7003,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3596⟩,⟨⟨(R u71 Z746 71),Z4931,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1761 98),Z5833,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7259,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3825⟩⟩,⟨⟨⟨Z163,(R Z4265 u90 90),Z163,Z163⟩,⟨Z1064,Z5290,Z1064,Z1064⟩,⟨(R u71 Z2007 71),Z6733,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3201 126),Z7572,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4567,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5462,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2323,Z6866,Z2323,Z2323⟩,⟨Z3445,(R (R Z7759 u28 28) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z653,(R Z4805 u76 76),Z653,Z653⟩,⟨Z1553,(R Z5638 u96 96),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z7070,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z4964,(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1823,Z5994,Z1823,Z1823⟩,⟨(R Z2771 u125 125),(R Z7333 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3996 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z877 20),Z5030,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1895,Z6210,Z1895,Z1895⟩,⟨(R Z2874 u120 120),Z7417,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z272,(R Z4319 u96 96),Z272,Z272⟩,⟨Z1110,(R (R Z5342 u90 90) u96 96),Z1110,Z1110⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z6775 u108 108),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u126 Z3302 126),Z7620,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4666 u48 48),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1341,(R (R Z5514 u48 48) u96 96),Z1341,Z1341⟩,⟨(R u126 Z2393 126),Z6894,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3510⟩,⟨⟨Z691,(R (R Z4836 u76 76) u96 96),Z691,Z691⟩,⟨Z1659,Z5696,Z1659,Z1659⟩,⟨(R Z2635 u52 52),(R (R Z7133 u28 28) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4059 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z956,Z5214,Z956,Z956⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z6422,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7476,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4415,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z5375 u48 48) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u34 34) u46 46),Z6811,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3352,(R (R Z7683 u52 52) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z551,(R (R Z4744 u48 48) u76 76),Z551,Z551⟩,⟨(R Z1391 u123 123),(R Z5567 u48 48),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u107 Z2440 107),(R Z6957 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3564⟩,⟨⟨(R u7 Z716 7),(R Z4878 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1746 98),(R Z5768 u48 48),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2694,(R Z7211 u108 108),Z2694,Z2694⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4215,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z5252,Z1032,Z1032⟩,⟨Z1974,Z6530,Z1974,Z1974⟩,⟨Z3071,Z7515,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),Z4508,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5419,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,(R Z6841 u28 28),Z2256,Z2256⟩,⟨Z3413,(R Z7732 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z629,(R (R Z4788 u76 76) u90 90),Z629,Z629⟩,⟨Z1485,(R (R Z5610 u48 48) u96 96),Z1485,Z1485⟩,⟨(R Z2506 u108 108),(R Z7025 u52 52),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3611⟩,⟨⟨Z754,(R (R Z4939 u90 90) u96 96),Z754,Z754⟩,⟨Z1765,(R Z5845 u48 48),Z1765,Z1765⟩,⟨Z2746,(R Z7279 u108 108),Z2746,Z2746⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4275 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1073,(R Z5296 u48 48),Z1073,Z1073⟩,⟨(R u71 Z2016 71),(R Z6738 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3205 126),(R Z7584 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4621 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R Z5481 u48 48),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2334,Z6871,Z2334,Z2334⟩,⟨Z3452,(R (R Z7766 u28 28) u52 52),Z3452,Z3452⟩⟩,⟨⟨(R Z673 u30 30),(R Z4809 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1574,(R Z5656 u48 48),Z1574,Z1574⟩,⟨Z2556,Z7075,Z2556,Z2556⟩,Z3663⟩,⟨⟨(R u1 Z823 1),(R Z4979 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6014 u108 108),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u126 Z2815 126),(R Z7357 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4992,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1851,Z6030,Z1851,Z1851⟩,⟨(R u56 Z2826 56),Z7377,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4287 u48 48) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5315 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z6750,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7591 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z453,Z4632,Z453,Z453⟩,⟨(R u57 Z1248 57),(R Z5489 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2345 u125 125),(R (R Z6879 u52 52) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3469,Z7784,Z3469,Z3469⟩⟩,⟨⟨Z679,(R Z4818 u76 76),Z679,Z679⟩,⟨Z1591,Z5670,Z1591,Z1591⟩,⟨(R u98 Z2589 98),Z7082,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4010 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,Z5042,Z909,Z909⟩,⟨Z1905,Z6350,Z1905,Z1905⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7444 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4343 u48 48),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1116,(R (R Z5350 u90 90) u96 96),Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z6786,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,(R (R Z7628 u52 52) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z515 u43 43),Z4687,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1368,Z5526,Z1368,Z1368⟩,⟨(R (R Z2423 u43 43) u48 48),(R Z6899 u52 52),(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3521⟩,⟨⟨Z699,(R Z4844 u76 76),Z699,Z699⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5715,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2645,Z7160,Z2645,Z2645⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4082,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z5230,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u98 Z1951 98),Z6469,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2965,(R (R Z7484 u52 52) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z328 71),(R Z4438 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5391 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u98 Z2180 98),Z6818,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3373,(R Z7696 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z561,(R (R Z4771 u76 76) u96 96),Z561,Z561⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5587 u96 96),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2482,(R Z6980 u52 52),Z2482,Z2482⟩,Z3572⟩,⟨⟨(R u7 Z725 7),(R (R Z4885 u48 48) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1754 98),Z5784,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7242,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4231,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R Z5261 u48 48),Z1051,Z1051⟩,⟨(R u7 Z1987 7),(R (R Z6694 u52 52) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3115,(R (R Z7527 u28 28) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z387,Z4558,Z387,Z387⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5441 u96 96),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z6847 u28 28),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3427,(R Z7749 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z644,(R (R Z4794 u76 76) u90 90),Z644,Z644⟩,⟨(R Z1497 u125 125),(R (R Z5625 u48 48) u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2524 57),Z7047,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3617⟩,⟨⟨(R Z780 u48 48),(R Z4948 u90 90),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1791 u43 43),Z5962,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2758,(R (R Z7288 u52 52) u108 108),Z2758,Z2758⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3975 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z5000,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1860 98),Z6078,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2851 u63 63),(R Z7386 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4295 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5322 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u56 Z2042 56),Z6757,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 Z3257 127),(R (R Z7595 u28 28) u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z461,(R Z4650 u48 48),Z461,Z461⟩,⟨(R u121 Z1279 121),Z5495,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2380 126),Z6886,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,Z7822,Z3475,Z3475⟩⟩,⟨⟨Z683,(R Z4822 u76 76),Z683,Z683⟩,⟨(R u127 Z1597 127),Z5683,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2599,(R Z7097 u28 28),Z2599,Z2599⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4020 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5196 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,Z6382,Z1919,Z1919⟩,⟨(R u57 Z2940 57),(R (R Z7451 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z298,Z4382,Z298,Z298⟩,⟨Z1123,(R Z5357 u90 90),Z1123,Z1123⟩,⟨(R u121 Z2119 121),(R Z6796 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3331,(R Z7646 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u107 Z532 107),(R Z4734 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1373,Z5540,Z1373,Z1373⟩,⟨(R u127 Z2430 127),Z6920,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3527⟩,⟨⟨Z703,(R Z4857 u76 76),Z703,Z703⟩,⟨(R u65 Z1701 65),(R Z5734 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z7182,Z2652,Z2652⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z973 20),(R Z5239 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u98 Z1961 98),Z6506,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7495,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4443 u48 48) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R Z5397 u48 48) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2230 107),(R Z6825 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3382,Z7718,Z3382,Z3382⟩⟩,⟨⟨Z606,(R (R Z4777 u48 48) u76 76),Z606,Z606⟩,⟨Z1461,(R Z5592 u96 96),Z1461,Z1461⟩,⟨Z2495,(R Z6996 u28 28),Z2495,Z2495⟩,Z3591⟩,⟨⟨(R u71 Z740 71),(R Z4921 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1758 98),(R Z5821 u48 48),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2719,(R (R Z7253 u28 28) u108 108),Z2719,Z2719⟩,Z3805⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4247,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1058,(R Z5285 u48 48),Z1058,Z1058⟩,⟨(R u7 Z1995 7),Z6725,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z7557 u108 108),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4562 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5450,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6863,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3437,(R (R Z7755 u28 28) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z650,(R Z4801 u76 76),Z650,Z650⟩,⟨(R u126 Z1536 126),(R (R Z5632 u48 48) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2541 121),Z7062,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨(R (R Z806 u72 72) u76 76),Z4956,(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R u107 Z1808 107),Z5982,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2767 u125 125),(R Z7322 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3986 u76 76) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z866 20),Z5015,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1879,Z6146,Z1879,Z1879⟩,⟨(R u127 Z2866 127),(R Z7407 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z268,(R Z4300 u90 90),Z268,Z268⟩,⟨Z1103,(R (R Z5333 u48 48) u90 90),Z1103,Z1103⟩,⟨Z2061,(R Z6762 u52 52),Z2061,Z2061⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7616 u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4655 u48 48),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5509 u96 96),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2388 126),Z6890,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,(R Z7839 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z687,(R (R Z4830 u76 76) u96 96),Z687,Z687⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5689 u48 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7122,Z2613,Z2613⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4035 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z926 20),(R Z5203 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1923,Z6405,Z1923,Z1923⟩,⟨(R u57 Z2947 57),(R Z7470 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4399,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,(R (R Z5366 u48 48) u90 90),Z1127,Z1127⟩,⟨(R u121 Z2126 121),(R Z6802 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,Z7673,Z3339,Z3339⟩⟩,⟨⟨Z547,(R Z4740 u76 76),Z547,Z547⟩,⟨Z1384,Z5560,Z1384,Z1384⟩,⟨(R u127 Z2437 127),(R Z6936 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3533⟩,⟨⟨(R u7 Z710 7),(R Z4866 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1741 98),Z5762,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R Z2661 u123 123),(R Z7198 u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3763⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4203 u96 96),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5248,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1966,(R Z6518 u108 108),Z1966,Z1966⟩,⟨(R u57 Z3020 57),Z7506,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4486 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5406 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6834,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3388,Z7722,Z3388,Z3388⟩⟩,⟨⟨Z621,(R (R Z4784 u76 76) u90 90),Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5601 u48 48) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2503 u108 108),Z7016,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3608⟩,⟨⟨(R u71 Z748 71),Z4932,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1762 98),(R Z5838 u48 48),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7272,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3826⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4267 u90 90),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1067,(R Z5292 u48 48),Z1067,Z1067⟩,⟨(R u71 Z2010 71),Z6734,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3202 126),(R Z7578 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4571,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R Z5466 u48 48),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨Z2325,(R Z6867 u52 52),Z2325,Z2325⟩,⟨Z3446,(R Z7760 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z654,(R (R Z4806 u48 48) u76 76),Z654,Z654⟩,⟨Z1554,(R Z5641 u96 96),Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z7071,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩,⟨⟨Z811,(R Z4972 u48 48),Z811,Z811⟩,⟨Z1825,Z6002,Z1825,Z1825⟩,⟨(R u126 Z2803 126),Z7337,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3998 u76 76) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z879 20),Z5034,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1899,Z6246,Z1899,Z1899⟩,⟨(R u56 Z2888 56),(R Z7419 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z290,Z4331,Z290,Z290⟩,⟨Z1112,(R (R Z5344 u90 90) u96 96),Z1112,Z1112⟩,⟨(R (R Z2080 u72 72) u120 120),Z6779,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3317,(R Z7621 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R Z491 u90 90),(R Z4667 u48 48),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1358,(R Z5516 u96 96),Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6895,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3512⟩,⟨⟨Z692,(R Z4839 u76 76),Z692,Z692⟩,⟨(R u1 Z1672 1),Z5700,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2638 u52 52),Z7139,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4060 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5215 u48 48),Z958,Z958⟩,⟨(R (R Z1947 u34 34) u54 54),Z6426,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨(R u121 Z2961 121),(R Z7477 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4416,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z5376 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u46 46),Z6812,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3353,(R Z7691 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z553,(R Z4745 u76 76),Z553,Z553⟩,⟨(R Z1393 u123 123),(R Z5568 u48 48),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u127 Z2441 127),(R Z6961 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3566⟩,⟨⟨(R u7 Z719 7),(R Z4879 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1749 98),(R Z5769 u48 48),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2695,(R Z7217 u28 28),Z2695,Z2695⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4221,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z5253,Z1044,Z1044⟩,⟨Z1977,(R (R Z6562 u28 28) u52 52),Z1977,Z1977⟩,⟨(R (R Z3092 u52 52) u64 64),Z7516,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4531,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5421,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2257,(R Z6842 u28 28),Z2257,Z2257⟩,⟨Z3415,(R Z7735 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z631,(R (R Z4789 u76 76) u90 90),Z631,Z631⟩,⟨Z1487,(R Z5611 u96 96),Z1487,Z1487⟩,⟨Z2507,Z7026,Z2507,Z2507⟩,Z3613⟩,⟨⟨Z758,(R Z4940 u90 90),Z758,Z758⟩,⟨Z1766,(R Z5848 u48 48),Z1766,Z1766⟩,⟨Z2748,Z7280,Z2748,Z2748⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4276 u90 90),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1074,Z5298,Z1074,Z1074⟩,⟨(R u71 Z2018 71),Z6742,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3206 126),(R Z7586 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4623 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),Z5482,(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2336,(R Z6872 u52 52),Z2336,Z2336⟩,⟨Z3454,(R (R Z7768 u28 28) u52 52),Z3454,Z3454⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4811 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),Z5661,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2560,Z7076,Z2560,Z2560⟩,Z3671⟩,⟨⟨(R u1 Z825 1),(R Z4981 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1845 98),Z6018,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u126 Z2816 126),(R (R Z7358 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32473 ok32473)
