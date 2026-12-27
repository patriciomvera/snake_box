import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s22642 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 981890277923356683) (lf 155653) (lf 155653)) (node (lf 95668720124038) (lf 8486403096093294919738) (lf 95668720124038) (lf 95668720124038)) (node (lf 6375989319) (lf 127554087092256) (lf 6375989319) (lf 6375989319)) (lf 1810621)) (node (node (lf 81605370723245044590002182) (lf 105564659515416) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 15302492246) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769417) (lf 127557308317776) (lf 66526963769417) (lf 66526963769417)) (lf 3506485)) (node (node (lf 10604437638) (lf 125355869569052) (lf 10604437638) (lf 10604437638)) (node (lf 175926222913568) (lf 16845668388) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890961617) (lf 936849887629803542) (lf 123709890961617) (lf 123709890961617)) (lf 3252619)) (node (node (lf 4228112411) (lf 11543429204) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 138001461477438) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 7969885257028256448574) (lf 1957999) (lf 1957999)) (lf 85770967351324))) (node (node (node (lf 1335435) (lf 9060401236) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 123157785346106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396644407632502259728) (lf 114360350015526) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3260675)) (node (node (lf 1187857) (lf 12482723864) (lf 1187857) (lf 1187857)) (node (lf 170427658059798) (lf 126450683002964) (lf 170427658059798) (lf 170427658059798)) (node (lf 1558297154224209946) (lf 7453178237092054122508) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522881)) (node (node (lf 102815008792731) (lf 918844285615931420) (lf 102815008792731) (lf 102815008792731)) (node (lf 9445602264933595545776) (lf 16846225512) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023779) (lf 936849888300892192) (lf 15504023779) (lf 15504023779)) (lf 3506559)) (node (node (lf 1318945) (lf 1867948) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 114358605185036) (lf 128106595147973) (lf 128106595147973)) (lf 663601) (lf 11543412747))) (node (node (node (lf 13221666949) (lf 15301926998) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 126456722931776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 122057602613296) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 1812127763) (lf 123158993305624) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 14630469718) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 7305604288900155785236) (lf 1826911) (lf 1826911)) (lf 3211601)) (node (node (lf 10477894764999764770828) (lf 1035913683047989276) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13624729795) (lf 1130494776270176282) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 8781650069469870669862) (lf 61029942616103) (lf 61029942616103)) (lf 105562176487448)) (node (node (lf 1008894837821505680) (lf 15302492212) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1486230763019452426) (lf 122055723565076) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1859763) (lf 105562444922932))) (node (node (node (lf 1663115) (lf 136354743804024) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 8265123239698251857992) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 122058542137406) (lf 53332287348821) (lf 53332287348821)) (lf 3277083)) (node (node (lf 46732801187861) (lf 1008926169741606936) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592303) (lf 126458467762266) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018385) (lf 7969885233938512265236) (lf 53332690018385) (lf 53332690018385)) (lf 3318163)) (node (node (lf 103914654638221) (lf 900822191598796858) (lf 103914654638221) (lf 103914654638221)) (node (lf 918844288368394372) (lf 1130512369261789222) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032807) (lf 999903583229689918) (lf 8121032807) (lf 8121032807)) (lf 15301926936)) (node (node (lf 12013854883) (lf 1035947767908483124) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 127553416003606) (lf 114912724033677) (lf 114912724033677)) (lf 141303956185273) (lf 102263641767994)))) (node (node (node (node (lf 548899) (lf 1116998269764829248) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 981886979388637242) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448519) (lf 107763145932836) (lf 14027448519) (lf 14027448519)) (lf 25636487230)) (node (node (lf 1433745) (lf 123156845821976) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 1035947774753685594) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 130856380121176) (lf 136904298930377) (lf 136904298930377)) (lf 3424567)) (node (node (lf 48930482233365) (lf 125354794975260) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691389089) (lf 2007224) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622460577) (lf 1071957876451164182) (lf 123709622460577) (lf 123709622460577)) (lf 3449251)) (node (node (lf 6375858207) (lf 1409108) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 1130534361642156102) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040902830) (lf 8781560015069509140550) (lf 16040902830) (lf 16040902830)) (lf 85767678558219))) (node (node (node (lf 1597603) (lf 123154362794068) (lf 1597603) (lf 1597603)) (node (lf 837765199679471754) (lf 109964048269376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085556881) (lf 130853024677926) (lf 123709085556881) (lf 123709085556881)) (lf 3416479)) (node (node (lf 3288604689) (lf 1008911876090232856) (lf 3288604689) (lf 3288604689)) (node (lf 2031801) (lf 1035947767908483156) (lf 2031801) (lf 2031801)) (node (lf 120410684874907) (lf 828750301761896460) (lf 120410684874907) (lf 120410684874907)) (lf 3162439)) (node (node (lf 102815008776339) (lf 125358017052700) (lf 102815008776339) (lf 102815008776339)) (node (lf 9445602263833815416992) (lf 1130514566540247052) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007331) (lf 8781442903887011250214) (lf 15504007331) (lf 15504007331)) (lf 13691314187)) (node (node (lf 35736342700049) (lf 1008908577555300404) (lf 35736342700049) (lf 35736342700049)) (node (lf 119311039013061) (lf 84672327663636) (lf 119311039013061) (lf 119311039013061)) (lf 679987) (lf 11543863382))) (node (node (node (lf 319495) (lf 136348502523990) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 13691846728) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 13154844740) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3457297)) (node (node (lf 10403111059) (lf 5772050456) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150619963546) (lf 1117015860944044118) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338135) (lf 828750302298767380) (lf 6510338135) (lf 6510338135)) (lf 3424597)) (node (node (lf 1279038238836817932) (lf 119857237147676) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 1130512368456482842) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 972878686393663536) (lf 135805726957799) (lf 135805726957799)) (lf 13690404875)) (node (node (lf 1008911880453062800) (lf 119852807913524) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410282221763) (lf 87970996813846) (lf 120410282221763) (lf 120410282221763)) (lf 2007269) (lf 5637570571))) (node (node (node (lf 1206973497100812292) (lf 16644137080) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040452263) (lf 123158724870216) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 118760409858116) (lf 53332287348809) (lf 53332287348809)) (lf 3440925)) (node (node (lf 85771907383428) (lf 125359358738456) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405471) (lf 126458870415456) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 8560262109091584475156) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440993)) (node (node (lf 6936696433977169445004) (lf 900825490133680192) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 1130512369530224682) (lf 1630279) (lf 1630279)) (node (lf 8121032777) (lf 972886383511928902) (lf 8121032777) (lf 8121032777)) (lf 136348502523928)) (node (node (lf 8338730055520019054755) (lf 1867828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 936861435992506508) (lf 108861986488346) (lf 936861435992506508) (lf 936861435992506508)) (lf 9445854497302812360888) (lf 1008908580172857402)))) (node (node (node (node (lf 1204357) (lf 1008916276754251848) (lf 1204357) (lf 1204357)) (node (lf 7046832165) (lf 1008908577555529786) (lf 7046832165) (lf 7046832165)) (node (lf 14966972619) (lf 122056797306916) (lf 14966972619) (lf 14966972619)) (lf 17248821441)) (node (node (lf 1695883) (lf 109955995041816) (lf 1695883) (lf 1695883)) (node (lf 102266595197074) (lf 1117015866581385312) (lf 102266595197074) (lf 102266595197074)) (node (lf 16644776136) (lf 6124985642184786214924) (lf 16644776136) (lf 16644776136)) (lf 3506491)) (node (node (lf 1261056276323049492) (lf 837755298369716252) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 106115557171377) (lf 16845930564) (lf 106115557171377) (lf 106115557171377)) (node (lf 8302034753247350751392) (lf 8781695096670051434518) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3187075)) (node (node (lf 14966595743) (lf 125358956707930) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874309) (lf 81373255860236) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407076245678) (lf 8781650087062056714310) (lf 131407076245678) (lf 131407076245678)) (lf 1008892084880637963))) (node (node (node (lf 4630618117) (lf 688139) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059277) (lf 981890277923536960) (lf 103915460059277) (lf 103915460059277)) (node (lf 941365585509941392) (lf 127554758180906) (lf 941365585509941392) (lf 941365585509941392)) (lf 3383707)) (node (node (lf 10805715085) (lf 112163608395800) (lf 10805715085) (lf 10805715085)) (node (lf 34638576050203) (lf 1117015860944044116) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 5682272796012252938260) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457353)) (node (node (lf 8043618172539944263818) (lf 981870486714220572) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6644342851) (lf 1130491477466808342) (lf 6644342851) (lf 6644342851)) (node (lf 128108474179749) (lf 1044936279760633894) (lf 128108474179749) (lf 128108474179749)) (lf 85771235328024)) (node (node (lf 87046201075363972919787536) (lf 125357210992692) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8560262142083443769540) (lf 96766955749396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2007267) (lf 123156845821963))) (node (node (node (lf 1630343) (lf 125359359058016) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 1008916274136907848) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 14497022040) (lf 52232775721031) (lf 52232775721031)) (lf 3277079)) (node (node (lf 14161240211) (lf 126450682986520) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 16643981398) (lf 12685107373) (lf 12685107373)) (node (lf 105784551419033653416149022) (lf 828753600833699860) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408215)) (node (node (lf 103914654638235) (lf 123155772080156) (lf 103914654638235) (lf 103914654638235)) (node (lf 1459205866317692932) (lf 1130496975696117792) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 128108608413863) (lf 8781541988576371720240) (lf 128108608413863) (lf 128108608413863)) (lf 9328820248)) (node (node (lf 2886000675) (lf 136347495596084) (lf 2886000675) (lf 2886000675)) (node (lf 981896882577490058) (lf 96767089967126) (lf 981896882577490058) (lf 981896882577490058)) (lf 206716307046488) (lf 119855827861556))) (node (node (node (lf 112710479093893) (lf 85767678558232) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477585) (lf 136352864600136) (lf 4362477585) (lf 4362477585)) (node (lf 48934106505241) (lf 118760544075846) (lf 48934106505241) (lf 48934106505241)) (lf 3211553)) (node (node (lf 10470203524) (lf 126459138850840) (lf 10470203524) (lf 10470203524)) (node (lf 864796144299262110) (lf 136354877866086) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401054597152) (lf 7231871356900223533078) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359079)) (node (node (lf 8117414155484147122316) (lf 1035933478955040832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 1130534359763107882) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 972891881070067792) (lf 136904835916005) (lf 136904835916005)) (lf 85765396856843)) (node (node (lf 125905692565637) (lf 864793388674187322) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 96767761055776) (lf 1695823) (lf 1695823)) (lf 2056411) (lf 12482723851)))) (node (node (node (node (lf 1204359) (lf 13691347028) (lf 1204359) (lf 1204359)) (node (lf 10994520702000933650442) (lf 8265123232001670463546) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040845519) (lf 12349390886) (lf 16040845519) (lf 16040845519)) (lf 3195139)) (node (node (lf 1433759) (lf 126450682724376) (lf 1433759) (lf 1433759)) (node (lf 3422871575) (lf 15436709990) (lf 3422871575) (lf 3422871575)) (node (lf 52232909840411) (lf 6124994649384040972300) (lf 52232909840411) (lf 52232909840411)) (lf 3408193)) (node (node (lf 50031738707987) (lf 864776896133988380) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197695665) (lf 16846028880) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746396616225063072) (lf 7969714100451206758426) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3383707)) (node (node (lf 12819095703) (lf 125359359361120) (lf 12819095703) (lf 12819095703)) (node (lf 12101532535098593321030) (lf 91268860657676) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7449944145) (lf 8781650092559614853200) (lf 7449944145) (lf 7449944145)) (lf 11543863348))) (node (node (node (lf 10000375941) (lf 119852807929867) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 9150566950839874437184) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 107763951239216) (lf 5839167571) (lf 5839167571)) (lf 3293453)) (node (node (lf 14027071633) (lf 13422362648) (lf 14027071633) (lf 14027071633)) (node (lf 1414162721943142426) (lf 16643981396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853149) (lf 7969669061156398088212) (lf 14832853149) (lf 14832853149)) (lf 3260747)) (node (node (lf 18143888236565) (lf 1116978477548601372) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1130514567211335702) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 7969930279830390702118) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 9328558104)) (node (node (lf 106113677893777) (lf 109956800512052) (lf 106113677893777) (lf 106113677893777)) (node (lf 1044953874766045382) (lf 108861583835156) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 2023603) (lf 102263641554996))) (node (node (node (lf 614411) (lf 1117015861950873696) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 981894675970048072) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 107764890763326) (lf 52232641372183) (lf 52232641372183)) (lf 3522841)) (node (node (lf 46732801122323) (lf 123151745466392) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992669) (lf 9150593986731289870426) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 999900282278887444) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391835)) (node (node (lf 121506572230797) (lf 11543412788) (lf 121506572230797) (lf 121506572230797)) (node (lf 112713432342661) (lf 138001058660388) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076843046387410583718) (lf 882809992917844030) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 119852807421963)) (node (node (lf 11476967587) (lf 126450683002932) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 111060741341206) (lf 114912724082829) (lf 114912724082829)) (lf 136905775456473) (lf 1138740))) (node (node (node (lf 7526974222789667537028) (lf 1035913683047514136) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 1671252) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332377) (lf 118760812511306) (lf 53332287332377) (lf 53332287332377)) (lf 3309867)) (node (node (lf 84023517438318590189256710) (lf 900814493943660572) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356162593) (lf 16442900502) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490649) (lf 828759098526138390) (lf 141302345490649) (lf 141302345490649)) (lf 3482023)) (node (node (lf 2214846487) (lf 13423181896) (lf 2214846487) (lf 2214846487)) (node (lf 8486430125394151096454) (lf 1130512369932877872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080093924) (lf 1071975470918910040) (lf 136355080093924) (lf 136355080093924)) (lf 900805696441352220)) (node (node (lf 125355399856260) (lf 1026926280639512634) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 108862389141536) (lf 7449747535) (lf 7449747535)) (lf 2056381) (lf 105558753935371))))) (node (node (node (node (node (lf 286725) (lf 125357211574336) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 112162668970042) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 91270471270436) (lf 7449731143) (lf 7449731143)) (lf 1153058959936684220)) (node (node (lf 1187979) (lf 11543412760) (lf 1187979) (lf 1187979)) (node (lf 105564995960976) (lf 126457528238166) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287234073) (lf 130855843250256) (lf 53332287234073) (lf 53332287234073)) (lf 3522869)) (node (node (lf 18143619768341) (lf 11544002588) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691421881) (lf 16845684774) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709890961569) (lf 972878684648833046) (lf 123709890961569) (lf 123709890961569)) (lf 3375481)) (node (node (lf 6375596059) (lf 119858310889556) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 1130517868430622782) (lf 44535120453701) (lf 44535120453701)) (node (lf 909415) (lf 8191246185913173721150) (lf 909415) (lf 909415)) (lf 85767544340491))) (node (node (node (lf 1597579) (lf 5772050443) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 15302344762) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573325) (lf 118758396592166) (lf 123709085573325) (lf 123709085573325)) (lf 3285391)) (node (node (lf 2214731789) (lf 105558753935384) (lf 2214731789) (lf 2214731789)) (node (lf 1573049) (lf 704596) (lf 1573049) (lf 1573049)) (node (lf 1558295504352788506) (lf 7969687071156861091852) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3547567)) (node (node (lf 102814874558611) (lf 900805693018800156) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933595545760) (lf 16846274670) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789635) (lf 999900283084193824) (lf 15369789635) (lf 15369789635)) (lf 3539327)) (node (node (lf 35736342732825) (lf 15436447846) (lf 35736342732825) (lf 35736342732825)) (node (lf 119311039013063) (lf 118756651761676) (lf 119311039013063) (lf 119311039013063)) (lf 7047094321) (lf 11543863380))) (node (node (node (lf 13221798021) (lf 126452897726550) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580074636) (lf 112163608494152) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 127555160834096) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 10134659219) (lf 15302492184) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 1117012562409111638) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 7969687075554907602964) (lf 53332690034775) (lf 53332690034775)) (lf 3244369)) (node (node (lf 10477894764999764770828) (lf 8265123215508996046876) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161600707) (lf 1130496975293464602) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 8781695105466144456742) (lf 57731273252903) (lf 57731273252903)) (lf 105562444922904)) (node (node (lf 1008911880453079196) (lf 126457528238132) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1486237360290619402) (lf 127553281785876) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1728691) (lf 109960223064116))) (node (node (node (lf 1155085) (lf 15435874315) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 127556100358206) (lf 48934106603593) (lf 48934106603593)) (lf 3293467)) (node (node (lf 46732801122309) (lf 125358956036120) (lf 46732801122309) (lf 46732801122309)) (node (lf 532543) (lf 136354072559706) (lf 532543) (lf 532543)) (node (lf 53332690018337) (lf 8191246162823429537812) (lf 53332690018337) (lf 53332690018337)) (lf 3342687)) (node (node (lf 121506840682637) (lf 981886984891613242) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026930679425286276) (lf 1130534359494672422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274569) (lf 1071961177267748926) (lf 7047274569) (lf 7047274569)) (lf 126452897726488)) (node (node (lf 15235080355) (lf 14630469684) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301325) (lf 87971265249306) (lf 121510062301325) (lf 121510062301325)) (lf 141303956054201) (lf 102263910203450)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163608911944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 125356808503354) (lf 3288653861) (lf 3288653861)) (node (lf 14966989007) (lf 108862657576996) (lf 14966989007) (lf 14966989007)) (lf 25636356158)) (node (node (lf 1695889) (lf 15302230040) (lf 1695889) (lf 1695889)) (node (lf 483379) (lf 14631403610) (lf 483379) (lf 483379)) (node (lf 136354476007624) (lf 127558247841886) (lf 136354476007624) (lf 136354476007624)) (lf 3359035)) (node (node (lf 1261025489527685140) (lf 1035913683047710748) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 141300197744825) (lf 2056376) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441441) (lf 7969930271034297679894) (lf 141302345441441) (lf 141302345441441)) (lf 3473785)) (node (node (lf 10805829787) (lf 15302230102) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874311) (lf 1130534361910591562) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407076245678) (lf 7969930297422576746566) (lf 131407076245678) (lf 131407076245678)) (lf 85771235803164))) (node (node (node (lf 7158066364012550996100) (lf 123154631229524) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 13691781184) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085524113) (lf 12349423658) (lf 123709085524113) (lf 123709085524113)) (lf 3449251)) (node (node (lf 5436088337) (lf 125357210992664) (lf 5436088337) (lf 5436088337)) (node (lf 16644571321) (lf 14630469716) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029675210) (lf 7305631306099873546252) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211591)) (node (node (lf 120409073868947) (lf 1035940074951065628) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1130485979774369812) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 891813892429758502) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 9060401163)) (node (node (lf 53330676293657) (lf 12482723892) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107132035269) (lf 87970862596116) (lf 128107132035269) (lf 128107132035269)) (lf 203416228479026) (lf 119858310889483))) (node (node (node (lf 581639) (lf 1008926169741606923) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1117004871196672072) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 13289062470) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227925)) (node (node (lf 12013723795) (lf 119852807913496) (lf 12013723795) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 126459138850902) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690001951) (lf 7010483405318030360596) (lf 53332690001951) (lf 53332690001951)) (lf 3490133)) (node (node (lf 1279039888305586188) (lf 9150566931048665137180) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8338874188302428700867) (lf 1130514567479771162) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 999900284157935664) (lf 131407277777095) (lf 131407277777095)) (lf 13691346968)) (node (node (lf 1335331) (lf 15301509172) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 90170020102166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130791) (lf 9328820276))) (node (node (node (lf 95118293082253) (lf 94568469200920) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 9150593976835685220424) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 122058944790596) (lf 66526963769431) (lf 66526963769431)) (lf 3490077)) (node (node (lf 10470203538) (lf 1035951066443415576) (lf 10470203538) (lf 10470203538)) (node (lf 864796144299262110) (lf 15436906598) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457315872) (lf 828750302432985110) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490145)) (node (node (lf 8117288054694580748428) (lf 112163072344128) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834058006599) (lf 1130514568553513002) (lf 47834058006599) (lf 47834058006599)) (node (lf 991337) (lf 999907981276201030) (lf 991337) (lf 991337)) (lf 136347495104523)) (node (node (lf 1351717) (lf 15435874356) (lf 1351717) (lf 1351717)) (node (lf 990906280989769868) (lf 118757591285786) (lf 990906280989769868) (lf 990906280989769868)) (lf 9445854497302812229816) (lf 1008908580441292858)))) (node (node (node (node (lf 1335429) (lf 125357748445256) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 125356808519738) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 127554355527716) (lf 16040714443) (lf 16040714443)) (lf 141303889002688)) (node (node (lf 1302663) (lf 5771788312) (lf 1302663) (lf 1302663)) (node (lf 169328347856932) (lf 126459139686502) (lf 169328347856932) (lf 169328347856932)) (node (lf 136354476007624) (lf 6272559594774731063308) (lf 136354476007624) (lf 136354476007624)) (lf 3522875)) (node (node (lf 1269787) (lf 8043618171436002656284) (lf 1269787) (lf 1269787)) (node (lf 106115557171361) (lf 16443293766) (lf 106115557171361) (lf 106115557171361)) (node (lf 9445746397716005191840) (lf 6125039693076896153626) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3219847)) (node (node (lf 10671579287) (lf 1035947772606201946) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745221) (lf 82472767504396) (lf 57730333745221) (lf 57730333745221)) (node (lf 909417) (lf 8781695123058330501190) (lf 909417) (lf 909417)) (lf 125354794778635))) (node (node (node (lf 2483200005) (lf 136348502523988) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 12885606464) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322190992) (lf 130853293113386) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178765)) (node (node (lf 11879456909) (lf 109956800512024) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629418) (lf 126459138850900) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956382669815962) (lf 5903633724897170210836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490121)) (node (node (lf 8043618171440365453450) (lf 125354795237404) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 1130494776001740822) (lf 5033746499) (lf 5033746499)) (node (lf 1099005867797004484) (lf 1071957877524906022) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 11542921227)) (node (node (lf 106113677910173) (lf 1035933474257109044) (lf 106113677910173) (lf 106113677910173)) (node (lf 972891882211819716) (lf 12349243412) (lf 972891882211819716) (lf 972891882211819716)) (lf 2056439) (lf 15302230027))) (node (node (node (lf 106507) (lf 1035951068658057312) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1035937872303784008) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 14899675230) (lf 52232775720983) (lf 52232775720983)) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 688152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 1026943874973302874) (lf 12685107357) (lf 12685107357)) (node (lf 123160269373646) (lf 7969741118750436147220) (lf 123160269373646) (lf 123160269373646)) (lf 3424599)) (node (node (lf 121506840682651) (lf 15302098972) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907571876035) (lf 1130500274231050272) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394310) (lf 7969930285327948841008) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9060401176)) (node (node (lf 3422871587) (lf 119852807929908) (lf 3422871587) (lf 3422871587)) (node (lf 981897982089117834) (lf 12349259798) (lf 981897982089117834) (lf 981897982089117834)) (lf 25233924200) (lf 119852807651339))) (node (node (node (lf 112711552835717) (lf 981870486713761816) (lf 112711552835717) (lf 112711552835717)) (node (lf 532529) (lf 119860458373204) (lf 532529) (lf 532529)) (node (lf 66526426882073) (lf 122059079008326) (lf 66526426882073) (lf 66526426882073)) (lf 3244321)) (node (node (lf 1237015) (lf 15435874328) (lf 1237015) (lf 1237015)) (node (lf 105565935485086) (lf 16845471756) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025212121) (lf 7305658333195195957270) (lf 123710025212121) (lf 123710025212121)) (lf 3424615)) (node (node (lf 8117414157133615890572) (lf 12886310976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821735768226848774) (lf 138001058758704) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659657) (lf 999913478834339920) (lf 128108608659657) (lf 128108608659657)) (lf 85771235524636)) (node (node (lf 94569074278532) (lf 864793388808405050) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 12349341728) (lf 5436465227) (lf 5436465227)) (lf 2056379) (lf 12483387450)))) (node (node (node (node (lf 1335431) (lf 13690912779) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 1026940574290886714) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297862) (lf 104464745218086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3219847)) (node (node (lf 1695903) (lf 426008) (lf 1695903) (lf 1695903)) (node (lf 4228177943) (lf 119852807929940) (lf 4228177943) (lf 4228177943)) (node (lf 50033349713947) (lf 6125012663782550487052) (lf 50033349713947) (lf 50033349713947)) (lf 3440961)) (node (node (lf 85231410240267290920763402) (lf 8043645193033766928412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197695649) (lf 16443441240) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859683) (lf 855785095008075808) (lf 1859683) (lf 1859683)) (lf 3408255)) (node (node (lf 14966579351) (lf 1035951071141085280) (lf 14966579351) (lf 14966579351)) (node (lf 12101532535098593321028) (lf 96766418878476) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7449944113) (lf 8781695132953935151192) (lf 7449944113) (lf 7449944113)) (lf 102266124582923))) (node (node (node (lf 11074117765) (lf 123154362794070) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123812) (lf 1026943873228472384) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107603027) (lf 108863462883376) (lf 6107603027) (lf 6107603027)) (lf 3326221)) (node (node (lf 14027202705) (lf 13690896408) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559963) (lf 1008926169741606998) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305037) (lf 8191029990041315360788) (lf 15101305037) (lf 15101305037)) (lf 3293515)) (node (node (lf 18143888236557) (lf 981870486714236956) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1130525562327777302) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867796758692) (lf 8191327237512327004198) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 102263641554968)) (node (node (lf 123705863938193) (lf 1035937872303685684) (lf 123705863938193) (lf 123705863938193)) (node (lf 1044953874766045380) (lf 111060607123476) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 2056419) (lf 102263909990452))) (node (node (node (lf 1155211) (lf 1117015860944044043) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 1008916274136924232) (lf 11879702695) (lf 11879702695)) (node (lf 12617996333166656897094) (lf 108864402407486) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3162395)) (node (node (lf 29139004497941) (lf 15301525528) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 1035953273251348570) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 1044936278552674324) (lf 123160269275294) (lf 123160269275294)) (lf 3440987)) (node (node (lf 88521223348365) (lf 119858310889524) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 1130500274633703462) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 891817192172601406) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 123154362794008)) (node (node (lf 12013838499) (lf 704564) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849541) (lf 114359276273686) (lf 121509793849541) (lf 121509793849541)) (lf 136905775456441) (lf 136348502523956))) (node (node (node (lf 7527046280383705464964) (lf 10469212184) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 136353133035604) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 127556905664586) (lf 66526426865737) (lf 66526426865737)) (lf 3375413)) (node (node (lf 86871553228934) (lf 94568469659676) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926223028272) (lf 16845553686) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179297) (lf 8781442895090918227990) (lf 123710025179297) (lf 123710025179297)) (lf 3359091)) (node (node (lf 4228128799) (lf 13691617366) (lf 4228128799) (lf 4228128799)) (node (lf 1035937878814244998) (lf 1130514568956166192) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108541542600) (lf 1044957171689521246) (lf 128108541542600) (lf 128108541542600)) (lf 900805692213133323)) (node (node (lf 125355869642884) (lf 8486367067296275890234) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 114359947362336) (lf 5302214727) (lf 5302214727)) (lf 2105565) (lf 105562445086784))))) (node (node (node (node (node (lf 548871) (lf 1035933476472012864) (lf 548871) (lf 548871)) (node (lf 126455045701766) (lf 13691732026) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449862223) (lf 96768029491236) (lf 7449862223) (lf 7449862223)) (lf 7449862207)) (node (node (lf 1187975) (lf 11543429144) (lf 1187975) (lf 1187975)) (node (lf 105564995944592) (lf 1671254) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769369) (lf 122060286967896) (lf 66526963769369) (lf 66526963769369)) (lf 3359031)) (node (node (lf 48929945346069) (lf 900805692213329948) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691421857) (lf 16845717546) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709890896033) (lf 999900282413105174) (lf 123709890896033) (lf 123709890896033)) (lf 3408249)) (node (node (lf 4228112407) (lf 15302230100) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 1130525565012131902) (lf 48933166964805) (lf 48933166964805)) (node (lf 909359) (lf 8560262132181328658494) (lf 909359) (lf 909359)) (lf 85771235786780))) (node (node (node (lf 1335443) (lf 9328836692) (lf 1335443) (lf 1335443)) (node (lf 837765199746654346) (lf 126456320278586) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085573321) (lf 122056931524646) (lf 123709085573321) (lf 123709085573321)) (lf 3326211)) (node (node (lf 3288473613) (lf 105558888153112) (lf 3288473613) (lf 3288473613)) (node (lf 16644571321) (lf 136347495612500) (lf 16644571321) (lf 16644571321)) (node (lf 12765570287405265141786) (lf 6125039685380314759180) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178821)) (node (node (lf 120407060603027) (lf 109961632350236) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595480224) (lf 1130496974353940492) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789603) (lf 7305703376888051138596) (lf 15369789603) (lf 15369789603)) (lf 9059893259)) (node (node (lf 53328528777241) (lf 102260353220660) (lf 53328528777241) (lf 53328528777241)) (node (lf 128107132035271) (lf 127552744914956) (lf 128107132035271) (lf 128107132035271)) (lf 1657385142991847472) (lf 11543830614))) (node (node (node (lf 1105927) (lf 126453166162006) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 112163608510536) (lf 3288719403) (lf 3288719403)) (node (lf 119860928987282) (lf 130853695766576) (lf 119860928987282) (lf 119860928987282)) (lf 3293455)) (node (node (lf 10403094675) (lf 126457528238104) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 125359358738518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510338139) (lf 6125039689778361270292) (lf 6510338139) (lf 6510338139)) (lf 3375445)) (node (node (lf 1279039888305635348) (lf 1026940572277620764) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235342531) (lf 1130500273828397082) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 855785096081817648) (lf 61029808136231) (lf 61029808136231)) (lf 109960223064088)) (node (node (lf 8265006124671624773776) (lf 1671220) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 113813212455107) (lf 130851816718356) (lf 113813212455107) (lf 113813212455107)) (lf 9224480056518695862450) (lf 13691346996))) (node (node (node (lf 9887580933094851559428) (lf 15436177510) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 9150566955237920948296) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 108864805060676) (lf 66526426882133) (lf 66526426882133)) (lf 3375389)) (node (node (lf 83418980732527781374738436) (lf 14630469656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516155) (lf 1035953273654001760) (lf 516155) (lf 516155)) (node (lf 53332689952801) (lf 7969930269934786052116) (lf 53332689952801) (lf 53332689952801)) (lf 3375457)) (node (node (lf 103914386137229) (lf 125356809224250) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026932878448541828) (lf 1130500274902138922) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 860263) (lf 999906881764573252) (lf 860263) (lf 860263)) (lf 126453166161944)) (node (node (lf 12013887651) (lf 1117012562409111604) (lf 12013887651) (lf 12013887651)) (node (lf 121509793800333) (lf 91269800181786) (lf 121509793800333) (lf 121509793800333)) (lf 136904835801273) (lf 102263641784378)))) (node (node (node (node (lf 1106053) (lf 109960223162440) (lf 1106053) (lf 1106053)) (node (lf 7046750245) (lf 12482936890) (lf 7046750245) (lf 7046750245)) (node (lf 16040730831) (lf 114360215797796) (lf 16040730831) (lf 16040730831)) (lf 17249018081)) (node (node (lf 1302667) (lf 126455380754456) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 1117012568046501978) (lf 12550824099) (lf 12550824099)) (node (lf 15034163400) (lf 130857453863016) (lf 15034163400) (lf 15034163400)) (lf 3391803)) (node (node (lf 10330573015638421454868) (lf 10469408796) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691323553) (lf 16845881406) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345375905) (lf 8560226081394077073430) (lf 141302345375905) (lf 141302345375905)) (lf 3506553)) (node (node (lf 10805829783) (lf 126455380754518) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745223) (lf 1130525566756962392) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040706222) (lf 8781623065464292442182) (lf 16040706222) (lf 16040706222)) (lf 981870486713761803))) (node (node (node (lf 1409392645) (lf 15301926996) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 105558888316992) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322191048) (lf 108863060230186) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3482023)) (node (node (lf 5436219409) (lf 1035933474257109016) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 1117012562409111636) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029675162) (lf 7969714092754625363980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227975)) (node (node (lf 6862900449933387776138) (lf 13691486236) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4765294659) (lf 1130488178797658132) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425541) (lf 972878685722574886) (lf 128108474425541) (lf 128108474425541)) (lf 85770966892568)) (node (node (lf 87045020344130017658339344) (lf 105558753935412) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128107668906181) (lf 90169885884436) (lf 128107668906181) (lf 128107668906181)) (lf 2023669) (lf 119858311290970))) (node (node (node (lf 1237127) (lf 14630469643) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 109956934828104) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 13557497930) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3211543)) (node (node (lf 14161207443) (lf 123151745450008) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 1867862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338127) (lf 7305631310497920057364) (lf 6510338127) (lf 6510338127)) (lf 3539285)) (node (node (lf 88521223397525) (lf 1026943870812553244) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 1130525562596212762) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1044936280431722544) (lf 131407277777063) (lf 131407277777063)) (lf 9060384792)) (node (node (lf 2617548835) (lf 126450682986548) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 91269531746326) (lf 927853687049044106) (lf 927853687049044106)) (lf 16645021926) (lf 9060401204))) (node (node (node (lf 112710479126669) (lf 864776894657298456) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 15302459464) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 127556503011396) (lf 53332287348761) (lf 53332287348761)) (lf 3522845)) (node (node (lf 10000416900) (lf 15033171992) (lf 10000416900) (lf 10000416900)) (node (lf 105565935583406) (lf 1117019166726881382) (lf 105565935583406) (lf 105565935583406)) (node (lf 1585320401457250336) (lf 7969714098252183502870) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 105564659695680) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687899719) (lf 1130517867088445482) (lf 56630687899719) (lf 56630687899719)) (node (lf 860233) (lf 1044943977549987910) (lf 860233) (lf 860233)) (lf 94568469200907)) (node (node (lf 3557072931) (lf 16643981364) (lf 3557072931) (lf 3557072931)) (node (lf 990904631520952460) (lf 90170691190816) (lf 990904631520952460) (lf 990904631520952460)) (lf 9187586568371679461560) (lf 12482723847)))) (node (node (node (node (lf 1597573) (lf 1035937874518523976) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 1035930175722405946) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972615) (lf 130852890460196) (lf 14966972615) (lf 14966972615)) (lf 3162371)) (node (node (lf 1433735) (lf 119852807651352) (lf 1433735) (lf 1433735)) (node (lf 169328347856916) (lf 1867980) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354476007624) (lf 7305577262904345001996) (lf 136354476007624) (lf 136354476007624)) (lf 3350935)) (node (node (lf 50031738724379) (lf 102265050841116) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557105825) (lf 16845946950) (lf 106115557105825) (lf 106115557105825)) (node (lf 9445746397716005126304) (lf 6272613645666841002010) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3416479)) (node (node (lf 12819095707) (lf 14631141466) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 84671790792716) (lf 57730333810761) (lf 57730333810761)) (node (lf 909393) (lf 8560262142076933308496) (lf 909393) (lf 909393)) (lf 10469212171))) (node (node (node (lf 4630683653) (lf 136347495596043) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 1026940574693539904) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 12349472816) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195149)) (node (node (lf 14026940557) (lf 109956934729752) (lf 14026940557) (lf 14026940557)) (node (lf 1414164371814629402) (lf 1867860) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305051) (lf 6124994653782087483412) (lf 15101305051) (lf 15101305051)) (lf 3162443)) (node (node (lf 8043618172539877081226) (lf 1035913683047972892) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5570617411) (lf 1130496975025029142) (lf 5570617411) (lf 5570617411)) (node (lf 1099005867797004452) (lf 7969849215037097885734) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 11543863320)) (node (node (lf 123705863954589) (lf 12885426228) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044949476249747652) (lf 104463537258516) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2023651) (lf 1409163))) (node (node (node (lf 221195) (lf 15033491552) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 13422461000) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 15570763880) (lf 48934106488855) (lf 48934106488855)) (lf 3408153)) (node (node (lf 1220629) (lf 136347495596056) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 8486511200076538052698) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 8560036929110215540756) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490135)) (node (node (lf 86322065875085) (lf 126454307012636) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 1130507970812559392) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 8560262124484747264048) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 5771558923)) (node (node (lf 6644097059) (lf 123151745466420) (lf 6644097059) (lf 6644097059)) (node (lf 114912724082885) (lf 107762206408726) (lf 114912724082885) (lf 114912724082885)) (lf 25233924184) (lf 126452897726516))) (node (node (node (lf 112711552966797) (lf 1008892084880637976) (lf 112711552966797) (lf 112711552966797)) (node (lf 401425) (lf 15302492244) (lf 401425) (lf 401425)) (node (lf 53332287332425) (lf 127556637229126) (lf 53332287332425) (lf 53332287332425)) (lf 3277089)) (node (node (lf 2080579607) (lf 16643981336) (lf 2080579607) (lf 2080579607)) (node (lf 105015844126878) (lf 16442884116) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025212113) (lf 7674593214670058078230) (lf 123710025212113) (lf 123710025212113)) (lf 3285391)) (node (node (lf 1302559) (lf 109962706190408) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1130507971886301232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 1071971072872398928) (lf 136904835915977) (lf 136904835915977)) (lf 837755301926486044)) (node (node (lf 125355869642914) (lf 8043645209526441345082) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 104464342564896) (lf 5436465223) (lf 5436465223)) (lf 2105595) (lf 900825487650652224)))) (node (node (node (node (lf 1597575) (lf 13691347030) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 119859250413626) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 107763280150566) (lf 1712209) (lf 1712209)) (lf 3227907)) (node (node (lf 1695919) (lf 136347495333912) (lf 1695919) (lf 1695919)) (node (lf 170428463464486) (lf 123151745466452) (lf 170428463464486) (lf 170428463464486)) (node (lf 1558297154224275530) (lf 6272586616372495335436) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473729)) (node (node (lf 85232590831888008332066826) (lf 1026926278626246684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197630113) (lf 16846094424) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913024067) (lf 882806692772347936) (lf 6913024067) (lf 6913024067)) (lf 3441023)) (node (node (lf 14966841503) (lf 15033794656) (lf 14966841503) (lf 14966841503)) (node (lf 114912455614661) (lf 12349177868) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449747505) (lf 8781695136252470034526) (lf 7449747505) (lf 7449747505)) (lf 102266125246522))) (node (node (node (lf 13221601413) (lf 123151745466379) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 8486511185782886891584) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933443) (lf 114361021104176) (lf 5704933443) (lf 5704933443)) (lf 3162383)) (node (node (lf 1543675923) (lf 13690912792) (lf 1543675923) (lf 1543675923)) (node (lf 103916399583387) (lf 125358956036182) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 6125012668180596998164) (lf 15101304989) (lf 15101304989)) (lf 3342667)) (node (node (lf 15944730714125) (lf 1008892084881113116) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1130534358420930582) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 8781623047872106397734) (lf 1892455) (lf 1892455)) (lf 102258473893899)) (node (node (lf 123708011454621) (lf 13422362676) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 114359142055956) (lf 1663051) (lf 1663051)) (lf 2056403) (lf 105562176487476))) (node (node (node (lf 1269899) (lf 126459139121254) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 13422477384) (lf 12819243183) (lf 12819243183)) (node (lf 12617996333166656897046) (lf 114361960628286) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3195163)) (node (node (lf 46731190542357) (lf 126450683002904) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592315) (lf 15302606938) (lf 4362592315) (lf 4362592315)) (node (lf 122610177917086) (lf 1071957876316946452) (lf 122610177917086) (lf 122610177917086)) (lf 3539291)) (node (node (lf 103914654638229) (lf 15302230068) (lf 103914654638229) (lf 103914654638229)) (node (lf 125907840311429) (lf 138001058676774) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 936853188446388286) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 123151744958475)) (node (node (lf 15235063971) (lf 1008926169741606964) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 118757322850326) (lf 112713566560397) (lf 112713566560397)) (lf 136905775325369) (lf 136347495333899))) (node (node (node (lf 7527046286980976582794) (lf 1116978477548142616) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 119860458373206) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972287513) (lf 118761215164496) (lf 48933972287513) (lf 48933972287513)) (lf 3391797)) (node (node (lf 86871553228934) (lf 981879287236476956) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926223028256) (lf 16845586458) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 855785094336987158) (lf 123710025113761) (lf 123710025113761)) (lf 3391859)) (node (node (lf 6375612447) (lf 126457528811622) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177416278150) (lf 1130517867491098672) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136355080093896) (lf 1071978769453793374) (lf 136355080093896) (lf 136355080093896)) (lf 112160655245323)) (node (node (lf 385063) (lf 105565599039546) (lf 385063) (lf 385063)) (node (lf 6375989323) (lf 118757993938976) (lf 6375989323) (lf 6375989323)) (lf 2105533) (lf 105562176667712))))) (node (node (node (node (node (lf 286739) (lf 12885426187) (lf 286739) (lf 286739)) (node (lf 126455515504774) (lf 102260353433658) (lf 126455515504774) (lf 126455515504774)) (node (lf 14027448523) (lf 12349374500) (lf 14027448523) (lf 14027448523)) (lf 25636487262)) (node (node (lf 1302673) (lf 119858310889496) (lf 1302673) (lf 1302673)) (node (lf 434227) (lf 125358956970074) (lf 434227) (lf 434227)) (node (lf 66526426767385) (lf 127557845188696) (lf 66526426767385) (lf 66526426767385)) (lf 3408183)) (node (node (lf 48930482233367) (lf 981870486713958428) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691389105) (lf 16845766704) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441489) (lf 1044936278686892054) (lf 141302345441489) (lf 141302345441489)) (lf 3424633)) (node (node (lf 6375596055) (lf 126455380754516) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 1130534361105285182) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040902862) (lf 8191264204709729747014) (lf 16040902862) (lf 16040902862)) (lf 85770967367708))) (node (node (node (lf 1597587) (lf 119852807913483) (lf 1597587) (lf 1597587)) (node (lf 837764100167843978) (lf 900825484228100160) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085556937) (lf 127554489745446) (lf 123709085556937) (lf 123709085556937)) (lf 3350935)) (node (node (lf 5435957261) (lf 981890277923356696) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 125358956036180) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 6272613637970259607564) (lf 122610245001371) (lf 122610245001371)) (lf 3195205)) (node (node (lf 120409073885339) (lf 112160655704092) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602264933327044768) (lf 1130500272888872972) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007363) (lf 828759099599880230) (lf 15504007363) (lf 15504007363)) (lf 9060122635)) (node (node (lf 53330676293661) (lf 981886979388424244) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107668906183) (lf 82473304375316) (lf 128107668906183) (lf 128107668906183)) (lf 811059) (lf 11543429131))) (node (node (node (lf 188423) (lf 704523) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1035940077903855688) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 12752191550) (lf 48933972254741) (lf 48933972254741)) (lf 3326223)) (node (node (lf 14161191059) (lf 1671192) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 1035951066443415638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001999) (lf 6272613642368306118676) (lf 53332690001999) (lf 53332690001999)) (lf 3391829)) (node (node (lf 1279039888305635340) (lf 8486484144393913319452) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161633475) (lf 138001058578458) (lf 14161633475) (lf 14161633475)) (node (lf 13208364209916567371814) (lf 891813893100847152) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 13691314200)) (node (node (lf 1008911880453079184) (lf 136353133035572) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 120410416455883) (lf 84672461881366) (lf 120410416455883) (lf 120410416455883)) (lf 2040053) (lf 9060384820))) (node (node (node (lf 9887580933094851559428) (lf 16643981323) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819226791) (lf 8486511190180933402696) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603545) (lf 114362363281476) (lf 48934106603545) (lf 48934106603545)) (lf 3391773)) (node (node (lf 85771907383428) (lf 1117012562409111576) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405487) (lf 15302656096) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287299617) (lf 8191327227616722354196) (lf 53332287299617) (lf 53332287299617)) (lf 3408225)) (node (node (lf 121506572181645) (lf 12483657786) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878649892996) (lf 1130507971483648042) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047274569) (lf 1071964475802632260) (lf 7047274569) (lf 7047274569)) (lf 1105944)) (node (node (lf 15235113123) (lf 15033172020) (lf 15235113123) (lf 15235113123)) (node (lf 990906280989769924) (lf 12349292570) (lf 990906280989769924) (lf 990906280989769924)) (lf 9445854497302812360920) (lf 102263910219834)))) (node (node (node (node (lf 1138821) (lf 109960223178824) (lf 1138821) (lf 1138821)) (node (lf 7046832167) (lf 981886979388653626) (lf 7046832167) (lf 7046832167)) (node (lf 13893198023) (lf 118758262374436) (lf 13893198023) (lf 13893198023)) (lf 17249018049)) (node (node (lf 1433739) (lf 1409048) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 125359359623264) (lf 12550824083) (lf 12550824083)) (node (lf 16644833497) (lf 5534689831825006821388) (lf 16644833497) (lf 16644833497)) (lf 3440955)) (node (node (lf 1261056275853262868) (lf 1116978477548339228) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 141300197744801) (lf 16443277380) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746397716005191888) (lf 8191327228716233981974) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3539321)) (node (node (lf 12819112095) (lf 1409110) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852101) (lf 1130534363252768862) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407076245678) (lf 8560289158177139441734) (lf 131407076245678) (lf 131407076245678)) (lf 1008892087498440732))) (node (node (node (lf 2483134469) (lf 126452897726548) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 12885590080) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 118758665027626) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3514795)) (node (node (lf 10035389090458612408332) (lf 12885426200) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1531963) (lf 15033172052) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1071957875780075532) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342663)) (node (node (lf 8043492070650799079562) (lf 85767679016988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 1130488178931875862) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 999900283486847014) (lf 128108474425509) (lf 128108474425509)) (lf 85763786211339)) (node (node (lf 87046200935750735069642768) (lf 981890277923356724) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128107668971721) (lf 91269397528596) (lf 128107668971721) (lf 128107668971721)) (lf 2056437) (lf 123156846141536))) (node (node (node (lf 1368199) (lf 1117012562409111563) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 981894675970031688) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 13960151120) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227927)) (node (node (lf 12013756563) (lf 15301509144) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 15435874390) (lf 12953559227) (lf 12953559227)) (node (lf 6376087639) (lf 7969714097152671875092) (lf 6376087639) (lf 6376087639)) (lf 3359063)) (node (node (lf 88521223397517) (lf 8486511165991677591580) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953868501719538221060) (lf 1130534358689366042) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805324288199) (lf 1071957878195994672) (lf 135805324288199) (lf 135805324288199)) (lf 5637341195)) (node (node (lf 2885984291) (lf 688180) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300426) (lf 93468555034646) (lf 981897982156300426) (lf 981897982156300426)) (lf 2039929) (lf 5771788299))) (node (node (node (lf 112711552868493) (lf 900805692213133336) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477615) (lf 126457259802696) (lf 4362477615) (lf 4362477615)) (node (lf 66526426882121) (lf 114362497499206) (lf 66526426882121) (lf 66526426882121)) (lf 3178785)) (node (node (lf 85771907383428) (lf 1117015860944044056) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935583390) (lf 16644866168) (lf 105565935583390) (lf 105565935583390)) (node (lf 12986944728738332016672) (lf 8191075027137100775446) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3539297)) (node (node (lf 8117414157133615939724) (lf 125357211877440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98530627489893313900199942) (lf 1130525563669954602) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032777) (lf 1071965575314260038) (lf 8121032777) (lf 8121032777)) (lf 85770967089180)) (node (node (lf 125905692565667) (lf 7379562422871689527354) (lf 125905692565667) (lf 125905692565667)) (node (lf 990906280989720716) (lf 91270202834976) (lf 990906280989720716) (lf 990906280989720716)) (lf 9445854496202495295672) (lf 12483354682)))) (node (node (node (node (lf 1138823) (lf 1117002667811340360) (lf 1138823) (lf 1138823)) (node (lf 1342097980609806346) (lf 12482953274) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16040714439) (lf 96768163708966) (lf 16040714439) (lf 16040714439)) (lf 3187075)) (node (node (lf 1695879) (lf 15301247000) (lf 1695879) (lf 1695879)) (node (lf 169328347742228) (lf 136354744336504) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794139) (lf 7969660049559096819724) (lf 1794139) (lf 1794139)) (lf 3375425)) (node (node (lf 50031738740763) (lf 864776895999770652) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288670369) (lf 16845979722) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397715736690848) (lf 7305631313796454940698) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3359103)) (node (node (lf 14966579355) (lf 1117012565899018330) (lf 14966579355) (lf 14966579355)) (node (lf 12101532535098123534404) (lf 87970325725196) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 909361) (lf 8781623070961850581072) (lf 909361) (lf 909361)) (lf 11543150603))) (node (node (node (lf 4630814725) (lf 119855827861590) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 119859653066816) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229187940496) (lf 104465416306736) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260685)) (node (node (lf 11879587985) (lf 1008916274136809496) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814563866) (lf 15435874388) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853197) (lf 6272568606372032331796) (lf 14832853197) (lf 14832853197)) (lf 3195211)) (node (node (lf 1286173) (lf 10469670940) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 1130500273559961622) (lf 6644359235) (lf 6644359235)) (node (lf 9003056068993060733092) (lf 8191246172719034187814) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 9060122648)) (node (node (lf 123708011454623) (lf 112163608395828) (lf 123708011454623) (lf 123708011454623)) (node (lf 1044953874296258756) (lf 107762072190996) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 2023635) (lf 136350985674872))) (node (node (node (lf 352267) (lf 15033171979) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1117002666804412488) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470487) (lf 15973417070) (lf 52232641470487) (lf 52232641470487)) (lf 3490073)) (node (node (lf 29139004465171) (lf 119852807929880) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953559197) (lf 123159932829786) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373598) (lf 855785094202769428) (lf 123160269373598) (lf 123160269373598)) (lf 3359067)) (node (node (lf 103914386186381) (lf 109962706092084) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907840344261) (lf 1130525562998865952) (lf 125907840344261) (lf 125907840344261)) (node (lf 8781695141208057757862) (lf 8781623053369664536624) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 119855827861528)) (node (node (lf 11208532131) (lf 15301525556) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301387) (lf 108861718052886) (lf 121510062301387) (lf 121510062301387)) (lf 141303956300009) (lf 1105972))) (node (node (node (lf 6346382602072256233604) (lf 125354794778648) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477585) (lf 126457528238164) (lf 4362477585) (lf 4362477585)) (node (lf 66526963769429) (lf 130855172161606) (lf 66526963769429) (lf 66526963769429)) (lf 3195179)) (node (node (lf 5838675991) (lf 94568469397532) (lf 5838675991) (lf 5838675991)) (node (lf 1581121) (lf 16845537300) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 7969741119849947774998) (lf 123710025179345) (lf 123710025179345)) (lf 3457393)) (node (node (lf 2214846491) (lf 1035937877001551944) (lf 2214846491) (lf 2214846491)) (node (lf 927851487757353094) (lf 1130511270421233712) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136904835899593) (lf 999917876880851032) (lf 136904835899593) (lf 136904835899593)) (lf 864776894657298443)) (node (node (lf 1026915284114751620) (lf 8265006138411358617658) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 107762877497376) (lf 6376005711) (lf 6376005711)) (lf 2056413) (lf 105562176651328)))) (node (node (node (node (lf 1204363) (lf 1671179) (lf 1204363) (lf 1204363)) (node (lf 102816082649251) (lf 9150566947541339553850) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223433) (lf 108862791794726) (lf 6510223433) (lf 6510223433)) (lf 3252619)) (node (node (lf 7600842271574581133446) (lf 1008908577555300376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 170428463464470) (lf 15301525588) (lf 170428463464470) (lf 170428463464470)) (node (lf 1558297154224275482) (lf 7305604284502109274124) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506497)) (node (node (lf 87421711769747) (lf 8486367050803601473564) (lf 87421711769747) (lf 87421711769747)) (node (lf 7121298999747529801888) (lf 16846143582) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6913024035) (lf 891813892027105312) (lf 6913024035) (lf 6913024035)) (lf 3473791)) (node (node (lf 8191210140627843104918) (lf 126459139424358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119310502125765) (lf 108861046964236) (lf 119310502125765) (lf 119310502125765)) (lf 860241) (lf 105564659515403))) (node (node (node (lf 11074183301) (lf 123154631229526) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580123788) (lf 15302393920) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107619411) (lf 118759067680816) (lf 6107619411) (lf 6107619411)) (lf 3211535)) (node (node (lf 1812111379) (lf 119860458373144) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 1035947767908483158) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832738461) (lf 6272586620770541846548) (lf 14832738461) (lf 14832738461)) (lf 3178833)) (node (node (lf 18143888187405) (lf 125354795253788) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 1130491477735243802) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 8560289140584953397286) (lf 61029942616135) (lf 61029942616135)) (lf 102263909990424)) (node (node (lf 864779649745649808) (lf 119860458373172) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12175256455500754599946) (lf 118757188632596) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1859795) (lf 105557411659787))) (node (node (node (lf 1400971) (lf 1867787) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 1117002666804428872) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 118760007204926) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 46732801155093) (lf 704536) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592315) (lf 1117018066544164954) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 7969849205141493235732) (lf 1843297) (lf 1843297)) (lf 3244383)) (node (node (lf 121506840682645) (lf 1409076) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026932878649893058) (lf 1130507971215212582) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 972881985465417790) (lf 1908841) (lf 1908841)) (lf 123154631229464)) (node (node (lf 11476983971) (lf 125358956036148) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301381) (lf 122055857782806) (lf 121510062301381) (lf 121510062301381)) (lf 141303956185305) (lf 864793392365174842))) (node (node (node (lf 7527046286980775231620) (lf 11543150616) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 123158993305686) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426865689) (lf 122059750096976) (lf 66526426865689) (lf 66526426865689)) (lf 3424565)) (node (node (lf 10134634630) (lf 1008900885000749084) (lf 10134634630) (lf 10134634630)) (node (lf 1441187619047604256) (lf 16845635616) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490593) (lf 891813891356016662) (lf 141302345490593) (lf 141302345490593)) (lf 3506547)) (node (node (lf 2080595991) (lf 1671340) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 1130525564072607792) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080077512) (lf 1071984267011932264) (lf 136355080077512) (lf 136355080077512)) (lf 112160656154652)) (node (node (lf 843815) (lf 9150449853951027707962) (lf 843815) (lf 843815)) (node (lf 7449731147) (lf 122056528871456) (lf 7449731147) (lf 7449731147)) (lf 2007229) (lf 105562445103168))))))
set_option maxRecDepth 524288 in
private def p22642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1c0ca82f504d62bec07a861b160d1a2e145868a9d0317c457184cf15a1239647284cf11bd1a2e15a868b0e321a5c13982fa8e0f1c2438346458c8a020273fce3b0d5139f636a86ed0e411b1e38a86c69cf70a2414a4e798be60b944fe4e778992182a73ac2890525089e02e85f3044e089401280990c6139ce0c58e368397064c0e5415580ba17c42f980c502aa04ca738c28b05ca0ad2737c26b1cdb10342c647178e321c5c3054b3f967e2c2a6dacdb515f939ae20c858c9cd3103404f4e67832a0bd2732c26b0b19398e0628e2e967f09b459f8e631ca12cfe59f8e6384d617cc714c2f504d638a2730c04d033203ea714c09b0b192d5e1448e0c967f39740ba8e2916ae2cc43188025002207cc72b4b31967e2cbc0bb8b3096af397471481750be217cc0e582f5013a2bf40c1817709ba2d5a72ec26d0c35085e10b80810c4619da72dc09b013a0bd272cc19d09b9186e591861b07fe100c729461b9646394472c80a90092092c72d8b0500ae020431f861b0cee397272fc057042d39760e880570496085a72dc5f300be098c11286a9045e395a5b4c5f116d637945b44e599c522bfa72bc20b160139560cc8101809a0402729c5f1162e379458a4e51800a2c0a706c2931c1a0ad2727c7190d1539360528e43164e2bca722c0a915fd2cfe0bc817f167d18d638986349c6300ec03b4e2d8e2619da713c1bd06512dfe0bb813b0102019c5bdc63d0e2218ca512c5f314492c9e2038b268c4f1abc04086270c8d1906320808096c302041b886410d5b1c043564b398092012c5b04b2780b617c471641fb866611641ba41cb80ba389a002cb23000a38c435481fb04ce013c2fc85f70be617c471982f50402023404d8175033a065401481cb02de0f4c59c8e4516a62d145938b7f1c9a2dea722ce4f008e3912727c5f90bee05bc2f88b2516862d445b58b6f1c9b04ec24c88fc9673023459c400584ce013c37b80049c6317e42fa85f31c62063c19482ec8c9f1c043274e4b8c9e1c043204e498b3a2c62723c05500ae2d0a721c0ad163100160028e4184ce0f0e0278200800b17e4133805b1c8208ec59185f1002600940148e2f1c62021c04d8175033a063c03b83d3026e0f0c0cc80048787009471781cb0bf2099c720823b00ae390c0238e45168a2dfc5bd80c1080a12641e18e390239198637a86609c8b2c5c12880570be20ffc4ca82170cee186c31f808101522cfc24c8b569c63099c7184e438bf2099c720823b0be60bd459cc0251c5e00a42f8809b033a06641e98b2f16722cec24c8994800b2cd45a88b6516862dbc5b580a904960154060840509320012720c5f303be08a230fc61f0cdd38fe2f9830705d938de0a78e368cbb1c4c32e46a98bf217cc11f824300be098c3544e3d84861aa60ec82288c3f1c44354461787ea012c0c180810c7a190430b861f0d7e1ab421084c306dd1ae632e86238e2618fa002c11d0cba198430d86230c7e1ae40408005077d38ee0c785f304ba0c341784e398cc21bd435c4b8b971619ba71bc5f30be204c602e81309c6b17e42fa85f305da0bd412e83289c6717cc0c7830905e138c62f982f49c5f065431841fb8be6017c0fd4e2d87b20f3a6e6c0611b9938ae12e80b30501389e2f985f11c4d07ee131822483eb07d400981fa9c5317cc18482ec9c4f032409a4b8b8e2218f25c4c5f108020ff45c48de51715389602782670def075c100462d8c5a1bda711c6091c4336942e84e1f80a20ce41bd4e1d802a00a40f946318be617c4177c05d02690bb6177809905d918a615a868b0d1a18c4314867b0e061a1c14985d3041a0a72706ce0d0d15386e0f081e30b8937d616b84bf1be938660d284ea9c2f1c1433ec7150cf938561b6845a9c27027426d4e1183560bf2342c7190d0919fe0d382fc8c5719fc17e862b0d35383e38b8e0d8e3219ea705c0f7053d382633486c98e121b2232bc0b9065118be31786569c0f11c45ee46d78e321b5a702c1bd0a31380e3158689053d380622d8dff8d8a1b3e38c86ce9bfb17cc16382c9051a088a6fdc6691bf31c2433f4df7804a009c2954df5837201b40b74df388da36be07b845c8b6316ec2d88dae9be30b5c30146e984c2088a21bc5d109d21c1c38486e8885b10b404584369bdf118c6f6c439089137ae008802706c137a60ed81d91bbd379e1638ddf00be076413182229bcb0184207834107a5378e6f18c7d071631c22f7c60d0bdd378e6ec8c81071a31ba6f0c0e7004a07e2165c5f305a20b2a6efc5f30595377616a86029bb7022c04d81c09bb30e541c48c749baf01441bb46518dea19426eac091012e00aa6e9c1db03ba17126e8c051081e0dda6e7c061163e373620883d29b9701442f385cb06fd37262f284949b8f106404f4ce389760faa65dcce7197611546714dc5832213526e1c5cb0bd9370601380ee839312ec1f741c5810a024c0e241c38392021c0e14dbf891217ba6dec5c70bdd36ee20584349b7302dc18b82829b6f097c2c7450d8a1a141430144d9881610d404384d89b6b2c5c24c8b1e89af1024028839d06720de2269c4d70136134a6d9c19109fa102c26c4db1897e0b643014daf85ae36b625f86029b5712ec3014da9884a10ac04f4da78ba618246d2c7031b471c6438b4da188e61752104c1df04c208226cfc4c3087e1272548c41f1521) (q (ReplayFast.packedGroup 6 0x12b62f884ac895f17c425744b18be212c2255c5f109550de6028837880f3016c03c407780b601da03ec05b00f903f602680fc8a671724299453b8b9214ea29bc5c90a6d14e62e485388bd3171c2f445ed8b8e17b22f5c5c70bd50b362f982cc859317cc16442c58be60b12097c05d025d04b602e812c8267017409944b38be212ca1bdc05106f50df6028837c9d5f0ef472347ed80be1fb26e8c3411ba1082602782089d5b015405f813902353aae1f084309d330b5411d4e958d1626aa728c18d020105ae0268e5082d305ac30081689d27056c01c80f09d1f064427d81c086ff01441bf43278322136a18fc3270bfa0c7a5accb5901f5391e0048e3f16152d662f88e8f0b062b8235ec6950d79196e388865a80cb014c052802f00c92cce12080b305050026004811301f52866013836492c701740cb8ea88fdb17cc5ac46f7808e0124599463f809e1bda004cafd161a1fb4158863f00123a4c48a85f90be217cc50c8e4712c608ec735c1d713f9391e74a8db494332c1c2f88b231d563ab24fec26907851fb67498915160918fe0048e93016e096c1418081862e2c2a004cb0d0bea17e4004832501023a4a26cc08701161372040c91513fa2c1a004cb0d162e39ac50c8e93122a391c0c089150432096c02785f316462c1457f83ff05621fcc3f680090e2618fc355808101422dd40518ea915e6066c57d84d9162a245458282b104b63a642a885f30b5e16ec14082350a6a288a26cc3ff066617cc3f685f10b060dc41ba838108aa136427b8b1c9cd72864749825b1cd528665868a191d5d2e3e1fe83ff171d2866749891516762c141588a189d6339245834eab9b66392271ec4150ab9089602f85f90be638f411249fd8be62c1457f82b113f93a9e72b8b028c87190c0404e93961a3a9c7558e9303363abe5918ead8c0a2c7a755cb691d2528662fa85f70a2a17c42f98db5163e2c6457f84e514313aa605d840b013d2dee5bd80689d4f2c0c752c29b15f53a4e0808b0315f60a6c5864b7595fe02ac58c4b6588263a4a5afcb7516be2d925aac18102ee2d545c2424b84962c8a35bc0810d6e18fa751c5f10be628642648a0e970b06040c18b848d6f1c4c35b4ea180be096404f43cf80c20f3a74fc0b3013d392e05b81c09707020472580f896ab17c45c18db316a93a7605986769d3717c41e9c06107a53a662c18a248497092c12a8b5a8cef013c12d809e801319dc35b800893fb0be44fe4e9781160274140400980aa00241e04e9588323a4e134858c9d23102c26e4e8b9d160f4a747c583144a04544aa4207809e081a746c08b05053a2e00e809e9d13104c2c64e878be6017c1328229005217c420983d2970f09942c64b718a1210d25b3c3dd0769191e3238080843308645b38251170d2d8e0438099050108661278b708013093c1588009043118f631e808096bf2dd41248b6693ef0ac427289f684af2d8c12a825716bd2d8e5b18253170d1bf638a86fd0b552db619c836096d3026c04c858c96a317dc2fa805700a601645a88b2516d62da459384590a2a2db4272883c96eb093c1228b7496e3095c5b84b89880a2e225c5c081171606c2370c25d1ccd188e00580810c46186233cc6e10cf139e60618e6081ff013407f4e51831a03f2357c6950d5d38de183828296f72dec0404e3583b207ca718c63f01011ae615880810d72046a48ac05f122938365068300842b0ac410a4b81887e130c24f4a17809e285a5a3c099168d2dce02b821496bb18c40628172826b01742fc85f70be217cc008803f007604cc09a818b02e52d6612c8228922b17cc48a4b4d8e361a3638a868c968f021c1414b3d8bca0ab2597c0b705050dde028840906720dda596c03f01d918e633c86e10c712cae059823504f9288602d80b3046a38c2506c7070d3524560ef826104511fbe345889b139e0374486468b8d16036c06f89368d17234c070887a8403096c100461b95f6041c57f40fb81f60b9430d4629809a030c07f40fb8c360b8c73c82db0be217cc50e87ef0c522cac597868b018603ec0c6819b169a18142628b4f167a2882345cb2b0c360b8c73c85f1165a1a2c5a684d30be628342fc85f70be62d1c0b68914968f17cc0de8915922a2282345c5f10be61a2c50e491581ba245259ec5f90bee17d419285151677097c7364b2b839618a430d8b2b018a18c404c809b032e2cec302858d16792cae2f98a0d039618a459589ab0be6037c4504a1784b61bda314c5f3114203dc50b461b961a18a42f989ab05da2e045a3819505ea099c12e861b1c6a2d745b9820b16b1186e2f9862913560bb45c08b470c3622825a3c5f30bf217dc5a38b2d061205b448a80e114192e067318afc8d17133c50b46298d160a2c31481eb170238344da4b818c5239445c08e359c6a2d1c0c78e3b1c5e38dc01280110d5207ca71ace35032a2d1a728c6290b7616cc2f98b0d060e3a1c17a826704d639440ff8afd1c5e009400881f90552186c47985710aa93a1e586819515f93a0e11a81729d031c6c36cc7150db118a61458629056a1a3c34987090d461a24391829d03fe3a0c740860a9d07182c2d785bb1d0e3a0c2f88ae1099e2b3a743c5f115ba133c5664e838ae214d2314c6291d06174c38287150d1a39c2742c3a508613a0e2d785bb0abe14d44f44629851618a230dc1cb0be6) (ReplayFast.packedGroup 6 0xa2c00f800f00be01743d180ed01be0a5433d86850ee61ea264ec2950d061c3c2ea4c9380b6017c11f4825850e036c14a4819850e0a5239fc2d700b6017439f47e385ca369a3ddc7050cfa39d2085c10b05511eb602f8c9d0f5a04ec09e8cc68f5b327402d805f192604e465347518ad6174a39fc4bd037a05ba085ccbf011e00842e3860f07861d4468a810b0f761e64184831705ae017c79b410b85ae345418481bd062e34540d0805b003e003c02f805d01da05c425f84b9047e1eb4143810b0e7e1f8c3f580df052a3d843f3410b904a1a0440c862f0ebe20ac06f810a904b39ec3d180df0e692066412874b01be2062412c74b0d021b2c33d868500be01743b988250fcf11e43e5c43b08951dce1458cb28ea31f9c39cc7730f961ce407087508f97037406d87ca8ee71cc43b980df0f0932ce07b8cb28fcf007c00780e7197e1f9c3988ba701ee1e2a659ccb7053d1f9e00f800f01ce023c01083c3197e3da439f87bb050e0a54340862f0fce0684184810a99630a6c669410b82162ed414d8bae8fcf016c02e8c8f01ee1f9a647ccb1191e04ec6594cb7996e0ac46584f69803e003c073808f011a0bd41728bb49ecf10e4233844a9ecb03dc23380dd08ba37fc2254f63852a3d8634186cc9a2b016c00f800f00ba03b40b44cbf811a007c07e4c9d80b6017c02e8c9d1a2a04fc65f4f5f801e00840fc4e039c061c727acc6831eb13d7621a83ea9eb7131424f4f598e1e174a656c13d195907960f281e70b89191602b82450c893c9e79382d900f13d5e26d808708653d5605d843298ff138c2738c7e9ea70654160812c9ea302dc7a7c18f013d3d360c8809e9e9709641404eff85fa3bfc34d47178e2e1c0a7a4c62d0e153d1e740849e9e8b0a8c2f54f4389320efa31cc0670c722dca060c17f0182046a7a0c05f04c6027a79fc0cf05dd2e0e0238b829e7b010c29881f89e77022c044858c9e73100c29f83708327064c06480fc850b02cc03d427f850a022413f4df99bf21a6a79bc23b047e058c0a7823915fa2c141588b0c9e6b12fc03a81729d533aa41944f0185b63c02754cea90a313cce21c846108953cae21c8f2a9e6339dc797c4eb1e5b1b8c3904f2b88c239dc2258f298d921c72078c60f0c0503ae078801101d50d9e13182f286bf0d7c00a83669e4f02d403d4f25807a0f7419d83609e47179c2da8534894b133c2524f2188721b1c2244f1f85be0ada78ec6110a1d3c6e14382e3053d1a3e3478df91cf53c660de83229e2712e47894f178d8e132478ac6e709d13c4e09384ac9e2314940154f0f8b32181a250c4c509413c3602a80591dfa10ec36d86c908951b0632486c09e171494291802a9e130b443014f07837606d404f4f0581c2052215cc2890571162e20c858a9e0701540298147834e051a780c1a106453bfe38385d49dfb10ec2514e6784c60b047334efb802207ca77cc4b709613bde19c839f1bad3bd601e80789de70f3c1e9833b03913bc601f81f89ddf18d43554eed8b9207e2775c4bd02e53ba625a84bb025e004403c4517881a162a288c5170bf61442773c0a7006201a2772c2811dc702742184ee1807203b276fc50b0c051c461d787109dbb125c26a4edb8816136a295c52b0b893b6612e82f29daf08dc30146b989120ab21a2c34506861712127c057049e1ae276ac25d060e3b4218ac31d062a180a769c40906f1127621d849c9da302ec1414ecf809a066404f4ecd8622180a765c25f05013b2605d84309d8f0c3412e8b2e9d8b063c0df4ec3833a0baa760c25d05050ba6174809e9d5309740ce8ea89b8f06746e34ebf865a0dba75ec1af00ce18d43384ebb882a0dfa6e3c26b1b8d3ae620a837c9d6f10546eb4eb5804a03b2328c4091bad18863288620847308e43014eb38616180a6f3c5e50921378e135858e9bc3067426a4dcf86720dfa6e5c01b03e53706204837e8d7f1afc2104dbf807602c411c816100ed16c61ab85b10a652dfe29883628b571b542d54b7b804a03ba5a8c0b507c201ea19fc6a105f90cf619f833d0b891c6613582f28e2b0a74342867a8e271b8c27447118bca15f230bc0550c2d1c2600a8dc08e03014c5bd46ff81462dfa10ac05704291bee2608b5083f70ff40fd46f98b8e372a37ac55f1bc51bce01f8de08de317cc6f346ed8be2373a375c5c71b7d046e02a811a80d3014c034411d80aa04721b8c04b06e10f0602c83c086df012c1b7437580960dd21b9c04b06e503e602380f8877f01641df406780a6019a369c7090de51ad638486d28d131c2434446678e2a199a30ec7010c39192e380864a8c7b1c4431e46158e221852351c7110d691a8635186a08d271a8c34946838d461a0a336c6a30cd9196635186588dc71bb437546d58dda1b52365c6ed0d951ace37686b28cd71bb433540af8df202ba358c6f90d61189638c86248d4f1c6437846958d2a1b8a33ac6f50ce9186638986188c931c4c35345ab8dfe16aa312c6fb0b5502be32480ae8017189400546218c42002a30ec61d0015186630c800a8c2b18540054ead82ee3ab2100c04f04011ba602f86e88bdf171c2f74dc38b8e370a1e5c061079501fe02d807e80f7016c03d45358b9214d21e6c06107990f4603083d0840b013c1024203809e080a114c05f0451088602f82208447017c11142c78be60b1a2f3c5c70bcd))) (q (ReplayFast.packedGroup 6 0x345c09e8caa993f04fc09c8c9e98830f9476b4237846e09f25f1c48108d221225cbc07507dd0bc616982f0972b1c1433e82929027204c5d58b9102762ea2409c813172e04f45f14813827e04e45ca4741812602140e38fac8e53014c02c8729173a0f7462644ef8e562e0a1dac4ef102631041da85e50e823dec1c08095010a013c00e800d0706306462483630a620a0c7c24741902631041da8fa30e8a179404a8085009e15d43a082831f2a09cc6934fa390260ed42f28c410126021400c800d038e3e0e0768fac9d070144625838b18a913560288bc307162ee21dac093188202141da81c7012e0254027804d003200347418be117be2f3426a80ed174e083c106878117a22f2c25c827d04662cac0b94e8398820ed407b87fd10763ecc7e04e1580a201345f0838b17ad37fe0288c0107162fe21dac4ef076a3ecc7eb43b589de1d14028841d076a1d1c1ab87609a7f10e470a4c4190a61d9a5ffc05117720e0c5db485397fe3104409848d0aea3edc63088530cc23f32620c81317fe17947c14bff8c1e171c04b809317fe34fc26a804f1606006400680ed175e1e0416b8f8a97ff204c7d8860f00a213bc20e83b5069a37fc2ee8fa3041e083400c800d01da3a0c5ff8bb1060e0a6c5da4bff9d06025c049810317fe136c6204bff812e024c18b84db17fd3a0e00c800d01da025c049804d00362e9c5ef8bd117961e0426a8311062e07cc25c8e829f4701345f08fa3009e309a7d1c019001a03b400d8fa31efe07e45e18c130206082c600831718853e8e07b8fb69bff204c22f85e90b963ecc7d18d3f1bfe150c6bd4dff905e210c21c80f71bfd3f66028856d18e93f5e0288c731fa70e2c6454fb1891a204a7c0c20b181d217614d8c5e9027204c7d98c8490a309cc61f4813902613bc20e805110a23efc1dc85db1f61214630788510bcd204e277841d00a23f4c40983b90aee15d442e48139fa613bc04a808500a2003400d8f8103f2204c1c48c0b04160a0c61d48139f02204a7eac6991e6d3e060288f811bb207fc40a85cb1efd3e062b88f81083e214a7e9c2a31f053f461c48c1e9f9f013c61048119f9e2044231883a9f9f118423a880e9f0315c42bb8f8090bb07fc42e4fcd83fe1f527e5c20b187d3f265d6810517953f1e5e8810517613f16027804d179a013c0828bae9f87013c60148519f7e15dc420876108da21427dfcfbf1f8620ec241880e9f8711b423888109f7f1d6c3a284690ea531860ff882e89df3ecc2778fb518c1214e0ff88529f6b01440268c8517be11546394c6189de3ed404a80931a7e32147df82f318c13f0604980850356071c5ff4fbf809a2f7c3a9810718c20c245ff4fbd84e61ff27ddc5751f6d3ed62778fb31f693ee622a880e9f6b0134028804f1aee35cc6b58d051a5e11547da85cb1f6f07fc4214fb59aee01446b5804d1a0a115404a85eb0c1e1ff476882731a953ece04b809309b53ec604b809309b6314a7d7cc51020e2f4a7d6cbf3176601347bbc10317a5366600c800d01d9363e0498085038e0b5c0e04c419916083c6204c61809a2f7c14d8c6089df024c04b84db009a2f7c049809709b613bc00c800d01da03dc5e08d419042037c3e64d3f809e309269bcd8f1a7e34dc29f8d409b1f36646c785411b2136662a185451b3913be04b8095012613bc7d6853d1eee0ebc2c784db0b0636627bbc4ef0126025c26d85e51eed3eb627785e5012e024c04287630aea10d426d8d729f5716342ad4fa380a235aa277c45f012e024c3ad8fa31f56183c67c85b90ea6136c27782db1f5113be3ad8093010a3584172873b059e0b1c19181130342070427781270dce1d5c36c8b809f57025c04a80930e820bcc17184db1ac13ea6389860a9f4f160c3034fa38eb6177422f8fa31f4b1c4c3034fa380a2013c2c0855b0b061d8a389c7130e413e86171860b1f3f0bec7cec6a10e453e6e1058c429e6b0b6479a4f998cfa0a527cbcf7f06c53e560ff87629f27180c25f83609f232fbc1078bf09f1f025404282829f1b0b3c19247378f021cda7c5c4b90c053e267b08e7a9bff11746ff84489f0f1d8c3a2836d0ea53e16603820b18693e0e0278c189f0307fc40a4f7f80a2013c7bec5210ab13dee0288c4a9ef3003400d81f89eef35cc647c097010a10d2331c0db191d198621c86611bfe37ca330c0df1e6518e616882c68c6f0cb41c2836e86f3105c1bc42158136022c0e3400787ba0cec1e540039c360f0a000c2b10006046c00080070c71000e33186610cf218dc10a800300cd3dd603b807b1ee70b4c6d64639848a18e27b8c3490b8938b6020836484eb01640e88e5f1c5a09d47184f079e0e3db24e5c1130569225e44b8909921221dc06f89329213036c07088ce912f225c48480dd13951cde396874d01c21cda3c0cf710ede037c3c04f7181ba036c3e34f6f8be60b3c3014ddd8c2237726e0c3b71b820eea7b6c4bd0a293d060c78f409ed72c8c1358588997f148465f4f6985b201d411f4f5d86a60d6c0154a198022286279bc2e305f93b2e0ff8c189a8b172c67cc60f0bd11e7667c8d270536351239ac7350f393456367845c998f03747b34cbf8ae614ca65bc06100ba12e42574cb3849a18f2653cecb06411ea6047802107851e8e048808300c2016c7ae479981da05c23b9c4bf07d51cd665f87990e6a) (q (ReplayFast.packedGroup 6 0xe0c640415d82ba3ec4003c1fb02ba001c04a8051009a01147cd816503520dd46328bf917ae2ee4284818718de3a4c1fb8b9f0062029c6dc8c3b048e1c021bac7a515ea349c1ba8bb71dbe2fda1bac3750a1236645d54375865a0e0c2008097012a01143958f4917f6061c22c8e93174236e461e863b0d5e0dd429e85450b1e320a31dc053048e029432341a982ca07ec0ae8051189631245f983830a12313a0b2cf9b03f60574003805102fa06a45858b091766312c624840107060cb462785011f9a18ec5ce8fc102ca3fa231dc63b008a006402980a30062191c129824d188e30ac033813702763d4c5f34fcd80a2312c0268bd308b2100404b80950d5e0dd429e85450b1e315a0d4c051035236645dc4fc18a0e180a0d4c15d03f606a43d2c019001a140425e80e70e5506a60038d2702ba07ec3d28af50c06141c7a4845903513d260268bd507062f6a5ffc38b1f8106a60fd815d15ea001c6938f9b0f4a180c30885e3080205f4424856903511cae5ff8bbc83531ff4395845f008a1d4c0d48fde9a4f130404b8093009a007400c85f115f63a6c31884591b6a20da57ac019001a03b457a47a5809a3d243d28ba717c23fa42f28d269e930e1c6cc8bb68f4b11647a487a50c0217fc2fc800d003617940f98ddd05493d2622c83811e921e965e18fe70f493e6e0278d99175d3b7e7fd8ede9e9317947bc4e238a12323a5f1c5210a652eee7a485a4975311643a941fb8702007400683610032003407681fa8ab701340be8187179107ee0038ba902ba2f8c7118fbd0ab6061c2008097012a013c0228bbd175e3e6c5e183d507c214242a18bbb17222eac0fd80a30d5a190412a858d1789156e0038ba902ba156c5f18fbd08b20d3422f855f0bca0e6c358870b0ba221227dec04d174d388e5f183811c453ec61c08dc89d9b3e3c18cc3191d99388e04b80851f612f8e5d4855b07162f0c5f185311c462eb27cdc05300b22e441ee8bba9c47013c5d7804d174e082c14d8bb11c462ed25f1cba90ab60e2c5e1815d0bca2f8a7c0c5e51c6f0e042484e23860e3e3a70bc2e30c112ea66cc8ba898ff024c00c82ef161f0b4c0974811895e126441b455b9b322eca0aec15d0702007400c800d0ab612ec25e8361102203bc5df481180320034077805117720e145db455b8702156c7df8bbe8ab705741c0855b012e02147cd842e8ab705740038fcd0ab62c3c63f855b161e0e04800881108a22082587c093010a057c0e0455b8032003425e80e682bb001c027801b1c6e05747fb8fcd1c2e3ffc5878c3f18fa308c1c18c690ab63e02587ce171ffe13041c08451161e3efa70bc0510dea13040268c6f18e22f5c63a84e108a620ec587c50f0bc221242438752866b174c70b829484ef0254049861105e50576028804d200e09dc5858c4b17a6314458481d51fea0064006815d0a1909de0ea90071c6e001c2608051009a40245878c3f18e22f74200818708b23ef458d8b1d0abe1cac0278c23009a2f740288c71008a180c802850d0bc21ff45fe884904ee0be419a8e229f7b2c3c0278c231c6e30fc1078c86961f001c2609007201238dc1c08b0f1fca3fbc7f0900308a20e3459090051f79400e1c08fef1fc201440268b1517ae31d430184530c1a400a7f7c0511fde38ce1c6839318c930e604b8095003a3a6c7198008961f13048048051009a2c3c58a8b1318762f5c229900f0c052c3e0428381012e10c4260900908a20e148058b0f18724034807c6111f7940365888602a017006c2ad83e104861e92804c5fd1ff6144a803ce37000e13041c08051009a2bdc5d88bb917662bd45d384591f7a025c0428435200b184430183130a2538de1c08097012a021471b8d991f9a2bd476884351bba0a027e6c0511f9a2ee27ffc0510dea3ffc1c48c80a00715a44245001809a2ff463e8bdd09ca116441d4c7f898201440268bf918e231fc5eb845310753ffe02886f5190d3f9e00c800d1fcd3ff638b85d29ff70064006815d82ba039a7fcc01d001a12ec1b04ff780a2312c6288389189d3fd67ee8bf29fe72fa47f8c2d102593fbe0288fed98ea0e146364b0f80a22c6c5898385161d3fae1058c3a9fd3006400680e69fcf0b640774fe580a2310c61d838d187d3f8e7ac88189fc3007400685c906c53f5e01887009c6f025c00e8e9b1c8d001e6cc80068f5f0b643d74be3870215fa003c007175301445dc44d5803a00341b044a788c61d320eac381191d001e5e08be30702001c1da8fbf09262efa003c04d174e2ecc04b80451fae2eac0bc8fdd177e13dc5de8bff09aa0fd41c580ab0bca3f8471b81d500a6016402a8b9117762ea425380069c6f013c5d78095010a094c1238bb51c6e2ec20eac1790c8619d40bc80f705560bdc0d841d383aa074c3124fe1809e2ebc0268ba7008a1cac4248fdf866a0cde14d8da6866b151412a86410d5a0dd419b83350532174431287029fbb041c7edc4550ea53f5e27d84fd1f9b2efc1c48bbc9f6310d45de4be389be0ed45f18fb09f830e1c6334fb1876a107c1c08097010a10d42498c7c9f47148429a4f9b8032003425f80ee9f0b3e6c61346b38d661c327bcc57f0afa148429c4ed780aa1bfa693c2d70559156e2988ef08aaf156c2da85569a2f024c04281c696ff00740068b7e995714c47bc41f78a6208d40fb4c9f993e) (ReplayFast.packedGroup 6 0x3040a881f706d61d4a0fbc15103ee1c945fe804f184600d41c0829b18be093c060838118fa0e0c20f8c690eb63fe413b8518849f05e40278c23012e02140228ed5187e091c05486430cea10d404a809309be191a0fbc1f718fa00d4127804f1846024c14d8c5f0e320cc414c8c3e86630cc401a42998b3a3222127c04f18460c2442e41f782a203041c08097010a07dc21a41fd8dc61a7a0fbc4fd175232120a8c0c1000e0e04049808502062ff40a88c69070631f40fb81c709fa321422c8d4083ef0dd46474151800e040c5fe8b1b163a00d41c08093010a007400681510382071c6c7831b1f2505461c08007006a040c5fe8b1b163a3fe40a8831b0626180a0a8c3811ff20304003803502062ff40fb8c7d012602140df8151018231f402886f51ffe2c6c0278c23163a00d43018ecd0bc213fc61f8c8508b221242ce833682a304dc1fa80bd012a024c022801b02c2054416c82d317462fac11080a702fe30bc12782eb18bd07de58d8b1d0126021422b8c79191e3fe427e850d190a401422c81bf02a220445f54035800e07dc01a81fd020a31420fec04d17a500d60268bd3000e03540fb8fad01820e04049808503fa00d422c8c5309f6071c429849283fb001c06a81f71f5a03041c08c490706388c6274035806a07dc0038b0901aa3eb458580c10702024c0428e23189e0fd40fe8741037e3fe428584fb18a6061c3948603026e013c60c8095008a006c0b082d905a62e7411080a700ce0a6461541fd8702007400684a703fa0d82253c1f7000e03547d681bd0f0e036c3e641fd83ee001c06a8fad012602140e084bf009e07dc0038c19161203547d68b0b1b1e07f43014035809e07dc0038c19161203547d68b0b0702024c042802d006a00cc5ce8c49180e141c6df86030a16071c0fec30f0536311a0fbc0c1000e0134006801b17a602f43128c4f07060fd47418c4903fa061c22c84ef186a129c0168033173a07dc60344a789aa192c1c08007009a2f4c05e8625189e03041c18c49094e193431a8e83009e30640228b7f180e073430c8333189a0f745ce80a700d113561c08625189e03041c184d51891192e0608625189e0e0c3948c4889df01345e9804f1832091c05684ee83fb07f40608625189e0e2c7fb8c5309f6107c1da8859009a2f4c0278c1905363ff2253c1fd01821894627838b1fee001c0268bd3017a013c60c829b094e314c27d841f076a3ff442c41fd8c4a313c06083f5009a2f4c0278c19012a024c0228bf30e4a05e4055841f0536311c0fe86430cea191e0d882f705e507f602781fd183118961c08097010a10d431280c10a1213f46288c5308a21d4a312c04d17a603045f98fdd0ea6314422c84f718a5187604b80851d55141e00e800d07ca0d8227ccfe1012e02540428ed1086210d414083df1bb9129e0c3845901f1115e00e800d07aa0d821cbc093010a00340df81c100ee140c6ee4375837a1cda198c3171f1d08de04980851a2e06fc281850b03a7058430141af883e1e3a0abc093010a006400681571fe201da0aec00d1b95039618c827c8183014458a8007012a02145898c4b0182074c63880e517f205740d78c6f0a020cc405180a9173e30ec7e08319046d0cc628084df00a201345eb810316262c542538fc0835f137c028804d17ae05e405e810301f2193c33986530d2a2c4c58a8093010a006405581af094e04dc09f8139173e2fa40978ee9092e180c27c8c7307ee134215dc13f0146019a072c2bb1a2e01440268bd70612039462d42bb80a2074c6388509009a2f5c27d8c73030e0cc20e9c051009a2f5c08287528183001c028804d17ae013c60f8c4b070205741cb8c6f03a631c40828dd908de118c1c78c651ff20dd428c845701820a6c62d40e5809e0a6c60f40c18626014404a809305762fa41758051009a2f5c05e8b13162a021400682af05a23dd45cf802d027a0304072864b0cbd0aee049801902a20aec09644579ff201445898b150c050dd62f0876883a701440268bd701ee074a198c05118de13ec63983f70a16140c0278c1f16262c5404a8093010a011400d8603062606fc09b816105a60b645cf822100a600b40538067185a0a66659863283a7117c028839718de05740268bd718960e0400e800d0a0e13ec639818708ae0fdc0e985e50bba31d41ba83631efe158c3b141d383a61da20fdc3130559074e39281fb00a231bc003804d17ae02f40278c1f189602540228035072217446dc87031876074c12380ad0c82187414c83310c49141e028839718de057426f8c4b000e2fe405584a700a22c4c58a838109221d1c3068daa894f01440268bd702f2013c60f80950126129c0d786710cba0a6c62d830305d60abc15d8ead17d1129e028813f173e024c04280510032003409b81391fe601da1ccc13f1d790e5e7ec800700a201345eb815d072e2fe40818399094e31c21ccc55f00a21074625838108be0e64358870b0ba201442f28507010a025c21884bb009a2f5c0278c1f16262c5414d8c5b0c060254049830305d60b443db439780a201345eb84fd0a1231cc2298c7082bb01440ae8c4a83f715a42e886b3072d057602883811f7e31c424985e51fb1001e1c08097010a001c21a81fb00a2057431dcc4b18920e0c627415d83f605741bac051035305946328c6f072231d20b2cbff18da)))) (q (q (ReplayFast.packedGroup 6 0x1126224845b070613a20e6c6f5039919ce2678ac68ce30b6c7fe466f81c2037c436465f9bf20c0232ec01503f1196e2d686028ca7062c192464f80360254114464d84f6090a078c5c701e1192e38b85d48c93076429c46478992118416f81a71e6119162ae85550aea375a321c4270912143a31bc47508c22972312c6cd0d06206230ec35d03e214e230cccd719ba181466c45ff8e0e174a2f1c5830c11169e1ae83ee8b43037c07088748b13001c3e1458784b20a0a2adc4c913b514a60d288aa8a17001c3bc4509800e20320a2c1a70289141e2348aa28a03077c130822889f311d423b846114bd13be11888d508d6232226ac44b0b520a52000c2490001129e2058f56894b09747a8449588723d92249c43f09490efe25c83be83c307841024457897e2e5a217c2e30c15108630686ea871b01542f88059169637945a48057168624545a08e87169e16ec2d9838c826717c42f98133004e04c404d83d3032a00221fdc09300a22c542f880971a4e137458f4397872e01ec1fcc013002a0f6e111809d07990efe09384ae8733049c25685c31bbd0ae602a805705710e5e044808b044600a41e6438d8a8a15744314379882a3bda1bacdfb05290dae0a480e110610d3e2b085d2867b06f47b642bd81be3d9a15dc25b040d0abe012801103f10a660eb8204846f10646f041f783ee32b468c423197a6041c5f94221817602dc28841d58b0629ba0e6cc811bb2321a053c0a707f21c020d7c5c5067a14a401541659c42181a0b0c2f505e60b3c6ef415d8a960de20abc1df0dd104760648e608237161c04e858881cb160c304871d0d121b4c14e85a70a8d03061c78031014e0fd419680c10c6e1aac35686490d860d3c23c842081830e3c01880a708ce11b41a786c1084102fe233846d08e62ac201ac035105211ac410403588ee119441d400b8eb611843a94007800e002c060804d15f60e040278bdd179a0e241c2838d17b62f545f084f917a232ac019c20b1795001e026800b006a0e0407280071792388c5ed8dc91c29001e072800b01820e0404b8085003a0034003842f06c23d22003c0070016013405f8b93027e068401980e501aa0e0404b8085023606bc21a8bda823712fc0b940bf8016013457c80e515f600d4060838103aa3d245ed85071d9a16845e8403381ca002c0608381012e0214019834d086a3d22019c0e51b1e013400580c1000e0e0404b8095010a013c022801b179a2f241108bd500662f6c217861d07aa2e4c5ec802d027e0fec19982bb0c66196c35183bf092e31fc5e380bf02ee1bfc08d824d055e08a45e74033801601340278bcd006a030400383f51c2a107c0558cab179600cc0e6811d17a2091c0ae8b9302ae05845e382d902721e3a0aec41f000e04fc3d781ae823b18042ff804d15f63b32072c16509ee1424026800b15f60304003838115f22f245ef855b06d604740728b92823b10040268085001a1874793815717aa0f645e3832d17b202fc09c8499077e38e408e40e5809a002c57d816515f20dac28484f717be156c5e4850109be001c01680a3027e039416c87811d790396005804d009e2f3457c8afb006a0254042815d1796082c0728bd082c30884042804d008a00340ab807b00ee2f1c1ee8161017e2f645e4833302ee188a110c095009a006c02b805300aa2f3c5c98bc704620af41104165809a002c5ed803501823d2470a83811ff23f840268afb16fe2f2c0b28ecd17a10596026804f02a3082c5e6400b801605440038035018208dc0818e37070217940b2841d1c460dd41c38bf6846f05440608381046e0a6424942378016054401a80c1046e1da42f281650ea613dc22c8c6b070e322a11bc1510702173c248400b82a200d47c0800a83f710ec224400b80160e040a880350182001c11b81fb003a00341b183971efe17742484397809e0dd41cb85431842388c5f74397905e037c3ea43759902388c600429997520ed211bc007020607ee0a8803501820e0400e800d03f617747cb8f8683f70e0424881508363181c05ecda50ba9002e00381fb02061d1c1c0800703f6040c20f875b1ff21c94055817901820e2c7f08035012a013c14c823716422e9461383dd18f602f4621800b063200cc5958c12817b040c12381b080170304199838b009e309c003810302f202ac20f8299174a2c8439283f5017a00d404a804518860c645958c13039a002c35e83c0853300b41cc423782a23e0401a41fb8702054401a81fb046e37246ff42378126021400e800d0382363c1ba836118723f846d641fb853203041c583811fc2054401a8ff907b630e428581fb174a0e5c0de823683f73f842f28c3903f6180a1edc3811bce37fa14cc0c102a2001c14c803486eb0c6c68b4299805a0e046f383811fc2007404b806305323a6c006836107b60dd4053805307160fd404a8093010a013c022801b1bfe309c28584fb1b563f4c1898187037e04dc16c82d300ce08843198cb318610dd61c084950bca178c6ff8d8f0c050a661c0801d001a0d8420e8093010a0a6467184bf092a07042f28dfe8533007400683eb06c106c60558179017a011414c827303610dae2808fc0866f07cc29c433196e619e432242998ce619bc327863d06d603e213bc5c91bb907de09f813919450546003815103ee0302127c0e1104107de0828fda82a3) (q (ReplayFast.packedGroup 6 0xfe2378c4c50992235a352ce110c9337e414a46158cfa19522f0cb4308b9169e21f85a6821f03dc08745a789862d2c5c0457d81be3d8a2a4c16d1dc205ba283c507149a11b4459428f851e296c23388b689f3033407f4475883e31f21cbcb431b3d0d9e7b3845d020613aa1aec411079d0cde20383ce851f118c23e88d8851b11d478b8dee846312346de40bf89923e9a00ec01d017e183c5c9897e843f00f40b8414f887e130c6f940bf803a0b4c2a480bf0972049c1cb814f0982087c1da823106ce170c14784b108220f3400a833b06ba0cda0d7cf5d0a6502fe2a4899d017e25fc00e85cb1efe148416984bf04461ba411885350a661e8c090835517aa06bc0eb87190aa902fe4bf8223017e044c4c48995098a0a3474084f8817f0b4c05f454f97be12c21b3cddf06ce0b1a2a4c97f003a09fc2bb899d1726177c2f0898912e625e423a82731a9113e621786a30c0d13be01280290889122e06f8a4086bb2cb429b40bf958e08c41aa8093012a0bcc05f4231897e0b4c563835706ba1e8c118441b88220f321cbc12709720e5c25743c781be1f9a1dfc47f16250d4630a86a506a10dd62908536803b00744bf433782da05c4058807a8617004c0148360851b10ec7ad423185a6053c299853506aa37a45ea4071897e01c42d34223897e0054038835d102d06be71a81f3051a0b120abc2870539053e2e0852506e902fe16982c70592053c1468222803b0b4c00e8127017e087c25f84db0122025c1e38415083206bc77c835506ae0d742db85bf0b86110c0158ddf02ae079c2ae857c843f02345ca41af88160f1c1f340bf8f320efa036c0070e89007600e80bf00d9053e02e801717b102fe1ae82d3017e053c1ba812301d9053e14780ec817f0d7475a406d803a0d541ae82d3097e2ee4036814f04622e4c05f830b058a170414681f30a69053e0f3822280db0b4c25f8bb90462134c00e835d06ae0d545c9852d0a620cdc18d830b02da05cc10f812100da3c941f0814f0b7217342a4854f058a106c0d78222829f14b40a7857c866f02fc00e414f866e2f5400c8445029d0cde01284451745087e027815703d32f1c16240bf86ae02fc24541af803607a410f809e829f17245d181af1baa013c02880950b1a157205fc14f09f2120446a80bf1549053e19b8a5f029d11be26486608447088c5ea4337953a2ac42378a508463184c5c9414f94d6118c564401d897e0b4c00e86e9066e205c3788071091e17341188ba30032014442a80ed0766107415481f30a7217041ba8113029e3eb43a987570e9a11843ad4231897e205c378805b00e22e8c5ea401d866e08c45c98613097e0b4c40b805b00e201b4324801d17aa2f1c01282c501fe0c2c18788ef09f213ba477c4bf102e016c038806d003a19241698bc71726184c162830b0917122c6284231866e2e4c309848b097e0b4c40b805b00e201b4324801d17aa2f1c0128be3058a03fc5e7830b061e08c4477401d812e007421a83e697c7184c14682c506163142324c649012a087c5ea46f185a616fc2e184450a72048c37843378052005429183368eb72e04261875a97bf104426d4bdb899213144e94223812a088a2b4c56913792f6616382c900be2f1a45ac05d00be0b22240c48508d6120445a4bd585a62f1c015812306e92f3e5e78473090e296a5e7c8b708de23625e3c28d051e00aa5dcc05d00b605c240bc81707d92ea619d83cc974717242f9828d0a4a17125d0c5710bd92e7e264846b1f492b1e2998ac70a752e5e2ac8555082e375a5cac099033a37f25c9c5c916352dfe264846b02c9128e08984a296e7038440c439789720e643cc8396835f17cc015828d035d2d3e2648e1896971b6c35a8df296930cec1e84b438d6a1b6a3eac4c50fa91b0606d81a30d810dd66ef82c704c6088a0a4c28701b60dd40a44b41834e3cda324c649044505660ac82409657037c22546498a4a192258dc5f31ee50d8e0218362958b133c5624b1381be1b4a57cc1a70d812bd626486068d4f1a9c38148538a7614d41ae8f1088931b8c36a86cb08721324224479985a612dc42983c7024e0e6425685bf0b861bc4163853904c60f741ae822302de1e6400d8f40958f17043784ab78c4a3cca537c48d0bcd297e232847b14b521be06f886e907720ec2ea479980da1e62520cf6305790fe61438292873312e41698398868f0d1c7b843db859e03c21cbc3db07f20e5c16981270f310f6e012802707b521d623b80e10da521b601d807890c711dc36946c185c61b0242ec0b500f1214e221812b09590cfe19f872290770a1c5ca48318be63c22417c1a7034623a2414c59509d1205e1e9840707dd14a6294891c9023026c17947f5804e0f4a3eac4c915791f0e16a80f08f6f001c40b47af800e1fd23d2c2e31dfd1e3e7bc853a8f0309641144779804a009c114809d07a51bfe04c809b0dfd07f60fe83008eb71b6478a4747804e0054076472581be0a5200ec01d0e491cae2e3860d0c051ca670685d48e4b025c1e947179eb239ea383c41304ca1bfa0f3c1e703b214d237fc22900520f4a37ac5611f4e17fe2ff871c8dd715a42e846e986ae32fa369c5d509ab1c1433e86c709a91b0e05c84348d8318ac40c46bd8ae2148435546b38ae22f8a357c5e517e51aae2e585528d47160c52046958b062ada33ac0f71c0d) (ReplayFast.packedGroup 6 0x366404b809309b601340d687cd10421d4c06f8cb918d6024c042804f0ea6071c06f83091962337a0d6c85509923ed20a3c1270b860b1a034c57703f20a0c3f4402d828e0ed441b85b71f66071425c84ad02263c4c42a802d09c606b42e780690fc239c43468699187907160a38095012606b417983b5005a215427181c51fd2372439b846d08b6332a0a3c02d006a00b442c884881df3e7461e402d805a03bc1da8dcb0fb503be0d6802d00d202540498051009e03bc42485cb05e6210c17181471abe360469a85db0a8636120a3c1ad10aa024c0428019001a177407681c71f5a3722077c0ef005a36bc42a40ef835a00b403488550126021402681c71b9206ac07b8ceb0bba33b2034c85510120ed426487fc805b06b401687bd0b6a1ff441d81eb0baa1c1436387f71bda0d3429c8802805b00b4224885500d21d5c261875280d321542e781ad012602140d581c7054e2fca016c02d0b9e06b442a804d0032003403484b901de07140a3848f18d5051e39688750e9901a642a802d0baa1c143468449098216dc25681130f4a069c0a38c8f00d1051e0d684490b6e13043d288550356069c2e7809501260a9c3968f1305d61cec16e85cc80d31e1c78987e4805b112426088550b6e011439385d50e0a1c3438786670d1a1b8c35087cd0996130c26387d10c3e0b6c17082dd0f723c4c3b781a709e21ca40568e310c6a192c0898147028a00b4034464b8b7216dc2568601058d187e30f8f1309721ee4256828b1395187e33f876e8b9b01440268cfd08b2356a22dc2e30ff911260d680930b9e025c26d82a718a50dc66b185451ab50d9e09382d3058d093e003880e835b36fc01a81ac8363013c0268d3b0536343a0d6c24f0c9621546df85cf00a2013c2e681ad0a1206c42c085570ae620b20d6c5cf0b9a014402781ad000e06c440785810aae15cc42041ad8b9e173429e82f70baa10e438287030e1a0d9c3638da30d9e1b8c2248f331bda182c303845b09d213ac070832d02f6100c05581ad0c3e0dc25c0c1151701290614482b4849f192c42a8dbf1482093c5fb82891b9212143e38c9c849f290441b84c10c9636fc2db8f130f0e0a1c12780351939290626488548f8f037c410464b90aa1f342648dbf08d6173c32588550f9a132402780970126136c2478d3a8c97192c21c87c68c97192c14d8a410ba936fe42a8dbf0fb61f346e6c4c9076936fe6df8dcb90922164419804d003200343b480ed091e03dc06f8cb89b7f21541fd8093010a006400683b51b7e177441b80ed1b923eb46c7cd8f038212e4078483790aa132426288369b9313243a94dbf8b96013c00c800d099220847db80ed0ea611e406f8cd29b5f13244244da5983215146254c278a4201440278c2690b300d4419846110b1190e25d864297ff01d45ff4b9389722e4a19ec61106792f8e25c8be2988717cc621465f8cbe39ea6cfc27b04f2027a2bec2bd051215f2074c0411bd603a2293c5271bad35de6f58c2e9aeb038473d436180820d826b9c0db193919263248c3c9acf090c120827904513596262860a8c9b01ac3264d5d80b601841f64d5980ba01842584c3998d230e464340d38b6e16e40694001814a00026a4c10317a1350671d80089a4f0b5c0de8eea9a330f440044d178a4a07bc29a41e783ce08a268ac18b05dd338e0b9816f19af03145964cb381360f3c00441238056048c5ec4cad97e63ddc5d94b3f967e2c1a647c289191d32ae6ac8d650c0a359a63cc06118f1328e0ce82c6991f0b7c15a4c89960e2cfc0044be3824a2f8a5aec60316ba05ba257c4db095d320e0ca82ee98ff009477d4c7b87f605bc0b9805d188603147318041001231e619d802a98e70f44291833b0a7131ae5df8bdd18b7040c5fe426384c608a2621c029004a17c41778e2f013618ae74d8008852718ac1494b438b8617045a1411f823e05b40c680d2987b0b7c17e4c39870e31c25e7c4b9179d30c66af8d770c0a35e25e7c443024a2f3c20d84b0979f12e425584ad079a04946ea49ff85c627fa3f4c7e9180d12062408bce819b03342e24b51986235ca5a6c03d16a11fa63f48c3484eb095413a49ff85ca27fa15bc2df0c162d3415b4c319aea18146ae47e9841630623f0c7e10fd211843f246f180ea1dca31bc6f111c2133c46c45078c6e141a617c04101d927c617289f0985b1a2438e4c2b897a1caa613c5710b9615625efcbdf18692ffe25f83ec895712e42554bf78fd213243f247bb8f76174a5f5c2731f412fa616f85e297c7110c2564bdf841e30622ffc5ff0c0d0ba617382e897ab10541dc4ba397aa119423f88de972b2e8c5ca43c587d63bcc1e28dcc97ab2a8c23988d297472e8c46f846311712ee609084dc974711f42338a5c972b2a8c469847114a92e4e09384b09697022404382f296870d2c5e348ef882623ba589c4cf16250bee17182fa962710fc6d74ac9824e1522563c4c11b5d2ac627d8f44954b11743034a6b8b9629aa2f0c43f0bc129ae306848914bf15d42f34a4d899e10fc7a38606885310a4211809e88bb39f422e449f8b52127a1b3c7050e061c3436386cf0dc60d9a05ec0bd1ced290668a870292e70744198c2450661113e7b0844e8bc303dc2f0849e91df01847454725850e1c9245bc11302d91f9e6fa82808f333cbc305401d803a268238cc42f1c1e))) (q (ReplayFast.packedGroup 6 0xf061ff83c092b300bc0188c08868b0d146eb489980262dea3a1c74312b20374070889892b3234406d89cc80fb02c403e49358c223dba42ec3fd1e8500e601c885c8ecb00e403c461581b6043430a88188b5b16b42d98ddc8d332fb45f8820b17dd189e3b284030c4d198e64686991851083649a820d17da30442728c0c841b198c1068c2509ca308249acc8118021394645465f8346036c32f490b85b205b247bcb0f0589220e441893101b62722441c0dd01be241a1ecc40707b20f3a43fc06108223d320e4c427039121ae55f84c915a921a66288bd3020a2eca432c61105ae3c62430c78b18e11f6e3ed8b228ac315844f548559f5e2fca41fc2871ae520ae14f84530c1520760d981530202034a3ffc19d09b51fee1fb81890c791fce1358f4e8fd703ac65647df87ba2d223ecc2d706490f0619783c08fa30fa46f284b707dd1f16059822d1e951f063e08ddd08691ea60ef8a1704811e8e12c87a2881b02e420687a88f8310c425d84348f7302ec12f8e688f6b0e0c75f41e583ca08a23d6c55104051ea61d78b708f4708ac140427587fe09d2066c0cb019905ee0bd82490c7918861ea86208f1731a41c18c7c8f0b0b8c17289f88eff0b8c3e847758eea1dfc47d80df11ed1dfe06d80dd12b11dd6441886b01c221fa3b2c32d1e711d7e009807886cb010c1b24757882e0dfa3a5cc5518320834603474390f224d406f890a8e832e945cd820f17311ce65ef8c548e633e446004699841a3052331c20d17dd04b65d886631785033e067812c8cc7083c5d7464590aa198c3228c050cc72154108820d182d19161078c0283fb06ac0fe84ea895f0b5c075439d873a14ca217c43908ca112a165c43b01ba112a0fbc1f70ead005e2b58016811f1ee42174017802e21a2046c091011a018402e84ae802f023c0488023002e0dfa0a2c05b00be17f412040178122008c0478dd7011e024400b806100b6008c00f800f00ba157c0a2860f1a8a1cd437c810b17b20e8c77b80ed06120fa40b48662828b0b2c3a0808d0106071c32281450fb20a243f946458f821ffc3a187fb0afa1f7a0a2c05b00ba003c00f80ed02d21ce43ec82950d0219f433586990c8a05143af87eb105615f441f46458e621e2c3c2857d0ee905160d387ad028a0bf415887f28597172c048802300be01744e587b5059617043d486448e83023c048802310d2375c535837e8e6b0b5416787348c930a2432445918f460d5c6ae413d827a32922c6cc9f0e81023e43487650b1a219404780910b220084101874b15d91636048808f0b1a1af23a5c5431751198e007801f01ce023407e805b00ba20743bf874b0f8a03dc3314845896a12c23b2c86113f6023400f800f00422ea42a1876501fa07e442280f7041a2f2a5d4c08f0122163c0478021040630a429f8864908b150c422486190c2157c2e58091011e1ea47d54b4380be017416882c896130b3c16449fb811e00841e18c1f001e27ea576cc770a82307a4fdc20d03f2302a4e5c091011e1632148c029004e0a42327c2410486193c750412b85a204ac10e81e8825700ac0958bd8929f02cc03c49399eb20fe248fc5c705522c2232cc3d9016a196248cc1bd0a25224e1db83b911260f8477a490f9272037c4874893816a0ee2438c89310e2038446448a58316392a001c267000512061c0848090b3065c65148559f0a304a420c17f02ee060c67748378bf208ec644424584a209341228d289067011c0258bd6905b00a4010801b00260b4c0f4445d88ba182a097c4b5097a04ba3f2c601047d1f8e315833b00111f866f684391c011f6e20c8e64827f04fc09c8c9a8fa30b944fd426584ca08a23e3c40906f91ee67ce8f368e831d0464a476f8e7632423abcc97198604ec6674741999a04ec660473b997a04ec66247298ad61594576472797a2041c61f46cf981e041c5e546a59ba63bc233fc2d702dd196620384308c9704cc57e425384a618f21bbc39d06ed18d6043809b086118862038ba88c3f066c08045cd9a922ec22dfc94f10f206ac48f44f196860b12271c60d0a31098629085710a69077e0ef82610785132e10380990201131e207834106fd130e2f182731f3d123e264848f0356069c438448f914a069448c40f9854203e40238620890b09a4103445b81be3e62224c2cf095a12c4208833b05d22f6205ec46b017906162df84ad09620d2420d40f9853a0a840c280f8876b196436643058b0615843f142eb85aa0c82170c04318f10b76373871b1e1e13a2064c04d17b2032401541d38a8a15046b6416382c6074a153ce1b040907161bf8029040906c618783050c0500d673d8f611e6500b60768c6a8017002c01685cf091d00b66cc80350ea600d43e687c7006a21243e6802d10aa013c003880f038a06c46688fbb19f106c601a8849076a06c441b41c5850e1ff422d86a483630fec04980850546363c42a83fb175606943c384b905ae03c201ac8551b9a00d407b80970126136c42a804d1b5e0aa468241ad9c0639da01ac1c510a9002e01688551b32002c01a81ad036207163b48dc9076906c62368c50835b21243a985eb0c1e1d0201ac0350ea61214628403588d63142005c0970126136c42a81ad006a17543818da3001613240d88e76806b00d40d6c855035a002c2648461076a20ca005c1ad10aa208423c800a835b) (q (ReplayFast.packedGroup 6 0x13413982ad069e1cc46cc85cc869f0fec0498085038e1ef40df40978ec2002c03484d104e602540428283069e309c3b180970ea5134621086b900d9113624b83ca887b1f2c26886df0d5a3afc1b7843d08992186028804f184a100460f4809809a2f240828baa900b0a1c2454803809e082c61147fd85b201d412147f783e619123dec2d918550d3e1528420812f025c04a8051009a160c2c7834e8f5f0fec028850d077111ce23f847310411e762e585ea8ae712240054421812a021414180690126013c02682f304e61e721a7ccfb1aa211546ab40698f5e1fdc04a8085009e003400d834f101201a4210800a869f15cc40287f7012a02140278283069e1fa438281eb0cfa0fe43de45738ae61fdc04a8085009e0a0c39c4573812a0214006801b0ae60a0c0fc87f7009e1fa21a8c51d06a11fde00587f70ffa218440447fd8f5e025c04a8051009e29ac24488050b1e160c6c68d3d0a86200c6cd47f78fee27a440447f78ffa11943fb49e98ffa1ebc04b809514d620142c785650b06014402688031b26115468848038aee200a10fc041043d24f626784c5022a24f24f3c3570a65278e2bb853a8a6f179c2da853693bb037421749db8a4a075c29a49439286133c49e413b8b32168c6ab40018276000248ccbdb123227724eac4b508892746002862a939f0014004432d87060cb24e2c05300b23282166c2cd05dd26f616882c4865b0cb4221c04b08062d82220c443088200aa422c84509b926d619d8357079926ae28c81910a1d258e01d81f891ef07441268e5e859b23dc16646d58daa3bbc77340cf832a0afc067495f810e026c21a4919899e2752487c2cf0589074e6bf81d31a6124366cb859b1aa523560b481730972320a2f1c0bb08690cfe19f85e2919b065c2088631004e3a6a45bc075102d22767b087ca913720c448348958ae63e8a441c10910fb041c5d342fd85fa28342e941af9a2e06ba1cec3a5073921862e782a49063220c46580e111291f6e7c487ca8faf1f5c48780dd01b627423ebc8d510fa038444e4701834e30f2052c0a50e011ed609c8c3c8f170b9473b471f85ca182a304c0250c11193616b864c8b4b17cc2d240018302000238ec611123116b625d85ac8dab0fd43da46a98d522cfa368c05b1d391ad62098b868c87183432144178b6616ec08d8559082e17c46f28e650011129631880c50bf204cc2fb83fb00ba009c31584a502e6097474f412385a6048a316c2d51acd18260088bce8b4b17e463d4275809209d22b4c10518b5156e52c84c914c1147e0fa81f903b21f9227bc0b11de9138e271878b07120e1463344e390c231941c78c6e88bb12ec213835707cd10fe1338206859713247d441fd84e607f20b2c4c9011d03ee07d84e3136903ee07d89e713b613dc07d89e713b6132416589ed138a15a40b284378b2a10da165c9c51136276c28f89e3087e117458984bf0da224344e786c70595147e25b89db0a3e11764ed80f70c1e171c07d89e7099211741728f6f1355147e21c89ce89ef11b444d43518a3e0d420d6c0f70359138e5f580fb0ab6279a261c5cb0d7a3df47358fa28603167418042ff8776373c1dc428b8aea3512136cdbb0816021c26d41ad85ca0a2c0d6408f834e023a07dc9db01f6243417f84c1113612544e740fb81f627b430682ff04da27ac2e584c309ee1822261c0fb13da09b44f58a6b137a15b426184bd09c6226c4ed87d70b4a03dc68085e51a19169617f84c10b4a1b5439085950c0d16964ed89cf0872226c22f8ac705fd09b626184bd01f627b417f84c11f4e1c7435a826d083a138c22f8489139e276c69f89bc84db0bfc2608fa70e3e18b42c18565098603ec4f6860d0b4a20c413682730fb61f644da44c381f627b40de89b5116e172c17184c313d522de0de80fb13da183455882fe906312f407d89ed0c1a171c30182d912bd1f5e30f82fe8ac3184425e82d71d52219207dc56b01f50f1625e8e0481f70bfc2608ffd05b615844d582df136a184407d81bd0fb20b5c0de84bd05fe1f5c528895f138a17c413c8075078a258c0b740fb81f629422b0c2ff09823ff42b082e313691bae06a88b68ac317cc52842ff938a15842cf859505fe18344f68611136a0b8c6d3456193d20bfc30689ed0c2226d437586e913d615842c1827317761d42375c2ff0c1a27b44de89cf08f61bac38786a105fe18444da82fb84e60bea17fc9db05fe27b444d8b0f12be27a42e489c5097620c44d58a511b6226d4466890c85ff2d244da89db139e171c44d895f138a12ec41889ab05be2c3c6d8890d034603747b386c50d9a368c35082fe9693276c5878a51969229425cdc34d197d246625e891896f717246d54b71897620c2304c5e70ae227a22b4c5690ac21ba44f442ff8c12165c17f4b4989762712587c5f1163e133c4f14a9d8b92180a528c9e904ee257a07dc90d0be617c407d89ab022a278a466c1a31b42283461e45078b062bc21e4c4b707920d541f6428f8a0e0a3c52888cd08e22a7210bc057042d2bb605b81c695ab07fc07b82a08c2b03dc30a49fb83be081c13382c493f30b8c26149cd81be2612313c04b0c4d0bc616f8e76846f09ac0ce823705e20674135841909ba049c17a42f182de19fc1784237897212f411b49cb81b6037c48b454d8a9a121224fc71b056b1a3436c849f0569) (ReplayFast.packedGroup 6 0x1c1433e80fb0e4a28ba3a2c53108ad00663fe801900d91c363048ac88ce309043c082428cdf19bc4e588a2887b115c13e86f08127024c21e89048a53160c6bc40858132021208fc0ff0202032c08f41198e1a20bc2948a3a803f007c08c404d996e013208bc523022d0f1630883c48c13009c30445a58bee1692291c5230ce11cee02a89c482bf057c075473782ee2d140bc81cb166d1cb62fc82430fda0902393c15f10390aae6ac82aa85d322d417444c38ae2130a0bdc0a902f5032645a80c882572d0c095470d923a21dc0d5894c808300540398041102d04ee09d890c8dbf06f425e8d27018a19fa367c2e5134901e61a680788b3f17f411d4285846a0a12217c1011caa063419143cd81c210ba016cd231a4232a468e8d1f005a33aa0f4c7d50b3d04a612a81d1042d04661688027002207a408c821b0252027a09fc3cd096504f63b7813f027a344a339c86b098a19ca35cc1bf0a2119de16c8a9c8ce30d54299403f807600fc0b9465f8a423df419c8b968caf12f43088df087630d5c213845d1bca0ec2219c089013a10ca181c3031d6518f67aa86570865188e04582fe8187064c06143e9898e0fa230ac5bf0346069c47545d5896a180a2e6cacb15ca3ccc559459f958a2b4a2c9ce470d511626790871a8aaf244426789128a4f155c2aa84150a4d161e11d8963047d0b76204834483ef13247b386c705b9030e06181f68ae7167c2c98b9e893f0b946b284c5022a127a227c43b089e39ea2adc55b098a133c52d456185b2142e03a84bf02dd04e609c8e708a1318440de87d8885306f439f84290e3901e625f807889f70b8c17289ee89e30694236861489a303dc68344a384e6197a248c0891dc506fe045809b037d11ce62b859d18690116022817088cb0bbc33f406d85b201b2224cb33047511061488344887b024c4374007800e11020d7c007035d10a600385608843001c43f42e1800e0b821fdc0070f710e6600387f28257001c095434f800e3c2a0f4c00703d10ba600384f0855b001c6cf42ab800e1122091c007024509f60038c78849f001c174415b800e10a20a3c007178d04660038bd8822f001c42940f5800e3d72073c0071d4103360038dc6813f001c04f4095800e36a2015c0070055024e07080dd11210216003809b0c6a3c1a03cc2d900ea2ffc0b883bd094501b603a824080d3045c08c862280a302d4218404f85a6051c5c9404d800e0e64789821d0881011668a8172805b116436a4019816e161a006c0bb0ced002e06680fc800f002c016804f009a001c3a9806d14d63e540068019003711545e64019805a001c005806d14d63e5403c804f18450036028804f183d001e0428007005a006400680ed00363f14022846700d215d44064045801600b44078a6b1f6d006e0068045003203b403c800b00360134635827d037a1cdc0ad408580f20114016860f003200342f385cb01da01a404287cd1f6e037c04a408580f2006c0278019001a119c076827d0c8901e6003802d003200342b98745101a162412780ed01be03dc7de401b8016006c006802d03e607e4613800700f20fec02787bd1b321cdc04288150ec615cc2bb827d0259021601683fb003600340fc81f30f7a1cdc6cc807900a2013c04285730aee3384669854319d10216022802d0c1e03d425d8007101501e60058045005a117c30785c707f6024c042804f0032003400d800703e607e407a82d5184e1ef425d812f01ce1cdc03c8b91055a1cb415587451f2a1ebc39d42ad805a309c7e28c6108ce3eda155c02d001a006c0fc857700d909f6022804d10d20c5c635427185520192137c4c10ce1019630882d71c4d00b603287b704de0194284847f000e0114248880f0baa1c1436389dd0a1600b40de800a805b013400c800d005909be032806c82ff0b943cc417d83fe159407240f5801a006c07a81f280cb0194005415b809e05365d68baf04162ec207ac04505aa0fec006801b1dda180a032c2a900c9025e06e8cb480cb01340328767029a025c07a8848829b006400684fb1f05025e22f85d50702013404b80f581ee2f4a04bc70d0c5e1c14363804d1042053407a80971ef503d607a8d0502fa04320a6c045009a035406e8cad037a1e1a04bc4df18a6100421e4065829a01943a887031b460144027804d0ea6025c6818d2d1ad20a6c22c860a829b1da4032c045001a0134434801900ca215204bc4730ea611943a6406998c201a44104095809e3f146694069809e013407b8bcc80cb06f40734045884209f459e82ad008a303c4018f8f187d011604a84d1055a2cbc027804d008a2f44019c0331799011604a84d101260ab404b8b2f010a06fc0ad814d026e002c0348051009e01141558c17183e2f945cc8fc304e209bc02a817f00ca18cc31e83f510c213f47e742ab812a1344597834f04fa108402885cd041630ec22a81ff055615d442145cd812a13441568b2f00d209cc6024097812e02540268fc5165e17341058fc88b9b01347e342ad80360d3c00681f904fa0ab421044d1869e09f404b8421009a006c2e684d1110620222e6cf8f012e013c02681518d321c9c08381510d9d134677882ad8aee0ab21a7cf8f000e01a4028804d069e09cc5e88fb918750d3e428806884fb006c006834f009e021404a827d0fed0d3e0278095010a0a0c04b842100d2))))) (q (q (q (ReplayFast.packedGroup 6 0x15540b58915040a15341008e410786154458282190a7a2c8c58389cf161a026458a80570b3a393427d86311632110c3f98afd1b662e120b5c5f90be217d42f98027160609d43c38b691e762c3400488ef09f6097c192816b1d4909d65818b0b0be216ec2d985f3004e00a459181d50aba0da41a08e530012391c176826319060c247308b07160a2cc413a45558b7616cc5908a45082e2c8c2aa81d4948b08041e18b0704d2166c5914a418b962e82489c21b043a088c0ad843c8fb307ac3c74635837a12f430683c50e3a0e5420586351d221f641278127016a19fa305c5cb12250a7614e8c2d0c1516a629085710b962e5c31f809d04d2375c35e42f18cfa1b1c2d440ef81de0bc22d4c2950b522caa51dcb4b1d811c9635086830d261c92506c1f103de00aa107cc3b18ea083c60f49f398e2114c5eb484998c630dc1078c1a816302c443647d98c1e1f6230ac4b5109116fe2df8615034a28f24f8cc5f02122ed24f7c5fd04fe2d1c073824087d7016c03083ea93db3134629849917cd20861c98ed3104126966e887c71c3e0f9a441c61116f511062208dd6910313bc6e943d787ae180a43ec2731101006e4d2887d0416006c441487d981611545e5456998d621f42b48109179121f643e8baa93d70b8c45449a5934a11545e8491188b232120a8c1510fd90d166318c5d0722316216ec34505ba24424b6c27312d91ae604e8e8c83173ae41be87c70d7105ce0b9818b02e127a65768099165d277609689cb13ba04145e8820f17992776611820f187d272e643810517c108f60ef82bb04790f2e1a383ca938b09744de49a59106349204bc9211486291c04b8a44929b07fc07b8cb4925312e42a74419883238f248ec5830e851ca6024824c8af315e43948b20922715c42f44911882a1452486ced11ed1242e16d8008849b074412682168a4b345c01581f1022d11ae29281ef0a7110de5bf846b086d24162f884b70f85062e0c58aec91f313242748f2d1f4d1526621854891ef12fc5ae414b9bf6052a005c00b1bee03f23e8c41f059516262c48af483930874416407380e60d640e445e38bc61f4245bc07505b212fc79a88b702dd1fd63fa82ee8ca3375c3288415067922de0628c2e90b31d1c617881687f72da41fd8e890de1196e2d9865a8cbb00a432e46eb9cf61bac52042398472338a08ece79023a05b2042c197010920c60fa84d88cf319e447b482b920613544c447819b461a14415474d8be236cc0048d410d5239cc6da470d8bea17dc2f884d30a32109c19b8009084a39620fbc46d03ed01a602a80688c4f0e1c313461585ee1852326c137106118260b980c51905174625c870c89b3023454a42f581120bd2232c85909b50bd617a832486b7230c494889115010c6e0ff8742855709ac192422185ae21aa10fc4d9044107ee16c874c830b1e0428c41619106302a0abc009060e2c2a0a2c5c90a6a16ec301412b98e60022089c1bd097a1b7c232408d94f2023445b82fb0b9203ec63987510e061a140898657025611dc23f88ec825729e42b585d10e0a03ec143812b0a72146c37e808d08762a2a095ca79069a02342b585d10e0a1b1c6f681fb14f9044e00482db02ae2c2c72b8e3f160d023607d856b116e25fc25c82d90e9a04ac17d85cf011a05142e987050d1a3f8c06a890b022639c4502414585b20c7411d850102c1023625c864d05b21d340a28127011a1e3c185821f000e0aaa0b0c31d06361fa2095c8b7097217c42e48ddd05f5023625c8609011a049c0c2853906b60d4c07a804d0256051c10e819d05ce058226ac0e109aa174245bca790ad6174c382867d01f62dcc49640a784aa029a458c8f916e6255a457c71d075e0cf22eac6110ba922462368b4e89533b4425486f091073fac60f452b9ba614aa43fc2bb0fb10a1601d8284812b025428c45ab8b56053a04bc1ff01ee025a43cc4bf116d20be7048cc68ecb2f5417f40398eca00e4045882e9017202c45847cb9e521f2a437c09d0405204604e881090d717c47c5486185ca0b8c4f9485385c627c2428ca911495212626e85108bab17c42ea48438c2a22b2417c37f07651bd626086f48fc7141c7b5454f8a9e12b23d7c5f70be200243f187ae85eb021c17a47f78fee308a40ac1bd15fe20342f98509160e1e1c72e480d82ee05e457e81cb15f50e5628c85130176102c2184393902a20341c9839518cd208661c8e331fd920760ff887887ef10041fb8c6e902b2034636838f1901203e0ea8c56901b31a463e8391190d202e20f88c08f3b183c3ce4809983e0e1460e4803900615042a18d6e900734ac29f8d328fef30841c78c1c827b07fc09e47f38402390419247ed98463f2c60747d58a62138a3e6c0a317151ee6126825518651ede7e88c208f6b3584682829b1a5d1ebe1f783ce8383022404c81c08bc710242f1478784d638a23c0c40b0a251dbe05d8ee487072c64588838316291da66278c55072231223b3c42d09c504ee09d8d9b1aaa16746ca476388b235ba3b0c5711a891d4e55a846115991abe60086af17f91d362f884b915391a9e35385d28677049401542e18ffa3da422b86f103b2017c021833b05c2048c5f187788e4b323c3da8e7a8e1f240c070898880f31f2c0fd80d500f10bee5d1870f05f622ba387c72505f715ac2e8870f0d420bea392c56b0ba2) (q (ReplayFast.packedGroup 6 0x8ec3ef8e46800b17e42fb85f10b7616cc00385311aba0064002823f07da0fbc59d8de5080e02ec5918b15013e00343258b0504ba2c0c2ae8b0d0a8a0ac451240058a6217c40038a21009a01745938db300122c443258b05162e2c7c7378005065e217458186790d750176026806f000e28842fb85311aba0f9c02e80710be2379459c83bd0c962c145838b191ca6390c5818b2307ea07442098399161a0ac40c0833080bb001c036404d80c2001c510801900de013402e85f10bee14c41f38de5077a01b40388b39160e192c5828b0d16322dd47298b0305620fd44b9407196ca2c8a036ca211d6101762f885f70a620f9c6f28a2102660e3402e8b23000a092c0368b7916fa2d4c39b8b7716b61514055832c80db39245914061901a2bfa02ec5f104d623ba026ca21164e00243258b05160e2bfc58b8e6f02ee02a4591800507fe1ca458140198bee14c46ae800702660e342f88099010e026c0ba8019004e205c31583d314420674767818f07ce39bc5888b0715fe2bec58f8b171646274412583c10152011c5c486b6803317dc2988d5d03de001c2fc8a0d00322884026806100ba0c9400086e916b23daa030c1750136021c04c85bb0b7a2c9c1a58009162e2c145838aff0f5a06747678e6f171e02a459186f702522c0a02ec5311442013404d8087013217dc6ae8133071a17cc1f383bd06820174030806d1d9e192c5828b07161a2c7c58c8aff05f227da036c13300c217cc176819e80c317c4269405d813217dc2f984df0a2a066c7618e53160e2c34419838316322bfc5ba83f502f61afa026c32b02660e342f8818f032206340048b5f06820f6402681c309be2c1c5868b1f10660e0c58c83f71c861fec35f404d8322063c00483bd16be06dc729864b160a2c1c5868b1f07062c6472182b10c2e3a8a00cc0990a6217e42fb8007047e0fb41f78b3b077a2c8c5798e531622192c582804b080600c41288ed715fe36e458540078b920b6403a800700323cd428580c5009a2c6c6d881fb11ee320c621809901361ebc114890c809b006479a82d90a1603140268b2d00d9013602685f500323cd416c850b018a017403a85c900c228341aa83c917fe0d1c16186ff1e7d018600c8f3505b2142c062805d000e1ff40308223069e14e41aa802b043a01c2030c7fd04b20b6400c850b009a17d400385c9024e12a40f2404d80323cd416c850b018a017400385b50c3a013403081170a72175c1aa802b043a399c17d89ff054a311a038cb4705dd018602680191e6a0b6428580c500ba01d4506835507922ffc03086ff05dd018600c8f3505b2142c062805d141a148c2eb80750792013400381211226184a026c5b50c3a16e400c8f3505b2142c062805d000e01d40368f6903de28345a3843d07923b444e282ee803301d425f82d90b9200640268029004e00541e4843d0a1a17cc030404d803201d416c85c9009a108c2868e7f0c55013603a8773003201c425f83eb009a104404e81b5000e1ae417982e0809b06ec0da82d90b923bcc43584ff17c60134506864e8033001c10a8083097e01d416c85c90032184c58d8db103f63a6c111802700c303b40224019800e085404180190a460182041c6f10172079a030c4bf0b22020c003821500c20f4a00cc0070aee1b0c3a280188107001c506801880c3001c10a832717c5001e03a84bf05b20184003808303e207bc2988bff08ae101c09181b903660ab404f8f69043604940b880c7004e03b2063c2d9097e01d4030808303e207bc003853117fe115c203812303660ab47b481b9013e086c0928171037a00ac43c80c70a9d04963fa83c90675048e04182d91e6a335c28540918be61bfc3184083897e01d43fe80831e6a0b6428580c500ea12fc45b885908d6049c338408385b2172418a85bb0e5a310c29c8025185e05c2003c06100ea12fc16c8d170a46149400380110c5a14ec0a28123061e22da030c0610106024439f81e6800f148c16c8525000e3cd4062850a800f12fc2e481b3000e3da413c8315063a0c5c15683fb0b6616ec5908b231a8217a42078553046d001e0d981b900ea148c29286df03e2345c25f822b036202740f383d3000e049449441e78de22ffc1ab84348363172411281e70362048a15ac4c5022a0ad20a5c0db104a06940a542f59afa1d8c6844239872a18d417a8430807f0abc01f82390a9207e211cc23903e91036298835e8037006c3f6427d89921c4c57a427587020dec01380ff17b909a62448643084e1d9212ac7b7184508de2b585068433033402d8236842f125c2694201807e07ca0b5cb630ca50006585816b002a17c42f980270052080410b811b082e1e1c1328b691e76152c5868009160a18c44778b1504fa2bf412f8b1107062c1c1c28659163a2bcc206800115fd085e100816b002a17c42dd85b3004e00a410b8e471d5e379413e8e530aba0e0c58883870431085e1008b0316460954024816b0be600a4583826900122c5c176826306120ffc5828aff1c8a0744406821684d32c8c2f885bb0b6600540138029077a379413e8e530aba0e0c588859b04330e145908711163908060b580150be2009c0148915040239041e18b0716be2c34004809904d239341de8de504fa18c45918e5307062c4457e804b080619640c08fd715e505ae2fc85f10bea17cc19580270052) (ReplayFast.packedGroup 6 0x14f408d85650b06323212cc65d06ca3702125c2d701ca17dc0c68b1d022e0c2430d88de81d30d941d940e581d203943ce860f1d9607441028bb305ae2262123c2af165908f64048c22844b0dec1be802910dd03a63ce822515d2091c3078dbd0f3a0394074823d0aee17ac2da85b914ba096416d82e50496280212ccf2b14a5091e3ce8247159d092e167890f06420c8c05b87a30a71091e20f860f1b7a089411e8577048e11a413e82db0b0235c41368c30848f11a43e8423d81f60894072879d0c4a1732074c0e90c1e36f43ce823d0aee267a11ec0e9044a1e744cd879d01d225dc074834d0f3a263420f828d130d03a6112879d01d208f43a38e2d120a091a11ec0e90f3a08f450c80ff10d223c211ec22501ca1e74482823c81d3183c6de879d044a03942bb80e90496241426982578ce62f02125cdeb085a03fc147886910163392074c0e9048f134c3398c5281d3183c0fd890501d108f6269867319b1089607d80e50f3a183c6de85eb0b8e089411e8a93150625f42bb82d5148e175423181bb151108f607d879d0c1e17ac2d6898d100a2232112ca770b5a261a072c0fb01ca183c2f585b30f3a171c3a182251b62268a112c0e50f3a29dc06f88c481cb0394307879d026e3b2c0e882d50ee90396072860f0f3a089476581d105aa23ea112c60f0f3a0b5c76581d1887e0aec19040e581f6039421480e101be21ea0bdc1ff02f5039607d80e5051e183c6de81ff1832153429440e581be03943078dbd0aee236a072c0fb0c1e36f42af879d01c2036407180df03a207fc0728c1905b60b941048205105a22820e8c2870abe183c0e881ff01ca306447f82db05760baa0e8c5830872118426480bf03a21624552871b008e1bf41a887930aee1dea111c4610c1e171c1128247047a2e346d88222848f19844ae423d89be2414269423381ee32e2112c6611381088e075889719cd082e5ee8c8508b231c20c0c5a7028a126c2d54033829a3f1c0828032827b23c409e887682730a1c38c82e31f42082c14e4115830204e456e8753022a1d6c2ca8a4c830304e40c0823715de2ad43238a3f120a268209cc18104460894119823d017e1c6c390868d0d8e1b8c448813911a508f6374823d15ea1c84371889111e508f637486950c8e1a8c48289a28467088c0c086e90466127c5704233817e1c6c390868d0d8e1b643718b8102722aaa112c18104461ba411b8af1017e1c6c390868d0d8e1b8c09c82371571088e0c082e51cee1c84371889104460b2c20f88b8844739dc39186a10e360ad411b846108d21c045138a4f14ae24144ba4181844a06041114225826e132438f87210dc60d6a111c23d026e089451582230b9615c426f860f14dd08962648233044a29dc24a88c4844b092c1728e770e421b8c112423d846e08f4123823315e229ec125c4c908c2092c38d871e84971b1c5cd8dec848f08dc26484df1496214423484e90dce19f44e38d7514f508f654b8237899215cc21b4233817e1c6c34686c70e421b8c09c8225912222ea09cc4c908c210e4225813909d5088e1118225148e02fc38d867d136e35d452142258446132420f81d108d213a4373867d138635d453b4223925624840e8c46903a1056616c8158842b148c32e41ef850e1c5440c41e78b96297a0f2c4890c1a15dc1518dbc8307060c13041d5897a19da0dbc577036d074e2da89e683a3107c47c41bb913a2062048c5f1012106de535826880df153403741b5853208f20d8c0cb01fd04d62f983da824316bc09985f90bee17d46218201046a2d740ca85f1026a07e40908cb2833f2054032419180a61f320c7c57106e906362f880011a31060e2b885a90a46010a002c5f5000906060d380ee820f0c2421f8bef184604240838baf1cf22f320bdc43f183101e636386d900f105de5b1810082eb1ae4764415d93520a1c0ae417181be2aba0aeca11155e122c44f414f98fe1fa20a2c397029d00c62b880308043394472a8324801f00840078c9303e504a609483fd080a3622094cd8707fe3642092c02f0e860db4438412391ce2ab423e8a64824308cc0028a9c823f200c0e941178c5213e408f40cd87222eda063c2cf04360b9c16440c58be21724003801d0cae0bea03cc43b00f102e63538546815b12ec39540ab9b4a315a021c6b304c2130c0218b6c81531acc1cf84c2814f0e8470f405d8c8a1fa42ba805c814b311464682111829027e4f88bf481270b04131408388123a12038c655022101be4ed89fc80db17246d6405f8c1e15dc2d8405d8bca0a3c3f6404d88d6345c2bb830a8063172c2f3402f812622cc49180db1371006600387ee801b16fc42140058b76001c00285230a6a14cc1ab800d14420f845838b190b462c82006c5f10b7616cc590800d077a37941ea83d31ca62c64209838b0aa60754591400d8b260022002c5f70be217cc00380050a0200340f7822b0a6208bc131826507da0fbc12b83bd1bca10747298b391622192c5838af31646100c0188b55014900362f980050a02001c099838d0bf217c42dd853906ae0d543258b0116060124006824315e6391c01783d50e0e1bb458c8b230306029a006c5f30a022c0c024805f0be21f7c03783e1045a002458b8b19160e0fcc05682470b3a2c8c0ae80cd162a2c7c199885d03061ada002c5bb0bf217c400282410a72))) (q (ReplayFast.packedGroup 6 0x198c15d80a481930c6400d405f8c1e01cc28c842b0a261c340728a6b0032171c02f802b0106032432e83190c89032630780730a320ddc02f85130e1a09dc70e89e280e70394189860f006600ec03980390e5501ce0728313061229ac26380090e55017e535860f020a0dfc2128f1c8057081c04e81c4803303ec019860f003212ec01d802b120a1f0c02f8427007201cc0008eb680bf03943078f1d0a3226ac26e830908220022015c9a10c1e00cc00c84bb0076171c01881b7134a00e432b802a8077394430f85128057006407581b7172a00aa01ccb1d15f6115458a40198c1e006401d805f007207d202fc60f0076006402f80f3019200ca079c5771e450326480888b09e2266201dc0c900320a3c02f802b8eea2efa00cc05f0192183c16a815101e600ac01d85e7042a172c1bd829900320084084c20f025a27740924019920a183c2f384d30b9616d40728215051e0c5c084836307be00640e6855b19cd042610a853310420abc45c80ff0ad100ee01580c902a203cc2fb890505aa017c072860f0b8e176c0ec803103e214c4297829900760c5c18382350456178c08488b90ad213e40d885c4821314c43ea823d12be0f5c08082e90262042201dc033051e183c010803a83b303cc0158033120a0abc07f828f0077134c6428bdd01ee18da015c02b0aea03cc0a885f7120a171c07285db110215dc1578f3d03f200ec0ed80ff0192017c0ec41db874a0fa20ecc03309a607a409ec897197500ae064815101e6241402f80e50c1e179c10a85b90b6a172c4f382991b823d7c15783e506b20f7c07f802b0a3e0bfc0ec8317060e026c16685690279070669b8743197503ce482805f0192134c16a860f038200c47918577051e03cc0e9c1df057608ea079c03301ca1fb418b8c850c6e19cc2ad856906da03cc13a8c708383225c0f48bc082ef119c2368aae82a3017c06487c3000a225c57b4073963e2c742298afa80bf0324072860f0b8e0b5c25f8b1b00be01cc79a890500ea0c5c02282af0ff901ce02f860f0066171c58d8073139a222a082c4151d7615d437c40c981ca03ac02f87470b8e183c06489a10c1e171c6d8890500ea1ff443c83170b4901ce4cc8965006a261202fc07300be0a3a064c0eb165a31fc15780051b6102b607b8bdc80ff13c44028aae80e70b5c3078b1d00d901360e08206806709ac07d80330c1e172c2f38571015a236c49f80db0c1e172c2f3857111b615d452e8bbf08fa2a7a019c0331502041430785770bce16d429a80e5009a221463f80ff053202b408280eb0aee01cc18b856880e703ac3ba812c809b00cc45e80e5053202b408280eb0aee013418b8e5113b90136082860f0aee179c2da853306a60d340f88033009a0b5414c85b7015a03ac2b48e550326040430f80c90132026c2c789b5096601cc03bc743123a15940ff8d4280e72ebc0ff89d915422afc2278a14806704143078033007315dc0e985e6806702b403b86f3055e03fc12980e500ee07d448282d5020a02b4379803300720c5c11f81d903f201cc6ed88971b8a0a3412b407781ca00cc056807f05aa090c18b8077032618a4409893e80ff00cc01c815102ee01fa0a8c0330072236c03b86291ca207ba03bc03300fe00e60da898a80670414056860f007200cc10482050532081c15d801301123a6403b40398aee179c44985b513ce14d41ce862310d900ce05680330de607d4157865d144200ec0fc80ff03b6077401c80b104a500e607280ff015a171c482844511b627742ed889715ee1712019c105015a00cc01c807f815a039407588db007b15a418b824a8073183c2e38e5501fe04040088027010e026c03b837f0c560b543e1802118820f8c1d94033815a183c01980ff00ce004416a807e806702b401984f7007a253c0a888da8067039408280ad00720a9418b87ed0066236a152c03904a715a446d406781fe0084008894e80731c2401c40498146019c5d786330092094a146c1ff175d09f65d88bc50b3a2ef2136c14d041208ea134c20903c210fc4874263816a00ec436807707c61f0a0f7c2630d3104262b488131039041608288de820f0b94450410594ba09a42b380ad03de07fc06a80e50b8e041c0828205040e0094014809d01fe18ac2b489cb062607042ed82a713aa03c2082cc23021204145f78e51179907be13480e503de07fc083826b175e2ed410481e1121e1b3a135c0ad01d507be52e8269015a03940758bbf08fa07fc08381ef175e08240f0890f05ca281a134c0ad13b223744a080db14ba03ac550847d177d098e3f681090299092e01987ec8473107c52340ad815a098c11c824b04c6183c2e385e70b66172c6d88a828497098c307824b0bce172c4c6424b815a098c11cc5770aea2b2a056c2630c1e297405685e70b9608e44c640ad849602b416b84bf01e20a3c58e40ad81ca0b5c12584bf0c1e06f40c280ad0002067c183862a84970b5c1258c2b04c62a0c2b8842d14ba22f4547848308e9098e29e826314ba09a411c826b0af508e616b860f0b8e179c2d98db1039a10b425e81bd0e7e061411c41cd839a387c1c9426b84d2098c29e85c7000e092c32b828f009a08140ff8c2284d3098c52e888505ae183c4c5897b00da2c7423e898084cb10fc43f410b916a042a131c2630aee183c2e3817d05ca284c58d8a8084c7) (q (ReplayFast.packedGroup 6 0x183c0108019001e079c216803106be0394147805d060e00ec07f803d00bd00ee007802100ba006430781e700620a3c2e38011129e088426981e91909006e072860f004200c412381e70c520064007842d06be0a3c00d805d00760c1c02fc8b918be2f7414d87f68037183c010803103ce003c00c842d06be006c028c4e314d900ee307802103ce00cc314802f801e0a3c0564021801e0064019860f004201442bb828f085a03ec02f8aaf005e22e4405806711d500be15e80df0d8a1a140178a67050e2b52017c02f0e8e0d8401d405f8c1e00cc00c800f004201442bb80fb051e10b402f88b910162314033c1ff06da34e400d8d8a80bf0a1c21680f708ea017c0ff82a10d0e116c52a405f8472294c68580df0c523392028c0191186006453a8033001e006454784c90445008600780190066039430785e70b6e014402f806704b219141888073004209e403e84a71eaa145c2038409014a0edc50c8c2f007a23a40588c8500ee07a4255891c80fb183c0728019001e014402f806704b219141888021062e0ee43b283bb06720834716803d11d9019e1af842d072629b202fc2bb090a006c103843307720a3c09d40518c1e003c00c806700a2006c1038433077101460198019001e019c02880730106191402f8e1d18fe370407f807d09ae10cc253820f0a2e02c404b407d8c8a38741dc87650eae01f4230813a80e73a5c039408380a2019c007803301ca03ec55788890afa017c0ae82cf04d2007401080eb00790146033860f0bce16d42d9800f003200cc16a85350f8614cc14c802100a2020c26b8433094e145c10580b111d607fc2c1809e8163118446884c91a6d025e4888bdc8107183c2f385b30f8616d429a829900ce0b5401080510a660d4c1a6800f00660ee43b283690eae23b403e846109921f8203ec8d10d2a15942648d9c8043003c00c860f0202008404d80739eaa0bfa028c033001e05dc02880eb0972134c6438c850aca19ca033c60f0bce16d40078019085a073445c8067053214cc6f58c2f01fe0142033c0e50032003c21681cd1172183c29b8deb061630bc07f82050079017e14c8c7f01fe2cb4028c0e50ad20c5c4ee403b80620dec3b340398992250a00dc02b0b9615442f3400f801e0064307801b097a06f41e28185007201446934039801e006c25e860f006600ec2e387470ca200e432b401b801e006400d81011ca2187c043809b0862144200dc60f003600c444b8019001e006c3078031118603ac536805f0065006e00780190066006c1128e1f0f8e019c03988b903fe1fda039c0eb0cea025a033c0eb0e8623140178048803703ac00780190066006c3a188c50092017e2388232809326ec4028a52805f11c45df401b801e0064019801b009222e4017836d061608140ff8c1e809300cc072801b007203ac2e3856906261432017c00f003222e40ff823d0922081a00dc0e501d6003c00c80330092006c27188b9005e15a418b8313016209b403e401b81d60c2c77a82050166006c206810880930394075800f003200cc307805f1bd60c2c1028067117207341b68255081a058440e8317072a204c024851080cf039400c8569007a0c5c20689dc80bf019c03980eb00660a6402f407381ca03ac033800f0066138c01e81b512ae20144ba405f80be2532033c00f09c622e202fc74303fe03dc67b8cf319e232640608cf4801f017c25e80eb14d60064039800f0c3e13d42b487650aee230a024c197025d003e039800f00be12d425e86010bee29ac00c803301ca1444212842b00920c1c72a843f0036020c322404981d6006430783251b6e012404180a5123a2ed43028bc08093183c1928db7057603ac00c8033009202940748f23076e247403b8a1901fd012630783251b6e039415d80eb0bb615dc1d588970c1e006401985c7176a2f040c48077032606c4033881307962e4439d895917560124200812880ef27cc22c8451197101ce007805f096a12f42fb8a6b01ca171c2828073040a078401581e309de0ee42ed85c480e7039418b80eb0c8a05342bb8896801f039402f84bd01d629ac00c8299001e0c5c282807307760ee412c812d06a61d5c03b409f8aca350a039c0eb0aee19741b283b30eae225c13e400f8c1e00cc00c805f013e180400780730649027e53584f50eca15dc32e8365020a0eca039c4b5043e0a1425e80eb0c0229ac28884250f4636dc039865d055e0dfc07f856911ca04f2039c51114d60a6407585770bce16e42da82c5073a01cc0c980ff0192027c07480c305ca155a074c0eb1a6e1d0c5e040c991ca34dc46240c3818611442c6407381d615a447281c0801f0394535829903d6017c25e80eb0c0217dc26f801900660bdc16d83071caa003c2b480fb00e61444212842b04c6093c6f188a11cea2d5c144867b1082393c1598213048a1f940fa8e1d0aee0dfc398820f0e8207044198401032101ce25a8a6b09ea06743b284dd0aee105432e80e880bf183c03985130e1a03cc02f87c303e9017e079805f0c1e01cc28980330e1a039401d8a6b0b8e04c406481b5134104c630780730a3210ac5358019026209943af82048263039402f860f00e6144c019870d0076171c06440f38c1e01cc289870d04ee15dc072803b14d6171c0798c7f165a0a642b4813506060c6445082e5109103ce30780f2814b) (ReplayFast.packedGroup 6 0x209433d8685026a29cc50484bb1269017603380fb00ba030c402888680cf017c007848900e603ec03380710282003c22f843908961b1c37386c51b4613244148af480e3003c24480fb00ce01cc22f8abb1276235c0d2805980b201c20a0c80511c102e628e80b8827f2abc2d080fa827b0e3c0024045965a011209ac2e51c15037625e80dc80930b8c1438439052a19ec34087810d96112a002c005009204d40c18a6c814b13240fe4055835601647ea4005949204d4536813f01f60294492800f08be04f416a860f0b8e0014061805514d2298c52a84c501c21f2c7d340a5814a04fe0be82e31451029609a85c70c1e14f409e82d9014a07fc5818db1149104f64fc895712d222e44ba8135001e171c52e848d057a15f436689610d0617cc32b88b0827707fc76585e519a903762f980dc82732fa439287228093297402488b8826b29c409a897914da292406182fa826b25e45368a7114d22924003892502562952099c0c30c2207ec0ea8509050a027a098c2d700d904be5b98950825721d407d412981f639d45024093812606a2089c99d08ee2622084c82b01f5041616b86090cfd03e612f82aa81e720ec07d40e9961638fc0c640e5899204e2058c18701610376169872a81a7137c48b89ad114601fc51640c989aa2a8a062c67d1cf6035425f868d05ae220c69381bd07ba242c37540c38976001413b40c1837a0b5c32b816d1886080201cc03901f102c601c8b82815b00e432040a58532074a051c26704b60c7a04fc0050255025e40887fe8127179431d409198e2179463a407380e6226a041caa7128a038419a407d95ae252443a8aaa80ef2b6c5358ad280e71934033893b100a21ca033c8cb126201fc54d405d94fa22fc4028a7280b3037c178403386820d242ae40179a8a31540078017091215b401940178072351462a801705aa183c194827b085e0aec60c800f0e961e8c11a8bf3173a2f4c08d87b902f2028c62b82310b32313c1d183a91896189c62440179a8a183c16a81d10e7231546a2811b05aa183c0e88c19002e150462b40178c1e003c67c85b30b8e0c54281823105aa183c67c800f04f631542d985c7062a140c02c842f0b6a351408d830d03a2005c02e81af02be1c9c45280d280bb003c281860f0b8e0b540af86190e8621ac0f487b480b3171c269886b1d1d015e06f81f680ab12dc30140539af6150c6b54051837a12f4308867f010a044a01dc0751a4d00e601c875110be00ec07d87050cce0154029805106d61e52028c007103d00ee02a80390e0a1b64346866700b2014c3d9803b011a1e5c3d082b91e0a3bf43cd876d018a1eaa01dc7050cfa07ac1fc87968073019c01c879700ee00e402a80530e66068c06d81410cd61a7c79b403980ba00e403b8051155e212c02a805900a63bf436e866d1e0a03ea01cc0510072015402c884d0926211a01cc85f0dba1a4c433860d007601cc01c805500ae201c78f87f105a22dec40f407780761e5202ec051007600e403b877700ba1e3203bc05100aa016403b8f030cca1b5c25087d3104e038457c407780a200e402a805900a61efc40084a10dba19b478287f880a300e4028803b00aa014c02b87950fe2201c78f86910cd60dac07d405180a2207a033c039100d014601c880710ce12dc01d807305a21cac028879510ae069c78186650cda19ac6d186ef0d3e181c18084ec80a312dc433803b00e60b4439588570992211a01dc867007200ec028405d85c6015402c84a11d023592028c051003a014402e805500ae1e7c15b879a80bb01443d884c90f4d014640f800710bd00f616c8241047e2cb40b9403b80761ef402c805300ae17cc2f8838d00a22c9401e8b2880a30e3462185f10be601d47398051012608a4004809d079d01461c681cb00b2015c59a8b6b0df623345b7403b8c1a0164029805700760e341138b2516d639cc59388cd1ed900ee61582d30f421e5c39980df00a21e6a01cc03910ce00ec16b805900ae30ac2f985f1071a2c1458b803d8ef2024201dc03910ce00ec07d8073007a019c02e403d80aa014c3b68733007a1e9a039c1330719019e25d87c280bb0154029877d0e92206c01ec82f1e0900ee02a80530f921d3c0a48782807300e401d803d0ed600ec01c803d109e1f7441a80df08f23c3201ec03d00ba1d3c02e8059028a208a02fc48d001d017607d805900aa3bf436e86930db61b24007845f1e1a183c2e383c701c20ae439e872f16361d2201ec03d1071014634782b8807b1d643e98805104d00ee01c885b109620f4007845f00aa133c2f0875c8073219c01c875d0072183c2e3803b04421cba01dc0fb0e9e015402980e11e0a19a43648f330ea900e630785c70072088401d803d0ee211bc3c4403d80aa014c0d280dd028619a43648f3302961f3a01dc05500a603ec0a4879080732abc30785c700a61f240a582210f0500ce08d880e80430a5c07d401b93120efc447401983920072007c0210c1e172c2f3801b0aa2006400781e7085a00c41af8050805f075c4b1401b8c1e00840f38019001e10b4147801b101631f200dc0330c1e0084018801b055e03fc0f3802e803700ec00d803301ca003c307802103ce0a3c00c805d062e00f427c819301fe040430f81691026009c04d8c85027e00e201ec0e50042183c0188019003600f4461403b8036)))) (q (q (ReplayFast.packedGroup 6 0x6400380330062117437483bd0096133c4c7404b8ad6174c38286d9019e127434a40338be20bec06b8902803300642b585d30e0a254c55a80fb0d8e0f34566401985f615ac2e780670032000c418842705520cf41378864803326842b585d30e0a2b9c00c8031156a012c54a401985f62b9c0288a2300660b6c1b380190b862bac37a8f12806702f45664019824e031c1b3804f00322c242e185b90b821ad41e18f13083200cc1938561083501462b585d30e06368c3c58acc809711dc03c4045824600c201dc56d000900de01d82d7006e08ec48a8ea7160d00de01d82d7006e0204022403784f200ec0018075045a2c140408093163e2c042f88aff006e05540e58af715f6040c31b403795fe2c7c0e785f1006217cc57e8db509320f3c1ec87df1d120f4472983f116322dd45888b230656012c272803704a201a40ae40458bee17cc3388c4302dd00ee58582d70076002402285f705ae0c5c11a812102dd01162f88b07008a0cdc1e78b190826167459140458bee17c42f980751ed21de4022403b8bee17c42f982d7061204141838e25023a01841178b0716062c1472e8e450dee39941f8824c800712f40018277000e00ec064873f0c2207ec028813316160c1c0cf403b8c22000c0fd8007097a09dc01f803b112a02343f1809e8077000c25e8277037a050c11a80648007000c01d803f04e101960328509037a184416b8aff101a1aa4583806b1cba03e410c8e6d067900ee001803f007609e404185b30b7615e40428093067a22bc1d18e6d0aa5024e2f8835d02ad02160de870d0e39020e25e8082807f12240074003807612f416b8139000603a4078400385ae12f40de8611027200fc0a2800f0bca000c5838b2104222c02001c5090272003c0de84bd05ae001401d835f0126184401f8085028a17742f2806b0162396c2e8864500061fca0a2c4bd1616020a042c03b097a0b5c39f8611037a05bc0428090827300ec16b84bd037a184401f84d9152d04d62318004819f15ac2ff40cd8976020a049c60d01263db406685e501d61fbc5d940cd8c1a024c7b680eb0fde0332049c3810c1a13cc04987690352177475c8dd11d6e10541a187470052008c00a80cd01f6052c09c81350292033c1a282e30cde3e3418881450fe60ab45b48526819f0674067884482972c6459083911621024e2f283810296024c75c8eb70ae21c2444b8bb2829717642f284f3070218340498dd11d6e10541a18b0b02720a440a4c2d317261d1c5dc816c828b05140f9818e828b03ac44b80cc800713bc001414385b2338a066cbc3019a2ef2060c91f0181050648f8162807f247c01f4139923e0b7209ac91f0881002e48f800a8247247c1104115923e14aa077c91f0605035e48f865681a7247c58d40c9923e24d2058c91f0f8102be48f86a48007247c00140a1923e36c2048c91f16b9023e48f83188107247c6ee4077923e180a039c91f0b89006e033808d00e6001c00d80fa80e7019c00285cf0f1e0d3417d808d0ad603ec03989371312030c2408aaf046e0322039c56b0ba61c2c35882fb011a11ec26a882b0186254420f839a80e312dc0184041950603dc462403b923e12f40de861105aa01f401d8db100ea15842ea8041188607e433840678b9e15fc002856f0b9e0aa462a406385462f4a02ec91f097a0c1c0cf8302809318ec00240358bca2c82018cadd132a00c40038a8a806300c4439864d1196017445380fb0092235a018c94900621b040474031811e00c448389c9034611fc3d240318062001401a805d00ce12240388063146a15dc1d8896a80c701cc0d18031000a00d40338a6b0d820b8c031407391fa01c60188005006a019c02e81e5128a017401a8031000a29ac03889af13c2068c171833e80e3017401a8031000a079430684df00ee28d409c8a1b00fa2a1a033c05d129628e436089e48063019c018805d00e226bc4f281a3090e1e92038c0670c9a00c41c0805d00e228e40918aad03460162038c487107e019e01889071296121c03386d3126100c60388031128e01740398381006a24ec238818b06da35a42b18090806301c403980350c1a00c44a2407181d601c406d8073006a183402e8bbf08fa28bc2518a0914e601f44c1407380e2019c0758bb30ada17945e1407193a601744d789070346272403883b5198d01c64e4864d08fa0442031c33f13c100d656b806300ba01c44d7891b13ea034c0708035146101c656b806300e2241c4d3811513a501c60318ad71292069c041807100e6287a038c2df0c92028417e8070814315ac5714083834e2874077828905be04e4324829301c207ac55e82611551018e56b89490106017409a8063146d023e02e8a3680c70a1c02e81a705c61b0457c81651682023c19f829301ae1a6c34e8697099a07ac3448da31e36385c2c285970b2a02c405080af00c6050416882410486086c1414141932209844c9413580ba26bc48c8bea8107017417d8ae280fb247c5b84073846e283a033c0db01be24c202ec06700ba2b7c02e8067132e01740338a8d00ba019c4f2894b00e2030c56c8aad156e2b0a038c0e11559019e07d80670ad601ca033c07100ce030c03e407389b207ac49c89be80e3256c4c183bf110d019e2b589df050e020a02ec0fb15820174553880511c5017648f806701f6017449888cb050e) (q (ReplayFast.packedGroup 6 0x4476580210012013400e402d81f6232406d892e804300cc3b0800901f6242400b401d8146081a00bc009001703ac5d940098066002c0de800f091a002400b8033001606f4557860f01a60b5c07d88c100b229fa00bc03305160024307800b037a034c0dc82d7001e117c00b84c91509005e72881a109d61e6437282db1b463e9c00b80411a09005e05a821700ce01a416385c300d5002600b800b037a0684019860f003a0574460800900890076019800f08be183c016801d00422282016c033001e117c3078a03004300e4022401d806603ec007845f00ad005e0198017001606e416b860f00c21e1c65340178042313c01980170016003c00e8e51075a0e9c0168ec708e500b60198b0b0016183c0a08021037a311c0468217018a314a00bc03300020b5c00b80f1097e25fa004c03301f6003c22f80090fb62aba010c03305ae002c307800f003a0ebc67c802102a6196a010c033004212fc16b800b037a183c31e840700ce06cc76d89ec804300cc007801d075e33e416b860f0cb50076019800b037a017a005c0330016003c00e800309190076019800b011e00741af82d70c1e0ca43b78e97064638ac0078049091a375c3a38eea803b00cc30782d706460ca4047800b1c5600846f58d771dd6007446a402180661d8401982d70c1e0ca474b808f00161dbc052400b8066002c03c82d7007e023c3078323065209745b18e97050202cc33f816900ce1d1c76e844d13d9002e01982d70c1e00dc03b803300ce0b5c30780170aee003c2ec8037051600fc191802d004232b40cc800a8043046c10b80bf004235f2016c033007e019c10b800f05ae183c00b83af075a0e9c1918e7902ce00b4019803f042e003c2bb804718a61394562407980660a2c16b860f0646003c04885f300d20afc1608093002e17642bb80ad02b2197403c8114815b00cc16b860f012217cc03b40938066024401f801c812300cc30782d706461b84194408f8066183c16b8323065212fc030808f032a3a5c25280f0811f00cc16b860f06460ca412e80610fcd0236019860f0089011e2af83af008d01d62f2800680c300cc3078037014101462b2813a808f00cc62785e5190100260b880fa800b00cc000800f01de023c3e180050919001e01d8bc2800b1dd402880eb025a2ec40028bc304222eb2002c29903ea31fc0eb80f5197d0006019800f0be601840008489042e00140758b1f0c962bdc49e8e94800b00cc2fb80010bf216cc67c811700c2003c24482170c1e2c8458f8afb017e001457f810315ee1d1c00380091cc636d2003c0610bf217dc74d80750136101c2078b67012100160198061001e122410b8b1f030e011c1848317161a00245838249077a3934729840108b202b435680b901620cac29f862b08262c8a000c0611642001c01b8001000a2c540468b11169a18843a685a4800f03ac0038af6800300cc2d98cf9017a0da400080370126394c20483bd0c5638fc64440bd80660da4030800f06f2394c58f83bd093200243258e3f006e3222049cb211622024c58c4005800a2c82052c37d0091016601980f7050e003c22f860f01be116c32a8687021a3c0414f405781be016202ac565019e0154567846d00ae02944d94057817a015a02ac0330abe00ec6e180c908be01544d880bd13ad01560688a3300aa2a7a068c0a500af015c51740cf8abe159401d8ae915ce032601985cb1b861484359839f0ab201bc35540c78066172c2b8865f0d6502fe26780be818b0b6c6558b510c0a0bd46b786d5195d030e5e98c4b0156030622a8ace817f131446c40b5884201ee04c8e1280f3034403c405d85ae019c03b404f8d5e2fec04f8bf8806b161c0eb859e802300443f74007800e003c585803b0069004606a8611097a349c0de82d70e7e000c0b6805d0a2a02d402780d7044e2c9c3188009002201ec0ad825d018220da02ec0bf05ae12f4308805d161601da05fc0d5037a12f416b816d032e000c30883251d2e129406b4005962a001458c40bd88da029205cc38106dd02c61c08372800b0e2c002409f87120012049c391000902361c38004810b107c0024083870a0012040c36d000901e624b844480eb125c1e84031895a00c2035c4b1006101a6093803080cf12e40184065896a00c2030c5f10061014639a810a809f06540b5404b839a001201cc4c502fd001e00387d68067001c07d828715a22ae424588f48043160c575401b83be081421f882c803309cc4b840078032001c0108895003500865d181eb01e5001e01c89a3007200cc0108019000e012c4aa812b15d100e6019804f004200640288007009603ec1df8039060a0572028c30512cd00ce02780190ad6174c382867d0065013e00c856b00a2013c003808d03d624e407d404f8ad600842e987050cfa013c07d83bf025e00e62b585d30e061a146d1847710c621d407180d912aa160c41d81ff050e02fc0f680b900710146010801d0ad6044c084404f93120064025800714f1012e08d86950b9e03ac15487ef19b900ce04681eb0251008617d8021006615ac025896701f61c3c38b404b804200642f982cf110625fa010c0330ad6174c382867d00320bec061808d03d629e401080fb01c224b2019c03300060bea019c97f0066006400384bd0ad6174c38285cf05f603244b380fb0f7603143ec4033826e) (ReplayFast.packedGroup 6 0x1fac623808d01a9002e003800a802b001c0758bb300270b8c05280fa800f0364003400f815a311a003c059188e02a408380f700c5000e009800700ea00e400189a0800f004c0038039001e153462b80710006160c4cf400f8006004c003803903ea00543f4400798a2004c038800700d600b42fe85b9003a00a41b484510056306400c840b001e3b6c05384650336016a00cc01500e2000c02980191a9500ae00e8c510052114422a8071040e132c03d8d04805300b42dc806b0bfa01c40148207040a10fc015848513f601ec4ed809f012e360a014c0150e71007600a807100062b3c0698d4d003a351c0158738803b005403885430a7e30642428d4e8027004c06d4015800600fa009c003007e004c30f8bd318a2007461a845500290076003801309fa187c42a8003007e01c43e380cf1a8d004e001803f00e2004c61a80150102006200ac00301a5004e0018007007e01c43e3801301a6351a009c00700e21f1c6b58d6900d200a42db845300ca133c67f8505032600c2003c071189e004c00a807500720074003802e803b000c4c5400780d213042678006802b313c00e801500720ee200ac015005f000c5f58090803b000c01f802b003a0dfc70e87e8803b1054056802b000600fc00e80390e71007662880030122266417184e11ac100560018c5109c22662001c003005e005400e809b017a03f43f4873900720aba00ec01d002a064c001807101fe040401380cb01320dfc31c858f0047311c0558092803b395400ac02f00e2000c00a80ad1bc60074628807f06fe030a00ac055005e01c4001807d00ae0dfc0118027002a02240348075005200e42dc865d01da21a46238107137a1fa402587c50079022603e807100ae0dfc00a80271b9e000c60c8089016a136c6558c51017e03b442a8619088e07fc468408980fa01c402b837f005e000c03fc7390fd200e432e405780fa022c04d8409082a313c618807f00ae21546298c4709c202e203fc415081201a4288850f097a028a03ec00300e2030c628404b817a02d404480b701762154627804b00d2185404a404b98a2136c02580b8807b02f405a8b0b0006306403880e7003e26f42e185b9005217ec03480c509b602bc30c803d0635016e60c805b0126047c01c809680b733f41b88d5b0182357a02ac0710235012e27384e11a4500be0388013189e036c034802f016a0344066807d188e01fc054813518a100be0388013189e1f1c02a802f0af614c400187e8805f01d406d4013883a012a001c0df03be03840018061016600a4017859e8007037c02d8205087e00ac24284cb0026000c6258c5101ba311c2c1809281bb358c06e8d0881c302d405e86d081bf077c0da8061016600a42fe87a90069015602a8c5080e301840388041005201a406d40dd88aa02a2041c07b04ce3582025c0830095036e1478c5080cb1304267806500d2144a053c07b0b15020e06d8083014e312a06dcc51027a312204fcd6f0c0a356a041c09f18a101566258083189100ce2af80328003000402a404f80021122019c04f00650066000801880c7000403140d981ba00ca006c0010019035e1308032807b000401e40d580023b12069c00112d903460008174819f000443e40cd80023b62062c00113dd02fe00089e8817b000435c40b9800227aa05ac001168d02ce52080328163182c01940ad80022042054c00110c10296000866e814700040df409780021e12049c0010efd0246000896e811f0004247408d80022d2a03fc00110a501e635e803280ef1acc01940758bde00ca038cdc3006501b6244803280d736f401940698c1a00ca033c5d9006501862e5803280bf000451e405d800228ba02cc00105d9015e00081c680a300040e1404d800222aa023c0011151011600088ac808715c401940418aea00ca01fc00104fd00e62bb8032806f17a4019402d8bda00ca014c5eb006500862ef8032803b000451d401780020462008c0010545003e000809680130004519400780ca143a002c00100aa3152001c029028e08744de40018066007400780090bca000400180070c1e0b5c0368a78800700cc001800f091a00cc00e80fb0022005c06d89270006001c0028071050e2abc004800f0bca279c01b802c802f00cc07d8287001203ac0088007003a000c557800f0bca0084493800500e2005c4f3892f006f146c0c040218066004400e8003155e003c07d845f034a2094340862f0221004600e88d2800f00744678033000e00740018aaf01f6183c54f81ad00fe282c0698932800f007453a40038042007445d8033007e004400780090bca00dc00180eb000d00de0198011001e007407d845f10321a044c0862f021d0086019803f0022003c00485e50002183c0108b7b095e001a010c033001e00242f28001019a00744c240058066003c00485e500090076010801d01f6037c4634021803a03ec06f802100c21a2a010c033001e00242f280010c1e1dd4098888a803b008400e8033001e00242f2800101f6117c30781bb00ba25fc0388004803b00cc00780090bca000407d845f0f8606ec03888c70066002400785e500021f0c22f80fb0376019c0758071100a2a0468b801d040a014454c40218066002400785e50002035c075803f000d00760198043006602a400740178066002403a800e8013008400480170e86))) (q (ReplayFast.packedGroup 4 0x4003806709f203fc72a8e510202009c065809b12be375c315804900e614b40198091111606ac4cc4007801626844bf80010202026c04c80ff004e0094374820306fe163c08f89a28003001c006801300c200040078041019200dc2fe85fb1332005439c874b017e08d467140158bfa077c01a825b142e013a004cef700f10006001800700021232002c0d70c7e031a000c00700260104064800518aa000407d80e511b50016009800d000e00140048003010a00ec6278b0b085a315401080430142222a004c04101920132002c013000e00140008008800b004c0068007000602146278b0b085a00540108004802b02c405080908013010426880088027003400380150026005c004805d01f60a1c33080451d9607fc00d81070539005e5f58015800e003400b8013955e006400a8aaf003203ec009880511d5006607d800900be011c2be8ecb0036057200bc4c900120056567801383fe0b8c00b8c18801b001c00a800b0072014407580c90026336c66485650019005e21f8c46802701443a1813f03fe306421f82070026346c0478082802b001c075889700a2005c664400f800e002e2468002800f001c0758bb3001601a40588007112d002e00a800300da002c007837c8017000c003800b0e8600540368019024a05ec6ad4019800e) (q (ReplayFast.packedGroup 2 0x345c04c80b507861ce2001c00b00ee000c063800500de0274004400b8016001c14c80011caa040407f8099010e026c2c7837d003e008a005c001001602d4080400b81ae003400040078002001c03480ff0202009404c8b63134202c4101814e800f0004003800b008200e401f81f5001b132c3f4400b8006) (ReplayFast.packedGroup 1 0x22000407f80250202026400182af016a0f0c3f44003800e000400180390202))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22642 : (runProg 6 (evenMask 217) (s22642,get4 s22642 0) p22642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h27 h28 h30 h46 h54 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s22642 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4439,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z5527,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1995 7),(R (R Z6791 u4 4) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z317 7),(R (R Z4771 u22 22) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5719 u38 38) u50 50) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2259,(R (R Z6876 u4 4) u68 68),Z2259,Z2259⟩,Z3569⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4931 u22 22) u50 50),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5976 u4 4) u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2491,(R Z7252 u28 28),Z2491,Z2491⟩,Z3854⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,(R Z6536 u28 28),Z1818,Z1818⟩,⟨Z2825,Z7778,Z2825,Z2825⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4554 u106 106) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,(R (R Z5568 u53 53) u117 117),Z1070,Z1070⟩,⟨(R Z2052 u38 38),(R (R Z6813 u4 4) u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3323⟩,⟨⟨Z334,(R (R (R Z4822 u53 53) u76 76) u117 117),Z334,Z334⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z5756 u106 106) u107 107),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6926,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3619⟩,⟨⟨Z628,(R Z4991 u38 38),Z628,Z628⟩,⟨Z1654,(R (R Z6024 u4 4) u68 68),Z1654,Z1654⟩,⟨(R u121 Z2535 121),(R Z7448 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3885⟩,⟨⟨Z758,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z758,Z758⟩,⟨Z1847,(R (R Z6726 u4 4) u68 68),Z1847,Z1847⟩,(R u56 (R u54 Z2894 54) 56),(R (R Z4215 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4598 u50 50) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u118 118),(R (R Z5643 u53 53) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),(R (R Z6836 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨(R u1 Z398 1),(R (R Z4852 u38 38) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R (R (R Z5792 u53 53) u107 107) u117 117),Z1487,Z1487⟩,⟨Z2401,Z7061,Z2401,Z2401⟩,Z3690⟩,⟨⟨(R Z673 u30 30),(R Z5024 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1698 65),Z6244,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,Z7631,Z2620,Z2620⟩,(R Z3998 u76 76)⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5367 u38 38) u50 50) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z6745 u4 4) u68 68),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z2962 121),(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4688 u50 50),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5680,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,(R (R Z6853 u4 4) u68 68),Z2243,Z2243⟩,Z3446⟩,⟨⟨Z459,(R Z4876 u76 76),Z459,Z459⟩,⟨(R u27 Z1558 27),(R (R Z5828 u53 53) u117 117),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2459,Z7154,Z2459,Z2459⟩,Z3756⟩,⟨⟨Z692,(R Z5223 u22 22),Z692,Z692⟩,⟨(R Z1760 u106 106),Z6424,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2671 56),(R Z7738 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z4026 u50 50) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5392 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,(R (R Z6762 u4 4) u68 68),Z1963,Z1963⟩,Z3115,(R Z4382 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4462,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R Z5543 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2010 71),(R (R Z6798 u4 4) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z4777 u22 22) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R Z5727 u38 38),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,(R (R Z6880 u4 4) u68 68),Z2285,Z2285⟩,Z3575⟩,⟨⟨Z559,(R (R Z4946 u50 50) u90 90),Z559,Z559⟩,⟨Z1638,(R (R (R Z5990 u4 4) u28 28) u68 68),Z1638,Z1638⟩,⟨Z2498,(R Z7256 u28 28),Z2498,Z2498⟩,Z3861⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,Z6652,Z1823,Z1823⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7822,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4562 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1075 u117 117),(R (R Z5594 u53 53) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2071,(R (R Z6817 u4 4) u68 68),Z2071,Z2071⟩,Z3331⟩,⟨⟨(R u7 Z342 7),(R Z4831 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5763 u106 106),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2339,(R Z6936 u28 28),Z2339,Z2339⟩,Z3642⟩,⟨⟨Z637,(R (R Z5006 u38 38) u50 50),Z637,Z637⟩,⟨Z1658,Z6080,Z1658,Z1658⟩,⟨(R u121 Z2548 121),Z7587,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3931 u38 38)⟩,⟨⟨Z775,(R Z5333 u90 90),Z775,Z775⟩,⟨Z1855,(R (R Z6732 u4 4) u68 68),Z1855,Z1855⟩,(R u57 Z2947 57),(R (R Z4220 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z6840 u4 4) u28 28) u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3395⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1497,(R Z5800 u107 107),Z1497,Z1497⟩,⟨(R u63 Z2407 63),(R Z7072 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3710⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5032 u53 53) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z6268,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,(R Z7693 u28 28),Z2644,Z2644⟩,(R (R Z4007 u38 38) u76 76)⟩,⟨⟨(R Z810 u76 76),(R (R Z5374 u90 90) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1902,(R (R Z6749 u4 4) u68 68),Z1902,Z1902⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4716 u53 53) u117 117),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u71 Z1174 71),(R (R Z5689 u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,(R (R Z6859 u4 4) u68 68),Z2247,Z2247⟩,Z3454⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4883 u50 50) u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1582,(R (R Z5843 u53 53) u117 117),Z1582,Z1582⟩,⟨(R (R Z2475 u46 46) u64 64),Z7168,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3760⟩,⟨⟨Z699,(R Z5235 u22 22),Z699,Z699⟩,⟨Z1765,Z6468,Z1765,Z1765⟩,⟨(R u56 Z2683 56),(R Z7750 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4042 u76 76)⟩,⟨⟨Z859,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),Z859,Z859⟩,⟨(R Z1973 u118 118),(R (R Z6772 u4 4) u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3119,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4486,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z983 20),(R Z5552 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2018 71),(R (R Z6803 u4 4) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z4787 u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5736 u38 38),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6888,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3595⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4970 u107 107),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1643,(R (R Z6000 u4 4) u68 68),Z1643,Z1643⟩,⟨Z2502,Z7292,Z2502,Z2502⟩,Z3866⟩,⟨⟨(R u71 Z740 71),(R (R Z5286 u22 22) u50 50),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1830,(R (R Z6713 u4 4) u68 68),Z1830,Z1830⟩,⟨(R (R Z2877 u117 117) u127 127),Z7831,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4575 u53 53) u106 106) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,(R Z5617 u107 107),Z1110,Z1110⟩,⟨(R Z2079 u120 120),(R (R Z6827 u4 4) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3341⟩,⟨⟨(R u71 Z362 71),(R (R Z4838 u38 38) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1461,(R Z5772 u106 106),Z1461,Z1461⟩,⟨Z2346,Z7037,Z2346,Z2346⟩,Z3656⟩,⟨⟨Z649,(R Z5013 u106 106),Z649,Z649⟩,⟨(R u1 Z1669 1),Z6176,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2602,(R Z7595 u28 28),Z2602,Z2602⟩,(R Z3976 u76 76)⟩,⟨⟨Z783,(R (R Z5346 u50 50) u90 90),Z783,Z783⟩,⟨Z1865,(R (R Z6737 u4 4) u68 68),Z1865,Z1865⟩,(R u121 Z2951 121),(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4650 u50 50),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5665 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R (R (R Z6844 u4 4) u28 28) u68 68),Z2194,Z2194⟩,Z3427⟩,⟨⟨(R u65 Z431 65),(R (R Z4863 u76 76) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2423,(R Z7097 u28 28),Z2423,Z2423⟩,Z3718⟩,⟨⟨Z681,(R (R Z5038 u53 53) u117 117),Z681,Z681⟩,⟨(R (R Z1735 u38 38) u50 50),Z6304,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2649,Z7717,Z2649,Z2649⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R Z5380 u90 90) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u117 117),(R (R Z6753 u4 4) u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z4282 u90 90)⟩⟩,⟨⟨⟨Z291,(R (R Z4742 u76 76) u107 107),Z291,Z291⟩,⟨(R u20 Z1199 20),(R (R Z5703 u53 53) u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2251,(R (R Z6865 u4 4) u68 68),Z2251,Z2251⟩,Z3470⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4889 u50 50) u76 76),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1603 u127 127),(R (R Z5864 u53 53) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7219,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3784⟩,⟨⟨Z703,(R Z5242 u22 22),Z703,Z703⟩,⟨Z1788,Z6492,Z1788,Z1788⟩,⟨Z2694,(R Z7759 u28 28),Z2694,Z2694⟩,(R Z4059 u90 90)⟩,⟨⟨Z909,(R Z5511 u106 106),Z909,Z909⟩,⟨Z1977,(R (R Z6782 u4 4) u68 68),Z1977,Z1977⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4407 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4516 u38 38) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1049 u53 53),Z5559,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2023 71),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3319⟩,⟨⟨(R u71 Z330 71),(R (R Z4794 u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u27 Z1355 27),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2310,Z6904,Z2310,Z2310⟩,Z3615⟩,⟨⟨Z618,(R Z4982 u107 107),Z618,Z618⟩,⟨Z1650,(R (R Z6012 u4 4) u68 68),Z1650,Z1650⟩,⟨Z2506,Z7303,Z2506,Z2506⟩,Z3881⟩,⟨⟨(R u71 Z748 71),(R (R Z5292 u22 22) u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1843 u4 4),(R (R Z6718 u4 4) u68 68),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u56 Z2884 56),Z7847,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R Z4192 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4591 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,Z5630,Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R (R Z6831 u4 4) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3378⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4845 u53 53) u76 76) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5784 u53 53) u106 106) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z7049,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3666⟩,⟨⟨Z653,(R Z5019 u106 106),Z653,Z653⟩,⟨(R u65 Z1689 65),Z6212,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u118 118),Z7623,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z798,(R (R Z5353 u90 90) u106 106),Z798,Z798⟩,⟨(R Z1869 u68 68),(R (R Z6741 u4 4) u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u121 Z2957 121),(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4666,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5672 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R (R Z6848 u4 4) u68 68),Z2207,Z2207⟩,Z3439⟩,⟨⟨Z450,(R (R Z4869 u76 76) u107 107),Z450,Z450⟩,⟨(R u126 Z1546 126),Z5821,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2451 u127 127),(R Z7134 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3735⟩,⟨⟨Z687,(R (R (R Z5198 u22 22) u90 90) u106 106),Z687,Z687⟩,⟨Z1751,(R Z6364 u28 28),Z1751,Z1751⟩,⟨Z2663,(R Z7733 u28 28),Z2663,Z2663⟩,(R Z4019 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5385 u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R (R Z6758 u4 4) u68 68),Z1954,Z1954⟩,Z3105,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨Z295,(R Z4746 u76 76),Z295,Z295⟩,⟨Z1210,(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),Z1210,Z1210⟩,⟨Z2255,(R (R Z6870 u4 4) u68 68),Z2255,Z2255⟩,Z3524⟩,⟨⟨Z515,(R Z4925 u22 22),Z515,Z515⟩,⟨Z1614,(R (R Z5962 u4 4) u68 68),Z1614,Z1614⟩,⟨Z2486,(R Z7238 u28 28),Z2486,Z2486⟩,Z3830⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1814,Z6508,Z1814,Z1814⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7765 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4074⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5515 u50 50),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R (R Z6786 u4 4) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3199 126),(R Z4431 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4446 u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R Z5532 u38 38) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z6793 u4 4) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4774 u22 22) u76 76) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5720 u38 38) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2260,(R (R Z6877 u4 4) u68 68),Z2260,Z2260⟩,Z3570⟩,⟨⟨Z547,(R (R (R Z4933 u22 22) u53 53) u117 117),Z547,Z547⟩,⟨Z1633,(R (R Z5980 u4 4) u68 68),Z1633,Z1633⟩,⟨Z2493,(R Z7253 u28 28),Z2493,Z2493⟩,Z3858⟩,⟨⟨(R u7 Z720 7),(R (R Z5269 u22 22) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,Z6584,Z1819,Z1819⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7779,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4555 u106 106) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5573 u50 50) u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2058,(R (R Z6814 u4 4) u68 68),Z2058,Z2058⟩,Z3324⟩,⟨⟨(R u7 Z336 7),(R (R Z4828 u76 76) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6928,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3620⟩,⟨⟨Z631,(R Z4992 u106 106),Z631,Z631⟩,⟨Z1655,(R (R Z6028 u4 4) u68 68),Z1655,Z1655⟩,⟨(R u121 Z2541 121),(R Z7450 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3886⟩,⟨⟨Z770,(R (R (R Z5303 u22 22) u53 53) u117 117),Z770,Z770⟩,⟨Z1849,(R (R Z6727 u4 4) u68 68),Z1849,Z1849⟩,(R u56 Z2897 56),(R (R Z4216 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4602 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u118 118),(R (R Z5653 u38 38) u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),(R (R Z6837 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1490,(R Z5794 u107 107),Z1490,Z1490⟩,⟨Z2402,Z7064,Z2402,Z2402⟩,Z3691⟩,⟨⟨(R Z674 u46 46),Z5029,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1700 65),Z6248,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z7632,Z2623,Z2623⟩,(R Z4000 u76 76)⟩,⟨⟨(R Z807 u76 76),(R (R Z5368 u38 38) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z6746 u4 4) u68 68),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R u121 Z2963 121),(R Z4266 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z4695 u53 53) u117 117),Z247,Z247⟩,⟨(R u71 Z1169 71),(R (R Z5683 u53 53) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,(R (R Z6854 u4 4) u68 68),Z2244,Z2244⟩,Z3447⟩,⟨⟨Z460,(R (R Z4877 u50 50) u76 76),Z460,Z460⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R Z5833 u53 53) u117 117),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2461,Z7155,Z2461,Z2461⟩,Z3757⟩,⟨⟨Z693,(R Z5227 u22 22),Z693,Z693⟩,⟨(R Z1762 u106 106),Z6448,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2672 56),(R Z7740 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1965,(R (R Z6764 u4 4) u68 68),Z1965,Z1965⟩,Z3116,(R Z4384 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4470 u38 38),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z971 20),(R (R Z5545 u50 50) u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2012 71),(R (R Z6799 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z6881 u4 4) u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3589⟩,⟨⟨(R (R Z567 u4 4) u28 28),(R Z4947 u90 90),(R (R Z567 u4 4) u28 28),(R (R Z567 u4 4) u28 28)⟩,⟨Z1639,(R (R (R Z5992 u4 4) u28 28) u68 68),Z1639,Z1639⟩,⟨Z2499,Z7283,Z2499,Z2499⟩,Z3862⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1824,Z6672,Z1824,Z1824⟩,⟨(R (R Z2874 u117 117) u120 120),Z7823,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4564 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R (R (R Z5604 u38 38) u53 53) u117 117),Z1103,Z1103⟩,⟨Z2074,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2074,Z2074⟩,Z3333⟩,⟨⟨(R u7 Z343 7),(R (R Z4832 u50 50) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5764 u53 53) u106 106) u117 117),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2342,Z6939,Z2342,Z2342⟩,Z3644⟩,⟨⟨Z644,(R Z5007 u38 38),Z644,Z644⟩,⟨Z1659,Z6104,Z1659,Z1659⟩,⟨(R Z2556 u117 117),(R Z7590 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z3939 u107 107)⟩,⟨⟨Z777,(R (R (R Z5336 u53 53) u90 90) u117 117),Z777,Z777⟩,⟨Z1856,(R (R Z6733 u4 4) u68 68),Z1856,Z1856⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4623,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5661 u38 38),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z6841 u4 4) u28 28) u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3415⟩,⟨⟨(R u65 Z427 65),(R (R Z4860 u76 76) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1498,(R (R Z5802 u50 50) u107 107),Z1498,Z1498⟩,⟨Z2408,Z7073,Z2408,Z2408⟩,Z3713⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5034,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1706,Z6272,Z1706,Z1706⟩,⟨Z2645,(R Z7694 u28 28),Z2645,Z2645⟩,(R (R Z4008 u38 38) u76 76)⟩,⟨⟨Z811,(R (R (R Z5376 u50 50) u90 90) u106 106),Z811,Z811⟩,⟨Z1919,(R (R Z6750 u4 4) u68 68),Z1919,Z1919⟩,(R u121 Z3046 121),(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨Z287,(R (R Z4734 u22 22) u76 76),Z287,Z287⟩,⟨(R u71 Z1175 71),Z5691,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,(R (R Z6860 u4 4) u68 68),Z2248,Z2248⟩,Z3456⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4884 u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1600 u91 91),(R (R (R Z5853 u50 50) u53 53) u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7192 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3762⟩,⟨⟨Z700,(R (R Z5236 u22 22) u38 38),Z700,Z700⟩,⟨Z1770,Z6472,Z1770,Z1770⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7751 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,(R Z4043 u76 76)⟩,⟨⟨Z864,(R (R (R Z5408 u53 53) u90 90) u117 117),Z864,Z864⟩,⟨(R Z1974 u118 118),(R (R Z6775 u4 4) u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3120,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4490 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5553 u50 50) u107 107),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R (R Z6804 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5738 u38 38) u50 50),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6889,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3596⟩,⟨⟨Z599,Z4971,Z599,Z599⟩,⟨Z1644,(R (R Z6002 u4 4) u68 68),Z1644,Z1644⟩,⟨Z2503,Z7294,Z2503,Z2503⟩,Z3868⟩,⟨⟨(R u71 Z742 71),(R Z5287 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1832,(R (R Z6714 u4 4) u68 68),Z1832,Z1832⟩,⟨(R u56 (R u54 Z2879 54) 56),Z7832,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4099 u50 50)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4582 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,(R (R (R Z5621 u53 53) u107 107) u117 117),Z1113,Z1113⟩,⟨(R Z2080 u120 120),(R (R Z6828 u4 4) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3372⟩,⟨⟨(R u71 Z363 71),(R (R Z4839 u76 76) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5774 u50 50) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2347,Z7038,Z2347,Z2347⟩,Z3658⟩,⟨⟨Z650,(R (R Z5015 u50 50) u106 106),Z650,Z650⟩,⟨(R u1 Z1672 1),Z6184,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u118 118),(R Z7596 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨Z787,(R Z5347 u90 90),Z787,Z787⟩,⟨(R Z1866 u68 68),(R (R (R Z6738 u4 4) u28 28) u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u121 Z2954 121),(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4654,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5667 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2196,Z2196⟩,Z3430⟩,⟨⟨Z436,(R (R (R (R Z4864 u53 53) u76 76) u106 106) u117 117),Z436,Z436⟩,⟨(R u126 Z1536 126),(R Z5817 u50 50),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7103,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3719⟩,⟨⟨Z682,(R (R (R Z5043 u50 50) u53 53) u117 117),Z682,Z682⟩,⟨Z1741,Z6308,Z1741,Z1741⟩,⟨Z2660,Z7723,Z2660,Z2660⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u1 Z825 1),(R (R Z5382 u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1923 u117 117),(R (R (R Z6754 u4 4) u28 28) u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z292,(R Z4743 u76 76),Z292,Z292⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5709 u38 38) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2252,(R (R Z6866 u4 4) u68 68),Z2252,Z2252⟩,Z3471⟩,⟨⟨Z493,(R (R (R Z4894 u53 53) u76 76) u117 117),Z493,Z493⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5956 u4 4) u68 68),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2481,Z7220,Z2481,Z2481⟩,Z3787⟩,⟨⟨Z704,(R (R (R Z5243 u22 22) u53 53) u117 117),Z704,Z704⟩,⟨Z1790,(R Z6496 u28 28),Z1790,Z1790⟩,⟨Z2695,(R Z7760 u28 28),Z2695,Z2695⟩,(R Z4060 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5512 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4408 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4519 u38 38) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,(R Z5560 u50 50),Z1051,Z1051⟩,⟨Z2024,(R (R Z6809 u4 4) u68 68),Z2024,Z2024⟩,Z3320⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4795 u53 53) u76 76) u90 90) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u27 Z1358 27),(R (R Z5753 u106 106) u107 107),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2313,Z6919,Z2313,Z2313⟩,Z3616⟩,⟨⟨Z620,Z4983,Z620,Z620⟩,⟨Z1651,(R (R Z6014 u4 4) u68 68),Z1651,Z1651⟩,⟨Z2507,(R Z7444 u28 28),Z2507,Z2507⟩,Z3882⟩,⟨⟨(R u71 Z749 71),(R Z5293 u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1844 u4 4),(R (R Z6720 u4 4) u68 68),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u56 Z2885 56),Z7851,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4594 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u118 118),(R Z5632 u50 50),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z6832 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3380⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4849 u38 38) u76 76) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1476,(R Z5789 u107 107),Z1476,Z1476⟩,⟨(R u126 Z2388 126),Z7050,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3668⟩,⟨⟨Z654,(R Z5021 u107 107),Z654,Z654⟩,⟨(R u65 Z1692 65),Z6224,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u118 118),Z7627,(R Z2612 u118 118),(R Z2612 u118 118)⟩,(R Z3994 u76 76)⟩,⟨⟨Z799,(R Z5358 u90 90),Z799,Z799⟩,⟨(R Z1870 u68 68),(R (R Z6742 u4 4) u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u121 Z2958 121),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4667,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5673 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u59 59),(R (R Z6849 u4 4) u68 68),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3441⟩,⟨⟨Z452,(R (R (R Z4870 u50 50) u76 76) u107 107),Z452,Z452⟩,⟨Z1553,(R Z5823 u50 50),Z1553,Z1553⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7135 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3737⟩,⟨⟨Z689,(R (R Z5200 u22 22) u90 90),Z689,Z689⟩,⟨Z1754,Z6408,Z1754,Z1754⟩,⟨Z2664,(R Z7734 u28 28),Z2664,Z2664⟩,(R Z4022 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1955,(R (R Z6759 u4 4) u68 68),Z1955,Z1955⟩,Z3106,(R Z4306 u90 90)⟩⟩,⟨⟨⟨Z296,(R (R (R Z4747 u53 53) u76 76) u117 117),Z296,Z296⟩,⟨Z1222,(R (R Z5715 u38 38) u106 106),Z1222,Z1222⟩,⟨Z2256,(R (R Z6872 u4 4) u68 68),Z2256,Z2256⟩,Z3563⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4927 u22 22) u106 106),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5964 u4 4) u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2487,Z7247,Z2487,Z2487⟩,Z3833⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5259 u22 22) u38 38) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1815 u107 107),Z6512,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7766 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4075⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5516,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z6788 u4 4) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3202 126),(R Z4432 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4450,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5538 u38 38) u53 53) u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1997 7),(R (R Z6795 u4 4) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4775 u22 22) u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2261,(R (R Z6878 u4 4) u68 68),Z2261,Z2261⟩,Z3572⟩,⟨⟨Z550,(R Z4940 u90 90),Z550,Z550⟩,⟨Z1635,(R (R Z5984 u4 4) u68 68),Z1635,Z1635⟩,⟨Z2495,(R Z7254 u28 28),Z2495,Z2495⟩,Z3859⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,Z6592,Z1820,Z1820⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7792,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4556 u106 106) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1073 u117 117),(R (R Z5577 u53 53) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2061,(R (R Z6815 u4 4) u68 68),Z2061,Z2061⟩,Z3327⟩,⟨⟨(R u7 Z337 7),(R (R Z4829 u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5759 u106 106) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2321 u61 61),Z6933,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3632⟩,⟨⟨Z632,(R (R Z4998 u53 53) u117 117),Z632,Z632⟩,⟨Z1656,Z6056,Z1656,Z1656⟩,⟨(R u121 Z2542 121),Z7515,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z3895 u76 76)⟩,⟨⟨Z771,(R (R Z5331 u90 90) u107 107),Z771,Z771⟩,⟨Z1850,(R (R Z6729 u4 4) u68 68),Z1850,Z1850⟩,(R (R u56 Z2903 56) u64 64),(R (R Z4218 u22 22) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4604 u107 107),Z88,Z88⟩,⟨(R u7 Z1132 7),(R (R Z5654 u38 38) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6838 u4 4) u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3388⟩,⟨⟨(R u65 Z418 65),(R (R Z4854 u38 38) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1495,(R (R Z5796 u50 50) u107 107),Z1495,Z1495⟩,⟨(R u63 Z2404 63),Z7069,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3707⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5030 u50 50),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z6252,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R Z7688 u28 28),Z2632,Z2632⟩,(R Z4002 u76 76)⟩,⟨⟨Z808,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),Z808,Z808⟩,⟨Z1898,(R (R Z6747 u4 4) u68 68),Z1898,Z1898⟩,(R u121 Z2964 121),(R (R Z4272 u38 38) u90 90)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4696 u53 53) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u71 Z1171 71),Z5685,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,(R (R Z6856 u4 4) u68 68),Z2245,Z2245⟩,Z3451⟩,⟨⟨Z462,(R (R (R Z4879 u53 53) u76 76) u117 117),Z462,Z462⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5838 u50 50),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2463,Z7163,Z2463,Z2463⟩,Z3758⟩,⟨⟨Z695,(R (R Z5229 u22 22) u50 50),Z695,Z695⟩,⟨(R Z1763 u106 106),Z6452,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7745 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,(R Z4032 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5395 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1968,(R (R Z6766 u4 4) u68 68),Z1968,Z1968⟩,Z3117,(R Z4386 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4474 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z974 20),(R (R (R Z5547 u53 53) u106 106) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2013 71),(R (R Z6801 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4779 u22 22) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R Z5730 u38 38),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z6883 u4 4) u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3591⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4948 u53 53) u90 90) u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1640,(R (R Z5996 u4 4) u68 68),Z1640,Z1640⟩,⟨Z2500,Z7285,Z2500,Z2500⟩,Z3863⟩,⟨⟨(R u71 Z736 71),(R (R Z5280 u22 22) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1826,Z6692,Z1826,Z1826⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7829,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4566 u50 50) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R (R Z5608 u106 106) u107 107),Z1105,Z1105⟩,⟨(R Z2077 u120 120),(R (R Z6822 u4 4) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3335⟩,⟨⟨(R u7 Z344 7),(R Z4833 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5766 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2344,Z6942,Z2344,Z2344⟩,Z3645⟩,⟨⟨Z646,(R (R (R Z5008 u38 38) u53 53) u117 117),Z646,Z646⟩,⟨(R u1 Z1663 1),Z6108,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2589,(R Z7593 u28 28),Z2589,Z2589⟩,(R Z3974 u76 76)⟩,⟨⟨Z779,(R (R Z5342 u90 90) u106 106),Z779,Z779⟩,⟨Z1858,(R (R Z6734 u4 4) u68 68),Z1858,Z1858⟩,(R u121 Z2949 121),(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4635 u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5663 u106 106) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),(R (R (R Z6842 u4 4) u28 28) u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3424⟩,⟨⟨(R u65 Z428 65),(R (R Z4861 u76 76) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1499,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),Z1499,Z1499⟩,⟨(R u63 Z2409 63),Z7075,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3715⟩,⟨⟨Z679,(R Z5036 u50 50),Z679,Z679⟩,⟨Z1712,Z6284,Z1712,Z1712⟩,⟨Z2646,(R Z7695 u28 28),Z2646,Z2646⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R Z5377 u90 90) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u117 117),(R (R Z6751 u4 4) u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨Z288,(R Z4738 u76 76),Z288,Z288⟩,⟨Z1182,(R (R (R Z5694 u50 50) u53 53) u117 117),Z1182,Z1182⟩,⟨Z2249,(R (R Z6861 u4 4) u68 68),Z2249,Z2249⟩,Z3458⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z4885 u53 53) u76 76) u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5855 u50 50),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7198,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3763⟩,⟨⟨Z701,(R (R Z5238 u22 22) u107 107),Z701,Z701⟩,⟨Z1773,Z6476,Z1773,Z1773⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7752 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,(R Z4055 u22 22)⟩,⟨⟨(R u20 Z866 20),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1975 u118 118),(R (R Z6779 u4 4) u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3121,(R (R Z4405 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4494,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1044 u22 22),(R Z5554 u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2021 71),(R (R Z6805 u4 4) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3317⟩,⟨⟨(R u71 Z328 71),(R (R Z4791 u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6894,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3613⟩,⟨⟨Z609,(R (R Z4975 u53 53) u117 117),Z609,Z609⟩,⟨Z1646,(R (R Z6004 u4 4) u68 68),Z1646,Z1646⟩,⟨Z2504,Z7295,Z2504,Z2504⟩,Z3875⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,(R (R Z6715 u4 4) u68 68),Z1835,Z1835⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7844,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4583 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z5626 u50 50),Z1114,Z1114⟩,⟨(R Z2081 u120 120),(R (R (R Z6829 u4 4) u28 28) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3373⟩,⟨⟨(R u71 Z364 71),(R (R Z4840 u76 76) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z7040,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3661⟩,⟨⟨Z651,(R Z5016 u106 106),Z651,Z651⟩,⟨(R u1 Z1674 1),Z6188,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2608 u118 118),Z7601,(R Z2608 u118 118),(R Z2608 u118 118)⟩,(R (R Z3984 u22 22) u76 76)⟩,⟨⟨Z788,(R (R (R Z5348 u53 53) u90 90) u117 117),Z788,Z788⟩,⟨(R Z1867 u68 68),(R (R Z6739 u4 4) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u121 Z2955 121),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4658 u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5668 u53 53) u106 106) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R (R (R Z6846 u4 4) u28 28) u68 68),Z2198,Z2198⟩,Z3433⟩,⟨⟨Z440,(R (R Z4866 u76 76) u106 106),Z440,Z440⟩,⟨(R u126 Z1541 126),Z5818,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u107 107),Z7105,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3722⟩,⟨⟨Z683,(R (R Z5047 u53 53) u117 117),Z683,Z683⟩,⟨Z1744,Z6316,Z1744,Z1744⟩,⟨Z2661,Z7728,Z2661,Z2661⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨(R u1 Z827 1),(R (R Z5383 u90 90) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1951,(R (R Z6756 u4 4) u68 68),Z1951,Z1951⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z4294 u90 90)⟩⟩,⟨⟨⟨Z293,(R Z4744 u76 76),Z293,Z293⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R (R Z5711 u38 38) u50 50) u106 106),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2253,(R (R Z6867 u4 4) u68 68),Z2253,Z2253⟩,Z3472⟩,⟨⟨(R u27 Z499 27),(R (R (R Z4899 u53 53) u76 76) u117 117),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5958 u4 4) u68 68),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2482,Z7222,Z2482,Z2482⟩,Z3823⟩,⟨⟨Z705,(R (R Z5248 u22 22) u106 106),Z705,Z705⟩,⟨Z1791,Z6500,Z1791,Z1791⟩,⟨Z2700,(R Z7762 u28 28),Z2700,Z2700⟩,Z4068⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5513,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z6784 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3195 126),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4520 u38 38) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1054,(R (R Z5562 u53 53) u117 117),Z1054,Z1054⟩,⟨Z2030,(R (R Z6810 u4 4) u68 68),Z2030,Z2030⟩,Z3321⟩,⟨⟨(R u71 Z332 71),(R (R Z4797 u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z5754 u106 106) u107 107),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6920,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3617⟩,⟨⟨Z621,(R Z4985 u50 50),Z621,Z621⟩,⟨Z1652,(R (R Z6016 u4 4) u68 68),Z1652,Z1652⟩,⟨(R u57 Z2521 57),(R Z7445 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3883⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1845,(R (R (R Z6721 u4 4) u28 28) u68 68),Z1845,Z1845⟩,⟨(R u56 Z2888 56),Z7852,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4595 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1125 u118 118),Z5633,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2091 57),(R (R Z6834 u4 4) u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3382⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4850 u38 38) u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1481,(R (R Z5790 u50 50) u107 107),Z1481,Z1481⟩,⟨(R u126 Z2390 126),Z7055,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3670⟩,⟨⟨Z657,(R Z5022 u107 107),Z657,Z657⟩,⟨(R u65 Z1694 65),Z6232,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7629,Z2613,Z2613⟩,(R Z3995 u76 76)⟩,⟨⟨Z800,(R (R (R Z5359 u53 53) u90 90) u117 117),Z800,Z800⟩,⟨Z1871,(R (R Z6743 u4 4) u68 68),Z1871,Z1871⟩,(R u121 Z2959 121),(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4674 u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2212 u59 59),(R (R Z6851 u4 4) u68 68),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3443⟩,⟨⟨Z453,(R (R Z4871 u76 76) u107 107),Z453,Z453⟩,⟨(R u27 Z1554 27),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7136 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3741⟩,⟨⟨Z690,(R (R (R Z5202 u22 22) u50 50) u90 90),Z690,Z690⟩,⟨Z1757,(R Z6412 u28 28),Z1757,Z1757⟩,⟨Z2665,(R Z7736 u28 28),Z2665,Z2665⟩,(R Z4023 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5390 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,(R (R Z6760 u4 4) u68 68),Z1957,Z1957⟩,Z3107,(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z297,(R Z4749 u76 76),Z297,Z297⟩,⟨(R Z1229 u84 84),(R (R Z5717 u38 38) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2257,(R (R Z6874 u4 4) u68 68),Z2257,Z2257⟩,Z3564⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4929 u22 22),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5968 u4 4) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z7248 u28 28),Z2489,Z2489⟩,Z3835⟩,⟨⟨(R u7 Z714 7),(R (R Z5263 u22 22) u38 38),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1816 u107 107),Z6516,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7767 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4079 u38 38)⟩,⟨⟨(R u27 (R u20 Z922 20) 27),(R (R Z5517 u53 53) u117 117),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u7 Z1992 7),(R (R Z6789 u4 4) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3203 126),(R Z4434 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4455 u53 53) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5542 u106 106) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2007 71),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z320 71),(R (R Z4776 u22 22) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5726 u38 38) u50 50),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2262,(R (R Z6879 u4 4) u68 68),Z2262,Z2262⟩,Z3574⟩,⟨⟨Z553,(R Z4944 u90 90),Z553,Z553⟩,⟨Z1637,(R (R Z5988 u4 4) u68 68),Z1637,Z1637⟩,⟨Z2497,(R Z7255 u28 28),Z2497,Z2497⟩,Z3860⟩,⟨⟨(R u7 Z723 7),(R (R Z5272 u22 22) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z6600,Z1821,Z1821⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7820,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4559 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u117 117),(R Z5588 u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2067,(R (R Z6816 u4 4) u68 68),Z2067,Z2067⟩,Z3328⟩,⟨⟨(R u7 Z338 7),(R Z4830 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5762 u50 50) u106 106),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2336,Z6934,Z2336,Z2336⟩,Z3633⟩,⟨⟨Z635,(R (R Z5002 u38 38) u106 106),Z635,Z635⟩,⟨Z1657,Z6060,Z1657,Z1657⟩,⟨(R u121 Z2547 121),(R Z7578 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z3911 u90 90)⟩,⟨⟨Z774,(R Z5332 u90 90),Z774,Z774⟩,⟨Z1852,(R (R Z6731 u4 4) u68 68),Z1852,Z1852⟩,(R u57 Z2946 57),(R (R Z4219 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4607 u53 53) u107 107) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5658 u38 38),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2151,Z2151⟩,Z3390⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1496,(R Z5797 u107 107),Z1496,Z1496⟩,⟨Z2406,Z7070,Z2406,Z2406⟩,Z3708⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5031,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z6256 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u59 59),(R Z7690 u28 28),(R Z2635 u59 59),(R Z2635 u59 59)⟩,(R (R Z4006 u38 38) u76 76)⟩,⟨⟨(R Z809 u76 76),(R (R Z5371 u38 38) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1899,(R (R Z6748 u4 4) u68 68),Z1899,Z1899⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4715 u53 53) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1172 71),Z5688,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2246,(R (R Z6858 u4 4) u68 68),Z2246,Z2246⟩,Z3452⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4881 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1581,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1581,Z1581⟩,⟨Z2472,Z7167,Z2472,Z2472⟩,Z3759⟩,⟨⟨Z696,(R (R (R Z5231 u22 22) u53 53) u117 117),Z696,Z696⟩,⟨(R Z1764 u106 106),Z6460,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u20 Z2676 20),(R Z7747 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R (R (R Z4034 u53 53) u76 76) u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1971 u118 118),(R (R (R Z6769 u4 4) u28 28) u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3118,(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4478 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z977 20),(R Z5551 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2016 71),(R (R Z6802 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R (R Z5732 u38 38) u50 50),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6884,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3593⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4950 u90 90),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1642,(R (R Z5998 u4 4) u68 68),Z1642,Z1642⟩,⟨Z2501,Z7287,Z2501,Z2501⟩,Z3864⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1829,Z6708,Z1829,Z1829⟩,⟨(R (R Z2876 u120 120) u127 127),Z7830,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4570 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R (R Z5613 u53 53) u106 106) u117 117),Z1108,Z1108⟩,⟨Z2078,(R (R Z6825 u4 4) u68 68),Z2078,Z2078⟩,Z3337⟩,⟨⟨(R Z360 u4 4),(R (R (R Z4834 u53 53) u76 76) u117 117),(R Z360 u4 4),(R Z360 u4 4)⟩,⟨Z1447,(R (R (R Z5770 u53 53) u106 106) u117 117),Z1447,Z1447⟩,⟨Z2345,(R Z7000 u28 28),Z2345,Z2345⟩,Z3651⟩,⟨⟨Z647,(R (R Z5012 u106 106) u107 107),Z647,Z647⟩,⟨(R u1 Z1666 1),Z6172,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,(R Z7594 u28 28),Z2590,Z2590⟩,(R Z3975 u76 76)⟩,⟨⟨Z780,(R Z5344 u90 90),Z780,Z780⟩,⟨Z1861,(R (R Z6735 u4 4) u68 68),Z1861,Z1861⟩,(R u121 Z2950 121),(R Z4226 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4643,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5664 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z6843 u4 4) u28 28) u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4862 u50 50) u76 76) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R (R (R Z5807 u53 53) u107 107) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u63 Z2413 63),Z7078,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3716⟩,⟨⟨Z680,Z5037,Z680,Z680⟩,⟨(R Z1734 u38 38),Z6292,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2647,(R Z7696 u28 28),Z2647,Z2647⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u117 117),(R (R Z6752 u4 4) u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3071,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨Z289,(R Z4739 u76 76),Z289,Z289⟩,⟨(R u20 Z1187 20),(R (R Z5698 u53 53) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2250,(R (R Z6864 u4 4) u68 68),Z2250,Z2250⟩,Z3469⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4887 u76 76),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5858 u50 50) u53 53) u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2479 u64 64),Z7199,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3764⟩,⟨⟨Z702,(R (R Z5241 u22 22) u50 50),Z702,Z702⟩,⟨Z1787,Z6484,Z1787,Z1787⟩,⟨(R u20 Z2686 20),(R Z7753 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4058 u90 90)⟩,⟨⟨Z897,Z5509,Z897,Z897⟩,⟨(R Z1976 u118 118),(R (R Z6780 u4 4) u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3123,(R (R Z4406 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5555 u53 53) u107 107) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u71 Z2022 71),(R (R Z6807 u4 4) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3318⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4793 u50 50) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5741 u38 38) u50 50),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z6897,Z2295,Z2295⟩,Z3614⟩,⟨⟨Z615,(R Z4981 u106 106),Z615,Z615⟩,⟨Z1649,(R (R Z6008 u4 4) u68 68),Z1649,Z1649⟩,⟨Z2505,Z7300,Z2505,Z2505⟩,Z3880⟩,⟨⟨(R u71 Z746 71),(R Z5290 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1842 u4 4),(R (R Z6716 u4 4) u68 68),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7845,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4590 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,(R (R Z5628 u53 53) u117 117),Z1116,Z1116⟩,⟨(R Z2082 u120 120),(R (R Z6830 u4 4) u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3376⟩,⟨⟨(R u71 Z368 71),(R Z4842 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5779 u53 53) u106 106) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z7041,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3663⟩,⟨⟨Z652,(R (R (R Z5017 u53 53) u106 106) u117 117),Z652,Z652⟩,⟨(R u1 Z1675 1),Z6192,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2610,Z7615,Z2610,Z2610⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z794,(R (R Z5352 u38 38) u90 90),Z794,Z794⟩,⟨(R Z1868 u68 68),(R (R Z6740 u4 4) u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R u121 Z2956 121),(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4659 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5670 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2202,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2202,Z2202⟩,Z3437⟩,⟨⟨Z446,(R (R Z4868 u76 76) u107 107),Z446,Z446⟩,⟨(R u126 Z1542 126),(R (R Z5819 u53 53) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7128 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3733⟩,⟨⟨Z686,(R (R Z5196 u22 22) u90 90),Z686,Z686⟩,⟨Z1750,Z6340,Z1750,Z1750⟩,⟨Z2662,Z7729,Z2662,Z2662⟩,(R Z4018 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1952,(R (R Z6757 u4 4) u68 68),Z1952,Z1952⟩,Z3102,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨Z294,(R (R Z4745 u50 50) u76 76),Z294,Z294⟩,⟨(R u56 Z1202 56),(R (R Z5712 u38 38) u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2254,(R (R Z6868 u4 4) u68 68),Z2254,Z2254⟩,Z3519⟩,⟨⟨(R u27 Z503 27),(R (R Z4921 u22 22) u90 90),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1606,(R (R Z5960 u4 4) u68 68),Z1606,Z1606⟩,⟨Z2485,Z7223,Z2485,Z2485⟩,Z3829⟩,⟨⟨(R u7 Z707 7),(R Z5253 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1813 u107 107),Z6504,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2706,(R Z7763 u28 28),Z2706,Z2706⟩,Z4071⟩,⟨⟨(R Z913 u84 84),Z5514,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z6785 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3198 126),(R Z4430 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1060,Z5564,Z1060,Z1060⟩,⟨(R u56 Z2047 56),(R (R Z6811 u4 4) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3322⟩,⟨⟨(R u71 Z333 71),(R Z4819 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R Z5755 u50 50) u106 106) u107 107),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6925,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3618⟩,⟨⟨Z626,Z4986,Z626,Z626⟩,⟨Z1653,(R (R Z6020 u4 4) u68 68),Z1653,Z1653⟩,⟨(R u57 Z2522 57),(R Z7446 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3884⟩,⟨⟨Z754,(R (R Z5298 u22 22) u50 50),Z754,Z754⟩,⟨Z1846,(R (R Z6724 u4 4) u68 68),Z1846,Z1846⟩,(R u56 (R u54 Z2890 54) 56),(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4596 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u118 118),(R (R (R Z5639 u50 50) u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2095 57),(R (R Z6835 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384⟩,⟨⟨(R u1 Z392 1),(R (R Z4851 u38 38) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,(R Z5791 u107 107),Z1485,Z1485⟩,⟨(R u126 Z2394 126),Z7056,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3689⟩,⟨⟨Z663,(R (R Z5023 u50 50) u107 107),Z663,Z663⟩,⟨(R u65 Z1695 65),Z6236,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,Z7630,Z2619,Z2619⟩,(R Z3996 u76 76)⟩,⟨⟨(R Z805 u76 76),(R (R Z5365 u38 38) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1893 u38 38),(R (R Z6744 u4 4) u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2961 121),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5678 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R (R Z6852 u4 4) u68 68),Z2242,Z2242⟩,Z3445⟩,⟨⟨Z456,(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),Z456,Z456⟩,⟨(R u63 Z1557 63),(R Z5826 u50 50),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2454,Z7141,Z2454,Z2454⟩,Z3753⟩,⟨⟨Z691,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),Z691,Z691⟩,⟨(R Z1759 u106 106),Z6416,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2666,(R Z7737 u28 28),Z2666,Z2666⟩,(R Z4024 u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5391 u50 50) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1961,(R (R Z6761 u4 4) u68 68),Z1961,Z1961⟩,Z3114,Z4372⟩⟩,⟨⟨⟨Z298,(R (R (R Z4768 u22 22) u76 76) u90 90),Z298,Z298⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5718 u38 38) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2258,(R (R Z6875 u4 4) u68 68),Z2258,Z2258⟩,Z3566⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4930 u22 22),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5972 u4 4) u68 68),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2490,(R Z7250 u28 28),Z2490,Z2490⟩,Z3840⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),Z6524,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7768 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4080 u38 38)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z5519,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u7 Z1993 7),(R (R Z6790 u4 4) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3206 126),(R Z4436 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22642 ok22642)
