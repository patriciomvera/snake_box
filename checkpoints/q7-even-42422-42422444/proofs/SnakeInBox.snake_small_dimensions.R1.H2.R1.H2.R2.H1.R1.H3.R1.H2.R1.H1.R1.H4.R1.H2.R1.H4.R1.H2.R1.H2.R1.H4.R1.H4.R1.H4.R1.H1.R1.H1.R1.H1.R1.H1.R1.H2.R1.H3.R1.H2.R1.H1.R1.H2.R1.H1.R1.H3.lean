import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s32109 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959400) (lf 7969885242734605287460) (lf 90117)) (node (lf 88859811120685952352403462) (lf 112156226453544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 1008916274808094792) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 8559955857719852957704) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 12886040640) (lf 8560181059691454447664) (lf 352267)) (node (lf 3288719399) (lf 8265060173910305767468) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 15301689444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 1044936277747367944) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 774704900767809564) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 123152416636980) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 1130512368188047382) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 936845488911941644) (lf 3473723) (lf 3473723))) (node (node (lf 4228112407) (lf 85769021243420) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 918836585679126586) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915977) (lf 1130525564072607792) (lf 136904835915977) (lf 136904835915977)) (node (lf 3441009) (lf 1044936278686892054) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597573) (lf 1116987274916986924) (lf 8191147093527231856678) (lf 1597573)) (node (lf 57727649128457) (lf 15033172008) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323533) (lf 112157300310092) (lf 130306155323533) (lf 130306155323533)) (node (lf 136356019617974) (lf 6051225685288554807304) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 112711552835717) (lf 9328869462) (lf 118761215950936) (lf 112711552835717)) (node (lf 106114751766673) (lf 1008900881645305900) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272265) (lf 747672312786239496) (lf 15101272265) (lf 15101272265)) (node (lf 3293455) (lf 8191264170624869285896) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 8264916049926136627228) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 7379562420672666271798) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 1130531060154433562) (lf 15638241445) (lf 15638241445)) (node (lf 3260743) (lf 936831195797438484) (lf 3260743) (lf 3260743))) (node (node (lf 1581215) (lf 900814488306286632) (lf 1581215) (lf 1581215)) (node (lf 1679493) (lf 1116994970223198266) (lf 1679493) (lf 1679493)) (node (lf 1941613) (lf 1130522266477199422) (lf 1941613) (lf 1941613)) (node (lf 3219847) (lf 6272640667264605274138) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 837769595577647158) (lf 936857585284857894) (lf 1409392645)) (node (lf 837764100167843978) (lf 1008900880973856812) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 7114276950) (lf 16040714443) (lf 16040714443)) (node (lf 1153058409375531192) (lf 7969732104954111623176) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1695889) (lf 136348502523994) (lf 8191327250706466537534) (lf 1695889)) (node (lf 1387172460461703188) (lf 12482723892) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321693) (lf 666609718919331852) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 7453151215494289850380) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 105565935583414) (lf 100061598629942) (lf 105565935583414) (lf 105565935583414)) (node (lf 131407277777095) (lf 1130500274633703462) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277145) (lf 936859783100186644) (lf 3277145) (lf 3277145))) (node (node (lf 11476967587) (lf 136347495333928) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 105559156768832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960551) (lf 122059750285406) (lf 7449960551) (lf 7449960551)) (node (lf 900805696709787676) (lf 8781505947684724785178) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 581639) (lf 102263641784378) (lf 855785096081817648) (lf 581639)) (node (lf 95119232770189) (lf 837764095804915756) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 15301640282) (lf 6107619411) (lf 6107619411)) (node (lf 140754267504828) (lf 7305676339897124077576) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 11879456905) (lf 1117018061242564708) (lf 1044953874765250648) (lf 11879456905)) (node (lf 105015777091735) (lf 1008918473160097844) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457348696) (lf 1130488178797658132) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260715) (lf 6493992581253686394892) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 8486403079600620503068) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 1026920777712959542) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273498665) (lf 1130512369530224682) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375461) (lf 7969732112650693017622) (lf 3375461) (lf 3375461))) (node (node (lf 55528894341157) (lf 12482723880) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335817) (lf 126456722931776) (lf 14564335817) (lf 14564335817)) (node (lf 974899) (lf 828739306377019400) (lf 974899) (lf 974899)) (node (lf 102263641554984) (lf 828759099465662500) (lf 102263641554984) (lf 102263641554984))))) (node (node (node (node (lf 286727) (lf 94561490010123) (lf 8191327236412815376420) (lf 286727)) (node (lf 1035927981061849222) (lf 13690830888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113263322349706) (lf 125357748158536) (lf 113263322349706) (lf 113263322349706)) (node (lf 958565) (lf 6124994647185017716744) (lf 958565) (lf 958565))) (node (node (lf 1400971) (lf 1035937874786959432) (lf 8560262124484747264048) (lf 1400971)) (node (lf 4228243499) (lf 1026915279752052780) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 16643981418) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 936853185225015304) (lf 3211529) (lf 3211529))) (node (node (lf 1220755) (lf 918820090991149084) (lf 1220755) (lf 1220755)) (node (lf 11585104751532957909018) (lf 1117018059967332404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789603) (lf 1130534358420930582) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 114361558466572) (lf 3309887) (lf 3309887))) (node (node (lf 1302679) (lf 123155772080156) (lf 1302679) (lf 1302679)) (node (lf 15235375299) (lf 102261695627322) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093896) (lf 138001998348358) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359091) (lf 8560145016600784257046) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597575) (lf 102263909990452) (lf 909828290939273254) (lf 1597575)) (node (lf 1400875) (lf 15301640232) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8486511192379956658252) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583256) (lf 7010456377123196321800) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046280383705464964) (lf 125353654517846) (lf 999917876880851032) (lf 7527046280383705464964)) (node (lf 12886352016) (lf 9150611975841031946284) (lf 12886352016) (lf 12886352016)) (node (lf 51133398212635) (lf 138001058430984) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227925) (lf 8191327221019652587528) (lf 3227925) (lf 3227925))) (node (node (lf 1515671) (lf 837755296490618908) (lf 1515671) (lf 1515671)) (node (lf 35738356244535) (lf 7527172402059630149686) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616103) (lf 792723702222815268) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 6493992585651732906004) (lf 3195211) (lf 3195211))) (node (node (lf 1843357) (lf 1026915279751708712) (lf 1843357) (lf 1843357)) (node (lf 56630151028807) (lf 900825484362317888) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742765) (lf 1130514570432561222) (lf 7315742765) (lf 7315742765)) (node (lf 3441021) (lf 7453232287984164061210) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074084997) (lf 100064618528822) (lf 972891879862108198) (lf 11074084997)) (node (lf 26941055131661) (lf 11543150636) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 15033172054) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007675) (lf 6494001586253917896712) (lf 1007675) (lf 1007675))) (node (node (lf 1695879) (lf 1138778) (lf 8560199086184591867974) (lf 1695879)) (node (lf 34638307680295) (lf 1026926274868150324) (lf 34638307680295) (lf 34638307680295)) (node (lf 105784551419033653416149022) (lf 1130493675819008012) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195173) (lf 8559955859918876213260) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 8264979100320919928860) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 100062672371766) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 1130507971215212582) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391835) (lf 1071971070456479764) (lf 3391835) (lf 3391835))) (node (node (lf 12013854883) (lf 918834384642424872) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 12885606464) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958118) (lf 138004682899566) (lf 1958118) (lf 1958118)) (node (lf 1026906483658555403) (lf 6272640672762163413028) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1630343) (lf 1116994971498381370) (lf 972878686393663536) (lf 1630343)) (node (lf 97318390243469) (lf 8412580083304722071596) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728661) (lf 868442) (lf 1728661) (lf 1728661)) (node (lf 141303889002688) (lf 7010555456314998652936) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14027202705) (lf 126453166194790) (lf 8781695136252470034526) (lf 14027202705)) (node (lf 135802505322663) (lf 13690830900) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025179345) (lf 1130507970007253012) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457325) (lf 8560027917512914272268) (lf 3457325) (lf 3457325))) (node (node (lf 1279072873654468620) (lf 918820091930968092) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 141300197695665) (lf 12214681654) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032805) (lf 1130522265135022122) (lf 8121032805) (lf 8121032805)) (node (lf 3539301) (lf 7305658333195195957270) (lf 3539301) (lf 3539301))) (node (node (lf 125905692565637) (lf 1026926274868150312) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668971721) (lf 918844281186779208) (lf 128107668971721) (lf 128107668971721)) (node (lf 811091) (lf 7969624018563054534664) (lf 811091) (lf 811091)) (node (lf 112159514787880) (lf 936845490522554404) (lf 112159514787880) (lf 112159514787880))))) (node (node (node (node (lf 286739) (lf 837764098019508268) (lf 8191120071929467584550) (lf 286739)) (node (lf 22542605918217) (lf 123151745499176) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601153036) (lf 112156226535500) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8121147479) (lf 7010438362724686807048) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217805837) (lf 13422362635) (lf 114362498351174) (lf 42334217805837)) (node (lf 7449600047) (lf 11543429164) (lf 7449600047) (lf 7449600047)) (node (lf 1549304248486510664) (lf 138001997799494) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326217) (lf 8781505937789120135176) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 1026906483658653724) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 868404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162520101) (lf 1130500273828397082) (lf 59930162520101) (lf 59930162520101)) (node (lf 3440961) (lf 936857583540027404) (lf 3440961) (lf 3440961))) (node (node (lf 12819095707) (lf 1035913683316555804) (lf 12819095707) (lf 12819095707)) (node (lf 15369609411) (lf 102261695660090) (lf 15369609411) (lf 15369609411)) (node (lf 59930565173323) (lf 16846028984) (lf 59930565173323) (lf 59930565173323)) (node (lf 3375481) (lf 972891878788366358) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 125353654517812) (lf 1044936279760633894) (lf 1335443)) (node (lf 58827831861283) (lf 868392) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 1026932872340865100) (lf 7449731143) (lf 7449731143)) (node (lf 141303956185305) (lf 8781343808202534502408) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 385041) (lf 136348502523990) (lf 936857586895470654) (lf 385041)) (node (lf 3557187603) (lf 11543593004) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357961290) (lf 1130514566271811592) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227927) (lf 5682263784414951669772) (lf 3227927) (lf 3227927))) (node (node (lf 1515669) (lf 85767678754844) (lf 1515669) (lf 1515669)) (node (lf 11732417495893935505438) (lf 900819988146356278) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 65428391780391) (lf 1130507971080994852) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342667) (lf 936839991890591764) (lf 3342667) (lf 3342667))) (node (node (lf 1008911880251736208) (lf 11543085096) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98531217821732469624815622) (lf 8486403099391829803072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 1130534361642156102) (lf 7315693645) (lf 7315693645)) (node (lf 3383707) (lf 828755800259641370) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 1026920779927552054) (lf 828759099868315690) (lf 1155205)) (node (lf 59926672416805) (lf 8412535047308448284716) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085556881) (lf 868438) (lf 123709085556881) (lf 123709085556881)) (node (lf 893021) (lf 7453232278088559411208) (lf 893021) (lf 893021))) (node (node (lf 1140957193) (lf 1117015862219309152) (lf 8191327255104513048646) (lf 1140957193)) (node (lf 65425170161703) (lf 109956934729780) (lf 65425170161703) (lf 65425170161703)) (node (lf 15034212558) (lf 138001058463756) (lf 15034212558) (lf 15034212558)) (node (lf 3227943) (lf 7305586270103599759372) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 864776896133988380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 1026920777310224438) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394310) (lf 138002669289510) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277151) (lf 6125012669280108625942) (lf 3277151) (lf 3277151))) (node (node (lf 8338730055520019054755) (lf 1035927976698888232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477237858288345096) (lf 12885639232) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 16040902862) (lf 1130534363252768862) (lf 16040902862) (lf 16040902862)) (node (lf 1116978478823964700) (lf 936839992964333604) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 79791760605864921497911300) (lf 105562176667712) (lf 7305766433879904206896) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 105564659515436) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 126458870415456) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 8191147077034557440008) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 15436177510) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 7114244148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272273) (lf 1130534358286712852) (lf 15101272273) (lf 15101272273)) (node (lf 3391797) (lf 828755799320117260) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 918820093004709916) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 105565599039546) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 138001058758704) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391851) (lf 7305703369191469744150) (lf 3391851) (lf 3391851))) (node (node (lf 125355399856260) (lf 918844280247222312) (lf 125355399856260) (lf 125355399856260)) (node (lf 50032947060803) (lf 112163608428616) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056439) (lf 6124985639985762959368) (lf 2056439) (lf 2056439)) (node (lf 125353386082344) (lf 891813892295540772) (lf 125353386082344) (lf 125353386082344))))) (node (node (node (node (lf 1106053) (lf 1008900883859898412) (lf 7010555472807673069606) (lf 1106053)) (node (lf 57727112241161) (lf 737320) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480331) (lf 13690912844) (lf 15906480331) (lf 15906480331)) (node (lf 7986667575) (lf 7969669054559328321544) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017453136398098442) (lf 1035940073541779532) (lf 114362766786634) (lf 81000834017453136398098442)) (node (lf 4362477613) (lf 1116987273641672748) (lf 4362477613) (lf 4362477613)) (node (lf 16711885001) (lf 1130484879457419272) (lf 16711885001) (lf 16711885001)) (node (lf 3162383) (lf 8191246156226359771144) (lf 3162383) (lf 3162383))) (node (node (lf 10256777044238822162438) (lf 774704901304713244) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559227) (lf 8412553067204515938358) (lf 12953559227) (lf 12953559227)) (node (lf 13134604257418382426148) (lf 1130514567479771162) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3547567) (lf 8191264172823892541452) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 94561490010152) (lf 14966841503) (lf 14966841503)) (node (lf 1876169) (lf 1026922976736215098) (lf 1876169) (lf 1876169)) (node (lf 109412288176133265261609034) (lf 138004682702958) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473785) (lf 6125057707475405668378) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1089541) (lf 136348770959412) (lf 7969849215037097885734) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 900814488306352172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 1117004865827848268) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410315186392) (lf 828752500516749320) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 81605370723245044590002182) (lf 1138774) (lf 8781541996272953114686) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 100061598367796) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 1130525561388253192) (lf 6510321755) (lf 6510321755)) (node (lf 3162395) (lf 6493920523659648335884) (lf 3162395) (lf 3162395))) (node (node (lf 1777801) (lf 10469408796) (lf 1777801) (lf 1777801)) (node (lf 106115691405471) (lf 8412634131997808754742) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407277777123) (lf 1130525563267301412) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490125) (lf 7305766418486741418004) (lf 3490125) (lf 3490125))) (node (node (lf 3422855203) (lf 112155286732840) (lf 3422855203) (lf 3422855203)) (node (lf 927851487757353094) (lf 8265060184905422045248) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906676909) (lf 1130534361910591562) (lf 15906676909) (lf 15906676909)) (node (lf 774704907143184412) (lf 114361558581274) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1105927) (lf 12214919222) (lf 8560081977201117233194) (lf 1105927)) (node (lf 11068532859376786243596) (lf 100067101294636) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1008921229322190992) (lf 123152416637018) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056381) (lf 8781397851398063046664) (lf 2056381) (lf 2056381))) (node (node (lf 1187981) (lf 1035953267681312868) (lf 999913480042299466) (lf 1187981)) (node (lf 11437512784544503578646) (lf 1117002666804314164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269275294) (lf 138002669076492) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457321) (lf 6493947545257412608012) (lf 3457321) (lf 3457321))) (node (node (lf 711654513434574986) (lf 105563585773596) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575609) (lf 8412724203990356328502) (lf 12953575609) (lf 12953575609)) (node (lf 9076870068535266164902) (lf 1130534359494672422) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 6125057705276382412822) (lf 3440993) (lf 3440993))) (node (node (lf 29140078370853) (lf 918836583665713192) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013063) (lf 1026926275271098432) (lf 119311039013063) (lf 119311039013063)) (node (lf 1657385143260479536) (lf 6051162634893771505672) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 94567328481320) (lf 7010528450110397169700) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 900799099506311300) (lf 1116998269764829248) (lf 8560145030894435418160) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 900814490588217388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65427317907527) (lf 1035953265735155812) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293443) (lf 909828288926007304) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 1138794) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 125351037190196) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 1130496975025029142) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 8191120057635816423436) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 85769021210652) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 109963645616186) (lf 1630403) (lf 1630403)) (node (lf 7047028777) (lf 114361021456432) (lf 7047028777) (lf 7047028777)) (node (lf 3162479) (lf 891813891356016662) (lf 3162479) (lf 3162479))) (node (node (lf 56628540153895) (lf 1035937872303685672) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 1008916274136957000) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 7305577260705321746440) (lf 2056419) (lf 2056419)) (node (lf 126453166161960) (lf 1044936279626416164) (lf 126453166161960) (lf 126453166161960)))))) (node (node (node (node (node (lf 155653) (lf 1105960) (lf 8191246171619522560036) (lf 155653)) (node (lf 127005875298467) (lf 1008918473160097832) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 123158724870216) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 8781316786604770230280) (lf 1728691) (lf 1728691))) (node (node (lf 614411) (lf 918844284475113544) (lf 972891880533196848) (lf 614411)) (node (lf 4228259887) (lf 8412634126500250615852) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 136354743648356) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 1071957875511640072) (lf 3482023) (lf 3482023))) (node (node (lf 29139004465171) (lf 85765396955164) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576115739) (lf 1117015860944044084) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181459523) (lf 1130514567211335702) (lf 7181459523) (lf 7181459523)) (node (lf 3506491) (lf 7969786150348663422988) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 10469720092) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 9150503897146556252218) (lf 14161600707) (lf 14161600707)) (node (lf 136904835899593) (lf 1130531061630828592) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457393) (lf 7305766419586253045782) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1138823) (lf 11543085067) (lf 8560081975002093977638) (lf 1138823)) (node (lf 10920940892388331929636) (lf 1035953265466703912) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15906480269) (lf 1117004865827717196) (lf 15906480269) (lf 15906480269)) (node (lf 2039929) (lf 6125012661583527231496) (lf 2039929) (lf 2039929))) (node (node (lf 112711552966797) (lf 123154362794070) (lf 122059750834270) (lf 112711552966797)) (node (lf 105564995944592) (lf 123156845821996) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711950553) (lf 1130494775062216712) (lf 16711950553) (lf 16711950553)) (node (lf 3326223) (lf 972891877848842248) (lf 3326223) (lf 3326223))) (node (node (lf 1237141) (lf 8412490002516081475612) (lf 1237141) (lf 1237141)) (node (lf 12684992669) (lf 8412580088802280210486) (lf 12684992669) (lf 12684992669)) (node (lf 1062977070778040484) (lf 1130534358689366042) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3293511) (lf 7969669061156398088212) (lf 3293511) (lf 3293511))) (node (node (lf 1843359) (lf 918828887084204072) (lf 1843359) (lf 1843359)) (node (lf 1876101) (lf 12483117114) (lf 1876101) (lf 1876101)) (node (lf 893035) (lf 1130525565012131902) (lf 893035) (lf 893035)) (node (lf 3375485) (lf 828753601236353050) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483134469) (lf 864791188308672523) (lf 7969885243834116915238) (lf 2483134469)) (node (lf 102266058326154) (lf 1026915279751774252) (lf 102266058326154) (lf 102266058326154)) (node (lf 14966972615) (lf 737366) (lf 14966972615) (lf 14966972615)) (node (lf 2056315) (lf 8191093033839028895752) (lf 2056315) (lf 2056315))) (node (node (lf 1302667) (lf 136348770959450) (lf 8560262132181328658494) (lf 1302667)) (node (lf 11363716796102272647188) (lf 900825483422728244) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241755165) (lf 1130484879725854732) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 936830095748923404) (lf 3490077) (lf 3490077))) (node (node (lf 50029859676187) (lf 7379535384781250838556) (lf 50029859676187) (lf 50029859676187)) (node (lf 105565935583390) (lf 1008906378532274230) (lf 105565935583390) (lf 105565935583390)) (node (lf 131407277777063) (lf 101166210785318) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293529) (lf 972891878654148628) (lf 3293529) (lf 3293529))) (node (node (lf 12013838499) (lf 426024) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1008911876090413120) (lf 1646665) (lf 1646665)) (node (lf 61030076833839) (lf 138003609157726) (lf 61030076833839) (lf 61030076833839)) (node (lf 85770967367708) (lf 936857584479551514) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1122439) (lf 102263910252602) (lf 891813893100847152) (lf 1122439)) (node (lf 103915460059277) (lf 102266124582956) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728707) (lf 126450951569498) (lf 1728707) (lf 1728707)) (node (lf 17249018081) (lf 7969759126551875895304) (lf 17249018081) (lf 17249018081))) (node (node (lf 14026940553) (lf 15301927012) (lf 1044957173300133982) (lf 14026940553)) (node (lf 101717107859607) (lf 1026932871938015284) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556818524) (lf 1130494775867523092) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309867) (lf 7010501415318493364236) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 900805694495195164) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559225) (lf 125356540198966) (lf 12953559225) (lf 12953559225)) (node (lf 8121032807) (lf 1130514568553513002) (lf 8121032807) (lf 8121032807)) (node (lf 3391845) (lf 6494001593950499291158) (lf 3391845) (lf 3391845))) (node (node (lf 88253503491431971867082756) (lf 105558888153128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638077641) (lf 12885770304) (lf 15638077641) (lf 15638077641)) (node (lf 1007715) (lf 7010393326728413020168) (lf 1007715) (lf 1007715)) (node (lf 102263909990440) (lf 7010555471708161441828) (lf 102263909990440) (lf 102263909990440))))) (node (node (node (node (lf 155659) (lf 819749693805658123) (lf 828755801064947750) (lf 155659)) (node (lf 126456052375686) (lf 126450683002920) (lf 126456052375686) (lf 126456052375686)) (node (lf 1679437) (lf 126457259802696) (lf 1679437) (lf 1679437)) (node (lf 958517) (lf 6272568599774962565128) (lf 958517) (lf 958517))) (node (node (lf 1663115) (lf 109960491778120) (lf 891817192172601406) (lf 1663115)) (node (lf 7449468971) (lf 1035922479141011500) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769417) (lf 137999045009434) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 7969849198544423469064) (lf 3227913) (lf 3227913))) (node (node (lf 10537312403) (lf 85767678656540) (lf 10537312403) (lf 10537312403)) (node (lf 11585104749883086422042) (lf 15301640244) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007363) (lf 1130493676758532122) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 972878683977744396) (lf 3350935) (lf 3350935))) (node (node (lf 1564831) (lf 1026906484061798428) (lf 1564831) (lf 1564831)) (node (lf 1646787) (lf 12482953274) (lf 1646787) (lf 1646787)) (node (lf 136355080077512) (lf 138002266783818) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391859) (lf 936857584211116054) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1204363) (lf 112159514787892) (lf 114361558679590) (lf 1204363)) (node (lf 58826892337187) (lf 126450951569448) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 1008918473831350348) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988130267224) (lf 7305604282303086018568) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 7527046286980976582794) (lf 126452897726550) (lf 1044953873154637912) (lf 7527046286980976582794)) (node (lf 1466419) (lf 125355869110316) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 1130507969201946632) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 8781623031379431981064) (lf 3277077) (lf 3277077))) (node (node (lf 1777815) (lf 864776894657495068) (lf 1777815) (lf 1777815)) (node (lf 35738356244511) (lf 900819986804178998) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731273252903) (lf 792723702625468452) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 936838892378947604) (lf 3244363) (lf 3244363))) (node (node (lf 15101075613) (lf 1035922479140667432) (lf 15101075613) (lf 15101075613)) (node (lf 56630687899719) (lf 900825484630753344) (lf 56630687899719) (lf 56630687899719)) (node (lf 893029) (lf 138002669551686) (lf 893029) (lf 893029)) (node (lf 3473789) (lf 8191102050933888303130) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122437) (lf 100064886997046) (lf 8191327237512327004198) (lf 1122437)) (node (lf 24741897609229) (lf 7379517379178834346028) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858317001) (lf 125351439925334) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056379) (lf 828753600028393480) (lf 2056379) (lf 2056379))) (node (node (lf 1695903) (lf 123154362876000) (lf 972891882009591878) (lf 1695903)) (node (lf 34638307680279) (lf 1116998268757737524) (lf 34638307680279) (lf 34638307680279)) (node (lf 12913153249393756454942) (lf 1130494775330652172) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260709) (lf 8781316788803793485836) (lf 3260709) (lf 3260709))) (node (node (lf 85231410240267290920763402) (lf 102265050841116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 1116992771199778870) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 1130512369261789222) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 8191327227616722354196) (lf 3440987) (lf 3440987))) (node (node (lf 15235080355) (lf 100061329932328) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 1008911876090445888) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040902862) (lf 999917872384557144) (lf 16040902862) (lf 16040902862)) (node (lf 1026906486276390940) (lf 6494001601647080685604) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 40134926016521) (lf 12483354682) (lf 999900284157935664) (lf 40134926016521)) (node (lf 130304007577765) (lf 8486367059599694495788) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777813) (lf 16643981402) (lf 1777813) (lf 1777813)) (node (lf 3162371) (lf 7305703361494888349704) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 1117019160754192486) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 6040502324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321433) (lf 1130512368053829652) (lf 15101321433) (lf 15101321433)) (node (lf 3522861) (lf 6272640659568023879692) (lf 3522861) (lf 3522861))) (node (node (lf 1279072873654419468) (lf 8265060165114212745244) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17248559289) (lf 136351656640566) (lf 17248559289) (lf 17248559289)) (node (lf 7047258185) (lf 1130525563669954602) (lf 7047258185) (lf 7047258185)) (node (lf 3359079) (lf 7969741119849947774998) (lf 3359079) (lf 3359079))) (node (node (lf 94569074278532) (lf 105560230330408) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035209) (lf 8265060189303468556360) (lf 128107132035209) (lf 128107132035209)) (node (lf 811059) (lf 8781280757807751200776) (lf 811059) (lf 811059)) (node (lf 9060401192) (lf 7969786163542802956324) (lf 9060401192) (lf 9060401192))))) (node (node (node (node (lf 548883) (lf 900814492802809900) (lf 8560054953404329705510) (lf 548883)) (node (lf 57727112241189) (lf 126450683035688) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495254456089550860) (lf 1008918473160179788) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 8121147447) (lf 7305586267904576503816) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 112159514902604) (lf 972886383511928902) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 1008900880974168108) (lf 1450033) (lf 1450033)) (node (lf 1549304248956297288) (lf 138002266234954) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3178765) (lf 7453376393276635529224) (lf 3178765) (lf 3178765))) (node (node (lf 47832447049751) (lf 85769020833820) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150619963546) (lf 16643981364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13134604257418583777378) (lf 138001058578458) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3473729) (lf 7969885229540465754124) (lf 3473729) (lf 3473729))) (node (node (lf 14966579355) (lf 126454307012636) (lf 14966579355) (lf 14966579355)) (node (lf 1876163) (lf 12482986042) (lf 1876163) (lf 1876163)) (node (lf 61030076801099) (lf 138003206307928) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408249) (lf 999913476552638486) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 126452897726516) (lf 1071957877524906022) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 16643981352) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 9150611993433217990732) (lf 7449862223) (lf 7449862223)) (node (lf 141303956185273) (lf 6125057697579801018376) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 647185) (lf 136348770959446) (lf 7969885257028256448574) (lf 647185)) (node (lf 3959873587) (lf 136350985551916) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 114358337101832) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277079) (lf 6051198665889813790732) (lf 3277079) (lf 3277079))) (node (node (lf 12416360585) (lf 1008892084880834588) (lf 12416360585) (lf 12416360585)) (node (lf 11732417495893667069982) (lf 109963377180726) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808136231) (lf 1130512369127571492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 7453277320681902964756) (lf 3391821) (lf 3391821))) (node (node (lf 1335331) (lf 100059182432296) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 109964048269376) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 138002669584458) (lf 7315693613) (lf 7315693613)) (node (lf 9060401163) (lf 7010528444612839030810) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 11074183301) (lf 1035927979182309430) (lf 7010555475006696325162) (lf 11074183301)) (node (lf 11068532859376786292772) (lf 8486322023603420708908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1008921229322191048) (lf 16643981398) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1711434936395595868) (lf 7969741112153366380552) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3288473613) (lf 15033491552) (lf 8560262136579375169606) (lf 3288473613)) (node (lf 65425170161687) (lf 1008916274136809524) (lf 65425170161687) (lf 65425170161687)) (node (lf 123160269275294) (lf 1130507969470382092) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 6051225687487578062860) (lf 3260711) (lf 3260711))) (node (node (lf 102815008792731) (lf 864776896402423836) (lf 102815008792731) (lf 102815008792731)) (node (lf 21475369008) (lf 1035927976699183158) (lf 21475369008) (lf 21475369008)) (node (lf 9076870068535266394278) (lf 1130522264866586662) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 6272586621870053474326) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 100062672109608) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 8412724209487914467392) (lf 14027399367) (lf 14027399367)) (node (lf 7449976881) (lf 1130534363923857512) (lf 7449976881) (lf 7449976881)) (node (lf 10469212171) (lf 7969741127546529169444) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 9740205152082650513412) (lf 105562445135936) (lf 7453340386469849055280) (lf 9740205152082650513412)) (node (lf 6936768500368374268044) (lf 7527172396562072010796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 1117015860944126048) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 8560081958509419560968) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 136348770959466) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 136347495612468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821465) (lf 1130488178931875862) (lf 17248821465) (lf 17248821465)) (node (lf 3424565) (lf 7010528436916257636364) (lf 3424565) (lf 3424565))) (node (node (lf 10537312397) (lf 112160655638556) (lf 10537312397) (lf 10537312397)) (node (lf 5033746499) (lf 7527172404258653405242) (lf 5033746499) (lf 5033746499)) (node (lf 57731139051561) (lf 1130507971886301232) (lf 57731139051561) (lf 57731139051561)) (node (lf 3441003) (lf 7969786155846221561878) (lf 3441003) (lf 3441003))) (node (node (lf 1026915284114751620) (lf 109956934729768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 1026930672914841672) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 6493920521460625080328) (lf 2023651) (lf 2023651)) (node (lf 125353654517800) (lf 114361558663204) (lf 125353654517800) (lf 125353654517800))))) (node (node (node (node (lf 1138821) (lf 1026915282369413164) (lf 7305703377987562766374) (lf 1138821)) (node (lf 26940786647049) (lf 1026943867054456872) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980237) (lf 1008918473160212556) (lf 13758980237) (lf 13758980237)) (node (lf 16712130791) (lf 8191029983444245594120) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017453136196747268) (lf 112159515033676) (lf 972888582535184458) (lf 81000834017453136196747268)) (node (lf 4362477609) (lf 11543461932) (lf 4362477609) (lf 4362477609)) (node (lf 1777865) (lf 1130485978969063432) (lf 1777865) (lf 1777865)) (node (lf 3211535) (lf 8781541966586139164680) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044239291965446) (lf 6715389547731715719196) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685107373) (lf 8486340043499488362550) (lf 12685107373) (lf 12685107373)) (node (lf 13134604257418583777316) (lf 138002669191194) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3162439) (lf 972891878117277708) (lf 3162439) (lf 3162439))) (node (node (lf 1302685) (lf 819749693805658152) (lf 1302685) (lf 1302685)) (node (lf 1646725) (lf 125356808634426) (lf 1646725) (lf 1646725)) (node (lf 109412288176133265261609002) (lf 1130512370872401982) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506553) (lf 6272631660065350516762) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 1105972) (lf 8191210143922015158310) (lf 872488965)) (node (lf 102815948431523) (lf 918828887084269612) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 13691076684) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410315186360) (lf 7305649318299359805448) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1187979) (lf 123154631229530) (lf 7969903271426765963326) (lf 1187979)) (node (lf 12550824099) (lf 1008906378532012084) (lf 12550824099) (lf 12550824099)) (node (lf 6241869901) (lf 1130531058946473992) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 828743704692031500) (lf 3195163) (lf 3195163))) (node (node (lf 1777849) (lf 7527091322972686172188) (lf 1777849) (lf 1777849)) (node (lf 106115691372703) (lf 8486421108292781178934) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108608643271) (lf 1130534359360454692) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359063) (lf 936857584076898324) (lf 3359063) (lf 3359063))) (node (node (lf 2886000675) (lf 5771788328) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 8412634137495366893632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906480301) (lf 118761215402072) (lf 15906480301) (lf 15906480301)) (node (lf 85771235524636) (lf 999900282681540634) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 73735) (lf 12214951990) (lf 114361558712362) (lf 73735)) (node (lf 97318390292645) (lf 7527109346167288709164) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322158224) (lf 1117015860944044122) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105581) (lf 6494019600652427411464) (lf 2105581) (lf 2105581))) (node (node (lf 11879456909) (lf 125351439925259) (lf 8191327257303536304202) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 13422362676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14966964382) (lf 1130525561656688652) (lf 14966964382) (lf 14966964382)) (node (lf 3162411) (lf 828747003226963980) (lf 3162411) (lf 3162411))) (node (node (lf 837756402579759242) (lf 7527172387765978988572) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12953575601) (lf 8486511180285328752694) (lf 12953575601) (lf 12953575601)) (node (lf 9076870067985174806694) (lf 1130500274902138922) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 6272631657866327261206) (lf 3490145) (lf 3490145))) (node (node (lf 55528357437477) (lf 102260621656104) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035271) (lf 9150611986836148224064) (lf 128107132035271) (lf 128107132035271)) (node (lf 202317388120112) (lf 6124949611188743929864) (lf 202317388120112) (lf 202317388120112)) (node (lf 9328558120) (lf 7305676355290286866468) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 1138699) (lf 1116998270033264704) (lf 936857585955946544) (lf 1138699)) (node (lf 8707709974640019669132) (lf 109962706092076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641372183) (lf 9150621013826612281444) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 114361558433800) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 16644104312) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 136347495645236) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 1130500273559961622) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 8560054939110678544396) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 10469687324) (lf 2080595991) (lf 2080595991)) (node (lf 1663171) (lf 918836584336949306) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 138002669371440) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 114361558548502) (lf 3285391) (lf 3285391))) (node (node (lf 88858040197222780681601030) (lf 1117002666804314152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 109958277054536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 936830095480487944) (lf 2056403) (lf 2056403)) (node (lf 7113867275) (lf 7305766427282834440228) (lf 7113867275) (lf 7113867275)))))) (node (node (node (node (node (lf 286725) (lf 327691) (lf 972891879727890468) (lf 286725)) (node (lf 100066766635142) (lf 112157300195368) (lf 100066766635142) (lf 100066766635142)) (node (lf 113263389532298) (lf 1026930673317609544) (lf 113263389532298) (lf 113263389532298)) (node (lf 1126035161941164210) (lf 5682272789415183171592) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1155211) (lf 109960223178824) (lf 999913478297468976) (lf 1155211)) (node (lf 7449485359) (lf 918828889097732140) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 15435907174) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 7305766411889671651336) (lf 3383707) (lf 3383707))) (node (node (lf 10182836931262867980292) (lf 819740897712603164) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638576050203) (lf 15033172020) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 138002669158422) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 8191147079233580695564) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 8412724189696705167388) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 112162668904506) (lf 15235342531) (lf 15235342531)) (node (lf 136355080093924) (lf 1130534360165761072) (lf 136355080093924) (lf 136355080093924)) (node (lf 3482023) (lf 7969849206241004863510) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 11543863340) (lf 855785095410728998) (lf 1204359)) (node (lf 10920940888539839889416) (lf 125351439925288) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1062963875027697804) (lf 13690945612) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13872496543863466164312) (lf 6272586614173472079880) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6346382602072256233604) (lf 123154631229526) (lf 127557308973160) (lf 6346382602072256233604)) (node (lf 12886352044) (lf 8486529189186280128556) (lf 12886352044) (lf 12886352044)) (node (lf 16711885001) (lf 1130496974085505032) (lf 16711885001) (lf 16711885001)) (node (lf 3178773) (lf 999913475613114376) (lf 3178773) (lf 3178773))) (node (node (lf 12416376981) (lf 774704904928591900) (lf 12416376981) (lf 12416376981)) (node (lf 864795044787617948) (lf 864791191127326774) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 8191029990041315360788) (lf 3342663) (lf 3342663))) (node (node (lf 1286289) (lf 94563771711528) (lf 1286289) (lf 1286289)) (node (lf 1026932878649868420) (lf 136351925076026) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 7315742821) (lf 1130531062570352702) (lf 7315742821) (lf 7315742821)) (node (lf 3391869) (lf 7010510430214329516058) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483200005) (lf 918834388602028086) (lf 8191246172719034187814) (lf 2483200005)) (node (lf 1417261) (lf 94565113954348) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1026943867054456918) (lf 16040714439) (lf 16040714439)) (node (lf 1007723) (lf 8560027915313891016712) (lf 1007723) (lf 1007723))) (node (node (lf 1695883) (lf 1106010) (lf 8781695118660283990078) (lf 1695883)) (node (lf 1387172460461588500) (lf 105558888153140) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1826911) (lf 1130485979237498892) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 7969660049559096819724) (lf 3522845) (lf 3522845))) (node (node (lf 50029725442067) (lf 7527109337371195686940) (lf 50029725442067) (lf 50029725442067)) (node (lf 105565935550622) (lf 1026920777310191670) (lf 105565935550622) (lf 105565935550622)) (node (lf 135805324288199) (lf 101166210834470) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342681) (lf 999913476418420756) (lf 3342681) (lf 3342681))) (node (node (lf 15235063971) (lf 837769590141796392) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745223) (lf 1026926274868330560) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503516619794991923246) (lf 127557308473448) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 85771235835932) (lf 972891879056801818) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1237127) (lf 1026922978950807610) (lf 909828291610361904) (lf 1237127)) (node (lf 130303739125901) (lf 864785692227010604) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728659) (lf 15435874394) (lf 1728659) (lf 1728659)) (node (lf 17249018049) (lf 8191120055436793167880) (lf 17249018049) (lf 17249018049))) (node (node (lf 1450129) (lf 15301640203) (lf 1071984268622545000) (lf 1450129)) (node (lf 135802102669479) (lf 112157300195380) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556818520) (lf 1130496974890811412) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391789) (lf 936838891842076684) (lf 3391789) (lf 3391789))) (node (node (lf 51129237069845) (lf 109961632350236) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953559217) (lf 1035927976967716918) (lf 12953559217) (lf 12953559217)) (node (lf 7047274569) (lf 114360618803242) (lf 7047274569) (lf 7047274569)) (node (lf 3424613) (lf 828753600967917590) (lf 3424613) (lf 3424613))) (node (node (lf 88255274378863047984037892) (lf 105559156588584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399305) (lf 136352327729216) (lf 14027399305) (lf 14027399305)) (node (lf 1007699) (lf 7305541231908302716936) (lf 1007699) (lf 1007699)) (node (lf 109960491499560) (lf 7305703376888051138596) (lf 109960491499560) (lf 109960491499560))))) (node (node (node (node (lf 286731) (lf 819749699509993516) (lf 7010528451209908797478) (lf 286731)) (node (lf 1035927981061849222) (lf 7114244136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495254456089550922) (lf 13422641224) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 2023543) (lf 6493929528659879837704) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 1117002668079775816) (lf 114361961480254) (lf 1155085)) (node (lf 4228243495) (lf 94565114232876) (lf 4228243495) (lf 4228243495)) (node (lf 1549291054346977352) (lf 138000118751274) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3260681) (lf 8191210127429340741640) (lf 3260681) (lf 3260681))) (node (node (lf 1286293) (lf 85767947091996) (lf 1286293) (lf 1286293)) (node (lf 105015911211163) (lf 15435874356) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 1130494776270176282) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 1044936278015803404) (lf 3375425) (lf 3375425))) (node (node (lf 1826975) (lf 9150611967044938924060) (lf 1826975) (lf 1826975)) (node (lf 15369576643) (lf 1008908577555562554) (lf 15369576643) (lf 15369576643)) (node (lf 61030211084363) (lf 13960151157) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424627) (lf 7969885235038023893014) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335435) (lf 9060401204) (lf 972878685722574886) (lf 1335435)) (node (lf 58827831877675) (lf 1117019159478976552) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 9150593979034708475980) (lf 7449731147) (lf 7449731147)) (node (lf 141303956299961) (lf 936833394015420424) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7527046286980775231620) (lf 126450683002891) (lf 1071975470918910040) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 126455380754476) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 891787500862357512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 8781650052977196253192) (lf 3162391) (lf 3162391))) (node (node (lf 12416376969) (lf 900805692213329948) (lf 12416376969) (lf 12416376969)) (node (lf 35738356211743) (lf 8265042165009354391606) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029808365607) (lf 1130500274499485732) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260747) (lf 6494001592850987663380) (lf 3260747) (lf 3260747))) (node (node (lf 1843345) (lf 94565113888808) (lf 1843345) (lf 1843345)) (node (lf 98530627489893313900199942) (lf 8265042170506912530496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893005) (lf 1130525565549002822) (lf 893005) (lf 893005)) (node (lf 3506557) (lf 8560036932408750424090) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10000375941) (lf 1008906381418037302) (lf 8560289140584953397286) (lf 10000375941)) (node (lf 59926403964965) (lf 819749695953223724) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573325) (lf 15301640278) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007725) (lf 7010510420318724866056) (lf 1007725) (lf 1007725))) (node (node (lf 927828394321723526) (lf 123154631311456) (lf 999913479773864006) (lf 927828394321723526)) (node (lf 30239992635415) (lf 12885426228) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913153249393488019486) (lf 1130496974353940492) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162407) (lf 6124994649384040972300) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 7379562406379015110684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 12214517814) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941351) (lf 1130514568285077542) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473755) (lf 8560262109091584475156) (lf 3473755) (lf 3473755))) (node (node (lf 12013887651) (lf 1008906378532012072) (lf 12013887651) (lf 12013887651)) (node (lf 1477237858288345158) (lf 1026926274868363328) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 1958094) (lf 1130525566756962392) (lf 1958094) (lf 1958094)) (node (lf 1035913685262712860) (lf 828753601907441700) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 9740061023700435124228) (lf 12482723851) (lf 1044936280431722544) (lf 9740061023700435124228)) (node (lf 130304007577741) (lf 864785693569187884) (lf 130304007577741) (lf 130304007577741)) (node (lf 14497235092) (lf 1026943867457142880) (lf 14497235092) (lf 14497235092)) (node (lf 3187075) (lf 936845488643506184) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 15436144742) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 123151745466420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321425) (lf 138002669142036) (lf 15101321425) (lf 15101321425)) (node (lf 3178801) (lf 828753600296828940) (lf 3178801) (lf 3178801))) (node (node (lf 10537361557) (lf 8412634117704157593628) (lf 10537361557) (lf 10537361557)) (node (lf 17248559281) (lf 7379562422871689527354) (lf 17248559281) (lf 17248559281)) (node (lf 7047258153) (lf 1130531061228175402) (lf 7047258153) (lf 7047258153)) (node (lf 3408231) (lf 828759098526138390) (lf 3408231) (lf 3408231))) (node (node (lf 125355869642914) (lf 1116998268757737512) (lf 125355869642914) (lf 125355869642914)) (node (lf 8560262142083443769480) (lf 8486421118188385828936) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 679987) (lf 5534689829625983565832) (lf 679987) (lf 679987)) (node (lf 9328836648) (lf 8191147092427720228900) (lf 9328836648) (lf 9328836648))))) (node (node (node (node (lf 548899) (lf 918828891312324652) (lf 8781415882289246978086) (lf 548899)) (node (lf 26940786663433) (lf 7114276904) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432139) (lf 1026932871938097228) (lf 14027432139) (lf 14027432139)) (node (lf 7986798679) (lf 7453160220494521352200) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000833945388945089052676) (lf 1008918476045942860) (lf 999907981276201030) (lf 81000833945388945089052676)) (node (lf 35737416605737) (lf 1035922479141044268) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950553) (lf 138003608412254) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 936857583271591944) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856606773254) (lf 1116978477548240924) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224218816401005428890) (lf 7527109351664846848054) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280612) (lf 1130507970409906202) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 8191246158425383026700) (lf 3506497) (lf 3506497))) (node (node (lf 12819095703) (lf 10469851164) (lf 12819095703) (lf 12819095703)) (node (lf 1679561) (lf 1008908578226700346) (lf 1679561) (lf 1679561)) (node (lf 61030076801067) (lf 138003608961118) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424633) (lf 8191327228716233981974) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597603) (lf 126453166161972) (lf 7305766428382346068006) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 819749693805723692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 125358016593996) (lf 14027448523) (lf 14027448523)) (node (lf 141303956054201) (lf 6272631650169745866760) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 385055) (lf 1106006) (lf 8191246185913173721150) (lf 385055)) (node (lf 12550856883) (lf 900819985864507444) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 138002669043720) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293463) (lf 6124985642184786214924) (lf 3293463) (lf 3293463))) (node (node (lf 14564139157) (lf 1026906483658752028) (lf 14564139157) (lf 14564139157)) (node (lf 11732412989545260630046) (lf 918834385582129206) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214782563847118798918) (lf 1130514568150859812) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440973) (lf 936845489448812564) (lf 3440973) (lf 3440973))) (node (node (lf 2617548835) (lf 105557411659816) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 918839882871832640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315497005) (lf 1130522267282505802) (lf 7315497005) (lf 7315497005)) (node (lf 136348770959367) (lf 7010555466210603302938) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1220741) (lf 100064887128118) (lf 7305703380186586021930) (lf 1220741)) (node (lf 11068532859376786292748) (lf 819749697295401004) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8265082710607389065360) (lf 1026943867054456922) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105595) (lf 8191102041038283653128) (lf 2105595) (lf 2105595))) (node (node (lf 3288473609) (lf 15033171979) (lf 8560289158177139441734) (lf 3288473609)) (node (lf 65424633159703) (lf 1026930672914726964) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034212510) (lf 1130512367516958732) (lf 15034212510) (lf 15034212510)) (node (lf 3309863) (lf 6125012663782550487052) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 8412580074508629049372) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421873) (lf 100062672404534) (lf 106115691421873) (lf 106115691421873)) (node (lf 8781695141208057757862) (lf 1130525563401519142) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342687) (lf 7010456384819777716246) (lf 3342687) (lf 3342687))) (node (node (lf 29139809902627) (lf 12214255656) (lf 29139809902627) (lf 29139809902627)) (node (lf 15638012103) (lf 1008911876761583680) (lf 15638012103) (lf 15638012103)) (node (lf 7449944113) (lf 5460866824533992112136) (lf 7449944113) (lf 7449944113)) (node (lf 10470121500) (lf 8560036937906308562980) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 9740205152083120300038) (lf 1026926274868150283) (lf 7969849220534656024624) (lf 9740205152083120300038)) (node (lf 8707709976289488486564) (lf 900814489246040108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641470535) (lf 15033253984) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 8781442887394336833544) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 1106026) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 704564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821457) (lf 1130493676490096662) (lf 17248821457) (lf 17248821457)) (node (lf 3473717) (lf 7453250294686092181516) (lf 3473717) (lf 3473717))) (node (node (lf 12684861581) (lf 85767947468828) (lf 12684861581) (lf 12684861581)) (node (lf 5570650179) (lf 8265042167208377647162) (lf 5570650179) (lf 5570650179)) (node (lf 8121032777) (lf 1130512369932877872) (lf 8121032777) (lf 8121032777)) (node (lf 3457387) (lf 8191147084731138834454) (lf 3457387) (lf 3457387))) (node (node (lf 125355869642884) (lf 1008916274136809512) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979639883) (lf 109958277021768) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 828743704423596040) (lf 2023635) (lf 2023635)) (node (lf 126452897726504) (lf 972878685588357156) (lf 126452897726504) (lf 126452897726504))))) (node (node (node (node (lf 1204357) (lf 94565113888779) (lf 936845490656772134) (lf 1204357)) (node (lf 57727649128485) (lf 1035951066443415592) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906513101) (lf 1026932871938129996) (lf 15906513101) (lf 15906513101)) (node (lf 16712130743) (lf 8559964864919107715080) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293082253) (lf 13690830859) (lf 999910180299456586) (lf 95118293082253)) (node (lf 4362477585) (lf 8412724198492798189612) (lf 4362477585) (lf 4362477585)) (node (lf 2040025) (lf 1130488177992351752) (lf 2040025) (lf 2040025)) (node (lf 3244303) (lf 936859782294880264) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 7527046286976412385308) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107357) (lf 837769593363054646) (lf 12685107357) (lf 12685107357)) (node (lf 15638241507) (lf 1130522264061280282) (lf 15638241507) (lf 15638241507)) (node (lf 3211591) (lf 8191327223218675843084) (lf 3211591) (lf 3211591))) (node (node (lf 12953313437) (lf 837764092583575592) (lf 12953313437) (lf 12953313437)) (node (lf 15369576581) (lf 1035930175990972474) (lf 15369576581) (lf 15369576581)) (node (lf 109412288176133265261412394) (lf 1130514569895690302) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539321) (lf 6493992588950267789338) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 425995) (lf 8560145025396877279270) (lf 1409359877)) (node (lf 94569476931722) (lf 94563771777068) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893198023) (lf 136353133035596) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410315055288) (lf 7453223270889304653832) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1187975) (lf 126452897726554) (lf 972891881472720958) (lf 1187975)) (node (lf 12550824083) (lf 1026920777309929524) (lf 12550824083) (lf 12550824083)) (node (lf 6241869853) (lf 1130534357481406472) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 7010429357724455305228) (lf 3277083) (lf 3277083))) (node (node (lf 14564139145) (lf 8264961085922410414108) (lf 14564139145) (lf 14564139145)) (node (lf 105015911309471) (lf 918834386655871030) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108608643239) (lf 1130496976098770982) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490135) (lf 7969885233938512265236) (lf 3490135) (lf 3490135))) (node (node (lf 6644097059) (lf 123151745187880) (lf 6644097059) (lf 6644097059)) (node (lf 1035937878814244998) (lf 918839884214009920) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307430383788) (lf 118761215451224) (lf 130307430383788) (lf 130307430383788)) (node (lf 819740903416971292) (lf 7969849208440028119066) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 188423) (lf 900822189384204346) (lf 1044936280029069354) (lf 188423)) (node (lf 103915728511147) (lf 837764094731173932) (lf 103915728511147) (lf 103915728511147)) (node (lf 1008921229187940496) (lf 15033172058) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105533) (lf 828755799051681800) (lf 2105533) (lf 2105533))) (node (node (lf 14026940557) (lf 125353654567012) (lf 8560289160376162697290) (lf 14026940557)) (node (lf 101717107957927) (lf 112155958018100) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 1130534357749841932) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 7453178237092054122508) (lf 3195179) (lf 3195179))) (node (node (lf 837755303000948874) (lf 900805693421453340) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 141300197744817) (lf 1008906379203444790) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908841) (lf 138001058709546) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 6493992586751244533782) (lf 3514795) (lf 3514795))) (node (node (lf 55528894308389) (lf 1008908577555300392) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455614601) (lf 125357211287616) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007735) (lf 6272523563778688778248) (lf 1007735) (lf 1007735)) (node (lf 100064618266664) (lf 7969759141945038684196) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 106507) (lf 12886007872) (lf 7969885249331675054128) (lf 106507)) (node (lf 8707709976289488437388) (lf 918828887755554860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 65427317907479) (lf 126459138850916) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 972878683709308936) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 16643981323) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 737332) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 138001058545686) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 828759097855049740) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 1008892084881145884) (lf 4228112411) (lf 4228112411)) (node (lf 1728707) (lf 918836584605384762) (lf 1728707) (lf 1728707)) (node (lf 136904835916005) (lf 1130522265537675312) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375473) (lf 972878684648833046) (lf 3375473) (lf 3375473))) (node (node (lf 88859811084653856798556166) (lf 13422362664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 13422510152) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 7969660047360073564168) (lf 2056371) (lf 2056371)) (node (lf 9329000488) (lf 8191210142822503530532) (lf 9329000488) (lf 9329000488)))))) (node (node (node (node (node (lf 548869) (lf 1138728) (lf 999913477492162596) (lf 548869)) (node (lf 126455045701766) (lf 1117004865827602472) (lf 126455045701766) (lf 126455045701766)) (node (lf 112163810721930) (lf 9150611991234194735176) (lf 112163810721930) (lf 112163810721930)) (node (lf 991349) (lf 6051207670890045292552) (lf 991349) (lf 991349))) (node (node (lf 1269899) (lf 109960491647048) (lf 8191327243009885143088) (lf 1269899)) (node (lf 3154468903) (lf 1008900880974135340) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 136354877866086) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7453340364479616499720) (lf 3178761) (lf 3178761))) (node (node (lf 1243008891726479364) (lf 837755296490520604) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11585104751532957909034) (lf 125351439925300) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15369789635) (lf 1130525562327777302) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 8560081960708442816524) (lf 3277119) (lf 3277119))) (node (node (lf 1302683) (lf 1008892085552283676) (lf 1302683) (lf 1302683)) (node (lf 14161633475) (lf 1008908577555529786) (lf 14161633475) (lf 14161633475)) (node (lf 128108541542600) (lf 138001461477438) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539313) (lf 8191210135125922136086) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1335431) (lf 100064886702132) (lf 891813892429758502) (lf 1335431)) (node (lf 10920940892388331913224) (lf 1117018059967332392) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1695823) (lf 8412724216084984234060) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583272) (lf 6493947543058389352456) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7526974222789667537028) (lf 125353386082390) (lf 130855843856494) (lf 7526974222789667537028)) (node (lf 11879678096) (lf 1026915280154820652) (lf 11879678096) (lf 11879678096)) (node (lf 52233044189211) (lf 1130500272620437512) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195157) (lf 1044949471886901256) (lf 3195157) (lf 3195157))) (node (node (lf 1237129) (lf 819740897712701468) (lf 1237129) (lf 1237129)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 1130496975964553252) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457353) (lf 6125057704176870785044) (lf 3457353) (lf 3457353))) (node (node (lf 1581213) (lf 1008900880973791272) (lf 1581213) (lf 1581213)) (node (lf 1630279) (lf 7527172407557188288576) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 1130534361105285182) (lf 7315742797) (lf 7315742797)) (node (lf 3416479) (lf 7305658335394219212826) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 918834388870463542) (lf 8560181054193896308774) (lf 9463472261)) (node (lf 26941055131685) (lf 1116987273641361452) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 123152416637014) (lf 16040845519) (lf 16040845519)) (node (lf 1007707) (lf 6272640657369000624136) (lf 1007707) (lf 1007707))) (node (node (lf 1302663) (lf 737291) (lf 7969903275824812474438) (lf 1302663)) (node (lf 1499191) (lf 105559156588596) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1130488178260787212) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178789) (lf 8191020978444014092300) (lf 3178789) (lf 3178789))) (node (node (lf 50031738724379) (lf 837755298638151708) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844192414) (lf 1035927976699150390) (lf 105015844192414) (lf 105015844192414)) (node (lf 135805324288167) (lf 138001058676774) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359067) (lf 1044949472692207636) (lf 3359067) (lf 3359067))) (node (node (lf 11476983971) (lf 900819985864507432) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 105560230510656) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040902862) (lf 138004280246376) (lf 16040902862) (lf 16040902862)) (node (lf 1026906486007955484) (lf 8191327230915257237530) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 1368199) (lf 102263910383674) (lf 114361558761520) (lf 1368199)) (node (lf 103915728511141) (lf 8265006130714777223212) (lf 103915728511141) (lf 103915728511141)) (node (lf 1777875) (lf 136347495776346) (lf 1777875) (lf 1777875)) (node (lf 17248821441) (lf 828759097586614280) (lf 17248821441) (lf 17248821441))) (node (node (lf 1712273) (lf 15301959780) (lf 8560289168072744091736) (lf 1712273)) (node (lf 105015642742935) (lf 1117004865827602484) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556802136) (lf 1130500273425743892) (lf 193520556802136) (lf 193520556802136)) (node (lf 3440941) (lf 7969732107153134878732) (lf 3440941) (lf 3440941))) (node (node (lf 51129237020685) (lf 918820091662532636) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526449) (lf 126456051843126) (lf 12953526449) (lf 12953526449)) (node (lf 7047274537) (lf 138002669322282) (lf 7047274537) (lf 7047274537)) (node (lf 3457381) (lf 7010510428015306260502) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565667) (lf 1008911876090232872) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012041) (lf 918844280918343752) (lf 15638012041) (lf 15638012041)) (node (lf 1007667) (lf 936825697433911304) (lf 1007667) (lf 1007667)) (node (lf 112159246352424) (lf 7453277329477995986980) (lf 112159246352424) (lf 112159246352424))))) (node (node (node (node (lf 548875) (lf 837764092583575559) (lf 7453250308979743342630) (lf 548875)) (node (lf 26940786663461) (lf 704552) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285601153036) (lf 136352864600136) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8121147495) (lf 828744803935240200) (lf 8121147495) (lf 8121147495))) (node (node (lf 42333143932933) (lf 13422878792) (lf 972881985465417790) (lf 42333143932933)) (node (lf 7449468967) (lf 1116987273641639980) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248956297302) (lf 138001460928574) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3293449) (lf 8560145008904202862600) (lf 3293449) (lf 3293449))) (node (node (lf 10537312389) (lf 1008892084880736284) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 136347495776308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 1130496975293464602) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 7453376395475658784780) (lf 3408193) (lf 3408193))) (node (node (lf 10671579287) (lf 125354795368476) (lf 10671579287) (lf 10671579287)) (node (lf 1679555) (lf 1035930175722438714) (lf 1679555) (lf 1679555)) (node (lf 61030211084331) (lf 13960151163) (lf 61030211084331) (lf 61030211084331)) (node (lf 3252619) (lf 8560181045397803286550) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 125353386082356) (lf 999900283486847014) (lf 1597579)) (node (lf 58827831894059) (lf 15435874344) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 123158993305676) (lf 6375989319) (lf 6375989319)) (node (lf 136905775456473) (lf 7969687068957837836296) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 253969) (lf 9329000534) (lf 1071984267011932264) (lf 253969)) (node (lf 3959857203) (lf 1116987273641803820) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 1130512367248523272) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 5534689831825006821388) (lf 3211543) (lf 3211543))) (node (node (lf 1220745) (lf 918820090991247388) (lf 1220745) (lf 1220745)) (node (lf 96111964126363120197550110) (lf 8486403093894271664182) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65428391780423) (lf 138001058660388) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293515) (lf 828753600833699860) (lf 3293515) (lf 3293515))) (node (node (lf 1843393) (lf 1116987273641295912) (lf 1843393) (lf 1843393)) (node (lf 98531217785703672605851654) (lf 8412616123096857378880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892973) (lf 1130531063107223622) (lf 892973) (lf 892973)) (node (lf 3539325) (lf 6494019610548032061466) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074117765) (lf 1026920779659116598) (lf 8781650069469870669862) (lf 11074117765)) (node (lf 26941055082509) (lf 8264961094718503436332) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724066449) (lf 15435874390) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007709) (lf 7305658325498614562824) (lf 1007709) (lf 1007709))) (node (node (lf 1187857) (lf 1117015861950873696) (lf 1044949476047650886) (lf 1187857)) (node (lf 34638307581975) (lf 918844280247222324) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913148743045081579550) (lf 1130500272888872972) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211559) (lf 6272568601973985820684) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 7527136358968959959068) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 21475369022) (lf 1008906378532306998) (lf 21475369022) (lf 21475369022)) (node (lf 131407143297191) (lf 114360350367782) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 8560289130689348747284) (lf 3490139) (lf 3490139))) (node (node (lf 15235113123) (lf 1026920777309929512) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535098123534344) (lf 105560230543424) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040902862) (lf 1130534362850115672) (lf 16040902862) (lf 16040902862)) (node (lf 85771235967004) (lf 7305658340891777351716) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 9740205138888510980100) (lf 12483387450) (lf 1071957878195994672) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 9150449846254446313516) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775721031) (lf 125359358771296) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 7969786148149640167432) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 15435874315) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 125351037157428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248821471) (lf 1130525562193559572) (lf 17248821471) (lf 17248821471)) (node (lf 3375413) (lf 7305658327697637818380) (lf 3375413) (lf 3375413))) (node (node (lf 10537361549) (lf 8486421093999130017820) (lf 10537361549) (lf 10537361549)) (node (lf 9445602264933595545776) (lf 864793390150582330) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500738633) (lf 1130534359763107882) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457383) (lf 7010555464011580047382) (lf 3457383) (lf 3457383))) (node (node (lf 1026915284114751620) (lf 12885426216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 918844282260521032) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 6051198663690790535176) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 123154362794024) (lf 8560081973902582349860) (lf 123154362794024) (lf 123154362794024))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328858156) (lf 828759099599880230) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 136347495645224) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 112157300277324) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 936831194992132104) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017446539126980612) (lf 1026932874287022156) (lf 1044943977549987910) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 94565114265644) (lf 3288703017) (lf 3288703017)) (node (lf 1843417) (lf 1130480481410842632) (lf 1843417) (lf 1843417)) (node (lf 3244301) (lf 7969885227341442498568) (lf 3244301) (lf 3244301))) (node (node (lf 10256777031044682629126) (lf 10469310492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227823600260169882) (lf 837769592289312822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13134604255219359170596) (lf 1130512368456482842) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522881) (lf 8560181039900245147660) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 136349911810076) (lf 14966579351) (lf 14966579351)) (node (lf 15369609417) (lf 123157785346106) (lf 15369609417) (lf 15369609417)) (node (lf 61030076604459) (lf 138004280049768) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 8560262110191096102934) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 136348502523956) (lf 7453340380972290916390) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 864785690750517292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 126457528238156) (lf 14027448519) (lf 14027448519)) (node (lf 136904835801273) (lf 6493992579054663139336) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 647199) (lf 704523) (lf 8560181067388035842110) (lf 647199)) (node (lf 12282388643) (lf 918834384642424884) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 1130522262853320712) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326231) (lf 6272559594774731063308) (lf 3326231) (lf 3326231))) (node (node (lf 1515657) (lf 1116978477548339228) (lf 1515657) (lf 1515657)) (node (lf 106115691405495) (lf 8265060179407863906358) (lf 106115691405495) (lf 106115691405495)) (node (lf 108203214782563847118798886) (lf 138002669273124) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 114361558532116) (lf 3457357) (lf 3457357))) (node (node (lf 2885984291) (lf 109955995041832) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 918839883140268096) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676941) (lf 1130525565817438282) (lf 15906676941) (lf 15906676941)) (node (lf 85771235426332) (lf 7305703371390492999706) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 1351813) (lf 1116992772475125814) (lf 7969786166841337839658) (lf 1351813)) (node (lf 11068532857727317475340) (lf 9150404810258172526636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 941365585509941392) (lf 1035951066443415642) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056429) (lf 8560036922513145774088) (lf 2056429) (lf 2056429))) (node (node (lf 9731940489) (lf 15033524320) (lf 8781650087062056714310) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 1035937872303685684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269275294) (lf 1130514566540247052) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408169) (lf 6272586616372495335436) (lf 3408169) (lf 3408169))) (node (node (lf 6862900449933387776138) (lf 864776897476165660) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389105) (lf 12214550582) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076843046387410583718) (lf 1130531060959739942) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408225) (lf 8191048005539336503318) (lf 3408225) (lf 3408225))) (node (node (lf 29140078338083) (lf 864793387331960872) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512009) (lf 123158187999296) (lf 13490512009) (lf 13490512009)) (node (lf 202317522370664) (lf 5534653800828964536328) (lf 202317522370664) (lf 202317522370664)) (node (lf 94567060045864) (lf 6494019616045590200356) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 13490069641) (lf 1035933476740448320) (lf 8191210149419573297200) (lf 13490069641)) (node (lf 8707655931444491223180) (lf 8486403088396713525292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641470487) (lf 136354475212896) (lf 52232641470487) (lf 52232641470487)) (node (lf 3285391) (lf 891813890416492552) (lf 3285391) (lf 3285391))) (node (node (lf 10403111059) (lf 868363) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 123151745499188) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564909264) (lf 1130494776001740822) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522869) (lf 7969759128750899150860) (lf 3522869) (lf 3522869))) (node (node (lf 846763051944411276) (lf 1026906483659030556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6644392003) (lf 8486403096093294919738) (lf 6644392003) (lf 6644392003)) (node (lf 8121032745) (lf 1130514568956166192) (lf 8121032745) (lf 8121032745)) (node (lf 3506539) (lf 855785094336987158) (lf 3506539) (lf 3506539))) (node (node (lf 1368103) (lf 1026930672914726952) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 13422477384) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 7010429355525432049672) (lf 2023603) (lf 2023603)) (node (lf 126450682626059) (lf 999900283352629284) (lf 126450682626059) (lf 126450682626059))))) (node (node (node (node (lf 1335429) (lf 94567328989228) (lf 7969786164642314584102) (lf 1335429)) (node (lf 57727112224777) (lf 123152416636968) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432077) (lf 1035940071327088716) (lf 14027432077) (lf 14027432077)) (node (lf 16577781943) (lf 8781325793804024987656) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049477) (lf 9060434006) (lf 1044946176573243466) (lf 95118293049477)) (node (lf 91880723694654925561987088) (lf 8486511174787770613804) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930377) (lf 1130493675550572552) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260687) (lf 7969903241739952013320) (lf 3260687) (lf 3260687))) (node (node (lf 12282224791) (lf 774704903854850076) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 102266795671606) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 1130525562596212762) (lf 15906709733) (lf 15906709733)) (node (lf 3227975) (lf 7305586274501646270484) (lf 3227975) (lf 3227975))) (node (node (lf 15100797085) (lf 864785690750451752) (lf 15100797085) (lf 15100797085)) (node (lf 1876173) (lf 126456320278586) (lf 1876173) (lf 1876173)) (node (lf 109412288167125515646877738) (lf 138002669486142) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3187075) (lf 7305649328194964455450) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 1138740) (lf 8781505954281794551846) (lf 2483101701)) (node (lf 102266125508746) (lf 94564040212524) (lf 102266125508746) (lf 102266125508746)) (node (lf 14966972619) (lf 125351037190230) (lf 14966972619) (lf 14966972619)) (node (lf 1121531562716496056) (lf 936838891573641224) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1302673) (lf 9329000538) (lf 999913479236993086) (lf 1302673)) (node (lf 1387172460461703204) (lf 12214255668) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321741) (lf 666609718516678668) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 7305577262904345001996) (lf 3293467) (lf 3293467))) (node (node (lf 972878684649324680) (lf 8412535038512355262492) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 864796144299327646) (lf 112162400469046) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 135805726957799) (lf 792724802137096230) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178841) (lf 8191246162823429537812) (lf 3178841) (lf 3178841))) (node (node (lf 11208532131) (lf 125351036878888) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 112163071557696) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1957999) (lf 138003206504536) (lf 1957999) (lf 1957999)) (node (lf 837755301926486044) (lf 8191210137324945391642) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 319495) (lf 918836587893719098) (lf 8560289142783976652842) (lf 319495)) (node (lf 97318390292621) (lf 8412553061706957799468) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 125351439925338) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 7010528434717234380808) (lf 1941693) (lf 1941693))) (node (node (lf 1187977) (lf 1117018060974129252) (lf 999917878491463768) (lf 1187977)) (node (lf 105015777091751) (lf 112156226453556) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457348696) (lf 1130485979774369812) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244331) (lf 8191048000041778364428) (lf 3244331) (lf 3244331))) (node (node (lf 837756402512576650) (lf 8265042150715703230492) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17248559295) (lf 123157516910646) (lf 17248559295) (lf 17248559295)) (node (lf 7047274597) (lf 1130507971483648042) (lf 7047274597) (lf 7047274597)) (node (lf 3539297) (lf 7305649325995941199894) (lf 3539297) (lf 3539297))) (node (node (lf 29140078338053) (lf 102261695397928) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147913) (lf 1035933474525855808) (lf 128106595147913) (lf 128106595147913)) (node (lf 974947) (lf 6493884492663606050824) (lf 974947) (lf 974947)) (node (lf 100064886702120) (lf 8560054952304818077732) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 221195) (lf 12885426187) (lf 8191246178216592326704) (lf 221195)) (node (lf 3288719403) (lf 918828888023990316) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 1117018059967381604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3416479) (lf 999900281473581064) (lf 3416479) (lf 3416479))) (node (node (lf 7748434236364146507923) (lf 16644137080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 1026943867054456884) (lf 136352328261814) (lf 136352328261814)) (node (lf 6778806339) (lf 1130507970141470742) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 7305703363693911605260) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 1026906483659063324) (lf 6375596059) (lf 6375596059)) (node (lf 1859779) (lf 8265060181606887161914) (lf 1859779) (lf 1859779)) (node (lf 128108608659657) (lf 999895882152001584) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408241) (lf 999900282413105174) (lf 3408241) (lf 3408241))) (node (node (lf 88859811120685952419553286) (lf 112155958018088) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 8486511190180933402696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 8191020976244990836744) (lf 1859795) (lf 1859795)) (node (lf 136348502523944) (lf 936857585150640164) (lf 136348502523944) (lf 136348502523944)))))))
set_option maxRecDepth 524288 in
private def p32109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x359c88d8d6aa3fb03ac07891a71a1d35c66b891b3226a46ac8e1864b03160d0c1a382c705ce47f4668520180da000c08a51ff809244c28feccfd00ce47f40bd80f100ba034c124828b010247fc90080cd084e02e434e86730d6204746c88439086e36546c4c47b1b1148060738d90a3ff022c40f85971b1547f668991e7834e46c26b8d1ab1ae147860458435019944d603391e1037e479c0c591348cef19dc05c51f38f1e1ac28f7c6b123931e3c34e46778cee1a7a89ac0d923c206fc027808523b6019c8d9864b06860d1c0668349058e0b9c8e591f3048a47e48f7820723fa344c6b880670bf217c489a8551086e0edc03c8cb50442365a89ac285084e06fc0338549239233f402e80f1226a035405c8d890d3a19cc358811d08f6364421c8d94a26b32bc6528cb5086a10e489a8cb11972165c23d8c40a3fb33f40bd8d12a3df47bc8fe911b1a3605ec68251fda3fa347c0c18cf2a3fb05ec0bf8d06a3df47bc6b851fb800e0eba8f7d1f9084e06fc03385f90be2002406a91ef194a359c89884370aa2081a8f7d1fb087a10dc2218db31a3647bc6e151fb81aa06fc03385f90be2081c2a891c9193a47dc21a91351962165c50a51c9a39201e2004c285053e462c376800900ba01843368cf91a021b6c21e82350b2e340a8fcc07f0102343a8fbc0d5196947ce0df804f03d5478604291db00ce46cc32c86570c9609d40c58343068e0d2416f82e701b203348e591e123e6357467e8d711a260a2c0bd807f084e021402e918b01aa36446548047083e02a28f9cd7123e634ba8fac08502e6461a8f9c2471ab9478e3cf86aca3c3192c1a382df23c6011c8f051f183ba29228f7c597095a28528f6c06d017246268c48686a3d711ec08e51e980ce479e16f8204a3cb1dec35e51e38cb2195c04291db04ea192c1a180d9034e02928f0cd2f1ae2086c65451df8c9608b44f051dd83160d1a8edc64b038e090a8ecc5250769475e325835723ab0b7c1a05125808e44928e9c2c70692455233bc6770d6604528e8c28100be192c05c918b0d3a0d2433983410da20b1c0fd51a1a3421b328e7d18b1b9246140fa51cd82f604528e5c16f236147262bf81f0a2ab0a7c8aa81faa38f1e7c36651c58f421aea8e1c6590cae4706325827904fa46f604491bca37f09f48dec1c1048546ee20b8dc8a37310fc26d471b8f3e1c6a8dbc7a10d3546d60c5864b06b60d0a8d9d1ab1b3146c632591af810e056a8c0c5fd0be2019403382f1230146b6336868700d946ae325818b23530d641a151a7832245ca369c6b30ef61b4a8d2c11500da468e35691a18f3e1a1a353c7a10d4d467e3d88788a33b192c8cdc089047d466620b8404a32f19ec36a5195826e32f23b8c7a70ee1464e36a80b90cf61a828c6c64b231907d688d8dd083db07b400f81f485c3192c1708359068146460dd81faa31f136c6e8518d81ee057a8c5c29f01721bb48c4c79f0d31461e02680a4a30b10bc21591839b6210f46dc51818c96031c1a3517fa2f634ea8bec06722f706fc102478385f618ea341c6830f0545e60348379077945de010803503d545d6025911c8f471e8c32951738c9645c6043815ea2df110c26d46fb85f618f2342c0cb068519fe18486fd0dfe1a1433f86ef0f221bec15f862704260b5a8a0d1410df9072e0e481cb0c0945b624c916b8b0218e28b0d1610df945963c986f18f4e1bc2340c7950d021c441a644e38ca6138c8b287a4a2d3187433282f90c791c3638686f98f621be28b3c4b9053644528b2c7a70ead45063d886ee8f1b0b04379c65322821bca314c6070c511d1e3c685ee8d831d1c3d886c08e071d3c3ae8702a2c71ec43a351618f621e4239dc7b10e75457e3cb86f2a2bb073c11e515b892a198c31c47598c4a117626f87950f2e1d62229c453018211720e1c1c30382454221ec08b087a0e042045157a2ae3a8a8acc6630c81455e75383c51d29455636691538f3e1bb218ac64b06360c528a8c64b0629453e18f8660a29b01a41dc514b8e4215163bd86b28a7714ec2a28604a29303140648036a28f16ac8a2c6090a36450e329876522831e5c3d441c583860714302513f80d210f41dc513d888e0332792cf4b1e4a11cc79f513b831a134a89cc6650c8144de30d863ea26b446c88f5133817a031c0d8513180c60fac03c512f89da44b621c845aa257192c5d1512980c6038403c512780c644961f38078a2470394890c367055113d627a8660a23f32c42568cb89713192c5c4440181160dec20044d5886e01a41e983790775134626a80cb09a1447603180e307ca01e288dc18d223313b488bc43909ad0f76031843707ba0eea200c415086a100288ac653069a1e943d3870ea2270c8c330511186421982887c4bb0c8e0fcc2d384b1221b194c3a3910b8f621e8a2cec6470b4e0fcc2ce51098c0e189c28a91078f261d8e3d38762a20b191c25d85b504a6440e32986e90f0a1eaa880c5fb21ff16ec33050fd8c8e12ec1f984b6a1f7198c17d90f9894618f287bc0fd02b143d6303857b091618aa879c6070c2618a2878c46308ca00da877c5af0532176a5e1c64905660ca41834bad8972191c263846109612ea62d684bf08192cb6596848709122eb2596cba909162f0a595cb2d1656122c5a14b2d890e122459650ed853216bc12950eb83f2088a312c6070c49) (ReplayFast.packedGroup 6 0x3744975c54f0ba14ba610d918a82e300ec01e8ccb02e2338a973c2911add476606580c325be34d2693d2b925c6349a106c0cb018e030c6ce843d0812366c01a837108f6476410652e588f62e2a971c0c722f545fe16380c722fd4b8606580c325bf0dec20452dd82f202fc19992db86920aa2900c0cb234b150c2e8468f80b61a3c3a986d503f6004400291a48d1f016c34786b524014b662199184a39347240ff52d781720ccc34f877b0e0d4b569628cc4a5a710ac2178d03087a3402968cd73059e33ea94ac0cf01a2331c1b39294a59f192c93752cda2a62dba8dbc017017246dc33751bd8d4208cc3a986e29a5b192c69691bd1ab54b2e0dd83330e0a1c243c787530da21a8410080b90a4a10cc2e79184a5934b2469152b583824ad2964c3051add4b1e0e082788e4b1c2c39252c5810a192c12f823ea58717346ac52c18e121d4c35f521fa43e02e295fc04f04c207040f552bd8d3602e295dcd5b060a35ca8eac64b23a94ae604491daa56f4a5c1a952b58c96022412d8240a3d306fc8f452b380b60344049806f0d161a5a958c0f102294abe1828232a55b12e423084c709654aae2638c6ea553192c953c19106854a2e0408232a4770a541a95173962249940c391730062472c3258ba325524634043815b0bfa17c491d8ab1254e4aac94582eea55719642fe85f10c86195c8a0832705ea476c8918278a477061c8b9801d0062472c8c685fd0be2091493881eb247634b48da80e505de0bdc15152a9a4ca021c51881d3030e45cc8e58031254e2c440ec8ab0a54f196432b864b048609ea952c27504f6036c15446ff8f4e1bfa356c6ad0f3e1a9408346e18ef61b82951c0bf055149969328ce10262344a950c069086e0ee61bc83b8a53b036c94ac269054549f61ed83bea4cb056c1638a310202344c17b8129026e04ec6798c9d1a3a017401e92951a2a49f40c092650d5a1e7c343929d1a224a7e07282a8a53b088406a8d2100de0f1c68d8d170a92135294ac2df236a4a5294dc08501b609a49135299a36a344294bc7950e214a5668682151a214a1626e84d0a4ff1b8c00b87530cf1494e3138c8b8ca61e4c3d387a48db31bd433fc7850db1056e33f88f922a649fc325815b19164a146895189817246240374c8b8c96322c04380f5021a0572645c67f22a649fc0978c9d024633cc08088f51a260bf45b48c8b225619fc51882b305a60b3c5888c891a1a0b048bd86f71a161c6410f9252a527125c23652918b9a3422947c21b1a1519fe33f912aa51b192c1ab83408cff19fc5b4528b831646d48d391cb006200748e181ea8e931e9c3a446fd8afa148a33fc2b31462190c37e8c890c0e184c33f8b108dfb0acc588860b1462190c32583090dfa1ec4377928b1b0e49bc689528b8bf2195c2fd8b11057e0b040e981dd02023204291863708d9056e0c381a702b51e563cb8794a5131a8405c52879a2a463467f52858bf604ec2365283a31a344a940c60b055e0b0293cc2431abd454e1a4927922551b6e36d9153053d49fe325927916dd484602f864b232207ec9088d0ea4fb343468a85fd0be2192c67982f5059e49e458e527b86ae344a93ccb6906522f8a93bd20f0b8f14942e35275855e0afa939cd9d085a369a938c0870c9608fa937c191068d46360c7918c82e3021c32580f502e205728fac0d923e946a621d85cc9b1336244d84d979a1e165c68c4d89852636246b891a91a8e083c10a82171a5e32a46cb80df23fe36426c4d1a90bfa17c4325818b068e362417889b11a8e08540938ca8a23f447c64e4d898c96062c1a391a905ce17242a7926d19fa36546c48a90a4db111c2e651fd887603328f5c05d1ad635848fe818323d5492e217842b249549ae10d8d24a3530a4c8d4924ca30f02fc0619186a283182c8a051a98c9646a4934c0cb0b99499e21385cca2830abc8a05265822a03c40768ce0a4c708d405c91b70db949863cf86daa4a71e74313523ba4a648ec666525f9ac610f46b051d1837647448ef8a30a4bb0224325823f048609140d991d0a4b71e3c3685259822a33e292bc0d501a6325a92ac20f042a327a929c24f0492349a345c78f0d154946658843d195d48e602f821524714936170924ca49f165c6a6524d9ae248da925cd4d087a352a924c05d017247bc08e5247826e328a922c47b09b635528a0c2bf22820c226d7c5290a6636ba921c08b087a101466a84171b55490630582bf22ca189a91fc137194948f62388c40a477091c6645239807a01b291bc64b0bfa17c40c591ab05e20d1a91acd4d0a6636a2919c7a10d2948c61639190a45f343468c8533087a345a885c5ef0ca6442c3c4522d9b5645bc6e1519f8a2a17bc8cf8760a4571704634522981ba489e02780a4a44b1b3c911c7a10db947268e486d0a443017c907521f8d321e7c349521d810a011c05251fb8c962e7a8ccc435233119f621684311b5119ee39280b90cfa1a8a336c6cd0daa19b433d86870e4647ea339c67324371a7405c521981721a6434e866d0ce61a1c38f91fba3f601c290bc78f0e3d4856130823ea427017c0308d4aa42306cc121520f837607f28ccc085233148361b9847b0769482e0188242a41335dc21e8d74a40f165c1b984ad07fd4636043918ca40b020412480d3001144d621e8dac9ae344d48e1919d235635c46ae52038866)) (q (ReplayFast.packedGroup 6 0x32c0618415080948061638204a30b49a4218842f031a37428bfc18d0316368a1b8d1d71b2900260cf818702f2032c02d80091a220dc46b98195033235c467d8d810ba2480497580f10a4a360c6ba83c9085e11ec08b914b07650dc60cf92b90012356c0c38d11060a032c32583711aea10f46bb92eb1b0a349e2cb8ba288fb0a241828013002a05441fb823886e3061c0048d11033e4ae46ad830506e10e4601a820486e3192c0c4818d19f64b946c040098196173400442d384420f24106c05b243100260c3819f257247e402d8d71239e0834169819f257235c48e78371001210b41c84009830e067c95c91f91ae2473c0bc805b01721a7c3bd870705a60ccc16383310d321e7c343818906e20024693803f043601b2004c187033e4ae48fc8179060a45cc11692e3251e00221b8c187033e4ae48fc817900b635bc964818d1ba2461405c86990d3e1e7c3bd86ed0e0e0cbc8bf821b048e0a7a169c19f257235c48e7818723f205e406580c300b60dc41698d23259206240c68d091ba203c48c280b90d361e8435d8151095a4b7c6dc42d380b6061c0cf8d712572473c1b880cb0186499423e858f0b2e16541c882d325be34621c8c43325210b4e182864b1726061c0cf92b923f205e402d864301721a6c34f87a10ef61aec38383350722062416980f1029612f4165846117150b4e9708d0285970b4c165910a8723032c061864b0c12324c5cd84050722102223ed1f902f2190c3258d0f191a480c0c4818d017233e46b5869b0d3a1a7c07887a10f1e1dec35d86b10ea211dc92f847b023a0ca45c5447781e212b42c9858d02a2053426584cf0606130423e8477221549968fc817924ca454c1639295240606240c68cf91ad603c4924847b18d212b492f5295860a44aa948c431031a344a89ac43d1b6d0dc695c91f9041b063468a8da71abe368c0c48cff01e20dc40bc913501721a743c7871f1b3a083421e82c71b3649f623d9248a4970a5c14c89ee8cfb19f46d884291b71489e6d1819719fd484634c80b8a40b46646ce51cfa5e20a0c6af5193a3f2343c0dd8842a26b10ac2178d9d087a366a697cd2f051e0a446a44d2f9ab20a346d34d1d99ba46646e44d13a26a36da16ac68705a9323e6b184ad18c90dde16882c922150b362cb8b90833f06240c6819f030e05e4061805b0c9633cc67b8d0700fe0b34969837719f2090c01a81c119ea08449348d09051e323c42180d501a24b5467d4c8f8196031c292853307823402421d19303f90dde0cf80cb2522067c0c68d07030e33cc9708d0306e312b41a5c59718d10b36061864b036606ec1218cf8833f17f42f881112496067c166832705ea323c167837110860a340bc805b069606d41bb81fa991f492c0cf82cd059e04442fe85f1064e0bd41b8884300b603549348c8f031a374403f828d0c96344c6b583051389344e0bc80cb0186192c121823f006a0914204918b085a36da647c05b051a0b3c1b880d524d2210c03f818702f2030c9748c8f08664b5a647c64b239e4b24122823e90870a340c38179018648441bbc6d10f1e1c141994371859e0a340c381790196016c10a821106e234746898d111a160d9c95a929510864b2c6874375860a2c7a1b8c211042a0b3c1a5d2e9060a34b41a58367164d0d2e6ae92b51a5d0b369259303059a08546c38d7306ce0d2a166c187260634549258111031a4bfc0cf93011b0e0b341b892691b4d0dc60c38d1500fe49e4088817900b60a3c219837525a20ddc0fe86d50ea61a8439180b906e203446ce8cd3095a4b145e786798b2e357a1bbc5331b3610f46ce84ad13c90dd6147805b01aa02e434e878f0da207f42e08be2859b061c68a807f02f202fc061805b0c9606741b392d101aa0a049348da70866462c122823f1abe48141238cd3244e34c20cfc111030e067c0c682cd246e3452166c19f0692492c08882cd042a48dc1a5c0bf055235ca166c111033e4bfc92580cb26064bbc1668d9e85ab0eec1e18070859b4c0416a82cd24f203c402d837503fa1b543a9872306e2367421584ad06950dc606580c3087a10246cd837108f610bc1da43758196031c29285d11b4e14a42998da524fa366a1a5cc8f00fe05e402d86430d4219e435f80b9029a03540b092f90696005c387837506ee1e2e3d3878b0bdd4c0693c817900b64c1498081faa60b032c977c28f25dd4c0e0889236a6031b543a986b525614bfe91b8da2833f0d2492581110bfa17c419382cf05ea067c0c689d5017e08541548d809a3b063468f419f859e067c0c38b4d08e211ec68e8d17030e032c05f8d1b25fb13c41ec845a833f2d5c97481471282067c5af84c716994ba63258b1ea49704440c380cb018617f42f8864b1a1a48dc0c682f51a92355492592c3095a353421e84091a9600d423d82431a7a0c145c552c38c962d5c1948b92a497032c9618111246e35240c38d0d0c96492c69e830503422dc2925c18d1aaa044491b8d490522492c0c38d0d00fe05e406580c300b6192c121823f006a070412284091a4a35342568bd11a8e0d9c6a080d525d14bee02d8211007e01b297cc0bf018600e401d92f919a549e6061864b036606ec93c52f9883e029a97bcd6f256a34ea97ac41b08094bce040807d010633346b191991acd4bc6144827f1ae54bbe2e68da6a5db032c214842d1b5a) (ReplayFast.packedGroup 6 0x36e416a8d6305162e840bf800900b6192c34e878f0d621b440ce8d9d068e0d0c163925f231235320cec4371b520c140ce91ad8252362a649c0c105510b561dc84ad1b724b640bf807f192646b416a4c9381aa03446bb92c519ad165610a91d086ef0a2c004864b1a9a0ddc6ce834706860b1c92f43779a9a06ec1458c9302fe01fc3218305046608e419a85a90b2a0dda16ac05b0c9602248ed82431a9a009c01a81b303820a3c69a80b9042200fc34c88430f3e149416a9234a4bf016c8c882151b160d5c6bb51ad818a0ee42568db925b205fc03f805b0c96476c1218d4d03820a3c69a80b9042200fc8d686988dbf1a2c36f523d81aa10a4169520586ae36528c4c2e72562481a8a9c5250b91333e06a80d1199d02c605880b89b9b08544214db5a36a35da5b7c64b0112090c01386590cae192c044823f048603340e08b6e974312b46d94b95805203325c4c2471b110ee61dc91a91b852dbe06e827c88fb192c1ecc089048600d42208408877346a42568db3033f022c22092de81631a7434580708013032c0c3800901a202c46638d1b2332173494840b180120344065864b03160634058924308fa17340cf83b91b4636dc6e8830505990ee623e864b1726067c06580090162173423e80d12486062c0c4830519fe369c6ce8597077248f46d043b98316032c058819f060a367c9028d9a833f032c0cf80b108fa06340c492b9018e358467c8d6b1ace310c2388d6907b20ee223ec00901a2032c0589243031a062c0c4819f2572192c8c4918708fa0c145b78db7171236d42388b8a971302c4065800901a2490c5b78db3240a36a25b7c0b1031a032c0cf85cd23064ae48c3818b23120c140c485fd0be2192c25685971b5a497c6e68b890342068c5b78b9522a6121c17782fb1741497e0c68dc30196481605f92fca40713c422d40b1831a062c0c4800901a2067c95c864b24d202c419786a302210b2e6e8847b1a1104466d18cff1b4e367c669847b2332044462040b1831a06240c5800901a203540cf92b908ee11f48ec83050596067425680b11b010b2e1658cdb2332370a165c64b25c9067694a8db68163067c95c800901a2063423b818b23b20c140c4847d01e249a4058818723f20dcc2568dd119b6165c1658d392536067494e51d99b46367c66984ad240911f69038cc52332341223bcd6b199a359c25691991ac50b2e02d803f036e49fc11c4009833e061c06580090596345c21e92eb25210b2e0048187033e4ae48fc81790196016c16581890316063490191d901721a6c34f87a10ef61aec36e87290ea24b5497592d5087a11dc92f847d01e20544182834b1b39497e68492cb1b4d11de3218c8d1abe497c67c8d6b1ade11dc63452d59a0235846cd92cb81e20c140a8447d99fe340c23e83fea4cb192c351c30517250e4635180b8859700240c3819f257247e40bc80cb018e030c02d8189031606348c49203230e476418280b90d361a7c3d0877b0d761c1c9348391087a460c90382cb01e2052a165c3050c8612f49138db7192612ac89582cb0669489e182864b1a4d481e68384ad1a05460e6e884ad23050e4695c9187060a36b42568da9066a10241638390a407480c144828b1b364bac6d35203a572357c6b092eb2431461690c9184a3b3032c2e692d91b5a4bb489a51899b36368c21e84ad1b39461e92f84ad1ad5002600492ca8223165c6ce400982220024934819f2572062c8bf8d5f1b4e4b8467f847b1b3a165c2568c40a30b357c1458da6822300248c29269030e067c95c91f902f2016c0888195244e357c6d3828b01721a6c3d0872925c2481c6ce432f99f235ac11bc47b188500268c292690012061c0cf92b923f205e4063805b064e486405c869b0d3e1e843bd86bb0dba1d4419792cb031206346778237230e052c96b801101de03c41198cdf048a4b548fa8cf5049633128c3c19f25720c146b34cef8c962e4c1828cf91ad611ec267423782c2061c0cf92b923f246140bc805b24d2486405c92cb031a062434f877b0e0e1a6c3d086dd0d76031c0a392d7230e46248ec8cef2406091411b5203817e030c9324cef8c9633bc9728cc4a3b34ae490c917b058e0cd28c4c64b011a058c67792e519bd461e0638179033e061c95c91f900124614934921900b602e49658189031a4b5c197869b0f421b7419380cb0186195c96a918900aa480c11b8245230e4b7c2124237830e067c95c91f9046608dc0db8d3b0b2e47628c4c03b065e46241e3846b1b7d46260c3819f257247e48c2817900b649a490c9188a5af192c67c92e51ad54b562fe85f122f64b4e89182eea59749a406580c325be4a42964c40b0809499602880a48b1f4ae46b342cb8b1e16541655203819602fc0618405014e335c2568cda865f061c0cf92b923f246140bc805b24d2486405c869f0ef61d449019291065e49946b1432fa4d2480c9488187033e4ae48fc918502f2016c90c80b90d361e8436e8305065e08cc12292c8865f49a49019291060a061c0cf92b923f246140bc805b243202e434f877b0e0e002405f80c703664ae490c8205058e4b6c19752c9801202fc1534cef9a0e33bc66d80f102c6052a94ac64b17262e2c256847b1a054a460cf92b9030e4a3e8b98d971a450ffe2cb83fea4cb05e40c4818d19f235ac23d84ad099d486614492e6a407))) (q (q (ReplayFast.packedGroup 6 0x136c22184471b6105160ce800909b605142989227033a10e46d9459581820a9a298c19d0012136c1b8c439088e37220a2c19d028a00248dc4145833a00241b88595033a05141bbd2b90ba50b5600484da828b14c4148817d033a00242e9814505aa0ddc8b78da886ef06740be807f0d8e12bc25483768d8f00248b78d4a86ef0a4402d80b901120024325823f048609140d981c122de1a743c786d10d321e7c363829100b6190c6488d751a66085401f81e503c607f40fd85ab055a0dda16ac29100fe05f402d80b90d3a1e3c36886990f3e1a1c1d382d51a9a48d46bb821503fa001403642d580fe016c05c837305aa3504347c0890d361e8433786990f3e1a1c03f805b0c96090c0d981c11a4a00fc10d801700e203bc1e38ce308d6354a16ac08900b60024325853309b610e41218d7b036637320a2c08900fe016c05c819d0012192c95a92c5047e090c12281b3028a45bc6d4869b0f4219bc34c879f0d2601fc02d8d3319aa00fc16a414580fe016c05c869b0f4219bc34c879f0d261a3c01f86cd1a9a332c1b981448d9b016c299821110851a3e34d87a10cde1a643cf869300fe016c69a8cc906e600ec0a2c1450125174e00491191acd14c60ce8371001214c42cad16f0cf914c66b7808923b635641938d2f02fa01fc004805b01721a643cf86870a5a361410a853122de36c2298c0090a620f1c6e78dc9087213a426b45318112016c3258071007600fc66e92151a7514b634c879f0d0e35bc04491db1ab24bec97b4477859e1a3a1dcc283051a35021b8c00905c3111c26d41bd9ba20dc4145843100fe016c0dd82e10a660ee4421419d833a0b240de43b9842a3602164c4011b8506f61dc819d1ba236dc0de80d501a2360466d91b51b464b1416443f18ab60b462998b9c837b0ee40ce8dd11b6e06f46d182d11ad6165c1f883719aaa0dc46b843f1833a0b846c0821514610b86004864b240a0d0a168c00900b6192c04491db233a355412183470686091414781b303820b1c1a48d39042207ec366879f0dda0a7c8da8d80837b0ee40ce8dd1037a4ae4164d2271ad506f61dc819d1ba210b403f817d00b60a4405c869b0f421b746aa81bd1ad6165c18281bb047106f60ce8d5507723744216807f02fa016c14880b90d3e1dec38384a9095e325432182e11b0208542e981bd066a44ac16882c90b26442a0dec5d300fe05f41488303037a0dde298852d22150b86044869b0f4219bc34c879f0d26067403f805b0c964b1411f824319b609140d9803b05ab12ac04983f1028b051400b419d8772067416a82e108ee1654068837723b1165616a83b9033a0b8423b84a70516022c96c817f00fe016c05c86990f3e1a4c2ca8d711ae6367c5ca91d88e0b0924435459587720b540ce82e108ee00243398d9f23ae364223bc17f00fe0c141448067045210f404580090b2a033c06a80cd086a35ec6d58da71a3a1c7c3c7870508ed369e06880090116019c06780cd086a33642928207006a106c2034d1d819e4b6402d864b13c201ac1d984c7055206bc5cb4595851208a496c805b01721a7c3bd87070b2a0cc4200864b1af60a6c4f04b95849210d4435d2c90955165696c805b01721a7c3bd870708ef0cd419882c70692019c32c86570552036c8bd827b05490b860ce82e10b2a035406891d9236a11da2cac2d507720b84253828b033a10f496c817f00fe016c05c869d0f1e1b445ca8595080221aa5d0d24d1a8d16566cd8d4b0b2a35d25cac3b925b201fc0bf82d505c2129c145805b01721a743c786d1033a10f4004867310d636aa339c08b0ce521ae145800900b6192c6a88d9f037614cc1a382c704010b861dc85f1033a10f42fc855b05aa05fc03f864b060a21ac17080d11a390b866ac82890be210f42fc855b25b2016c05c869f0ef61c1c1704673886a03a45ca840885c3192c5cf833503f2278216ac3b905aa0b8495c8d5f06ef46d46b842e185c20ee416a84a7033a002432583770ce634bc142828f068635041ab8d468ce7022c3258243006a101c2058409086a08fc12292d902fe01fc02d80b90d321e7c34984ab08363362253d1b31b4d0b8616a819d087a0ee496c817f00fe016c6b78d3d1abe0a3c1bb86730d6200243258347058e47ac67c82e11ab911de66791991af50b560ce837705aa10042c743778116002432580cf01aa034423b8243004e033421a8d7b258a336216ac3b9064e34bc2f8819d087a17e42ad808b25b205fc03f805b0c9602e434c879f0d260b541bb823f048600d42048407086a129c0a3886b974617045cf44ab8076025a253c40b048a016c05c86990f3e1a4c2f885f90ab6026466c80a3132a17044c9437787724b6403f817f064e34bc02d80b90d321e7c34985f1033a10f42fc855b0116192c8c38d3d0a662e7c0a38d6708ee10d401d92c901290b56045807f0c9635bc11f8243048a00d40e084071a76102c8dd803f012e33720dec0b90d3a1e3c368884303fe06f416885d3221506765d083b9095a36e425384ab25b205fc03f800900b6192c16a8d63051606744358d9d068e0b1c6da80b90d361a7434f87a10f1e1dec36e86b10da21c1c8c483769b6b03546da486b9ac6192c182886f10d6039c066419d877212b46dc82d51ac60a2c96c817f00fe016c060819d017203546bb82a906ce362a0cec3b9095a) (ReplayFast.packedGroup 6 0x286214fc08901721a643cf86ed0c96446442182c703664b0c1208245053d0b265c7807f00b60b3469780b90d3a1e3c368834b05921a3c1828d49094e0854299920e8d1f051491542c98be20b342fc83a70ab605148c08145059a34742f885f9074e156c5c7807f00b634bc05c869f0ef61d441a582c91ab234f434782d51aa63552347c4350d1e0dcc6a642c9828a06f41668d1d0be217e41d3855b00120b245b78da71add0b260a282cd1a3a17c42fc83a70ab62e3c03f805b1a5e02e434d87a10e520d2c32580c5087210d41648243152a08fa164cd6f059214cc6474d1d8be217e41d3855b1aa2369c6e442cd859a2e3e0be8d3523910b365c782cd037a4bc41a5814500fe016c32580b90d361e8435d86dd1a3a3524182886302a2053c0088161046609141248247199648a46924d1d8d3a1e3c368843b00b6085493b42cd869605143258d51059a367a5c7d1a90696192c6a88d671b3e0a340448243047e05f454ac1b3048a497a1a5c1bd028a00246bd8d1d252236145098d75241210dc5b7834b1ab5284e6b88d411b0a19642fc85f10cae192c1d385330ab6318c5c78a13042234b41148597045a35dc54a919904f134760de8d7b1a3a35d421b8145001214b45b78d5a9a3b06f4948814523ae4ae468e5291837a46a46bd527f860a0b3c58b42cd842a0b325d0c2151741497e03f805b01721a743c786d1028a08548c581fb058e4b0a8ebc3a70be217e42ad8d411b4e361268ec64b25762e4a4edcd8108f633ea296d2651ae50fc6062864b048608fc0d9824522a90b3618289da837b051400483f100ce4ae40de842723ae173416684a7085a14b468e42cda5b2051400482cd249b45bc89a51d7884e0e9c2148d1d0ce6173433e4d1d8ba636ca0dec1bd02fa46d468e91c8837b46d40de83f12572019c0a28009099e17346d69265191936b66cf84a701d219cc8eb4c8d9ace14b607491ea899f0ddc93284799b3e10dc6cd44758606372421b8db086ef359c21b8d60860710ec2228daa837b0fc495c814500120c0c1bb85cd236611e411b84db03790dde18183f10012192c1a382e7058e4ae40a2807f00b60ddc8d98479046e06f421c843f1ace36cc145847488f30c0c1f880090c960d1c17392b9028a01fc02d8d0519f219cc1458d0308eb02e491691d10d350dde03f843b0996359c682922b01e211ec620822f24910c0e1f892b9028a01fc004805b06ee17348c280b90d361e843948479249a01fc02d83f125720ddc2e6918506050dde1f892b900fe016c23a84cb230a02e434d87a10e52132c1f892b9028a01fc1bb82c9087210fc1b8922d1b65132e223843b1b8511d61f892b9028a01fc004805b1b5a461405c869b0f421ca423a84799abe367c2538673245a367223ac07f00b60c0e05c81450c961a8c34f877b0ea21a6c3d0872907e24ae40a2807f0012190c325852d1ace32342678673172631a4265847908ea358c18185930b1a0dcc1fc84bf221536b6325843b1b3e1a8c6b342cd8c9636b46b58dd1087a0c141668db6a49b1a6c3d0872907e24ae400484db0593051403f8dd11ad60b246db922d86e60ffa0dec1bd1ad548ae3258b92a42b11ec08b4377a5720ddc6b551c982fa05fc6d143f1a36a0fc288cd1c9017136fe143919087e30fc46cf80e9028a00246df85cd094e44646cd8069087a475e6ce80cd0cf3022433c88bea233129c6a48dcf8bf217c41d38dce9b7f0fc46cf8d49028a17e42f88437087644646cd43f1828a00241f8842709b636fa89ac67d080236aa6dfd26725b23744218842d226a46221f8cdbf05aa05142fc85f10872110c223837107e2373c6a84dbf828a00246df91d71aa203a446291eb919203328ebc17d00fe016c6df85cd1a5e02e48f591d6a40b03a48dd51eb80d2051400488c923b3039406651d7828a17e42f8855b2312369c8eb4dbf82fa051403f805b0c9636fc69780b90d321e7c34391d91a6610dc6a88b93060a359c95a92fb1a6d47660be807f00b602e434f877b0ea205142fc85f1074e156c8ec8d551aa235646a9c4cf18ca11bc1d585271aa62ff41f48d56a3b305146d3817d00fe016c05c91d7828a192c351852c9b7f05f403f805b088210ec2228db31b8635446d58373051a02e434e878f0e3e454c90683af1a0a0f1c0958dbea3a31e8439451bb81120332202c08b080946262fc85f11b62156c9158c649a6705143258d4b17260c146b092b51a66084450c51819a92369c253512b9a7a4b146655119894e373e2ad8da78a66319269dccd3258a357a69cc5cd094d067605c91ef022d05160ce8009028a136a69ad11b1b3d347688d91b51b3d338e04584088d8f46040664145833a0fc40a2819d088e129c22184390bf217c46cf86c71af635c46a8855b0a66335610a8a2e8d8f00243258145033a10e46cf834306ae36420a2c19d0012051488d86c6992b0b3c648c59716391b1e262922c87e310e42218daa828b06740a280d1192a021406a8c91173a0c1406780090d8e332497a83f09993019c06646c7833a10fc3634c95a23633621f8c5cd223636cc6e4859707e1324688d8d7a973b446c5caccd9258a359a435cd6f258a3372363c14501a203540ce864b08720dc46d98d7b19b24b146b383051a4d0fc61d385f90be2192c1f88d50828b067400491b90289174e04592de8a63)) (q (ReplayFast.packedGroup 6 0x156c00880091a36348c68686cd01d214cc04488ed01990fde32583f68d9b0044947437786ee032411b92b908ea463432580c50012057c01885fd0be219ce969820488eb00448b980091a36348c3398d9686ef00441b88111018a08dc8b980090c9634bc36684750e5246340af803101d6090c1bb85970ea210f43398daa8ea31c7c1a584371b511ca668d84371a2d0dc6062801122e60024325843906e210fc68d8db302be165c01882431acd1b362f882370bf20e9c2ad801100121b343398dc91a3635446e18533231a341423d8c4e8d9b004408882371a5e03148b980090bfa17c432586cd231a057c17a803101d6090c38f80d1065e1aec2cb91cb19ad0cbe2f885f9074e156c350832e8d9b109c062801122e6192c6918d0d1a32365c04192b5258a090c6858cc703660344366471f884e00448b9805b0466020405c869d0f1e1ac438285971a9a1b54681470580b6342436a8d588467109c062805b046634f467c8083059e02e48f792588ddb06046848d030dbb165c67c46d5859e0452363c2d31a051aee8e58cdc8d4335bc2998d3c865f34f467c82d3859e2d9a11bd1a91b3e173416991a900220cbc68d84cb231a08dc682432f8022111c0888445084e032406291a90696002402d864b065e345c0408289231a057c05c8d0101d61a743c786b1022a1a841678d4a85a746a41698d9e87ef021c0af802523b10b4e8d4834b05a617321a5c0110012034466c91cb1a350b4e00884470222111421380c9018a0b4c14480812352002402d864b01721a743c786b106961a8468d84cb231a057c1fb8d048d430044004805b0c96345c8c6815f1a0200c4075858fa40204521fbc0eb24290d2e1698081051200442238111084e016c05c869b0f4219bc2228441018a46a41fb834b1b650fde040801122e6002402d864b1a2e352c6d4815f03760fdc07580f5002e00f467542d3a352163c169452d8e361a1a1f8c0110012192c68a8d5f028b021c0a242d38b9a0fc400880c50882111c22282d3065e08cc088828d06950fc60688b948697020c213801100b602e434e878f0e3e346c2659153231a4834682432f802200243258d17028a3582169c0110012192c68681451a7908ce00880090c9634646b18145a416057a088c181030a341c8c68d1e802300240a28011019e03540888233199e35ec04291991b6a0b4c8d98d71142635046ba843716de356c2cb8a1500d608641a58bfa85a710ec8d586c6846746d4088c01101aa0514197852d065e00240a2801101aa034416983f10ce608cc2538d9d0b2e285403f8145002202cc19782d30466129c00486a100ce36b423c80d501a20fc43398d9d245a1cac3c7871f1a6a04441b98da300b601ac1d6812b08de3682350c32f028a004406a80d105a60fc41198cd3094e35248cc8d9d0b2e1a3c50a832f05a6129c0a2801101aa03441f88cd3233236742cb806b04322fec1ed8da48d1f352425385f90be2156c6cd853318c519e63c384cf8e321c5c1a9423384660cba1ffc12905e90cbe0a2801101aa034416983f1065e333c6ad808523b635048eb8d751432004406a814500d608641a58bfc865f00240a2801101a22e7469d83ff00ce4ae464684cf065e35ac0958c4308de35a21ffc01101a244ac169886b0012051406783ff1b9e462403491ea87ff051400880d501a20b4c1f885f90be210dc2ad8da71a650fc63258d7b1b3e1a8c5ca42d3a3520b4a1a5c3db1b050c0e8e2871c85a7004406880d51af6367c1198b94859b136c6d141bd849229720a7d2c317a100460088009029e4b640de81f5086210b49268d12837b00446e48431085a44d421e8db2829f499c008c1bd028a0d2c008814f1ae22e8450c42c980b608541f8414f8022002432583470696053c13f82c923520b1c03f8d5105ce17346828303099603c40bd927c85930d2c0a7827f001200443258347058e01fc02d821523221b543a986a1017205fc26585cc829f0d2c00891a90012192c1a382c706860d2402d8d670112476c8ce82431aa209140d9821505024552008c34b037a051403f805b171e0b2495c91cf01721a6c3d086bb0dba1ca4008814f059a49946cf84a71b3610f46ce86790b2e0ffc1fe8013002a102c0a6823502c209141248cd301ba02aa166c14f00222e3c03f805b069606f416492b9239e02e434d87a10e521a643cf8693028a0b346cf84a7245a36740459199086a1c1466942cd829e08ce32581450d45053e008834b05924ae40a28d6f1ace35740a784cf1ac208cc2ea8d6c8467019c1ed8549077d053e16492b91ace357c5c7807f00b60d2c0de91cf01721a7c3bd8751028a446c0948cee80232e3c03f805b069606f416492b9239e02e434d87a10dba1aec16680111b3e10ec2e892eb0a4a150c6cd82d31b4900460a2807f0c960c144318151029e00440778161046609141248247235233b466c8d370b9a014c06080a4859b4ae46b3843b0ba24bac29285431ac20b4c6b642c9971e0d2c03f805b059a34bc05c86990d361a743cf87a10f1e1a1c35d86dd0da20b2434786ed1b3e366c6a48215241e149426a46ed828a08a42678d2f171e01fc32583051722054400882330492490c376924f1ab11bb65c7807f028a0c140a8800300b60854036468f859206f4004868f1a9634f46a8843716dd1a3e1a58145042a) (ReplayFast.packedGroup 6 0xc9c0088d111a3234341198427085a34e2119c2150022346404180390012016c32580b924ba1a74687878f0da248c41a340f58072004400485fd0be2192c1a1834706ae4a0c17840398022002402d864b046e00e468a9287010e46340af8377006200cc07580f51b3a10f42048d9b084e110421a843f07e2090c8c28da30102060c1a580b881eb004401c92871a2a192c043800902be03ac0128031046e0ddc8b9808301ea352495c8d5f08ea165c253823303ea060c9368da283eb016c0fa80b88467109c21492eb1b3503d60088039250e03d40c181719a6a368a07ac237007235cc0088d150c96021c004815f01ea33a41bb92390d0e1e7c34c82810106016c05c842708560b3201cc2370022002401c8233257211d416a843d01160044004864b02e2345c0af8033081210d46d541718116002402d864b065e05c40af8377006603ac2048427086a10fc1a592f301710d2e02d869d0f1e1ac468292151b850cbe8c68170846700e4008800904660b568dc8110846708dc1dc8039087a0fbc00882332412345c6a580d5231a08545b742338072022c00485fd0be2192c0b8918d02be0bd40198409086a10fc6828d511b860b3c23d8b4c82e3174c00884351a3500e60089173046600e495c86cd231a1bb4119803925721b3432580870012057c0758031046e0ddc8c6921900b605c46818d6301020b5405c842725b2136c6db42d580ce07d602d869d0f1e1ac42c74171846600e495c86cd0c96021c004815f01ea03ac0198031046e0ddc8c6801122e60d2c90c832f00b6020c0b880b9084e10ac216918e82e300448b992b900ce016c34e878f0d6205c42cb920124b105c634c879f0d0e019c02d8cf11b6200f4036806f04420f0c6e98549077900e61978233046e00440048d2f007246340b88181022245bc6804171846e08cc1978d2f00720ddc8c68171142648220b8c2331a5e08dc1978039010e46341bb864b0012057c01880eb0e3e17f42f882f505aa05c4215842d03ea37220b8d271048a020c32580870012057c07591b102c20ddc8c6805b01721a6434e879f0f1e1a4c34386b10e0a0dc41fb81710126332c036826124d50fde041805b01721a743c786d10d321e7c3498245002245cc10a918b0b824b0c42181ff07e600140da82cf012e33d41308cc486e3016c67d86d51a810b5654a82d50d7500e600880091a461b346888d191a2e3434041842d007245bc0884039842a0354008917300b602e434c879f0d0e00e467982cf0b82446201cc21501aa004401c80f32472338201cc0690112004402d92fb00da342c01c81c106f200da197c233046e00448b9832f25721b348c683770dda48641fb800906e2136a1fbc6cd0c96021c004815f01d646341d3867d002245cc02d83f7010602e434e878f0d621b743a885970596045a3a8c05b242a35aa36ec6dd1a110fde02d8d631a0636dc040847b03390d2e6bb8d5b0b2e3612197c011065e04441b88750865f08dc1198d2f171e192c043800902be03ac018918d06ee1c7c26d82331a5e08dc5c78087231a0ddc325800902be00c4075871f074e19f402d88ad01721a743c786b107ee08cc11b8d2f171e4634456864b010e00240af80eb0bfa17c417a8377074e19f4197834b24e2091443548ad8be20e9c2fc855b010636e46818db7246a11ec456486b842a0e9c2f885f90ab6016c435918b0a6647ec1949118869735dc9688cfb13b6020c924432f971e021c8c683770c9600240af803101d61c7c1d3867d00b60d2c19786bb1aee02040dd92351b991c7e32582430e3d2e3e1d385f10bf2156c0088d231a1a14cc0088cd51a212dbe23b8d0094273534681821508ed1d46008800909b604421bbc0092396333a1a5c3730852020c1dc864b010e00240af80eb231a016c05c86990d361a743cf87a10f1e1a1c33786b10da20d2c1bb83f799ee491408b43778c96021c004815f01ea03ac8c6805b0376005c01e8ce719be085416791908697192c043800902be03d46ad8ce5247234f2119c5cd046e0044004805b0c96031406484270876111c222834b02220ddc8c6815f006203ac07a824308ea08cc6ba8da91a0233ac04180b90d321a743cf878f0d0e1ac491c81152402352a119c2370c960314004837702be00c412184750022111c088843b019208cc10385250a860fda23ad2f1239e356a1fbcdc71ace36cc6bd8081247908ce32580c5001208dc1bb815f0062090c07a80eb231a0044223811108760d2c213805b077208cc04080b90d321e7c343834b1aa233b491c8d7a86ef004421d8d1a846f00448b980090c9608dc1bb8d15094e021c0af803307ee165c6ce8409086a367a1fbc3f106ef08dc00483770ea24ae41fb84748ea30ddc00880090c961d44509808b087a102468b803302bd284e3a882371a5e0ddc00483f714252a5632580870012057c075918d002245cc02d8083085a165c69e8cf9059e0454359877b0d3e02e406891cb19991aee00881110c96021c004815f01d6463402d8d6f1ba21c1404092d90d661dec34f86bb0171284e00891730012016c68b8d231a1a34643668083085a4ad4962916f1a16331c08881b5042203442e088428ea30ddc2e9823706ee00241fb875090d7192c043800902be03ac8c68011022234241658d59059e492435dc0d10d751d462f885f9074e)))) (q (q (q (ReplayFast.packedGroup 6 0xc141698d7b1b8609242568a5c85a7336c166c4ad059304dc0b8c6590bfa17c432a82ed06de053a096c64b025a030c0b89269251e090c00f8009193a447468d417182e208ce004840882e308cc09680c3001217f42fc85f10c960b240b88cb11a9a0b3417a8d03059e0b4c6b18243006a1ac42a983dd1b650b4e3258374859b46b40b8c12d031a05c2165c597259905c62fe85f102e20bd41648233074e04b406185f90c960b2c9628243006a0b3416886b10aa60f72168c0091946326c88f82cf16ad0b362fc85f1033e1ac42a983f685970b34182858f05950b3669e8cf9059e0fc2165c64b163a2c5c2cb9182859349a4096423380fe04b406592130b9a19f41198d9d1a92129c6cd927906e614cc0c48cff01e20b242cb8d5f1a764ad46988043002e19bc3d0871d241a45fa164c0cb0b9a1a3c256818d1b4508ce2f8812d019617342fc855b0bfa08cc6a68db9246a06241644233825a06342fe85f102e20bd4119812d0196173405f80c70d260dc416585310342053a119c2331b650b2617a86c6846704b406585cd0be217e42ad85fd02e20bd4119808d258a372416482cd244e44aa166c2cf05a20c1467c42c98c960ddc1828c90846717c42fc855b1b92354432b842509961aac3514171831204b205ac0b51ad504b6004864b046602241218027025a327407080cd02e20e9c3944171825a11d46918d0d1a2a17f42fc85f10ab6345c299817105ea0b4c6794171825a0024166412d8c9608cc0448243004e00240968cab01c203340b883a708f105c61198229025a34ec95a8d310086352402f847524e6129c6ce807f0c96022412181b31b360dcc29982c919fe03c400b866f0f421c749068170859300241648caa825b11d432582330112090c013801f258a17f42f8812d0d32067c07082c9019a0bd43508db307ef195c2128d051b920fdc35186bb8b822da2358c0e1004e007c1ef80788d4303841db80788d3303a421b80cc859308cc044864b0592090a096c4750c9608cc0448243004e17f42f8812d05ea1a643508db30cae4b1421285f10bf2156c6e486b109963542358c6a30d563542351c6a316a51aae2998daa8d472d941f98b3a8d33192c11980890486009c23a869901c20334224801f22390b2e2f885f90ab60b2c6ac8d4b1aaa355c256852716a50b2e3518b53168236bc1658db08d4712b46e88daf16cd1a660cf86a10d2504b62f8864b046602241218031004e17f434c86a1025a067a350c0e90d3b10e4066469988ea192c119808904860b24349c5f10bf2156c0048ca3197a32bc88f8da688eb46a468d91a91b3e46a411980890c96090c0cf82c91b6649b42f885fd05ea46a46828dc3095a2d5c1fbc2cf1aa10b2601880270bfa17c4096c12d05da048211bd21f012d08ce00482c9046e4a3c1fb8233081217f42f882f50c960c1423a8d4d1a060b3c58f4475860a0e9c2fe85f105ea192c23a86930d322e4436e8597059e356234cc3a708ea136c29846938886163e9328531895a481c1678d5488eb0c143258b17163a12b42cb85311ba108ce0048233081332ac09b8d86846717c411b85f90ab60fdc94785fd05920bd43258305046635346818db9246a0b3c58d423387ee08dc94785fd0be20b2417a823309b610e420442d18c960b3c6808d090dba0b42204c3050c9610245c88b170b2e132c6ac4409860a102423a84cb244e3562265c2cf1a0911d606080c90be217e42ad86570c962c7458d859707e635646d88b150a5610948928dd2881300243258ca31936325465e43f7846e4a3c2fe85f105920bd46af8d3d19f20b3c1bb83a722de0fc68c38b5686ef17e42f88d610ab61a845b34237a352346c16483772352367c2e691a9046d0ef62fe85f105ea00243258ca3193632ac88f927e86ef46a42fe85f105ea002432b8ca51abe358c69e8cf900c603841678377088a03340428855109610941f9884686ef33e49368d611ad611ec2568b40859303d4164928f024e0b52119c3050c96349c1198dd086e30fac025807885ab00242fc85f10c96328c6558cb1197a0c142cb8b91223e45bc2ad82d1195d0b262e6800905920b360938c9c8593111c00491ad0592049c65c42c981ea049c25680090c961a8c65542379b66132c119c305095a48aa0cfc009196903d60048127194902d62fc85f11ac2156c3508c8e8073362c008c4ad1b29002601c91b5002200241bb8038802300e41de800980720b5411b808b01ea08cc05780b500720044004864b1a1a34440cf8d0f06860d1c1218349058e00d41648408833f03d40088d111a1a085411b843d07de00e48b985f90be2067c8d9855b245e477c4d591c32332346a11bc23705990d2e3bd86aa859b03d411980af016a00e4008800900b6192c6868d11042a0d2c044919d048609141a183470366474a119c03904660b341f8837106ef067c6b842cd80720b348da837687e308dc11980f5087a00e4008805b0bf217c46868d171a220854140819f2366156c218853323261fdc92e4233807208cc1dec0090c960d0c95c91e706950dc68da803886970044366832fa352346a119c0390bfa17c411982cd231a0ddc95492cf06ae0bc2166c0d50072004494c4233807208cc16682d5a31a48da166c64b007200241a180111a1a0a0493d8d10846708cc11bd18d246e00e2119c0f50072) (ReplayFast.packedGroup 6 0x1c163cf87788def1c6438b46ed8e321bda375c7190dd51b1638c86c48dd31d743ad46e38eba1d3a370c75d0e791b763ae87388d871d7436146db8f0a1dd236ac7850edd1b463c287368d9b1e1439346c98f0a1d9a2f7c7b10bdd1b1e3d8876a8d7f1c2c3aa46bd8e161d1235cc77b0e8119be3d0866e8d671e8436446538f5e194a358c7ad0ca51aae3d286528d471eac32946758f52194a2f7c7890bdd005e33a80168ce319c400b466f8cde005a335c66b002d1a8602f8dbe8d3f03c402e91cc8d37182c93a46998c8e4ab234ac61b22d91a4e044915c8d1f039c89740ad810a02b2054c0850151081603382048807022c20144078116101a104c0670411081e03382068417019c10542438112090a11ec0890479090604482408623192c18843bb80d20eea090c0650241029e04280a6814b021405240ab810a02aa03cc06300f10c5e32583168627192c189430f8c960c3a33ec08721ed0566043815882af021c0ab415d810e05721dfc069077d03d61f780f48ce70024928458f870244fa298c0492251132e07191fe895f002465b44a9801232c2253c009195d11e60048ca688eb002465244098012327a1fbc00919350fd60048c9887e3002464b43dd801232aa1e0c009197508d636d8234877b107c22b43b98dea0cce3c286e8865f035491c42d5884213d2168c36b0cc216dc0f742c98b7609d20afc08102fa0c140af814a846701a41e0416d831a136a0afc2390dc21af20a7c0e708ad04463a9870881eb46d400840b98e161cc201cc79f0d7100461688d8b00220b446c340118022463416881870bfa17c417780390c96021c0af802505a900e600881410bfa17c48c682d105de056c32a82c90cb20dbc0a783f502da192c043818702be03ac8d891cb0106195c01c80f5077208cc212911b02720f94088863d035233f408a86b30ef61a7c05c832f01a63342197cd811afa11c45958b4a85ab00c410242d380fa034c127804301250b461648011001204dc6588cab02db020c0c391b102da05848e5918d0012329c64d9257192e3264141805d0302010416880930d2a1e8434d80b9196a10ac88d8cb885a30024122824924e23292164c2c900ce00448c680870bfa17c4325818702be00c433942cb86920cca164c011010e192c0c3815f00620b243258242859300448c685fd0be20bd400484090c96021c0c3815f003a46c48e5814102b6463416582cd034e03d4168911d0cae109416442d18282056c32b91a9084a36cc119c233029d03d607a8cfc859b002465442cb86ce04dc0a780090cae328c6588c9b194a0b3c1f98597167e32f48d48424859336cc0a786dd07e6372459f8597059e34f2119c3f3167d03d61678d46816b0774884403980ba017c67b4011802202d495c832f251d00460088d8705a2004611985fd0be203d40088137024e0bbc01c82c91b3100e62fe85f105de053c9368038802303d4008847481eb02d495c82cb01e900462fe85f1059a08cc1698127026e0bbc6cc801105930b246c5401185a604dc6c580b500ce4ae411982d30bfa17c432c82d50cae0dd413d8047024e039409b82ef040a06cc1058079010a069c0d080a71992102c21383b700210dd607282a685a7039416982a885ab04dc16a42cd86ea0b32008c137051205f405a92b923f206bc0d384d1243a091495786e30ea61afc397801125aa0dcc1fc4377831203321bac5fb02720dc6097846c85ab019c2fe85f122f6049c17742d380120d9c65442cd801246a465a4233816a002495c8ca5026e3572096c1bf03e102d609680b51a22002464e8d1b23524a3c6918089059a175469040b5816a08ca168c009026e32aa166c0e300c6196432b864b07d647fc03c801f008e09f412041bd80c6012403c40b5816a446c6c880b5223606f2165d11b033d0b26325830505950a7e25784a9221506f609b819e82e3110c2ad40b5816a002416940b5816a04b4004817108f232e20b8c5fd0be212b40b883ff029d03d60048ca5223e499205ac12d0012196432a836f016a04dc65840b58caa04b432c836f053e002405a9247059203d41a4805f037a04dc004911f14324afc92a41bd885a03d41dc817d00fe04dc92b80b90d3e1dec3838333058e04a416840f5801204dc65340b58caa04b432c836f016a1954096865906de17f42f8818901e902d614f82c90bfa17c405a80f585ea04dc16840b581ea0364042829f025a192c03280cd016a0b54182859706ea129c5c840b58012329405a843706e903d609682cd06e206f407a42c98012465211fc0890cb2195c32591bf047d0a7e004926905a6195c32c812d05920224325823f0486070413e80d9004e0ee40be807f24ce033421d8447088a484c166829f026e00440b8429f8c96022412181c10012328c88f91f724aa454c14f42c9a4d20b221b8c12d07ba06f41de83f706e10b2600482c905a732c409b8d8a859304b41bb83f105a60b24253d11b095a11e609b8d9488eb196432a813706dd0b4e88d812d00120ef488f812902e106f6182812d077205f403f86590cae192c13c81bd05a609240698a5d101e298425683f51aaa02e40dd91bc837b0024325911f037a325a1fbd11b059b002465382cd1b010fc688d83dd9ad612b40b88009247d0e9e34f80b886ef04b40cf82e106eb0b346e143718cb2195c32582791ace)) (q (ReplayFast.packedGroup 6 0xdaa3ddc1a7035e1eea1b5c2150fbd0b4642a87cf0c260d8c1b586610b42006c01682d111361ff42618d368f770d8c1b5835906ce00b410287bb109a341c3f4484d8c92181c3ef884d1a02209c26081d910571bcc34d47e9848a006c01681eb010a0224699882b0cc216dc3f480911dd63b3c1678ef29a9734d464f87989a0f08b46834d498f261bc434d47bd810a021c12582471db11eee122801b005a07ac102808501121ef43db87bb03b2349c69983051dc609247f148318dda1e7469a482b905607640f087f290571f6c0ed88308fd31fa40ec882a9a83184c69bc6071a6d34f627e85149a7708b447c4d398186022c1a380109a6f322c69ac5770c4d341e68387ce9a673f647ad82cf1f9134c62b685149a5f0fcc2584d2d87e6167a693c0850112021c7698f9b04923e72692c08501120d9c1394d218ada200268fc0c30056048229cc5390c09347635186830bad346e35186c90a25345640c848b1025344e68882789a0713f46814d1181760aa24edc42913b5342e00d802d03e12e765ce859a9a13168c2d6889a9a0f051c45f4d058c921aaa681c5690a2933e63768cf89a0316a442a4cff88b6109267ec2af0f1933ee05d82a699f31e743134cf7838e081a67ac051015107360e681cf0c0933ce0df8206993b327419180a699e3136405f84588cd7017c0da866a8f570de43d540e581ca0d9c1514cef81e20672675c08308561c1a674c0db04be02a2673c191061a055a672c0e503160332670c0e5031a0332658c5ab1961337e2b4851b19bb441c3134cdb89fa146266ccc8b21e5335e14c911496972d2c2cd4cd58bb2334e34187988d7b1af43484cd181ce03647614ccf8dd21ac23d2c0d100761e7c276845502c21e92666ce1f0b2e38520cec05d0339332e02b852103e1332602b8036998f06dc125928a998b187c3024cbd831e03dc0904241861a090265dc0db015132e68af8710996f0cdc15a830e996b15dc2b489be996313ec28a4caf89f6467a655c6650cc132a6289870b0ee5329e30586a2994b0a642b58ca38d46327e34185da993b03740544c9b8c7217cc2914c99855a1bb415f44e18972138258ec5a51639325e2b486268eaf1d5c26f4c958f3618a2648c7930c51103e2d6840e8a0f14242838036991f4a5c1a74c8d821a11b2631c29904a92e8618d8660973b1b6c3514b958ca617743144b8f863219825b7cc8b0c492d96368874c96a70abc1854b1d8106020458e4b4b8f2a1dca59dcc8b0c512c7627e859e96370c34937472380be1c8c90b9197243600340fe4b17810610b43834b1580a2029a19ac30506692a5602981f094bb2a540bd8a5c952b2a547aa81831f7d2a560c0817d030a3d5a3cfc0e70f3d29760bf817d1f0d284e06880d51e01276e1b983c900e30ebc296807085070a0c73482911ce91a760c680e70d39047602e847b0e52452c08e4283850a0a0c74848ad831e03dc0ab486b81821732423c0e11087012c893480f83020b3c08a438581d20a9a136c26d06c90e0e1c283830c091fde278845286db0aa41b2c36d06ca19823d8c437077509de13682768f5f06d497d91a103f51eb607482a88f570f541dd47a986c219823c7c343068a0c743c747a7897219d21bbc06506ed1e9620580948f4303a422b479f89da06c20a5c30502fa052a3cbc3450f1f0ad48a84339867203320ccc199227903ce07981208887110c11947898886453201cc03902990c1e15783068f0b038c898477b82c6041a3bcc43722991dd615f86f10e1e0d323b7c1c503e11b4e08b86d30401005e08b8545002d1dae21b845485ab036416a4271817e0d0a137c27104de19823b3c37922991d9601a83a48ebb045c3add1e30d491d5623d811c8ea713a422d475186f208ca3a7c301067d1bbe0b08106884317bc3774277884202a2139c2770cbe09ca3a3c5ab0d551d168a185188e7b010439e468b8d161a5a3a0c52103d908d60408247036e08d239ec0930d2e1aa4083437f8ca61bdc1a7437d86fe0df43024739809e09c421180a88d171a2c036415f82c6057a179c6b10dd2137a175c6dd0d610b5622d82d508ad057e077815e84ff0bac2fb82f283eb019c0fa423584fe08d211bc07d046d1cde02f88428e67017c88c4731810648f2336c0610cd9057e144815e8e5f0204957472988564832393c07d25651c7e2ae9156895701f425547198c924502038c05b00e101b602d806c80e7016c039406f80b601ba03ac05b00e9167e322859e8b3719142cd45998c8a166225ac647096912c632384b08a2f182428b45198c1214620a5c07f029507ee02f81fa812f01f404b409b80fa026a0a6c07f0299054603f8150876301841d843af80c20eba049c07d01250fee04183fa875b01841d643b580c20ed21d9c0610765080602f820083fb017c0fe41ff80be07fa08ec05d0239045e02e81168233017408c411b80ba046a08ac05d02290fe604183f887fb020c1fe409580fa025204cc07d01310b0e30582c28583182c16042c58c160b1215fc60b057d08e604082388c4f181c31343078c920c1a25bc647096d12ce32384b28617192418543098c920c22315c6070c55146e304851a8a27182428945158c12145238bc7970e8d1c2e3cb87648d571e9c35547098f4e1cca372c7a70dc919c63c786708d531e3c35447078f3e4842335c79f0cd5) (ReplayFast.packedGroup 6 0x369e3ee8d9d0786032405e80691b511f9e2ac8d9f0786032405e80690fce369c1e5846b1b53116c8654da78fba3674034813521a51f9e1e383c90ab20f0c06480bd08d6116c87045598786032405e87e70ab20f246d2c45b1e8d368e37882c48ab30f0c06480bd00d2368a2aac5590be615523f3c3c3019202f403487e71b47116c79d47e787860f1c6aa87e70fba162a3f3c0671e6215743ee839f0a423cac10887ff0fce18ac25f845c9b3f0f0c06480bd1b3e116c79b4d9f88d60f0c06480bd1b3e1f746ce4da19b420f2c1e390969b43424c1e490aa9b3f116c8504d639ac2358a6abc5211aad367624584851161366e1b983f899df05ec6774d998f26365e37882be9b2b07842d9851a80e300540028070901b16cc4064d8b8c3a0be444d4775855a1dd26c3c29b06a536162398f589b0701a403380631c9e36067e7821b203535de42781f911b135d610782111cdd35ce40882be9093031c0328f91059e0d1485e47dd9ae6212417e849d1aee019c82580651f2a437c45a8d751092031c17d8d810fba0b3c1a290c09b0308546bdc7ad210d35de24e88b51aea01946bb8f93110a032405e839508b135de42482fd00ce01a445a8473208a433424e8d751092031c17d8d770fba0b3c1a290b49aef019c0349045042a1eb483f4d7580d201940318ea91c3611cc74c48ab853621c2424c49d1ae62122442c06500d2032405e845b21be3e4c86683c708e62212424c06500d2019c85490a3212a3dfc81784731aea186c30e88ab109207e43f54d75a15201a484a80651efe11cc31e866510e21eb43f5829b20d535ce06480c709b135c66b8904d208a149c8274d719ae2435429490d69ae314ac29990e89adf032403480670c3635b62e685589743192c5d04d6b841e39ca0f9c019004e16dc2dd81f29ad30eac3f54d67817a0aa26b1c06700c6392c80b821b1f99358610a82111fc1357e03480671abb14142ab4d5b80d2018c73b8d59842a418a6abc019004e07c26aac0c9017a116a6a9c2810e6d19b633681fc8e1b1c341a74d518bfe180c0e84d4d86360c426a5c1b51a770a3c0fe43bba2920eea699c0c10b9d349e20d84049a4b03bc0b1814c9a2b0a14069921a9a0f072c1024d03863a19820a8c4ad02a132de1c486049963015401b4201850e080264bc0fb0241035e06b807897531b6c3a64b8f863232da45cc067040e00b406646c18d8205a2457c64b171d22262da840c90ab199c8a7485389fa144a428c18b237520d63bf85da905716d404888278d461b4420942eb897e0bac5d4462f8b8214042cc439d864616ec0518278871b0e341ce8036815b0144056436b900e22241b5862f10a620ac428883519620774413483591120dac317882b10a216ac42988550cca1d8c3bf87e9063e0b44061834706de0a4c2ec482b8fd2199418f8d3910991f6e305882a8c5f23c416887e906d60c7c042808903f21f6c2dc862f04f6148444d47db83f20b441b587db0c5f03142e582d110de22241b5802d040a347c061802f011208cc1a388350c5e22bc47c88b90b824052457cf67207e40d481c85c108e622ba45cc087060a40b445c8f5108e63e9a41ac089010e404c7d6830520791f6e332889b0c7a12642c3436b911221bc3f4831f05a203140428089192e16142dc85cb04f209ec14981d306d519fe80590290b2e40ca1b5c02d040a0dac4758857100223cc0fc85c120650dae1b586270f261e64378867f0d36209c41a90eb0fb5325e44482d1192e1fe406287fd0b9617048574c9791120b44062808b0112325c82e909f0b9623a42cb90ae992f222416880c50b9600b41028c9710aa42ba680c70b0f0121562e08854992f07e48184bad91d6159c4004889975a22242bb85630ff122265d688070aba0b442bc856711d622242529138975b2eb430d87e511fd2eb65d687e58ad215dc2ba87f307321f925d6c2d10aba226c400856d0af223841cc888c91af186c44dc6650c75207e33a915f057d20663328817893a18f240acf6d202e0b3c83047e990de1fa441281ab0faa0b4446481471a7602240438fb0901b076c28d47e99172069c16880c50186021c26987e91f7623240a387d48fd3232426388d68f7300b410247b787e62eb2168cd3905fa23fc16887e90f6e20340d387b906c61f643098649102a206433387bb102e12f469b4815818a02ec045808509ba130444d85a1103e2054212839508b5226e26e86130c0e1aac3c986290c4e34542b88399103520c616086ed0f3a18a240fc5a7103d1eee2d086608f6f216c418802d0526226c3db8d25152a1eea3dbc6130c92181c68085a10b761edc3e58d370d561fcc3c98c968f97130c25e88928f6f184c3e587b70ad2352a680c31f010a006c044802d03e209ea44dc83106d20c7c426c5b90cc121062d18d3690630c7c414c085011209e413985b91a15204636486f48fd30bf447f88410c261fa43c98d350fc51fa6168881105fa23fc18f808501121d8c69281d30fd20d9c13c47e98b4216e44338d0310c91f7e15682c08f770c7c042808702ed0b4617e88ff05a21eec42047cf810a021c3dec10d02ed1eee3f18613105207641568831057d0dae309860f10a50b4668f82fd11fe069c32482451a720d9c1ac81370f760dac11687bd05a2349a1b5c02d040a02240438f531f423ebc7d98e25059e))) (q (q (ReplayFast.packedGroup 6 0x19c0328f8d208642cc10a82811b7d1a2e1e180690d161fba370c3671acd1aa620f87ee82eb05d433044ef80d20094140828d050e41c4673905488ff184423f86e11929108e6e380691b060d861088fe481cb01a403180031cee0d840724261817a006413080a487eb02040dd866e81cb018c03480c7004a03946f283f51c5605bc0ac43f580c601a40328e1301ca379407684a7019202f400c817b022e1abc8e283f5014e02942dd87c3113e051c69388611d260c6c0a886611d3213bc89d43f580c601a40328e1301da05ec08b86af0d4e47140728de501920584083814d008a38ec6938e93095a3a6405e873900c601a425380c9018e05d433084ef09a50396031806900ca384c07680e51c5605ec3ae83a881cb0104031806900ca384c07680671c9e031c012815922e2058408386a50d52478c34b880f022e3a14057830d01263984122824901ca39aa1b0c06300d2019470983611d2e11c46d88e98875301043bd4361892e0d821b2c5f508d90d861e180c9017a116c1b0429d849e025a09ac7990c55000e14e81350786032405e8d5b000611ac1b283a907923d1c24b84548753018c1e1846b019202f40328ded1c0211ec6fd8455092a36da1b2c29d078600a400c800308d60e946ad8135019202f40318521092e11546fd806700ca3c847988f2b08f60d9211bcdf10a66380a001c29d08d6356c14e83a9000608dc1e484f11e8d08de03184f11bf5000e09a8d5b053a1ecc1d4842308f6120c2ae863700060f4436687990c5622c2001c29d0f6618dc09a8d5b0752108c23d8183085e0f0c03383f5046e000c20f841b1e623cd46fe8f408007019c02c8ec31d6a3ae420a8ec10106000a11bc3c3085e102c21181830c6e0fd411b841501a201f423d8183085e0f0c2c585890a4214943f3806700b2000c793821b0fd51f9e03380591e5a3ccc79487290a5a4bea11bc2371e690fd603183f50f51108e03284f11e410ea66ad83c3026a01941d4847b1aaa3c821d4c06307ea04d46ad842f0f660f0c14e806700ca36741e48da51aaa3c8479881830fce3b0c20d84231e820ea479a8dfd8106016400147e780c60fd41e18d550c6e102c11b8f350f531f9c1d4cd6706d30da43d4423781a200ec0338f3100b20064013821505020ea411b8f2b048a37d629081ee9b4b032405e8da49b3b018c06480bd1b39356e0348d5b1e7611ac14e4de1845a2f0a6e9c4970ea5374618e81589b9f1bb416247b38f66356e1e1829d10e3032405e92028f670a742358f36899b1adc35f84cc89531844314436584221faa14ec29d1b7204c41b2436180d2018c74a429d80ca0a743d98361078e12a40988f22895304d42548361826a01a4033806506c2410c6ad8f6886c31ecc034806506c204c478f4361826a0d84034887120fa356e23888b490e30a7410a81350f660d8c43848ab8c4e4594160487180d204c479e400381aa08541408707033a1a1c001806c8f670a740348361026a019c03287b321263df4816906908f608543f547b380d204d40338065078e3de48138d5b06c711c43f5429d86c204d41e180c9017a01a4033806500c60d8c7338e771c96383c73e842f08de0a040c1875308ae107c6f0840b0f6601640d7887105320a7411b8003033912a623d88b486c704c41b08135078601a4032806307ea37cc6fc8df51bda11ec345836311561faa1b1c0c9017a116c33383630cc10d861b0836509520f0c6e4c0bd1aaa1eb43458855054d0d9603483651e760f1c7a1436580c637ea1b0cdc906ca36e41b08d6686cb197c25483650f59372625483c3019202f40988db908b61a2c27a4db980d236e484883c72141370e03480630ab2455a6dbc575116115661e385589b6711ec45145598792438209acdb71b860f1c2ac8db31b92156409a8db31b6e370c1e38dce998f0a1c6634dcf89da04c48544dcd9022146a6e4c1312141370e2ac80691b8604c48484dc38ab204d42768dc29b6b0a1c910468b819202f46da44ab9b8e035403480671f9e3bbc01f824f0d1612aa6e3c293042a360a6e1c069026242526bdcd7b21bd36fe0c084769b73018c73d43a9850206d41278237012e0ea434b925b03f90cfe19f8e849aa7083c6a94db78ab236c403181311cfd36d620e845697132e2423a44a98192018c0148ce301eb03d42544db3892e04d62ac846b026922161088ff2826b0f0c06480c7026a136444241358192031c031813509b23aa209ac1350fba233c24488a29b5f01a403390408fdf432c1e590ce8ab301a42ac8f3b00d2156479f84ed0ea70f0c6aa45598786032405e855907920f1c3f78f4d1e8e1d4c7a747ef8ab204d41e18daf1aaa1fbc6ab8f2a8fdf019c79882110fdd36be2ac83c71b5e36c606480c709b536be7a584f11e8936a606480bd08ad15660318dff00ca37b46fa8135027637f42398dfb09da228a09ac3c3019202f403184dd0ab204d46cec45b1bf504d626e87dd1b3a15641e180c9017a018c09a845b1cf504d609a855900c6032405e83c308b63a8a6d3c4fd0b4a14526cfc5050a4535ae6b58e568fcf02f42c585b9054d15662ac87e7026a367a3f3c7e70aba369c1e38da90c561e6c37484e49b5b13ec2894dab851a11da424c2c7109136a66d383c70fce15641e187dd019202f4033802708b641246d4900504221ffa6d4c5211529) (ReplayFast.packedGroup 6 0x322c31547af8c262afa3d4c64516211e962438b3a8f3f130c415477b80fa3452397c43919e104760c1811c866b0a2419a46938b561a4a335c6010cd50ea607783a8853b010c14e43f580be0fd20a8c17f02a11ca6144872e8e4f0184394432f80761c9a0c9c193065d1d4e2d28cda8d7f0bf440c462f8b4618ba23ec18d0f3d09de06e8276887b01fc0418d19087a345c0408d0f2572343423e8d230bf217c435f473983260d8206bc04701ad1c7e3258d388ddf14cc03846e180fe02045a946bf8a66156c47746ad83c2095a12ad10304a91aa615a82ec8d270774698468b8bea18e2336c031003a07c2335c311062e0c6c3494559837e082227ac6010aad13c62ed8cd30c5513be30182f089d711042e8407180e219b2100c1bb040113962d185ad0b5630c220bc56b082d134e60585c11819133630f85050aa113262b1857713f1115622a871e8957038415444a79d4e11562ac87ee8847105c603857713ed105e2bc8575144d07ee0da828d03f50fde2868036868f0d1c1a283cb863245421dec1c704790d8607e917086bf360410a8360865f10fc26b426d84da0cbc48c81dd12450cbe0ec81db126909b6480891103c2240a052c051014903962d8851280b30ab488540298a6634ea001c02900b20394001806500ce0d7c1e38f6b07923e5c6ab8f61036a0f0c03183f71f2237247b98281042a0cbc136868686bf019403183f70786019c70c8e09078a385c70e8dc91c1a1d4c2768e1b08de355c703820f0fd50b56343806c84db471c6b481fc84c305bc05341f3836a354a064c6cf03f9025666784e680b30164014c13b005101660728067012a0f1c06480591b8641240d78d672106035410a82811aae401442487ae80b3000c06481af09da13741e180e5012a03b4200805903e603941e48003007a0f1c03390e720963c7486d8d7b00fa0dcc19786870cd6355c80441f3830610bc23d84cd04810326001809501ca00f40768029018e02f406481f308f6090435788b10d4e0bf437781b083e7039406481f3078602541e38003001203b401480670fba13943af86f70ea6370c824826110f21ea4841832f0d0e478c407834e84c3019c8248367210608543ff41f3919e36cc3ee40c98786032405e845b01ca02541e380c9018e07cc23d84d321bd07ce001809501ca0f2401e83c701da228c315879b0dd21394273824109821ab204ac09501ca055e23988b4812b018c75180e500060f0c06480bd012a116a04bc35309ce1ba438a409581da031c05e8063004a006426e84ed1d52060c217847b04821adc0d486bf0f8613240ac8e2f02c612b46f48e9f082e029a014c06300520f2c73d4059819202f41de4029805203540688063059a0f0c02c906705aa3bf202cc02901a203941e383c3019202f402c845708b6107c2788f0a80b300a40688f0900c60b3405e82a904da0a9a014c0e50792019c01480592056429497d8d571fe50166001803d005201b403182cd078601646e48d571ac501660348dd31b4100a607283c9000600f41e180c9017a01a4033806500b2009c3449233005236848188f81214a13c407684550816105420f909f1e1a0dcc04b83f5048a08f482e40298d0e478c34480e50006019c03283cb1b723dec81580ed101e42340f9802909d609048514029800601947bd80ed07861a9c919803d018e00a40128019012a0e9427a851f1e12041c1d4816102ad025606380250816106420d8f09012a05840b18157a2663ee41af815683e7000c07280651ef603b4033902b0d121a9c343803d0786016401480192132020c1b9866b07ea3fcc82d8521074a041c0b0826103e610921e5c3c3019202f49018063000604041b1c065027d09060c1847b022d055e457815681cb090403480e5078621c48484241800601940728063020204fa072c0e500060f0c06480bd00d2019401480190dc204ec120907d1ee20f2c83d9081094e11541d284ed0a4241fc2118362894f01a403184a705aa3bfc06880672036102c255868925f6355c7f244ab81a201a40328f7100ce406c01e80252466025404b8d5702c2058c2118fe51f6e092c27790550f5e339c1679070848304ec1e1800301ca00f40348063094e1ecc076824109560b546d7821505020cbc3438689238e1a9c6ab8fff036a07f429284f5073e161a27ac0bd00321bbc05344ab80d2018c25383c3019202f400c86a90fde1a2c22a8c9d09e909063d980ed01aa0f0c06480c7017a01a4033805904821fbc25584010e720f2c82390c905020cbc343868923c648cc40790b706b21e943f390d48e73035406480c7017a01a4033805920861ce48638281065e0d64343868924661e943f390d089573c5c1e58f1284831ecc06a86e1007a0f0c03484ab1b5e085419786870d12478c91986b31aae3ffc78881b500520064120824f0816079428783a48957032405e84570956355c21144ab882a102c06a803d00da1a1c34491e32466355c255828104821a3c430424180d2009c04a809702c60a7412282490ef63e7c1208fda90c301a402c8f151e1e1f9e0c18cea8f67035401e806900c6129c1e1806700ca00640138f691f1a08541e58f8b00da3e3c344923305aa3b446d4840b012e09141278df51ebd0b5606480bd00320b5420f8c9c8ef701a40328f5f1ff603b4407475d85320d4a39cc0d500d2)) (q (ReplayFast.packedGroup 6 0x34042ed4f8d8c8e191462f4da18e163e3265bd10d0d3114de28086170b8207e429b444f888232dc671444b8896113a541ca831b41435e8b187609aab18246aa4dd38c8a374a86ac577053613c2869c577138d279614c829713c9433e21a8404a193191c3228c20a18f129417e9138a15f01440bb50a985f618fa84fc3f30c5d299e1a283108efb0a642ec46c78d8e1df24f3c9e714ce0a6c4d349e785320a5c4f350958c8a3222572c2ad0f1929161f9840c947728ec5728a44a103191c3228c58998b14146624f818c8a3e0283ecb950dda0afc2f385e1167541ee83d85a70b522a0283dcc2b0b6a2a82830c5e7057d2d2e5a58626a0bb0a5c1295055855a184c16b504f852a0d3267fc085011602ec0628cfea09b021c0118fcea0973efc187475789721d5a175c39f0732114c7a582eb09a22c148098dc115be1ea42715047821a41160d28cf502ed410e821848b090a2bca821cad915a3121c5684aeb95f6121c57547578d32131c3ab501b8a0217042cd50158c262dba809cafd098e2bd27fdcaf715c243f45804fdb8aea15dc4db4fd98c0e1eca572c5b515c92b7e25f84b915bd3f3e188831301123efa7e4c08701120c4a7dfc2bb057a00da7ddc50903a11e36305878c9f6f043418e81771dfe069400f80a8979f191c3228bce972b1e745ca4b35897e12e459a4fb381ba116a5a1c6110c262d0a7a9c7a322c643f27a7c49d05fa1902175c2eb1113168c7a942eb9112182c1cf8399184a0bac6348bfd0c8a310c242809485d7182c7a78fb30c8e0e641cf82eb098e1184242910f17e13ece1cc8c0d090a31427a7c60b0c8e1ac43748f4f05e60bae1758fb1873e3062179c647098e0bca175c3f305d53ebe243848b17ed3d3e7a784de9f5b15f431f4f9f8cca1a527a5c5a31e9522263058c751546317432285a9073e309461786a307e61b444444f9b8bea119c31c4e01866e38027cbc1d9057d3e562ab85531f2711148a64ee384523b8a5a7cb4f09762cda7c7c1c503d53c5e30e82b5063a3c5a7c6c299063a1b9c38890ed04520c3c19383509f03191c6344f73894a44da7b6c1d91b5d3dae2ba84f09ed3184c6b14f618d561c3c1a94f17861e0ef478b4f5f9b2a34048774f5b83c245127acc665115d3d5e26084bf12e13d4e2d78ab09e9f131c6284f4d86f6101a7a5c5ad0b5e2a127a0c61316d13cfe2438c50906318446b14819903217742f388309e7b44243c985eb1b2d337e5508c6d03c215a42d78cdf1b2a3cce2f08d729e4712fc25c8c209e3f130425c89809e3b2ac42d98c8097eb121c2458bf489631184258474583c21d1278bc2fb0d51316e0f081dd134d308e61184bb097230b2611cc5b097e308a78ac61f0a1a1812789c1e103ba26ba787cae109762bda786c3bd061d3c2e57e84b916093bfe11e91509033181c40c4c259dfe12e425f8c2496a32d6425c8b509e03181c59d4eff985e12ec62e4efda056085473d4ef39de62ee425d8bca9de712e425f8bb69ddf18446214bf389162fca775c60f0c22313a5b7c60716dd3b8e19383129db31c2c28c4ed3a20e189240ccd630cea178440c4ed183b2286a754c48915d93a9e0ed89bc9d233a4425f84c112d93a8e25f84c1129d3a5e261890e9d23309c26189849caf395c6178e758986262272bc4bf098225ca70ecc6f097e30d2499ce1d15c2130c4994e1d897e13044974e0f8c960ad430e86049c0717dc2ab4e0185ee1aa26adc4b91ab51a0634086269bff0ad418b4cdd8b4a3374429477583ba1dd24cfc1e103ba267a6fed14310a537d6102855a9b9f1bb46e74de98e161c426e9c5a90d613246156878b1921373e2f082be9b9307846aa479782b21e5c189481f8c16207a6e3c2b5171e0cdc30e82f9077a0bb26e1c1dd136136fe40882c49b730ad46dbc61f05e136ce0f08d3b9a7643ca6ccc1e1055a36643144d038c96340a6d8c1e11b5f0ab415f4cb7870e32da6d4cdcf0ca52a0e2d28a82947716a42d38a3a993332643294da586320ad419b83109b4336842d985b11509368655385b518612a0e2d485a71505367602780a69acf0ab46b342c390220b0a6c1c29304e905a636286f706360c541878141064e05a41a8808d052609e26c0c5a70b4a30ca6bdc1d304f535a68b286249acf074c15f4d638c162cea3cbc1590f2d356e15684612215355e0c3818b0625355632284fd0b4a354e8a185149a770ab46cc4d398c36156a698d28105820ab458c4d2798b2121c6204d238c262d3268cc0cb068932ae18f8caa9a2f1dcc38588529a2b181c3048b089a1f122c2448c4690570ca4415488f8006223a3d2c6110f49323e0658c8e8eaf1d243ab4b5382822d4a488c5ab1221343619382d6889f113c0664cfd8cc61982678c29306a533ae95b862899cf18446264cdb83360332667c6450a02183c3c58922993b19243058cfc992b2ea425b41cf839e07042914c8f848600d46714c0785de27e60c780f702b127de073845a92471e4c31349118ad21eca480c57d0a0a129a467c4fb0abe16ac68d44a78c36154222ac455094d02d62b880b491630d4c94b8626804300840f848a38ad2442244fc2a104f921e61d5853490c3184457a48498ab6154c2c0914c9057323c8794819a2be0b02407c18701991ffe14d8ca28fdf1e4c31247eb838e090a3f3c18703611f0e2d58c7e8f67) (q (ReplayFast.packedGroup 6 0x2a6610d820f1c952a3e46988c5098e22d2546ce8120da08548184a87a1e200dc085846c94fb05dc0cd917094af028c2124a4d8c060bb2522d0171ac2399a466c1a519b5232e0c583428f4b1e9480b82191ccd230617d82ec90f30194063834304fd1ef62d68ca28f4b085c1108e4a8ea730342448c508b33117c2cc47459b9a0afa375c1a901691b766e390fc88a302fc1a2444d8c221a02175c5c110f10af630d8663093e45aa12ac451089a033205ac0b505d631bc05a825505d60af463f86eb0dba12e462f46eb890e312a36ec2eb016a0af462582eb04aa02d415e8c7f0c222c1c7c68f1d1ac50af605a82eb057a12e463042bd816a0bac15e85a915550af615e8645016a0bac22e8c4c8b330404236445d8c0e1e9215ec2eb016a095464140b584aa02d430182ab05760af415a845d0dba2c046398aa116ba078415f86ed0f3a184c46688cb1a76189c241856f08da166460046dd816a180c35686eb0dba13f4322845d016a0ad43048745149e2a4c6488461150d1d160f08d3b16bd1bae36e845d0ea51b7612a8c7708bb02d4301845d0d5b120c646445d88ba02d415a86ad0dba1bac25c8b551b662a5a375c0b508ba1ab436e82b505560bac78e8609172a1bb415f81e121d62a3236ec6ad08ba09546e48aaf212a319c25c86ea8d5b11745884599821e0e2c01b445d834e1ab427e85a50c8a02d415a860908ba1ef425c8599149a120c243848b14891666304874488bb1ab42d280b5056a095422e859909722bac5638ab921e61e642b48299193d117651f8a3d090e11722ccc6ad016a0ad412a8b0f0dba2cea25ac599175212d2356c1a704aa1ab427e85a50c8a02d415a86091182295c54786191ab62a62460c2550d5a13f42d28645016a0af415d860903c23b6433a84b91186230461183a1071e00da356c25515b22bea179c4bb185502d635682f3016a095463982eb19bd29d632284bb1ea5269e7998514906317fc2318f94816b20c435682f30b4a13f453a8a870c2202d44d34a75906213f42d286ad05e607847538c4887ef142c1fb483185e6095463b46ad85e62c0441886ad05e6182432285a515da2bdc230848915a60e547878fb7028244347fd483185e62c0435682f30ea7290457686111b411ab6179825516050bce17986ad1e7e20c2179c5a50d5a20c4245848709060bcc5a084b90c8e18243a98a458c8e0c7453a810d072a411c2368a7d0282117c7a947538b4a18240f086750e161d4a418ca4505e62d0435682eb10612a367b48a54906312e43238af1151a3c744184af18c1216cc68b4a4585e62d0435685a50972191c57885a514892bc64188a90949b191c4188f69149929163048d1685e71ab41798487147a2bc435682f31682095436ec5a5090e12e43049043072a374c56e86dd14890bce5888b410b4a12e430482f315e9117625c8a3d146a131c22e90f296771ebc2d284b90c8e2cea09ac1350a292d0635682eb1e3a2bf46348c4309fa184405a8a18961f2bac66c47bd96821ef454b88a38ad233723decb4103c21ef427e88a295e735cc3a947bd96822d546938d988dd718240f085198cea1c2c8af82bf0bd61462356c2551e1a2c4c25c86471b921ab40a082550972191c6e486090f46458c34c8c528d5b182418e9151156608a432986eb0d5a02343de4ad98972191c12a8dc90c122c3c5238acb15e6131c230910f15ce0e546528ad89e1b09546354b418c22184c5a04f0b8aba154a6e4c5b30b4a2aba66cc5b30c12336468bc1e120f933663d48cd9157104d636481348b37345c2cd4d3d9a7a18aa6d0c5a5137a36842b88dc89923184c6484ea78ad2184488449118c1224426f4c3330452094a6e4c6251a7b441c69e4b3b8c122cea6e3d0d70ea510865b2840c84ab108412a82eb18dd108612a842118e936860f08ea68d530ad478686a8884336846e384fd0c8a09543048c5d08422a8a6e1cde90699368612a8da11e2e0c9c5eb8aa3160a0a6427e834d0e1e1d8c3498a209b432a8c62e84fd0c8a1824210cb5f18922c140f082ad08c218642108dae996f280c25d8a108d630784358425584aa1afc2fa90f68d63370c524425585d63c7465b82eb1f0209540a08c4d18c21a6425c86e30d62182c5854cb78c1209540a08f81223a36845488cb7153536866e484b91e1631a40f090f709fa180c6d085189b9318247c086750f46457c8b18dc915fa1a6457a4dc98c1207846d7911f0d3231445a68dc90c3a0bec2ae856b0c7e12945fb511f8c1231a45ab8dc90c3a0bec2ae856b0c7e12945fe511d97a22f2465bc4b9196d09561758f1d04aa0bac7c08bdd16162aac63084b90c16446635583518e1e1d7212ac2eb2232182418e825506a20c9c188860321ef0434771c49d08d90d46304831d1f020d4415a861d05f64544114810d093a05dc31f808d0aba43dc88e43519f020d4477182ad223e1c3c1a7511f8c121bc435582bf0972078454d4ee38c122d5c52c84b919ad0d463048f81164e2f445e48be3055a186425c846109fa442a12acf81063a2b345248f0b05321aac387810d02ee023412a8ee306a1166e27e859aa23b26c454d916714e143b60ee90ec9e3b168c78e51198b4a3c726fec6451bf943de0f08d9504ae1bac3b4425585320952876cdaf102234f2875c6470c8a2a5a86dcd731a7919e633c85da9a03) (ReplayFast.packedGroup 6 0x38623dcce1b011638540438e05095a385c46180c5017600bc00d840b074a0af422c41ef9a4215740f7861b018a1ee46b644e182f603c423d84e10e4d07be30d80bb010a006c044802d010e15746c58dff05f618ec32d865d055209e40f787e31cbe006c01681f10112021c473886f100e20fc0ee8e21060a38d2181c089010e0c0a432c089010e0c6c189430386320c4a0a8c7270606054240dc0f1023a39923f1c085011209cc3f1856d11ba206c11688648fc71ff4469822d0fc5348669088e08797377471a824f1cb50cfe892833f0796331e06280c309b5327e1828e848797021c715808b22550cfe0438e2b011239840458e93018a030c2ae861b067e18ec33185cd09b23a6c74c9128867f021405d801b011200b42ae833f1b1607c471d83cb0fb30aa413943cb810a37940448e610496327c3ec821d1cd50cfe30d8525011200b4043855d040a155c300833f07960b4219fc02d040a393c00d911f01123984109833f244a36d219fc0891cc206ec0438e2b010a3794061824b198e1ca4180833ea24b44943f9c55f0ace1fca895ce99118544a62cb88bea24f3a6c2948e4ea24b1fe400d802d040e393c109911f83e238ea88ec0c50b99443e32285a709861aaa876c5a521d93b4e76988529ff319445c6c5711ff125264a48b8d0982251a4a4c4bd09722522886c98309823172791c64b1721316625f84c312910bce79182f318b1441e13d80db014d3c7e78f8987097a316287dc6450b463c02160c2b102060b0286bc4c10d55422e09582eea0f31d8c6cbcd970bd6145a08cc0ed023133e63098cf91b5d3b464de8aff03b6290262dcc5b1da22a72830c5eb057d415e2d5851b0ed21bb48309146a09b16ac4d350478a5a1f72810c5b3204107f614081fca087107c58a4dfd83022ea264ac5ab0b5a30522f4c5a51bf9167630f82f4896b12d41f9859d0bd2325225ac5a707e612ec25a430b855e08b41854b4b8a0217042b18b4aa04717042eb4d8386522f0c1a682291b0540860f089a69ff708ec18a4e3f9c7e0f1c7ff4765803e1d927fcc1dd134d3f562dc85229c8b340428d42eb8aca0baa6b5cfd51ad639127eacfd5042a08447f74fd59faa086c8114fdd80b601740308e129a6b00d40168027003e0c7482547598c22131c3ac4b5596aa0dec0084d2f88c234ba27fc6131a69005612780d3002a001c36792330d66024c14e81e5098616ac27f8d1a9b6702246d94fb7a11614ac8124a4d8bea2932377c4310ddd185e30b81f905ad3e3e21b83be98f731ec7fc906d041e40c263dcc7b043a084c80b4c7b9fc2085c7e64a2d9f1e31ec513855f1459270651389c103c226ba584c1d903b62c22669ccd30bb53e3e2bb85690ac6288a51aca35157a07645284a3583ba076c51a4f5380923e3a63dc56d0ace31ea7a7c7b901993c5e01f8f169e7f00bc1d24f3d861a090a799c0f1022d2a560e28a949d333a642568e929e2f086c036448d88e61232787c3d325413c3601d806e832f065c64b4309803a3c32159c2b30611032614380c89e1b00cc1d24f038586365277bd027059e422a37ec5050df936060e382049923003c00a873687eb324c2e740c987ea032261cc2930bb5269e61c85df134d30e679e8626951f182c64841df83be1a6a3d9c60709861eca24fc663093e18e2381c70309650e462d185ad140902e66c08c7f0b6230e204cc37308520184041817b07224af405c922324660fe49458147013102c602d80b091a7022404282730fb123160c1847117511f76214837307591d560c187548a6b1b1c29a44e18e42151408b44a9895223ec54787dc895322d4469848709521e6c3748a8f09c22312669ccd30c4d0bc603380650c0217cc1784ee78c920abc2f74ed99c9614cc73b42d785660ca416b4d8980d2019c032861f1b12180417a4ea78a9e081a747c6651e9d214e2d28852853b034c14e4d738b7235ca68ac60b1a292e563258b949cab187487d40598c16016271cc29125b919de02e867686db03741b64cef80fe33ba6e9c4bb0ce9274e86a89d29b9b074c11482729b8f035c1394db381ce47f26d0c5a30b5a30e244fc24304f5027604e889e9b3317d42fb80fe8f1f0c74043808901861e3c8264adf95be3c3a2a6c54d0c09362630f855696833efc5a0445d897e11725a0d0f1168200da6b9c50903ce148a0e7c1cf048535860c391709ab713442244d27806e05547e74d178316299a129c22d04a511d64db848b13790fc623c847507e1337e123834c99b7191c3248b9299b333645c684bb16fd336625c84bf16f9333e2da85a917793296043808922a1319e0458c6697132e2482b8f0304963faa5c4cb89048e093c77b4b899dce09247ee440988f200445c48408993f02ec1514c7386522afa23ad19d1b12092423a4c6786f600da5d4c0ed022d2e268cd8b88972b00d40189171234e032c5aacce300210e1e1c38402866b39f483482152059052e077814b25820cd25a0ca870217042c0aa812b01fd2cee30f8aeb0c092c3e01e806e960f16d412c4b0393aa278419489ee948b291471c8d611f992c060ec869a95ef03ec3024aeb856e2baa43cc06710f12bc63038cce95332a8c54d84c71521291654c8a4495d70ae401b4ad9a0f23a3c10a903c958f2b1c81082211ca92b1e10b82191ce12ae625f84e6955f40b47fa82111cf9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4a1bdc37b100237521bdc54f1d7e150c7648525019e030401f821f13b63b041bd8ec3082a100a07cc2e7024203e457b47d588f61f5240dcebb23d23aca400c0e31d851fe616382e70d3e3aba3f6c1291d751f9614082871d72481475b437d86fa33223f1cebb05c63aba3eac1211d5d1f4609b8eba8f733604399c2df1d750b563f5830d03ff1a7c758400183fe1ccc8e3800105a9132e26587b58baa3b223d2c217041e08547648eb31baa132c761453f827a3aea23bc4771d5d14e629f85388f07413c65c8f968e5b2f845cf832916cd1b2e5b18bdd06522e6a33dca7114b20ca4531434b86961b2a335c4450465173e67b8cf304f5025e260809689eb1e9454644d79576293c0f08b5883df35ac27a81ef09ae35ac27a81ef1c6d172e5c58b4d06522f222aac9b5133e27a227acd6b043a087c1098e4889af085c71943f981c20f5e02580788797169c53a40238fca008a1b5c4bf01290d66324864510cd0c4e879916117850b46116808b010a022404380911dea3b5c1f9814710cd023e04788950972224a047c4bb097e22ea011c3590046230c468808f00460d64189836b11a2230c25c8647018a030c26b82d11b82138a1b5c0c501761162189c023073e0e54470856b1119023e26388b28047023c062802f004608ca0a6c0850112196c32e827a80470314017808f229a3e7c0618695010a196c2ae84990c3618fc32e808f018a008c05d801b011200b417d82a91e9e09e40f58807104a0c4c1eb814c86b3023c062802f11fe453415e8232868f16ec88943038bee18042a842d18b4623ca151c5af19ad08be260837e811f023c05d88ff045e0d1c15182a910510a8e40382d1045e02ec151821f0442016c045808500f6006c044802d010e07ac1818fe11fce3e747f28ee11fae081c17182df08520dcc1e480d10a4a3d747f183af02f60a2433d434785a218742ae865d0f050b461688806862702ec15481ee860702ec00d802d06050b4601180c3018a02ec7a7822f003600b41a282d110ca0c0e15181eb03dd0b46663822f0046030c06280bb1e9e086416883450116022404383031f42403c80684ad10c621cc194884a860708bc01180c3018a02ec7a7821905a2347c043834514ba016c045808500f60c0c7d48fa71daa3d447d2842b0792034423d82890cf61f72181cd1f045e030c1a282190046031405d8f4f01161cb481b8f67206a12b423d88a085a3030c1a28089010e404481d872d1f5508be2ae8d8b045e0b4446b836a845f030c2ae8d8b0112021c18183470bee173a0f7c2190442087c7e5417f8b722152047c1ef045e023c0bf855d175a18748ad855d0fc6362c06285cb062616dc1e54313805a081c06280bb08b20c4c3fc8877053639b2189c359062639621e5c39719fd0d66294852720810c4e2958e9a845f07bc117808e8463022404382b5062908be05d855d0552362c5d641ef811e05fc2ae911d0999023e2ae83f9011e33ec047822f0112021c2ae823106d6219418a835703de17dc44d88ea84633444047422f8176006c03c82a90aba431c5d6408f8aba023c11780c30176006c03c8345218e23fa117c22f011e030c04480870aba0d141a381ef0bee23ac1ac889a845f023c016855d040a030c044808709ea0d1a0a6c085011202661e580991bb2091c6ef40998492092c71b408f82fe022c042807b0112021c2ae87b90aaa1fb43da885711e621ec3e883131a3e21a43ea83291c52397c6f18e871cd23844117822d0462034c214837302f603c404c83a7236e0fcc8f2808f02990c4e0448087062619ac32f87188fa305fc479864510f6215c044802d010e157447582091002206c43483170626219441c86010cbe0c7441085230fa216a446181d3097a326240dc7d5065214ac7264801995a14ac65047f3898202523f6c17f0aaa1fa447881ef818a1744016820903de449a3f4c0c50b9a24023eac089010e398464f8e2a83df14ac0f74719a2fa367a2aac5550fda1fa4042808910b60ca43f988250b7209cc13c883f03a60c8c3ea8719028e23223f9c32911f202241169053052a201a3f4c55d10de0224043831310ca197c32e87e88fdb1ee444047e98176006c0168079094a07ac64d45558f72155443d47b9810a022418187e90b720c7c13c45559002215c2ae83490f7221a419485548f73008c06180c501763d3c38f8089010e0c5c43282ff0c0617dc7a98c7a8aab0d2401180c3018a02ec7a7855d07f223ac17f8fb687f302ec01180c3018a3d3c2e6855482ff05fc1fc8d2089eb17dc27a466b8112021c18b866b1c050fe606280c3004602ec7a787ed0aba0fe43dc47ed8c361ee20bfc17f0aba34843f1c61d0176006c03c84a5215105fe0bf87b98fe623c22e7c2fd113507be06285cf03dd1cb6182886e83df00b4104808b1ca202240f78e590a4e23a219fcccd1c1507be72385971cb105fe0618089010e07bc0bf85f70c3e0d1a0bfccc702fe07bc292833f0186022c04480870aba44742a88601068e0b1c39687b91d4211ec3f6856d11511ee604387b90b2e3ab42708e308f730224043881b1c491cb63fe856d11b90fe60628d6c82ff331c0bf81ef018a030c015855d0242187c1738d6c82ff149419f808b010a021c7028dd71c363854256842f02fe0dcc3dc83f90e561cb490b91e5076a34942378ded08d6) (ReplayFast.packedGroup 6 0x19c035816b0fa2375402d800719863b0c8f08ec10106017475f803f08520dcc110821b1d92000c7598ebb1d9633cc8f4917d05c60b7417282850a4a14f475e8eaf0c0a060490d9217104a0eba02ecec300ce001c21b80cd005e008c764854907b61ec201fcec300ce001c01f8ec7087246ec0668eb70046000c0a8403f9d8601ac3e88dd5007e0f241e380031d8a3b2c02e818302563aba02ec28506e610a4041816b0fa2375402d800b000e486c90b805d0e4e03ac1da405d850a05ac3e88dd500b62c5c343852519e63c5c759403f8852020c761806700d605ac3e88dd50326000c765828500ba08340588525007e01d202ec7d11baa061475e805d03e9064e03587d11baa001c01180cd08763b2c293828503921cc20a8cecb0b2e1ff208ec1f901fb170451840fb8396081a075c7e30fa9022e1e4807080eb33cc759400f9d5e060423b400381163ae4764843b000e1f440738dd50006085475a85431171000e0748ec502d610ec00180751d6e1a1c00791a51d6903a6073843b107101d63e88dd5087601d41e38ebf0a821eaa007d1c70b8e36d2001c7d11baa039c21d8007011236cc1bb806900063abc75f80e91d8a11cc03a852d001d03a61f48870801f1f74007408b9d9210ec66180e907c6115c75d80e90f5a0da42dd82a680bb022c02e8eb68117478c6c082c705ce0b54757405d885a165c382805d0a4a171202ec59723c6498400580070416081c0d98239060245c43fc8eb0803b45c4758400d801600b400d802f0116008c7608ec908523afc2a083db0775002e003802b004a00cc1448ebf00ba3ac40058427085e10a47638ec11d86100c12a81928017002c763802500561a74761400b80163ad4018801d001a04742928206801b0a2475f80eb0fda3abc00e818308f6003445b9248803b002c0fd8eb480171fb4757800b059e03ec75e400b85123afc00e8ecb0a661fb4757818308f60034075811d0016492207dc0fb1d72001c163828d1d7500763f68eaf03060a2475f847b001a03ac00e819d006603f207dc0fb10ad033e29987a5019d03ee0b587ed1d5e060c1448ebf08f600340198215019e14cc76580fb01fb020c760844119c503ee3f68eaf001a060c1448ebf08f603ac0ce40cf8e4632441da405d819e01742e68eca819f017407d8eca80bb0a2475f80fd1d6a14cc3f68eaf01d60094015800705960174067816b023a03347618eb9059e10e421a8ebd1d763b1c76083570e9e054202ec2891d7e10c407e8eb50fda3abc0bd807f00ba00349449197051e3ae43d281f300523754002c00523d90a3e3f68eaf01fa3ad41478ebb059e3af4165800705190b2e1448ebf086203f475a85330fda3abc0bd807f001a03ac1638677023b0a2475f87ed1d5e03ac012802b000e033c0668ec3087210d4763811d1d8103f60188207006203f4399820481fb1fb40a08d99006203f40b58ec31d7208143d682b906ce0bba07ec0fd1d92150c76581fb051f0a2475f84310fda3abc03f817b01d6003433b40fd804a00ac003828f084e03f2147c7ed051205042ae828f003a3abc0bd807f1d7e017400680eb000e0e9c2a281fb0eaa0b84763428f9b320c0c2a885ff01fd0a361ab834485130a2421b8ec2851300cc8a683d31d8507ee018880083e705ac29981f31d66132c76140fd99a20332035c06b1d710076012802b000e033c07d80cc801b07ec018820503f6007476582910019007600e80fb88763b0a00ec1fb004a00ac0188007019a00741218eb705123af4103837b10350076015802503f600cc00e803119863efc07d82070a96153207dc033060207ec075800701f603f47578ce31d623b042e885250a9e3afc0a884db1d8d07ee75a80251d860a3c765800708761f920e4c1830fda3aba0bcc3db0ef101ae8918eba801f100476040079d86212c0e4806b000e3ad4167800f000e3ad4167828d02f21ad4088919703f6085475c82cb0f5907ee0038eb5059e05e46d581fb0d4203547598eb71d72096c1c2424d87a6163a0ffc1cd048507d634380748393062c75e416b81aa215a08dc0d51e2d003e0c4818703fe3aba003c1890fa2001a006c7331d79001e7578dd503163af40c68ec7030e3ac4006800f040a001c1638ecb0d3e10cc14886b503ea044406a883e801f062c75e81871d62003406580c7018632fc66081c9037e071c7598eb7062e0c140d188cd0342277448389d7098205ac36286c30ca61c54126899d19e209ca006c7d11baa00346798eb304363ae400787ad1d850036006806b83123aba006c53f1d92150c76585491d7e10c46ea806b001a0ec2035cdd5017e08140df8eb304363ae4154800f9baa3aec10d83671d71003675f847b1d9614940bc82c702361adc39283b3076a01ac00780130cee0a44145800d1d7914fe6ea80bf04423aec8908eb8800f081c2a18ea71d7e216c102811f1d5e001c23d83b1831a3b1a003c205023e3abc76482c7040e14940bc811b0d6e1514392868d0a7e37541e48073000e0ec242dc2070a863b247538ebf040a0b1c29281791d8a0f1408f8eaf08e6046c35b85450e4a1a341d8800700e6215e761884ba2ea375241fce391d710ece23d83b290730fa49014825878e119c7624821837e332a0fac0f100fe05e40fa4801858e08123dcc0690da7008c066400d8f723ada005c00b001a)) (q (ReplayFast.packedGroup 6 0x19c0328327068a0d0c1a78db90e221e541cc8a2d0c4d1cd617888fa8e671ccc03480671dee0b3c239902c8e6701943998f7708e6423a178c06700ca1cd41bd82f11c1e21e2399c06900ce019439947378c3618f239ac0bd055221f4063806700ca0d1442c880305362052399cef71f051cc62d190228e4f086c72947238d3a3e1238cc4fb0abe144a38ac055215d1c3630488ce8e0b22b47008cbc8bfb18042fb85fd0c06341c2ab436380c60d8a381cd7919451bee7f086371fd50d5e30e83568de70a3c36385d88ddf037c1eb46d98a1206fc29146d398b63b42367c59720c91b16043880e8c53404c58244238c5215a42114629882e108c2b689fa899b0124314807901821d9c024862900f221ac0248cf3037e081441084cc887f01f40418edc870f10fc1c346c386360c3a359c6111a451ac683a847320e11ab65e4829b141d1a86239847120fd1a7634e847b08e242ca34ed0b508e6430207fc5ff01fd1a2e0c581b0899b06fc26681f08cef26bc14c89ec8c5301240df839903e1186602481f08c2f063427b460d8c1e2d2a218c4bf1d2d0c5e3248ba481d703ac18b405b81aa016c142843123d9116e05f80cb08b5132e265894a8bdf131c5fb45e99a9218922f1c6b11386076c8f8412d80ae04b2113c6d9044d174e23784711f0517466e48aa90b5231fa2e3c1d30d3517160fa855a8b37034c0ce4593828e13622b7c6090b5634122a7c70d0c2d153630485e8822b197c08a454b85361dd22a0c01b1e7d14fe2bf8d9e8a7b3fd4834820f205914de2d18b108a5b16945c644ef8b56091a159c7030565132e265895882fb05f40bd8f8489d731cc56040ff81fe0fda274cb7f0982251226cc3290565133e2b489a689970ca44a04477855e077420444338c322daa058c4c7016104260848cb0885f18a43cc86cd0aea0f3215cc5af0ef903de15c80f684a716a4129442d897634ba04ec321013910ae2148d9a87e30bec0c243d9a3860fc20b9c0d11e1900be01783d8809b05cc02640dd81ba410a210c60b2229103e18e8d26881b0c7c44f44098b4a436a201c60b20f90ff630d8848829705f40a543e98c9610221ecc01b0f1d0eee25f840e876716942cd43b1856e3c521d7c58f254210921d3c0d916290e0e1e9876a84c30364130435d82f63cca1aac35506ba19821bdc5f509dd0dde24a866309ed0dbe24e868b21ed0d9e18280b486af127437d43058b76340a181c61b0e323572177c4c10ce90b9e3a883ec85cb0bec0f142e38b5a175a170c20303a10b7672a812085a7125472a80f3992e03cc23642b1892e323214eccd50c4d093e2dd8ba083c716047b941038b5e417202fcc870b823222021c43b08b5005610781b500be093c021807d0d9e005491986b30cde0b4c14e81e30562130c2d681030f190b5604884c322060962165c5b521ad0a9e0409262851f159c29b428d83ba36fc34941bb8536133a064c1bb01910a2628f8586849b184c125c60724a5092625f87bc848f0774106c60b0d46194c36486ed041908e62d981e10ec61bc4106d0610a2907ee157874483eb0e0c8a641f38cce22ba059c71d0d120eb4059806e83970ca45d941c98176030c0d841938cea178c28940a78b62169c640404d81b2013405340f79b4a2e3c19b80f719ee0bd20c2c4a50c3a18fa0bcc5e3221105ae0ee8a1880a7014c024813e82a316ec139827d06360f6421241158ba61092075cdd1061d001e0038f071dd2091c77d40cf8cb6197c1b740b78b5631ba058c4bb0b4e0fcc2108d2e8007019c001408b8b46406a03ac5c10aca175a038c6f31ed901ae1f0846c807f086c1e8401d98ba191c62484610c1a181c00e87910c3e2d7c58282ad0bde1e4c3b1803f0f021cd40388c6f0b5615a4035851a80e30e641cf8c03184a30bc2ba85ad0bae10342c98c7480d70774510405d8ade146a01fc795003b187c5af85f50d5a43ca007c5bb016900362dd8a56801718042f982ec800f001c82c824b1fdd001e12782491fbd001608a91a31e2d000e0df837c8003334476180011d7e01a40038437000a1b4c001400580ba000475f8071001e3b0476580011d7e10dc003806900ba00148dd8eb70b2e00fc75a81bb001a01ac14087d11baa08540058db50d9e488c8e882390602115c20583fd02920072002c00f1d82020c00280011d7e0174038c5251f1d0016006806b007e3ad414087d11baa08540b5805b0009017676580011d7e01ac1ed87b4801f000475f8381086e001c3dc81791d91003676180011d7e0034765842d049a3b02006c05d1d8e01ac01f8eb5050205ac3e88dd5042a1fb40078ebd00023afc034800d033101760008ebf00d2001c2158ec323c23b02000c001016e1fb402e4001807e3ad476180750fa237540358215050200040b58071078e3b141e1812b1d5e060c3478ec6800300fc75a8ec300ea01ac14087d11baa08540b5800b000e017409082c7000101d6299852b00063b2a02ecec300d600fc75a82810fa2375410a816b000e017429280751d96000c21d808b085e3b1c27684d880eb1f446ea806b007e3ad47578ec3050208540b586ef0862033c1e183c708f63b1476384e922590176035803f1d6a0a043e88dd5042a05ac02d805d1d9614cc21888ef000b001439b405d9d8601ac01f8eb505021f446ea80030a561cc42758ec0807f) (ReplayFast.packedGroup 6 0x18943cc868321dd236648d84c1149d234e359824a91a312f42618c20919f3d5c43984c318552336303867504961c2c2ef86110c26144c5a248c9988a13044bb48c38cb6197413a48bd84d232ea450c6131395226e45084c3113522e61ca8e90916b22d445c8908917712e44b548b98976243245ac4c3097a2802459c61321f520565ac84c1127d132640a84c8915f43ec64048458ed6126c422846c91531a6c6d78b18914f37845cb4899977e0ca45c24895912a13042618b36886310c450184c11211225e44b8a510b4a295244bc5a90b662d8244ac93b097e24f2439cf57130d20863228b6889932084264486f897612fc62b486990d209d2410c0230aea208444a855d1ae614147ea839307461dac43981d31fb621bc44c488181b209e2437cd3b0aee21ba410c8810aea20cc1cf8821112d22060d488a8904322044108bf8912f229c3098575112e15fc2bb886f1e0122a62ba8833073e203c45448ad82024a4a454c575114e29ec2ba8adb0aea15fc30388970ca61bb47b689fc914f15d444c45b58b6a29cc2d38a788b6b16a42da8bee914325fc25d896c913712f460e489985be434a44bc5a30b5e29e244ac6230845224e1168312911f19243228a60911b0de47ca4881897e12e42ba8be890f30e4c43c487d8c8a321243dc76b10e521c643d9068902b0e6440a4033806a00ca16fc81505be0e6426446d98c8a28c2019c03310e113262ba84c885bf20541cc88150a0a187c011855d0db235cc7ea8393073e3e5443c84cd080e0b7a43dc2211cf91b6640a8393102a1b642ae86570a0a187c0118f95040621e628283a310ad1b6640a855d1b3e141402b861f03d645dc36c487787320e7c229404390d6010a439c10925251b6636c8f9490e3008c1c6433b85ee0cec08f827e90df27cc24389f490d3367413c48658182032c0d8486382c63f1a1ecc0f507b1216e0a383ca90b312fc58248578ed61f4216fc01105be0b32428c3791f25213e425846d071e0422425c3a10ed5142e28685ff0a160424236405580aa11b240ac5691029212615a8337180e369216ac5b505a921161c58108907f16b41b1483b83a60bc21b5c5ad06d520562bb8a28901f2054407895c90730a4c6694837981e20ce604882f95b616ac5c689fc905b2dd425f8b728e2b1c5405187f883972094590882503962db2412cb7906522cca17ac9f905e9208625d8bea8d83130412544b78d8212da40dc76b08d9205625e84c317d1203e25d895a9007250c2608b749003200426184c117d520064af84bf12b51ff62d585a318091fe6236846514f90a3627d828c8fcb1f944db471588da11942318d610e291fd626384e28fe336bc3f6c1d30fc11f960f089a08e2b1c541d2475989721d623f1cad115a51f8667882f08faf2b4c25f8ace8d8b133c69e8b108d3b0c8c34e45c58bfe180c2e240db8c22092a055c0db0155006600c86c481ff006407f47d580323382084c01902110fde00c83f686fb00641be47d180322cea283c0190a0d1f3600c904a8f8f00647a7440f8032103a3dcc01911991ed600c8b408f630064633433980320ce23d5c019150d095600c82548f4b0064575444b8032112a3c7c0191f7d1e0600c8fce871b00641c6477d803221423bac01923751db600c8ce4833300640cc40cd8032033201bc019006d1dae00c90f08eab1dc43b644ef8ada13ba3a7c329069d1d162dd8caa8e6b0ca488a422f865208ba399cff909dd1a762dd80a304f515fe3228c0c8ac7162429144a985322682002c0d50009127e018823b1ac10bae28082ea889b424c816853321590fb62d883628573168c7ec4019803212a214ecf2d1be6084479441578c26334a00cc1af003103961088f62817b456c24a836480d3170415c40638ac6018a033c5b922250196862903f0a5642e2012c32919be2f0a00cc803004a21f414d8577003223b403188f4804b039401282fb11f5018e30783ec8033223c012861f003215fc6af401981ca009403282fb10fa006446f87f10aee0a6c3408611114d006643e88030536200c072802500ca0bec43e8019106e07741a6870f004f1d8c37890610d2500660338063017a0aa4013801903e2200c0f7855d10fa200c03285ab171a11344164065900621f414d8067004a187c0348065064e1674300855b0b7e223c6c4857f0aba039417d8157106e20bc41685ab0539055e012806900ca0c9c0138019111e36242bf81f1017a0aa425484a111c607747f28f5d02ae3faa14ec61105390096012888e87db168c2e0829c86c7191c6e940c78d3a3e1a012c0e507da1ccc1ca8399004a1f3444c88d90fea22f4261856d0c8e13bc41940258e66039409880c7017a06c4949860310b20e541cc85f5004a056417f849f0aba02f415480670e6a1c3c3b187451b5a1f1c1b1882f112e1fc46bb84c30c1634fc35547458b5616b444b473590fa1d741a9834f05360c9c19487d71a9a1f82399c1a909510fb617f85811add0d8e43e829b0fe10bc619180a30b7609f2057c0af00dd0396072888f018e02f424d8363021a06c2072c8b510761cd43088065111e12840d483630202019c178827f01ca1ccc03480651ef23df42378f7e81cb1844034806308fa0fb41ca83990aba22ac31385eb055a1e4c422884f0ec60392399c06500ce09fc399885885e321f444782f1018e))) (q (q (ReplayFast.packedGroup 6 0xf360c98f8c869703c402d84e505e7184c26486270f261d8c3ca82f312e230ac61884c103250bce17984c310e50bce30984c90c4e09343ca860706c61e6c3748c412102121c27342db81e2016c4ab8bbd098616b430984c9179e092a078c05b0c26132407886270f261e7437886f705b61fc458842db835203c402d82db0b72184c26486270f3a1bdc3c986ff0f2a0c8c5888cf903a6360c61d85ad0c46181c1b18f2305e50b6e02d8c3b00b6184c26486270f2a181c053836318d103c602d8bc701e206a45ea40f180b6184c26484870c4a1e6c3748ab9177a0e7c02d8bd90b56132430986250f261bc45888cd30526359c17840c9898612ec4a9405b80b60e7c06480f100b6184c26482db0c4e1e4c30381a907320d2c8878931091224b21a5cadd09122b3a16dc2db07321f8a16dc48b1d51032602d839f0992016c07880c905b6184c31387930de21f7c08083990c460bfc46f42db85b60e6416b42db8c26189c3ca87930c8a181c2d3910f06c6093425f897c85af0b5c245848918250b5e5f3848717d5032602d839f05b603c402d81a909061324322834b1e9602d412686130c4e1e4c37887df19f2011415687910df21bfc3228607191a117c66c8af10f160ca426c8bc305ae140c34080ef01910d2e26484830c26189c3c986ff19f2074c2dc879d0dee0c8c6c182ad0f221be43228c8d0f9e0e8c4788cd9085d0cb673c8e830b2e3972189c5a70f650b6606b884704f903c602d84c901e20b640d4839f0c26189c3c986071272443c57442d981e2016c1cf85a30c2613243228adf049507962c48d7281e3016c287861305b61324313879d0dee1e4437c87930de219143118607055a33e43ef81d302020e7c0f2849703524a4c2cc8393080e0e8c16c8d6301e2443c25e87cb0e9e2df43ae88f114fd03c667c81d3055a184c31387910df21e6434187950c0e03c44b983630f8a251c87788f1123d0b662c882ff2135079602d81e511660e7c72b41e585b6132402d839f0a1e188c0b080f111660b640f2864b016a0bce2dc866922250b6616d86130992189c3c9839f0a1e058407888b30ca21e6434186ff0c8a0b6405a82f308ba229a179d0ef14b50b66264839f0a1e058407888b30c4616e466c86691a0507965bd84bf170d03c667c86130c4e1e4c37887df008a0ab43c886f90dfe224c19484d906261a0416c80f1036e07941a5810680b7016c17981a9065a184c2648645085e226c1ca8833091225dc25e8c3e865b13244b642f38c26132431387930ec6191466e8909072a168c179824a80b70f3402d81a90c26044e47390fa80b7184c16d84c90c4e1e7437b8645065a3c7412683cd0eb2232402d875d1485016e45c88330c26189c3ce86f70f221be43cc86830d9a1e4c37882ad19f21f7c089804521aa016c3ae8a9c8eb30f3416d832d099202d446e882b14bd0f362648874865b132443a832d15fe2bbc3ac8af8865b0b6c19685a321a90cb616d84c910ea191448d8943072a20cc2d186130c4e1e4c37887df19f2011415687910df21e6434186cd1ac62324089805b130a12f462a405b92be1f247b583cd0bae016c1e84113865a044c16c491b8c26189c3c986f10f3a1bdc32287f10b4638746b145998fbe1664547490992122fcc62249098912302243ac6131da50b6e43a82db09920e6430986270f2624241cf891b09122b144a889011769246e30986270f2a1e4c30385a31236248c88784bd176d248e4a7836312a5246e2d186452029237e37788de92132b0c4a68901073e2e9a46fc49708da04fc23281a3024121d616d84c910ea184c66e8bc5175e237c24490fa90eb184c26486270f260e5466e8ac912aa24045dd47ef8c8a246a3dbc5a30d551a96322842f8b46092a16dc1a905b500e601c86a485b7184c26482db165a1edc49142db85b60e7c32286130b463bcc78042db8992184c3f78833099225b42d184c90c2618943c986f1159236bc3ef8045055a21d45e287910df21e6434186d50d9a24241e8842f0bae176c08d821b00b61a1c08991c71a960b6a3f7c7ef0f6f1d8c3a48853072a0e645dd8bd3178a1edc5e648d38c8a234a4b6c61319b923c63b58603121a08ec0fb8d0d0d8500966d784c9004a1a047b688f0804b26b401289de902b16ac51242ef83ba36ba09ac62b0f2a191430382ef1fb2205409a89cd12be241209ac4fd0b4a077409a46818c2636bc340820f20a9082601a820892d30a5c53247b18f6200324afc4c11fb123664cf855503b628da44bc4c90c0e225c355881511b24084177495b8122104a4accaa115722a1247ccdb111f1252e25e84bb12e5229e05a88a71545250e2648e9109ca093249fc9330d5524ee25f824c85df249c1778aba923716a486b490d8ed608ec6a848bb917625a2484c2eb17892406305910e91f7182c77344338c2210ca0bcc5dd02f11d6624387588c1b168c30647198b561c6221fc07f087d06563228b9c832718240c94169898205a207cc19501f10c0e2be830282f319340bc40758b4601d225ac4bb09691f6e32487da8f9b3f243e642eb8c2a0baa47cc025173123d62648b6120422952479c5ab0b462d82478c32914c123b63b1885291d717d42e242f385e6214c70e48e9967e130c4a048e7931e12f463048e38cfa299a470d10d097212f44c448df92aa12f45e648dd8c26) (ReplayFast.packedGroup 6 0x1e4c3038363221e2fec2448c408b2f43242cb86aa8eb316b42d7875914e520de41b848b15a121762e581cb07561cb241dc0d7108e09ca41bcaed09122b4a208c4c30821062609f8189024120ce67b92a485eb0bd46a64831840636dc526811f068513a662c84e88cef16bc2d68a5a8c03180433b48158b462052409c8130c091f66044808501761f62415c39519fe1daa409c1d10ed51fc61af8e4f041e39aa300c29b0c011fb62b68aa88e9b13f43a5874d0e161b6c6d38dcd0b3d1f8e02788bc8f931f2465b462f87e618ba300c29714dd03fe30080fe8eab1844450462f8c5e1d5414747e1853619e23e5c95f1e0212fc48e47c9897212fc50047c5853226723e1c5af0b5a268a054ca7d015241123e0c25508491ebe2d187c28f17122424588a48b27177c2c940a980a202a23acc48b15011d3e11e81908e6f0c3c1a28191861e06448a845bd883a16f2393c46d0bea20c2367c18901e51a0643289f6815329f405480bf22e117be294852720690ca65cb8bd706522d7a288c51118e116d688382748b33198c31e4597897a130460d45938c12354a2c8d2ab18c1151e2e08c7c8a2331942638c4e865b0cb433f42cf9ef64234167902a8a0710e422b44e181222c1a26ccdef041e37c2185c30b2141135e332873688bb11746ba8e41042a3faa22ed01f0e4e3f4a168c88b1106217440987c105a2221a196c45d042a0cb222ed0510d9e41ba217ce071c4238ec71e84e11c850fb65fe85ef18050f3601e803b00010d2e7318eab0b2e3a7a195d0e920be165c86e430b9cf60f1c8484307982212f44b342f390de307c25c8c2885af0b5c177c4bf1ce90b5e32882d71176257c25e8c1a85b70b6c26184bb123d0b6e48e84bd14fd0ae615c84c30976251a15ccb7d097a2512116c6111dde12f425d8966819303245db84bd129d04d649c84bd15f90176308848716dd00e62d68b3c804b009401c8b6880b706a40128039169200e4012805b167a2d7459284c90c22121c31287930f321d8c34181350ca20e54598839f0bb643bc5b0829314aa20ec02e4135804a00e402d8b3d073e009401c8b5d090e132430886250f3a1bdc02d8b3d11e6009401c8b25162223d43f6840280b7009401c8b5d164a2d242d6848713a500e602d8025007206a41cf88e90269077e6b981e70476151c0e8413589921acc352405b80b600945b1405b8d66228a01cc039073e016a01cc05b004a0bbc09a82b9004a1914264862b0f261e5444b80b503be058401c82da83bf194425c8b5109ae34f201cc6ff0de223b455e8a51163234c418581df045a03bc1838107065600e209ac2b900b60094264813505df0e5459541358ca204d4177862b0f3a1bdc32882f319ba2d42179c6110fc21ebc5a281d3134d0bbe315879305b71d8c4298b228573009402d82db05720e5c59542db804a191426482db05de2d642d28b4304950bbe24388d30b4a2d1216dc0250c8a13244798fd880b70094078805a85731324128c6450571016e264802500b619141cc8b2b0571016e012805b01e32cd45a7405b804a016c32284c91199016e2d285a71671009616d839f00b6132407886130c4e1e5401286070352234422e40f181e20e7c16d40f181e23d2c2648f8104990096128805b01e22c4430984c90c4e1e4c378879d0dee1e4437c86ff004a29b47b689ea84a3016c07882db016a09441cf88ce84a3016c07882db1622184c26486270f261c243788daf016a0bbc3cd86e905e60d2c12884c911610d2e550839f073216d4245895885e7184c02d84c90c4e1e4c3788b1101e20b6c3cd86e9049a0bcc7b6864714290bce550839f150a0e6421742ef94da2f544ab84c1073e2ef4667895a85b70b6c26480f100b62c4467c82ef05e60d2c4c58f8d18be12f478e88cc86970ab426486131156040431387930c0e40844929293152e43ac22f84bd0f16144446642f38dd60bca177c05b01e20b6c58882f30992184c313879d0dee0bbc05a834b0eba2a9a1a5c6130992189c3cd86e920422a8449284c1072a2fd427342f38c26132431387930de21bfc3c886f90f3a1bdc01242ef80b603c458882db15060bbc05a82f285df2a0c2648cf90c26189c3ce86f70f261bfc37888f909922a84542888f12750b6e02d8bd900b603c453684c920422c420b2c089010a344a078c2db073e016c07882db0696184c26486270f221be43c986ff0ec62c4415688ab02021e5467c81d30c46181c1ca82ef07da4a4c22f83a10a061e2c2c8883702ca0f342888c4b173212244154165897a059426c8b908b23180c18d8ca511e10fb630984c90c4e1e6c3748f1f07da16ac636890909cd0fb630984c90c4e1e6c374824d0afe343c1f684e718d90fb626486130327189c3c987630f2a064a177c4c90c26189c3c986f113160bbc489434b96222f6430984c90c4e1e4c37882ef13d50b6e1a5861305b6132431387930de2016c58887df020233e40e982ad01e21e4437c86ff0f2a181c94983ed074611744688503049a34242d688f11842164c5c045038c8e336c45f88f088bb25c441f898087db184c26486270f261d8c3ca860707da234427283cd89920f3446643ed92e2262c1f689808697132402d86130c4e0d2c1cc879b0dd203c422e897118560b5c26084e688bb132402d86130c4e0d2c1cc879b0dd231d4217cbf51571)) (q (ReplayFast.packedGroup 6 0x1c2dc831f04ea09f407880890a0a0b2a04ecfaf013a300a003c009003a06bc31180cf2336001c0d086ef04a1001e31184c90b921624056800709a23d345588a99065506863c582d0819f068417b864b056a3694067867d1989053611a80371faa081c2c4410b8b720a841eb827b007216240e7401d834e007207bc20710f1007600e800901ee042c1508b1507ae00e62dc831f04f60224282861f07460e4c15b87a50fd63d3407a80388217002408580f7803a0024311814d0b720c7c1508589162a0e8c7ea8d7304f617cc121808901ee141a0a6c009035e13247a58e57029a2e3c6d2823d077a00c419d815884ff27e413f401d834e0072128c5051e9a0fa443c919b040d0076004801d0a0a09442dc831f04ea09f441482cb962a01441c982b70fd6187c060886b229a156a15bc64b0476215a128c009003a042e264810b19b606bc7a58e571fb1081e15b82e08217187c15a8337171e36941de87050b3900760d380090c460074078c5b9063e09d4078810a803b06bc3118f4b003a002426480cf1cae05320ffc5230bf219820abcf4d002103c607885f30b123f520a6ccdb1dd62dba067c319066e1aa406785f30ac5042e2c48d73048503c65c7823b066e0ad410382f4813b1224624403986aa0da4176401d85ee0026004801d0352208401c84c90c0e03c4355879307320272048c5b90642192c04840ab897e328a04ecb2b0c550246889814d07260e8c3da823b04ea0d543e6401d803a024430984c90c0e189c3c987c907221b64355406d8b46055a02dc2cb097e12e453f401d812200741cc88830c263e0404e401d8122002402d832100da184c26486250f261c2420685b91f02007405583d1013b309469b401d801201b402d8091099210342dc8f4d0c2618943c886f9013a094431182ad02160bbc2dc805b013a0e641eb83210c4609d43f581ef08ba1624233801d03fd042e033814d0b7202741cc83930746114c3c788f1021614742c486050a7614e40ef8d5b0672103a085c14d0f1e3f546b9850702161eaa206c6130c4a1e543e186071e9602d444782cb081a29fc25c8d36881b12fc69b43d18b4630ea055c5ad097e02aa177c293185e16b427842cb95260d8c54042518bf200447ea8327108641541669255251a11e211ac5b90a12141c04f840c82af16b45c0406d8992184c0488ae910b201b2048c1a9001101b63528b108073168c01c40098732002201fc2511621002644380091656002444384c90c0e184c3138793007e220c036848b0afe2004355406d8992184c31387930c0e165c4b5403f80da221c2d682ef0992184c31387930e1216e41658024801301b42dc8025063e0e8c2da8d81110e114c04884c90c561e64366803f00122ca40ab85a31679002601f84c90c561e64366806d0b72009418f83a30b6a36044438453046a0244004841302af0f44278821b042a3f42004c0090b462fba004c4c90c561e4c3788daf0f321b342dc845307a2002410d821120560da480e403f899218ac3c9870900da16e4012831f110e00fc44a8156807f16b411a8887007e104e2bf88011ed100fe11a84c90c561e4c2d687990d9a1bc404886131b5e00fc669423581220094036831f110e24cc11a8ab715762ad487a848b0f261c242dc84c902af16b40ab4235910e20dc44382350992184c313879b0dd224cc27342cb863e02ae41c80aa846b13243098627110e24cc0368025063e2b843c987090b721324165815789e20a4c055c27d011a104a048c0ab02ae221c2648235091618ac23a879b0122272211ac4310afe27c42d6823488eb132430986270f361ba4055888702ae10c42734157910e132448789cd1406184c31387931202287a055c887099211d44de89b90c561e6c048c6e9157101b644385d70e060a4c264860700da122c2bf880101221ef45944091891620042bf8759049901b6443845300da175c38180ab052613240ab864f149e2cdc49e81d901223b92327c6130c4e1e4c3788f6d20f6225a0abc2cb02ae2aea2ebc4c9110e3d2c3aa806d0bae114c32787ca8eab13242eb806d110e16bc3aa47c38c2635a47b645d7910e175a3aac62b22ca1f0a381c06d110e13243aa8f4b0e061f2c40c8897912e122c2bf8801049a292a44bc921149e2a04261824d0c8e2a4a40cc88708a60a5c0ec8fe88f97114c31587930de21f0c40c8dbd0f963f6240cc921149e2a042618dbd1ed11c0e22984c90c0e24cc2eb8703052e28e42458a408eab221c229806d0992120c31587930de21d547a587c30c9f2064241862b0f261bc43e187990d06176c44b864f0f97225430987ca912f120c7ec84031b1e086c09e8cb29033221c55147c383b23db444a84028eab120c2ebc4c9147624cc3d48fd8859716b4570406d80da221c3e184530862132411a86470afe36f42458a10846b3f6412689cd0916271a036c4c9110e120c44b8755027a132431587990d061e4c3e18453086200941a486230c0e22842c48525059620642018fd921f601142eb8cb30bb6035403682350d0e35948e38d811a96353a450c4c90f86114c2188dc51fb10b2e4de87a90595225e3e188968597266448182cb1371225e22984311b1e3f62449cff51cfa086c834488b852e270a443c1af0049220e2d185ad17de122c6154875860e1224407487392ba12244ba486f8f2a) (q (ReplayFast.packedGroup 6 0x148e0fd8b708a3b148c28e8f1b078e3c42291cfc3078e3f1228ec523078e3e2c28e8f3a8a473e447a1851d87521d6c34f450998960f2c61f45078976133c1238a30899f0fcc3a690fc896f12dc0ee89ee896f1b745f144a9853612a2257c9e9052e29a2254ce371fca0f1c7f5449b9b0e12a41a941c98186031624e84630bea17fc1cc857d1f2a119430185fb0c72196c00186fc8187180c2fd85f5018a030c1cc81f50fd1030e06280c3017617ec2fa81c9057a198c24a863d0b9a23ac17d87c68393006c01681c90f9e197c32e869510561502243c0df108508666ec8ddf041e376a0fecadb0d362de20dacad9036a088410c9018836b39a410b8e4c802b06d400a820f03f908fe11f8555159207645344481895609f223fd07520720854745427b8cba196c15292a30eea09ea23cc57d1fa902a62368465015108d611a87e488eb16446264467915a1e32223c05703e1104e2bc85da881b182c6d443ff83c20abc57943ef8eca332a1b4c1d305d90d7e3508f7508de3dc2072c0e506be0da410787f108e638221b4ce3b08e6381a1afc35f043608546c240e586d211cc7ae80e51c190fa63588f6e818f174c06343dd84d60a921e8c3d1134a0a644f143d1853625a21e7c0350a1a17341fe43918c960d0400883ef07ba217433943859a2e35321bec74f02b23bfa1b4c7f11fc90d8e30e8598800b0e7c0024171888e05c21aac57d0c750cee14d82991351079611d81e4867312648b441098726042219bc3a30ed50cae44088688643191c3fa4319872621ea17ac61d05510bbe261839518650bb61cf800684ff159413f42eb89a2182c3148dca85c3182c4df42d7945a16147f742d5854a108c2c58fee80170cdc005861f10910b461ca8c228553198c87c423583ba076c51c420383ba355208fc357093a187431f85870a16197432a865b0d7e3b8c301846508c608d408f82d1003e080c3b282ed06860adc3cb81a505520e72168c4650c061dac1be805105974a7c13e42c182de09e2150c2b5066e422a13fc7310d8e0baa12ec609195d09462d98f5a847f143c46c42358dde04fa116c23b1a69081e24d810d0ff107fe012814d834e05320f9c8530459008601a802082b742dc299903c829b00942b4814d0b4a064c66e86131dde12f44a0414d829a08b42dd899502b607cc63a85ab098207fa0adcf411746056c63a86270982081a0adc85502b6051c634422d8a1e2c4478e9021171a26b20a6c50f0ad205341168235045a2adc309805d03a6189c3c987631b4e2c4211ac571137108b602e81d30b62133c65a85b100ba074c06784c31271064e30381930bbe177468d42078ade1e4a0ffc6b3032507962868206839f0c8c38a41a1897a12da0bcc1790e6503de2438a3c81eb0ab415789c4814f0a5c16a405d899203d400380f700ba029c504852d1875029e0538b8d144228c425f854c80bb30d47c68c6f1c3a029c02e40f7835203dc07a814d8b562e3450489171462130c2a640f7800e28a40d48007186a029c7c6889b19ce34da02ec05d189903d60038b0b01e3270c58888610ae23372067c1790b26092a064c2970bb5016e4088d94801326c45148db11385001e3118007000a016c28285b90a7e3f54004832305b206a42298669033e019a004c009000e001402d850507460e4c3ec85b90a7e0324067809d000e0024002805b0fb20324264850507460e4c7c085b91e9a14fc7ea861f08a60b5c7ec85ad01e2196443c87d1040e080c233825d029a0f5c22e85a3140903c63ec861f05b216d43f580f5162a067c07840f58fd61f6430f827d055203d4078c0c110d617143e840cf8fb21e9430f887b040e080c94f83a7047e1f4441888cb07fd032628283930746192c15b80f680b70e642648f4b00b603c4064809d035221d411680cf0c4d032630386750496457c2f08611141e2a447cb8af480b713240048007000a14147a580c919b63f6431587930de21e5415283a30726016c24b81a11b2604dc25741a1892e466c1038857010a2e240d482da819313240038f4b0c561e643418f811fb21bac064414d818221ac2e2410b85361f12002c3990009016e3038fd919b22b7c02d8b010f9100163118007000a0534334810b0b720c8c2c481fe8217188c0a680070992001477586270f26042c66d86071e963094355410b821602d20a6c1a90009042e01783a3072607943da40f18c8a1d4a067c6070f2a21bc1b18872800b0e6400240c981920b6a002c00501e21324775810b019e191443a824a82173bac31387990daa1e4c30387530c8a443c125880f12f60bac4c940f1873216b42d180cf982e12245f7400587320012064d0ef01910016264862b0f321b540028c3b183230dc1758bf0800b0024264862b0f261e6434182c70c0e16b4002910f2046264a002c5ad1dd618ac3c8873b0f321a0c36687930de22c446288995190a303406783ab09860b042f283cf090211fc20185db03060012067c7b3132902463228c508113168c2d68c168073118447d401d86be1fc471d400b971e369467b827e800f0e6400e84830012188c003800b0642022404883a30726042c042825f0f5600c40a6400b800e002431180890b720c7c1508b1507ae00e408585cf0b120cdc7ea82f70015022600e809d000e199c00e848319f60e142ca87d509ed001e0d380090c46) (ReplayFast.packedGroup 6 0xf1c239806f022e1a1a129c05104ee0db2066c0870542033421d903305220a2c129902484ab03747764173880240aa091d02b025e409c235902d22ea392c1e3902b22ea392c08680dd1dda04bc81381730d1a1ae4235902d009a137424681231ec904be787902a822f1c6c8f183ad0026045a026d02b025e0a84026843508b1013612a83e51c9604bc1508383204e11ac8169029009a40bc21c8458809b11bc197804d1dd90956229812f825e0952197c3c7057904be235902d083e10547769029025e048c7258f6505d70f1c23982bda08e05ca150c0e720550956787902684a70c34805423582ee08a45a942218c3a23020fdc5530aae11142e641f583da0a947f741cf8f0e1bdc91d41cb8c3618e20cac5a3032907262dc83970392107c06b819e839319640e483f9238107260e483d90021072620a819e82e316b43f9416d8c1619242d6837e801b112c006415199ee38020a7c5a30b5a2fba09fc0e508b9031e0638722823f047c4e0410f821e1daa08fc11f16123c4c523411f944e2c2455441158992176a081c61b1f5903e63298dcf049503d630e82f9054245a2075c61b06a9030e282857d0c3645f47ca400f852e003a04cc64b10f102562648cf88087077408186e722be1c2c7cb85eb0d25003e0ec825307722c02004c49d001e03ac0e480c300121a542c0839503c6196c32e83f1026e1fe41cd929f108a395c02182cb03820caa021ccdb09a22a0c02186090ca61bb404a862909de2c0c07a837f047e0afa04ac6090d461b240f68341012a19ec58181db101a390c1108fec812b07b47fe837f047d002607584d108ca003c6b0849d0392030c23186030bfe17ec2fa8009039e21940fa89f7119602541bb8129013211d436590be813321944fb929f19b602640e982731b023e541fe855d0b7e054472b86090b56347204cc86513ee336c26880990c520fb42b585ab041a07ec4a44099919642fc0e584cb0652172c2428f2510c63c6a04ac2fb023d002607584d1001e07240f680950682010c004823503960fb47fe400983921274075800f012a010c1bb813703da134423185ff0bea00243bc89f70876154478e855d0bc6146c3b480990dda18a46d7869b163d02668048e43078e400a021c341054a134423a86cb04a241da004c09506ee04dc0e481ed093a0a9407584d1001e1494004865f00860ebc0a785e304a900260948137068207b415284d108ca358424e86030bf617d43fc886503ea11542ae8633008619843dd84192336002404c40958392003c075849d0186180c2fd85f505f60d5c41880f90cba213c37787f908a621940fa830a801f03ac24e81c90186119430185ff0bf617d400782fb06ae078c32e86ef023e025409f40f983da0a9426883ed20d63fdc11a8250812b1aa405a80f910ca0f3c1be400f893a030c2328603001e045418d83850282061c0ac81610f721cdc11d884f02da324c04a416d8bfe17d41db85810aa1025624e81c909ca17d407584630bfe117c37783a50eca015c102816d1e16091404a82bd0cf205c215ec4d107da39c41978f04812b02544fe8f8105362e9c5618507175502560b8809505361f242a68a1e812b18247c08095090a1ab204ac45d0f9202520b8c171057a121422e89ee857b2ed45e084b7158905c65dc8bd5099e2f2a0b6c45309a211d4604908502e20af4514845d053612145e94115801e03ac23186030bfe02d443283fd077a1cdc32e869513ee045407581c90dde010e22982a509a2010c0b6825588ea4214128c33b095d05b6541860902da18a42b5825103ba146c82b876903763bca128c56b0c521b643e48251153105b60f682a515061344842816d0db21f2480384e30da505b6752821b200d010e22981ed09a20fb46048235200d003e06181c901d6180c2fd85f500860954007816c84ab118c30186950cba0e6c3b59269068a238c53387cd093e02d20b6c12118122fc41f6857f0b6230942718c02824318243058ad480870724075849d008604840b686090c160bac2428aee80870f0c30185fb0bea003e2279269008621ac212800f036105b61e18377026e118c7c980eb093a0724292845f08a611542ae854322460fbc0b6814f024212142df926910d606c418e80b502ee09cc0a0822904aa0af62848c1482430f0c1bb81c9093a118c7c980eb08a604dc22a83ef224616fc30182bd06360e1413981410452048423a8c2718aa12d4636412183921274075846307863e4c2298377057a04dc22a912307de09cc114855d0b7e04841d98c4686ef127423286ef03110af609b81ed0da6053a090c49d01d60f0c22984631f2616fc0e4852508ca49a44358121036202d41d2804b00ae062422a91230aba150c139816d045203941d98a1e84ab0ecc58881dd141905c6304860b15f22bfc5888ae301622bba0b6c14f1b7a420c78d90491b7600520a7ce3f200902660f6851d085e026451a899a81d7030c0e4814f0bea1274331863d22b6121c0d184651caa04a42ae82bd0c0617fc2fd816d22de05c46498d190006360413980eb04aa2da452c8b63157e0ffc58f425584e63c74004c009047e178c1bb400984aa00243b4851b06ef0cec36583e91899002637b86ed093612a40044255959a148c5ee414f8bea12740d18e55057a17fc1bb8f0f04aa213c0a7843b1be9095615e82550ec9))))) (q (q (q (ReplayFast.packedGroup 6 0x1347fb82111cfd0356332863d0be20c7c87f864109ae06bc2688f4d0b0e17241f180d484bf0a5c270425989ae2c3204ec20b002d026e332863d02020d92048c60905c1022604e84c90136024412f82ed03a60e7c044825884bf02742648c510a9a313204dc09d04be3e0404d425f8912097c13bc7fd029f0e7c0a7425f872a0e64272425981f22bd212ac1d91511094e17b800a813b02740d4825504a6184412c88a31329096625e8c690c22228a129c25504a6096425e8eef1145096612a89311ff2242a12ac25504b225d44bb84bb073e0c1a12cc4c3097a30441cf8c3e84ab122412a880f0732226a12ac39f11cd094e4bc84bd1881090632889a6813b02741ca8c24847b0a6c4aa4239853a136410d82151e4d083e0228e27041e388a11ac21b1fe108ae4428e7a844f1a6c5cb40d39426034c6f3402b806200ac42742238c3645aa106c29b0b5619e2100c6090e8d07ae16f862683bf132431340738b46159c03941db8b5615ac72241d781861bf20eac76303ba365a0e5c61d22b506e62be915a836f196c16541678576059a019c033004106762828478833308c415b418387ce0b620c0c3e7107505ce2d78c6282cf14340ef40f98c0e03e2061c3930185043e08781768273169c696412f825e16cc0f0829904b2182c09c82c502ce446209cc6f106a104be19987130eb904ae64987a0824f0a5c0ec82271f2d048e2d5856d03ba0b0c28d411f8ace41b208cc5ad0825045e79b86371e85044673386371ce504162be81ca81ef16ac3048674803700b400d882903d503be51a89b3133607844e740e98bc628a455581d91615036e17480fa81ab0f5422440cf8646028c11a869c819b1aec5b340c99d06085483740b39db23a0a057c5ab1c8901c630580708137132406d40738b820a6c379406187aa45e2021c09b015e010c0308073204202cc2d580c90bbe340428a40c98b56334a059c299052e26d2057c09b00e616ac0218061015e032405984f10b562e3407b8a40816716ac05940c98086018403985ab013641340d48919147e12f406740b38536269c51b40af934e266204dc5e300e5021e4dd81db147901ce0218073009e162a039c061054a094402181ed1fde08fc1a987110f2a189c30887130d0643bc54440618086108c027c1ed072a0172021c043009e1fb44d7404f854a18040f6811f05aa010c69585d1009e0184168404f9a2a194c02786f70eb90186043856d00c206a448a4061897a285a021c2a503da180408f82d505ae174468a8061013618041528073156618041528fe105fe010c56582391069010e51984a11fd6137416383c30a4a02bc25e84930e86465c57d823900861b5c1008222815f3d7c0d48936813718040f6811f054a0b5403085d11a2a01cc043c2ef03522632039cd2b1945018615281ed0c02047c16a8d2b0ba2345416886a300c21a0c55480c9144d018615281ed0c02047c69585d11a2a1a8c106804f0d0643bc523404f93da2b2c2778bda808b38847cc82151f3900f63e88d06802f04bc00b8127002e409c725803d078e04ac816403d82463cbc01e902b010e058402281732052409c1b980610106351c15e87dd01663bb439286a702de1a447d18073161e03bc06a866f020a405c0ea836d1f9a013c13b4087a056011400b81732052409c0938e4b025640b41978254808b409c022902d08de094a022c12b002f409c7b28017008a11cc09c902c808b005c08b81231e5e3d9407681732052409c1b9842900c2020c07487dd010e1abc8e8923308560fec022902f095a3e8c057816102de3bb4020809b0cde09140d9822b047a402a057c1870306048c79780ed02e640a42148083235e04e481683c5205640c442380dd019a405c2cd8eec808b409c0b9902906e610a47b2811701d20ed48a9902702e640a41b984291eca045c07483b5010e1abc8e883fb0a0210ac35a81110fba0f0c00b81231e5e03b403080830542350c6a290330cfe170c297858d037a3f34022866f037202bc14f8fa2815f01840b990290106048c79780ed06e6011433781b3031a3cf48128181015e046423e902a8233048c79780450d4e48cc0b0816f020a3bb40eb809a815f0d241988301034e46ba043c1732052409c7b2811701d21f741e183730852005c0918f2f01da018404182a1023209041ae8dfd058e40bc7d19025037a3f34022808707f61cac33881b71636402a043c2a1010e06640b980ae81d3048c79780ed02e640a41b9842905421c7439091d10a8a0fec08c824106ba37f4163902f1f4640940438199015f2c6c33f40179eca409c0b9902902463cbc725803d0516005c05787dc802f0a2c0918f2f1c9600f408b8f6501da05cc814902706e610a40308083078640ac1e383c9205a40c407490330d1e40bc0c18241002e1abc35b81b323a21c941fd83b50cfe170c0ce80d501a2405c776825f04790a2e7b2902708f6094e817911b205502be39087250a8a1a440578ba8822f3d94815840b204e0a8408b8eed04a6392c1f28503205e060c1298e4b027240b423983e502463cbc0b99029085201841508ba90d6e47cc39287dd078a40c4423901708ae1dec21d903284a705cc814828b05d640b208bcf652056102c0b99029204e10a40918f2f1a8e03740b78fa302f6094c80b91751c9600f406a8117205a0a2e1f087f6822f) (ReplayFast.packedGroup 6 0x21e432181c900fe1e4c378869b057201b416f80f880370e641168323073e0bb40f3803f00fe1e4c37881d30d361e6434182df00da006c43c82432386035c29083c0848701fc3cc868305be30e200dc01b05260452116c39f011200fc03f87930de20bb40e9869b0cee100c0d48cd8826b0ae4106403f87320e7c01f8af515b62ba456689c3091216b486a403f826a022401f4135845a06ac09a403f85be00fa116cb05073e20dc03f879b0dd218a456f84de815f01fc3c986070d56191c057407f85be01fa108c27116a9083607c85dd0bce4902006c00d0e0d07ae2908ff283c3492c538829b1361076e0ee89fc83431a140084109866e042423641578392055a0bcc46104b905de0ec825e82d708442074005943200145fe839918c22bf40578b57055a07742b6840918d102be0578c6b000a2ff40b5833917a105ae57e817718ca05ac63084fb143215b42d58693053634020bbc00517fa02bc1728c6a815f2bf40578577143102be0578c6102d700141cc8bfc815f05ac0bc8a18800b02bc50c817718d615ec31587930ec600146308afd03ba369c6344005943205dc635857b015e18ac3c986f1000a06840e98daf15f906860bb82ed18d500160bb8c6b0342001450c817718d615ec057862b0f261bc457e81d30d362e4c0d08c6516ae002c5e8829b03b5002e17b81a70015076e0bb8c6b015e183c67541a196ae187c0bb8c6b03b6068417641db97a228640bb8c6b0af602bc31581bb0f3906860e98a1902ee31ac2bd80af0c561e4c37882f715fa1a6c5c981a7109105de24e81a1143201345e8829b02ee198c0828c6115fa07740ed4177943201345e881a10af20a6c05783c318ba025c4c181e103d635f484490830afa18cc2298c61068e05da0f5c1a1143215e40268bd1015e1eb4870820d0afa31820f0d0690f5a4282088c1111cdd077e18e8cfc8343310c632827f18d102be0578c6b0912310a057c483143206846308573009a2f440578afc83432864241804d17a206845ab8c43090a3174331810518ca01cc63441a19caa31742428c42815f0a6c0ee80ae82ef2bf41a48a9b03c215ac4f280ae828b0e041c4855a819f0a2430c40838ada3022040c61d215101ee08080ce801b05143c9817711ee0034264807b0ee61e5403f407b801a01ec1a48025010602042d188e50b3e177c2f581eb0f261bc441e8369057d01f632287b680f7003403d81df001a184445b407b90fe01ec0d08793063e00340a68709010601f4472822d0cce23541dd839f113908b6121884c834300340a68793045a23942d1800d06d21bc437282570342202a12bc07d0102095a116c00d029a1e4c372807d0102236c40e85af06d2095a0d0cdaf101101ee43f879300f605de2d58771163a00345888b8d0ff501ee3c988e511ee1dc437f86f1001a01ec04180810b4618342cf88ef0bd620f440286e11f2e21b4411864b056a2e3c11d8173866e33120a2c00d099201fe044862a801b00343e9807f010601f446381a108c222da006c8fd051a06a400680b5001a01f4040887f104621b40b9883c801b0a7c00684d1010601f40bb8f18801b003403e829f010213440bb8ef8801b00340a284d1053e01fc03e8edf02ef22dc46a84c7118d003614f829d02ee4b840064177853e0c8c116817700fe01f40988eda845b0a7c116830d05420d12116c22d02aa0a7c14e832306ce0adc3d88057036d0ade20a800d873e01ec21f8153001a23dc44888e50b462c7427e856b19510a8603e808105f63bc214fc0a3053b235444e807f010601f446388b707762d9434c4145991e0512121c43d172a192c12192f282e71b84380833302e50a4624a804c851b23f4145c49d0099010e287862300850056299801485134b1c13e4255806e1e3c7fd4211845a02d2093c7af073e3682025c04b1035048e2198c5281ab0f543c4405b80b636c2043c0d5010e2bba06ac1dd04a9026e8bc8454809b0bf404d9169157e013404d89c303f245a426b809c8137013433286410aba135c8b481270136160c0918a290e321d8c3bf8395141203f4171409b8136199431e85f506e1026e0d78127055a013404d81a7051206bc33284d722f2049c156809b0c7a17c418580d504223d644708cdb11121e32144c57f12ca300c260878d0e1a09ae2d68c0904b30e7c5f84211883a114a015c02b0611049e0d7804d0cca45a45a68641024e160c59983ab13aa135c8bc85210c7a17c45af84852002432c0ec80d514b1049e8b48b63009a45a404d828d13a9048e0fc809c809b013412c809b0cca19042ae84d722d2049c2c183e303da08445528a5313560ab4091421184d627441088a2284d707647f94127809a06bc12c86650c82157426b916922f2161c290826b16b628745ff8127153d09ae332864109ae161c144866509ae45e402682590c16026c320855d0c7a17c48b4828b0afe29dc59989fd0b5e0ab414b878d015609aa145c6650c82148402682590aba135c8b4828b090a28bc55681d91fe90a2e5a38a0b1516049e15681d9024e3fc41e38ff484d71304888839f12dd084615681e11e0503563a28452809b199418f863d0be2213426b8a2f0cca190426b85870736172406a863d0be20c7c87f840510fa121c8b4820b035e15742fa846d1956134428882f3009a074c0f881c104d60cb48a38c78809b)) (q (ReplayFast.packedGroup 6 0x72a0a7c1ff00f701fc3c982df11d900e601c8cdb029d00e607881ff00fe1e4c37881d90d36077437f804300f600143c884bd03b600e40ff807f0f2603c437f86f1008601ec4bd41db800a12f427e891283b303c40ed81dd008607fc16f807f0f26076466d81e713be16940ef41e7800a12f448341df841a07fa0edc1ff05be03c40448cdb048224420ecc5bb0646028c0ec8a7d0062227c0e9907883b31d8c0808da310a607744ef41d78b76106c6bd8516829b342c3ec40438086053403f87930ec60b7c0f940398c2200e20e7c00508ea10b20e5c3a10f6906762dc831b056a079c11d8fbb171e20ca090c231056a192c090405988c2185402c40c3846e37e204cc57d033a35cc04c80c280f71a6c94081d300f501961a080650b960ca439684c71ae106ee2068ae501dd06e61d784371f650656047839f0112065404781770a42221c2648453027643820cac08f02ee148444384c908a642920bbc2ed011f00940a68623011e05dc2118b6301d233e2047c1a7029a003c047848b16c6263c30984c1115d023e047814d18dd023e333831f02ee05342648b63055a184c67c88ab03a60404047805c82ef053458541198232003a0b9c565001d052e0ee814a82b7130c097c4c902b504860bf817281eb0c6c42640a783d2079c2dc88550e3e0c62047d1012525020e3ed8b9680d3170464040278a8e31e2007c0691816009c007808f03ae023c56d802713fa029c331800f0afe30245998495009a2ecc2a5882501062e844b2812f14f5009e01380a705ea023a013c0691816023c17c89fd15b603d46048bb303ba04842ae85ab0536009c41a4121811e072c05340f5811e029c30e81b8814f2b6c03480a7011e04841458bb0814f029c04780f50caa0d5a07ac0a7011e03d46c5817681eb03d40bbc121176503d6601808f13fa15740bb8c09014e003c2bf866501ea444427784c1100611dc4b14177811e05dc053412180d2302c053808f024205de2be849d0101048609089fd1812052e2d5829b004e15b441a4121801e023c0e986fd0241029e56d8b33055a300c2bf8277014e207c25c8004814f2b6c13b80a70243076c60440a796660ab460180a7001e023c2bf86fd03a6207c25f8258814f302c034cadb181a168c0348b33014e15fc65386d5051e27f2034cc0d0a0201a40538525001e023c2bf8adb0c1627f426985670b4601f40ca86530efe08a437685d905260a6c5d9831f01ea09d40e981fc80d301a45d9828b011d029e00284bd097225940d48c0280d327f42b38a7b181a073c03440838c96077a007cadb01062ecc32f86570242302432d884d14f609c40078121181216dc5f8860b1b5e457c41f8004801f197c32b81211812196c4268a7b053216dc5f88c0d0c1616842bf8b3313fa076400780a7056a06ec2f68005097644141e5840d02960a8a090c12114f6020c5d981771ebd06ee14a865f0b421e0c15f83270dea37a418741778ada27f2090c5bb0afe2fc44fe84ef01d712ec002408381063032055c56d08ed020e04782fd0cb6023c0418c0901d6302c055856713f9020e041808f1d1e157412689fc810706ec4fe82010ace2ddc0bb81210b72020a0bbc5b70105048653b8121165e2b5c7b686f50666023c0268bed02ee258424a80b4840306ec047855d05fa235a0ddc201015716dc32f865b0cae21344fe808f009a16842bf8adb14f62fc43058297015606ea100c9fd0242302456d90ed166504864fe82010b720484604808f0b760134241857f049609ac5f7836b180109ae0478d8b0aba03d45bc824d88ee2b6a125c291011d08064fe808f01ea003e6068adb16f2003c53d41bb892a300a047cc0f0c0e15fc264808f049606ec355824d0f2601fc5b441bb981e023c135857f029f07fc03f82010f25023e56d8c0f011e09fc604408f829e303c04781ab004a2ecc03f879d037627f20a7c39f101d023e1468c09029e0a7c1468c09053a053c60784c905420e7c1d18007011e2fdc04481d303ce18442f4822d10590a861468c090572053a14ec28d1812053c607829d00fe1e4c37882a1056e0ae61cf8800856f02d41cf80070b8e20b2150c14f051a302414fc39f0fad0a761468c09181e13245998adb06d233e20a7c28d1812303c303857f04960a74598807f0f26053c355429d899215fc0a7824c84971324303857f0b4601f412587930c2601fc599428d905e303a13fcff913f909c60ec89fc84bf08ec0f385b483cb1aac326864503ca2c42036c5370d3601b202cc4fb00b109762999090841b181c645807e82b716b41064071969a01c457a4065818e313c0ad806484af062c1a242438de2192434d893e844f089c58240198636219400c81b1070a0cf4188422d87261ed204ac3690129079616f820c8393191c3d3415b8bde056a01fc5af03b21f6a00dc39f0732006c17681d30392091401f807f05be1bac3cc86830b5e083440788b5052e104a0e4c01b0c96141430f82b50c0a0724118817f066d072617681d3007e0b7c1cf81c903523d2c16d820c83930e7c00d803f05da074c16f81c9016a395a0e4cf4b041905fe0f381e4826b07240bf401b807e0bb400d822d073e01fc3c986f103a61a6c16f8677026908b601f807f0f261bc417681d30d36006c11682df073e0d64433885f0f7e0224189422d85da079c00d81d3007e) (ReplayFast.packedGroup 6 0x182c0cc807f012a01b40a786a300d21b441cf80a7000a11841f983cb02c6104207bc19901ed01a6572806882ab0ab403441539bf63d1c1068f3a82a300c415d81c3038206440ac41459d3a12b475241419e22003c6f3408981123f0a07cc60b097e138a044c00f1c5901f603e80f9011208dc3ed4139835202c2087c1fd0ead010e03680b1035602bc0878005012a118409c805f000e13f405881ab00860c9c0a98141005e182418e83cb014e16ec051839d03be1f041498dc303ad04e60028075016206ac0878005028200bc02f8007063a04e41878d3505560ad409181cb00da191c30484fd0e2e1d2c0a24139816206ac0878005028200bc02f8007045201b427e81d902721ddc3718145a1fa029a087c0b1021e0ac209cc139014d043e30180b1035600bc18e83150476043c04f876a81630514053808f016202520a2c367034e19a203ac4610129017e03a8005073e01b402f80a70976191402e860b0ca61bdc0578d87019d017e00281ab09a206ac036839f02aa054402f839908a6089c05383f321b2101c0b38035040a05120b3c4410809017e0d5839f02ee017c2e4839903a105465c7812102a105560d5839f063a17dc652816702ee017c2e486211b4a05fc0aa838d03a1059e18e85f7194a0e8c0b3822c83a3114c292858902e6439201ec03d213101ae1ca85bb19fe076c1cf8447060a19941ca85bb19fe028c191823b051234d4649876c807b428c2568fb88047157411882430c36456c43b8243004643dc11882430c3615742ff8f0f0079008e2ae82430462186c12683d3004617fc01ed1a90aa1008e12682310486092c1f083d3071601ac11186550aba186c0118081108a142c2fe8a95007a07340e8424d8aba090c118861b22b60a2c340424b8aba090c118861b22b60e6c1d084528487090c1cc81f3019d090e003856d019d09063048518846f001c0ee805c846308c41cc823718fa159c51442378ada157c517423182e607cc5174227811e131c04a40f1897212ec078406f878601ba093c3c3024d04561e1811484230f0c1d6400f878e003a106c3c9001d08061e2800e83ff0eac00741fd890a003a0f9c579001d067629083ee82ff05fc0ce40db81b6082a07dc35b04ad03561bc80d481a70a4c069403d807a03ea0f4c4b90641079618d838483bf0e54007839f082d073e24b884e8333001425e807e832b430c2398f88832741cc7da84ad20ed026e04d800e82133a742148e94816301b4058800480ab0c6c2dc8497073e042402a825e800f001c6414123800e048a0bbc007190d056e003831680bf001c02f40b9800e02e20a7c007212904d600387ae825f001c47f4127800e124208ac0070925044e003848e81f3001c57340f1800e30b2067c007146502be0038be4814f001c61e40a1800e2e9204ac00718a5023e0038c768113001c5c1407f800e265a03ec007140d01ee0038da080eb001c093406d800e3222034c00716d5018e0038ab280bb001c5894043861a4a9a013c069004d00e614d8b26804b035c29880ce80370a5c14d8a6a800f00940038f8100362384021807f0f261bc401c84c9011201747ec40078086094c003405d873e0172021c03907320652012c1a7000f188c00d8025007219a4021806300da0e7c2dc800703a601fc3c98607048607945d084e880db16e43118669004a01fc3c986f10f2a181c1cf8005000e074c68181c9044d018e01c85ad0b460e7c61d405d800e074c036404383c222240218024809f030432582108037013c00d404380fe1e643418114803700e400381d3008600147c0801b004a06ac4a5805d0b5a018c6a08abe80c716b4031405d967e30ec3098840803700e4002800703a6010c03f87930ee2006c02e80751622427c5864075800a16b47c084bb00c7132407c405d80fe1e4c3b886f118762ba461b869b00c6022c5c2829b04522e3c5df404f873e00e602780890072313430881131901013e0278043007232040d58075011e2d8c27f87930e920e5401c805d186901d601c81ab18de001425c8c810b4602ba02ec1cf1899013e012807f0f3a1bdc01c80431b0e2f72021c05d0086137402780b50992181c36c8a311362245c2d487ef0d821e4c309807f13a90176518805d032a01fc3cc8683009e0284090800f00ea28ba02eca310992010c3038395011218ac3c98a09097e01f2027c0a107320e7c00381d31386010c0ca807f0f261bc434d89d9097e04ba021c03914520e7c021807f0f2a181c002883f1411010e02181a91441010e02189c3009e01ec1ca809500b901ee00781770aea01ea021c0250086028409a80a700b9028601c8a28809f013c047409583a6028404a815b120902864dc80951391010e01c8b050086286a03dc1d319f22752021c095139900e60ff803900fe1e4c3b182df10a62c440ee8a30807300e42d882df01121b1201cc1ff00f630ec0ff82df00fe1e4c07881d50072143c40a8192807307fc01c804301e201fc3c9876305be19444d381d3029e077c18d85bb04fa028416482f10ca20e3c2898dad09f206644c881e7897a00120efc14f01e207fc16f8651134e074c7fc8043007208c403f879d0dee1e4c3b1829303b60e3c1d085131b5a13e40ef81991455077e15a831b0462192c5c783150d860644193867d069a1f445ef41db8d3a076611d81cb871e))) (q (q (ReplayFast.packedGroup 6 0xf5c04390a5108e419c6c68d8f1a66161c85381eb0a42005400b8cf70302078204bc00b012e025422984d10141025e043809503fa2f2457a8c190c1612fc7c080968143021c0058dbd1b76437c00284c709722f2404b8c188133021c00580b90c16082c329813f0dee2f2491d8a908113161c88d8007010e002c04c81a9092a45e4331861702420e7c1d381290262136c2368c930cfa082c22e8239027e0504044816312f502660038087092a068c34784db0242324c051406b800e021c24a8663034603cc27b86ef035245e42c3800b026211b4301867d073e06740f2812b1e96082c09f80af1791018e0038495017a04c48ac402f800e0014005861b00c6456c04a84d1097200bc05c849d00d607f426381f321cd01ae043860b1792052c04b8fb1189900be00380870c36456c01780a100d612740038099021a1d9410287268143021c003800b03c20a9487b80c501d207b40f98fee80c7022c04380070afa018c07481ed03c20a9402c80a1014e38dc00792a11fc902868ba8fe880c7001c005857d000a192c18d80a1012a12e403180ab0c6643dc08681a508ca0f5c0c44063817213bc0438bdd189a018c4c740ab800e0c6c2be855d0c961eec0558101021a02e41238ae516c502ae04380070636192c87f846d08c60e9402880088143021c003861b0cc602ac87f81a9014102e60398938816f021c0f680e9072a078415280591dc23d7471b80d1007601bc34686b9024e045423884dd1fd21cbc7f640a7810e07b407481e1054a3fa2045c49d000d002e5188a0f1386182c0058a210b46022a03cc08703da03a40f082a51a55016604381ed01d207841528fea801701e4514800b141216c44e181a900b101e61cc80070cc6016c0828a2f02e6283c30a81ff146203f428080f680b71254003400b800e128c0038087138639544ea8663072a06b40d4839f141e00ac1eb89171452002c02d89b1049e27841a08b03014e040403c87de814f001c94980050346117c25e814702ba0b4c1598fbd08e23d5203cc0070cc606b41ca8807039e007c03c84a30dea1b2400588531461002e2ae80230015016600389170816198c1ab89d500b2029c5174059941e016400240af853607cc33c4095810e2f5c04a808717ae28843898d86812b02bc04a8a20815f2884341829b02320e7c617409583e60a6c34180b70bb501ce0438acd000e01cc04a849d15ea270c03181f3160a198c0828b0b0c1216ac0f387a90ffd02560438399159a270c04a8b0a80e7021c5668af5015e2c2c1cc8073160a13040fe84e70ebe1bdc6c389c280e7001c0438b0d00e62b32057c0af161901ce72a8abf138601cc58840b18b822c42057c4fb0abe02c458280071caa021c00386630b562b3428980af0ed2130c37b8ae9069e1d74275824f149102c62af84c1015f153458840ab8552001a053c087000e186c15480a1874e04c4004929280c70a6c03140598c8e12f402c409783e616b43ff40958b5615b43f0408f855e0ab458f40878516001a03fc1451c5901f62398c4e80f703f45174075854a031c1e8819280db1b2c2b08b0280d30a940f08fee809b001c0f6804d054a007422e813f07a2021c7f38ee1065e38da033c0071fce3ca437d8ee11fca38dc197812506bd017e0fe83d080bb04cc04d4043957e2c344e1862f15d100fe86690df001e3a92005c0070c72186c04d400780d2023c003805f033200fc005804300fe028402e839f014e16b4005803f0086056c305807508be001442d806c80bf01a401f80070016017c1cf80a7015e028404780eb000e00fc2d6805d0c16017c0ad832302da3274193810102ae019c413808d09e61fe2034c03f000e01a402f839f014e025402e815b0b5a001426380f880d3001c1cc800700d2002c01f8043012a01fc0ad81fd00ba182c0b8406383fa025a01fc00500fa01ec031803f0c8e029c09c879f00fd01ee1cf8006807f00fc25d800700d30e7c053403f807e0172003c06900ba001c03680ab019d01a60348139014101d6157846680970a24025400b835e02540058075000a023c0878147034e01fa005c00b014101d61ca8005001601ec03680f1044e056c02e860b0f46029c8b183f309620252005c00b00ba02e4002814f00da182c058819902460e7c003813509fa055403a910a817301ec0a7806d00ba182c05881990f46458c04a80a7000a089c216407d8c160172005c00b000a0bdc09781690172089c26880f102ce01f403683f3219e42720b4c12f0732114c00282f702cf089c0a8c4d1214504be1cf805d072a069c0cc8423000e01b410180ce8243148404d403f80c6033c01f80a081ef14d439840a384162912045c1e90009004614586550c36205c32585fb0b0218dc23681330022163c0d08766802317e430d819f080200448ea91a90ab5000e3a285bb0c3619840b286310006213c0e681c5253e230a001c5bb0cc218c4319874502ca0e8430d860308ca11a442580030116060c486818911960882045c5bb02ca212c234857d0b76160401284650c06062411080091196028c0a8400382ca000c0e392a480ab06e4229404380aa010c034c14f000e03dc385806d09fa017434980ce80ab017403685a3029e010c03f80af025e16e40cc860b194e01a432986db056a05fc090833702ee022c114816900aa023a034c04300ba) (ReplayFast.packedGroup 6 0x38429880d70311006e00d802b82d2005200dc059001641a400d802b008e02ac19a80e32141011e67b8047099a371a023ccf3112500ae2e4800b0092011c43888932156156404e80d500fa196c015404780b2012467b800b20d2006c26682731186011c05c8104809341a40058017066a14f410b8049215602e63c290a081570cd40de853c80b3172406f9093089a42b405c90ab015600ac32d807d01aa082a015c059001633dc8568d93005601f42fa85f701aa036c2ac908f0d86009c7fa81dd006902ae04e81ff015500ae32e805919e600aa06fd0ad017242ac07d80d500fa196c32e80e7077e08cc06f809d004200ac02c40fba15a02e4855820b01be039e21b90a081bf0efc119809d07be008455780fc8173157404080d50172172485685270a52424c00b8209046502e60bf90690baa172485640ab8b82314201fc04f007e03640ac4019a3ba04f40b3877d01f605cc1608018809f3a24858800f217900d627580aa8063068c59f402d80e602e200fc0350182453402780e701be03042e68031005a007c04d83f7024d013e027839f035a025a027c04f0b0d03662638094809f036402780c1006200b400f80d107ee06bc1d88d070b9a04ba0d7c469001106ae802800f1ffd00ee00a81310075021e043868a8073021c01c4075810e01d2036c08713cd01a6043806c800f021c03440038006001a0d3c087254900460088006809f021c027414d810e053200dc0870035068e043889880cb021c03241a1810e217200cc0870031067e1b7800682230444003419d810e0f420ccc0870479065e04381b68323021c340418f810e0782095c08702550626043827a8013001c0438008830b021c1284183810e07d20c0c08707b905fe0438c9282ef021c5814173810e0792081c103000d05c6043839082db0d8c0034165810e05920b4c0870f59059e0438d1882b7021c1944159810e172a0abc0870e6d02f605e800682ab021c26541538606001a0a8c2d3000d053e04386ca828f021c3964145810e19ea0a0c087047d04f6043845082733e6c0034135810e3a8a097cd39000d049e25380068247021c3f3411d99fa001a08dc087253d04668ac8006822f44dc003410f810e0c92082c641000d03e631c800681ef18cc00340f18cc6001a075c62d000d035630e800681a3186c00340cf8932001a066c087177d03160438bb88173021c49540b1810e06c2057c087068902ae0438acc814715f400340a18b02001a04ec583000d021631b8006810318fc003407d8c7a001a02fc08717c1014e31a800680870bec003403d810e0a940f68fe88077001c01e8399000a00ec7a380bd09a23d140218c4d0ada002a021c4c7001615b4637403b800e00f424c846d1e8600541ea8f3b05f600ec239846f1e42065c7a2403b800e021c676803d072a126423685f50bfe180c1cd85810076000400a82fb00863cd41f38dfb0c663d0c09386b90d1a0f4408d826f1e55010e0428ce904161f8c409403b800e00f424c83e71bf6034401d83d51e763d0c00a812900de3c8434684730d72049a01ec007007a3d1c08b80431e76003c2438dfa808745e4043803d1e8e010c6fd85491e621d9c6498f35042a002a021c84301821d9a01ec043007a3cd40438c930ecd010e2ae80151e76054c100813d1e8500f642885d51e9100960438bc8802b001c00a803d0b0616040128ff30016010c853805303ba009a029c0070086429c00a803d0b0202c45864043800e005401e85810b9100f6852800b010e00947f9821d043e419c2558e7a804b001c00a81e3004900ce03786bd024d00960038015006642942c1866d004a00f40c782dd02a2001c0438015094a428401990a50b060084021846f21220f7c1198c9319e6419c77e800a8087313c0219067010e1ab2021c007010e005401990a50b0600841fa8cf31926429c00b823304b900f60038015006642942c1803d0ab2005c7bd8021094a428402990a308864244239804280a7005c7bd84710087172462790a7023a033201ec007002a364430e84a500a61dbc0f881bf06f500ce00380150aba061404380150066009465e85591ef6005c01e906707ea4a8c85383450a520b3c5b3403d800e00542ea90a7094a19ac85090910a5601f2012c007002a12940f18025214a020401e8559002e010c83382170015010e0038087002a078c2528025010200f42ac80170c7e17dc85282a507ea096c95190a7062a0d0c294872d211900f60038015094a009404090a503c63fcc00582130139009600380150b0600947f980e9004a0054005803d002e0f9c115403d800e009400a84a503c600f4015865d0c7a1874105403d800e00947f980150b0612940f1865b0b7618f42e4861d214e009c0ee800500862c42015c0871065009600380150b06342c010866d03da015c12a8037036607040df905b00560094005402b87ce0052012c087048a00547dc8e7b1dfa419c951826906863c2484680d100761ca436f806e802b001c24e8007010e005430d81030c7a196c32e802b01ae00942408007010e0054081802b0c3618f432d865d004a3fcc15490a1054a1b4c02f9066804b00940f6402b810e001c00a8103226e428473d800f212200ac002876701aa163c01e80cb02b243dc086816f001100568bc90a12122003c73d80d7214208040078e7b1e12)) (q (ReplayFast.packedGroup 6 0x2f432e802102ae019200cc38b072a0044002846d0bea001c1cd8399029a010c02a802f0c0617fc2fd800900ae014c00c865d06360c8c07c91dd074e15741ea8a13079a01bc34686b9003e42f40198115250a031a00fc4e50c8e051c0a780310c1236b425d91428033101c272814d0c8e002408e8661041609d413c8019065613440b5802d03a60234130801f097200ec01e815902ee131c0234057841605fc40982e704ce00b4330405387160e54002839b080e01540298261074e06a4268807e80a70e2c1ca801108da17d4003839b08ca0e640a6803700a2101c0d982450086015401782890cba0c6c19180f923ba05742ae83d505063f74084805300b2017c02b811101a6017202bd1dd00ae11cc06981591cd1017e7058e111c0a375c19f815f1bd9015e239805680bb0d2c7178e6302fa0a9a02ccdf91bca058c7154057a3ba05646778e2880a747740aa8e8880a300242e4400194260f3403786870d12498491986a70126000408380ed1d9a3b3c143928a809b1d843b491630dee12cc25d834f0199000e02e80028093049400140438252000a01cc133000500b607b8002805703ac001401b810a000a00bc0530005004609880028013000c09880030072028405180090eca1504042846d005a206a004c0030086000c01c8011010a00ac05080a301ee15740988007003611b412790ff029a0024425826f04c635440fb854923ba005c0bb8035029e07740ea86d703560892015c0030072028407b80110092001c01583470321012601c80a108a600ae0018131035203740154045808a086c1074039800604ec01c4047958e438a01fc18b015d00e601780d101f2001c0108003007204c4236872700120e541d340398236034407c8007005e00840018131000e034407c865d0cb60594094803902de027c07f81fa807b06d40488826807700c40da809103d227fa00fc15b0076064c25d801e8077020c582403981a203e432e80070cb6059401782791b02142c0fd402f8086000a016c051001100ae0049292800f000c0178007005a03dc02180390a3e054c01d8007005500ee0d4813702e219840878003011201aa01cc0e9005a1d040c7802f000e022c1ba8feb1fca003c01e91751c6d00be003802d22f2028c78780a6800f00b41f383d5005a0f8c003802f00da0e64369803c805f000c1ca8399005a028407b808b008606a4056802f0c2e13dc0a8813125260e1c105804d001500be1f1802d8006022c0168399005e02f48fa8125026602da017c02d000e01b41cc86d30306008c01e402d80c600ae04a8007805a0e541cf81ed005603a400381f3001500ae001802b005e043c016839f072a006c04580f70b0e004433080a50b7a00ec080800908d900b60168399007100b6017802b06ea2a0c03c800309ba010c016860b000a12e40e486ab22be1c3c01f80ef04da0504117810b06a500fe12088a8805b000c0f68043005a01cc4938919111624cc494826d1a521cd2017c02b06ea00bc01f839903da2a0c023810100b2015c03989031232222c49a804904da34a42b6824880b300fc1cc807880af000c26e8043037604d4748814b08610126039892e808f000c017803f07322a0c0f6802b09ba022c0218375000a11b432384b9015a012405880cb00aa04a40234055826e000a024c003011611b401f802b005e02b400284b90c8e0e6454181ed00860dd405f80c100ee03cc023c0090ea2026201fc02f007313740458096805f00ac26e801b0246000c00d8395005613741ba839f03da02941eb802f020200ec0118f0f000a44b42008647097203a40038067228e061200dc3950116006a017c00301160014323846d073e0e5401584dd008600e432e8139005e161a01cc00307420e3c0218781027a021a015c4dd016a000c01c84dd0056022c00284d1008605148ee8129008e00fc024839f014d01260d2810d0116323467a80a900121974030819e807f000c045800509ba134401c8043005605148ee8129008e04dc25c8647007e031c1cc8395004a067451e8c950841011e787840100e900e60458c8d0072066c1b0403989ba02d2015c0030b5e001425c864709ba010c1ba84d100560a6400580710972191c2638d7f1ec100ae26e808b000a13441ba8025098e063c012908703fa0e640f681411fd9000e04580028043197432d8d8122fa069a00bc3d7009d00560bf8046800700ac00a80d1022e028403e80f100050056005801700be008414d906900aa003c00a91751ccd00860108017161a017c005809d029631f2010c01700be2c3400581190006052c1cc8c7c802f005c010820b19e603540b68081031e3f84074809d0005005e005801703f2012404080d50072047a024c04900ae0fac00a40578016005c0fc800302da2d3401c81ff00ab45e483140498b92002c27a804900aa0f6c00a40559f1e0052024c017019202cc2998d58804333dc1058cf301aa230c03e40038006114c00a401f94060a6c062400380060f5c00dc0bb003e213a001c003002a006c7c78453073e08c42c39097001e3a02001c0d100fa196c00180550029000e068807d0cba196c08b8103059a006c001801508b6445c0058453083e09f40108e77046a418a010c00f1cfe399c237819c8007008402b83a5000607b200dc01b020600ac00a917500160cd40968892808f) (q (ReplayFast.packedGroup 5 0x3c08d805502ee161c1058121027d003e004805b013600e405e400da3ba004c00a80170012016c3679179001e002402d800c801f1a3c008800508da100400f802100aa003a010d0bb218212b47de401f830e0d82007c1130e7e478c00f800f216a3e0c4628f38803f3a3470888c51bed005e0098c48802b033c0004013a3ba000c0098015002e033c00f804908da0f8c09c401f872a033c00f83db0e5e031a00fc0cf07a6008c01040178026477400f808b000603e42fa80d108da45e401180168043065485b401f802a3c3c00d91dd22ea001400cc4d101b23a34860800f216900568ee8014802f42dc0248194802b016c00484ed0d9e13540634013a3ba022c0048001001b45e402a804e8007000c00b8000800700bc32e802d0056196c00b800702ca000c285801300422232001c00d0cb619740038165005a005c04d8003002a035c02540138cb61974017800702ca00b401580170a1600842ab400d8cb61974003816501e205a4229800d083e0a22006c08b109d0006004839907160e6c1ca801108da17ec232802f00aa010c003814d006e00040e0823b038e046c01f8019003e004c006800b03de11741ea813f02b2009a00fcc4f028e002c0da83d5027d003600c801108da001c1cd846507160e640a680370002071c0e085fb072a004c0064019802211b4003839b08ca0e2c1cc814d006e0004028802f0476071c021800500120f8c1e9911b017a0192009c11b00aa0e9c1328175005a07bc005400d802211b4003839b08ca0e2c1cc814d006e0004028823b0236071c0e08395080e06cc122804300aa002400683d5027219740cb400d81a600341e6806f0d1248cc35380131e3600cc09f800a8027034c049816102ba002c11c83a900890036069810901860034009816102c60574718804500f5004e02080930e7a1a5c00980ed242e496c70c8e091c3e384c10880e5005100366f5821900f500061c583950022001423685f5000e0e6c2328399029a00dc0288407036609140218055005e117c004803b0032196c07c855d07aa3f7401e91dd00a613140c684d109b61ce426e81a9084e05fc1d3820b04e6074c00f800d001611fc0008027808e39a2006cfdd07d2002c000c001050a0a0481f400181a61394004847f022a1cfc00680270a3601340bd81430292000470840278332009c0a18fc080a700bc004820b08da17d401780090086477432d80f90aba197c003814d00aa119430185ff0bf600141ca8813030209bc103815d0016007c03f847f018e011e50983cd006500f632f802f1aae02bc3e6403b80a200442368007008600bc301800500120f8c1e9911b0272) (ReplayFast.packedGroup 3 0x2022c008846c8003000400181388003006c00080050012161a002c0050c96000c07a8006800b00bc0078009001a13748ee808b00aa00140009179003200946278b4d1716153c005400f801a003c0a7839909ba022c1cf8096801f003426e8035011e0564004800f00620e540d081fd011645e400284d10025003e2d8800e80270364868400f8a1e00d40ac8009028e18540348177000a07743238178801b00340ad805b000200340ad8063001a003c0049179034201540bb858704160e7c290812b0039003e004800d02b6016c8bc86cf02b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32109 : (runProg 6 (evenMask 217) (s32109,get4 s32109 0) p32109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h56 h63 h64 h76 h80 h84 h87 h90 h98 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s32109 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4184 u84 84),Z7548,(R u1 Z4 1)⟩,⟨Z943,(R (R Z5140 u84 84) u109 109),Z943,Z943⟩,⟨(R Z1919 u109 109),(R Z5689 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2962 121),Z6746,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4468 u63 63) u127 127),Z7716,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5261,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2213,Z2213⟩,⟨Z3333,(R Z6846 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z440,(R Z4904 u84 84),Z440,Z440⟩,⟨Z1447,(R (R Z5399 u90 90) u117 117),Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z6208,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z6987 u40 40),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5032 u109 109) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5538 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2700,Z6524,Z2700,Z2700⟩,⟨Z3828,(R Z7255 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4248,Z7585,(R u65 Z23 65)⟩,⟨Z989,(R (R (R Z5177 u63 63) u84 84) u127 127),Z989,Z989⟩,⟨Z1966,(R (R Z5728 u109 109) u117 117),Z1966,Z1966⟩,⟨(R (R Z3069 u107 107) u127 127),Z6765,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z292,(R (R Z4592 u107 107) u109 109),(R (R Z7759 u28 28) u40 40),Z292⟩,⟨Z1222,(R Z5294 u117 117),Z1222,Z1222⟩,⟨(R u76 Z2286 76),Z5977,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3388,Z6871,Z3388,Z3388⟩⟩,⟨⟨(R Z545 u107 107),Z4930,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1542 126),Z5431,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u98 Z2602 98),Z6288,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3647,(R Z7048 u40 40),Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5061 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5582 u117 117),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2772,Z6588,Z2772,Z2772⟩,⟨Z3868,Z7320,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4316,(R Z7613 u40 40),(R u1 Z40 1)⟩,⟨(R Z1074 u117 117),(R Z5201 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3123 u122 122),Z6802,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4642 u109 109),Z7791,(R u71 Z322 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),Z6031,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3451,Z6895,Z3451,Z3451⟩⟩,⟨⟨Z599,(R (R Z4965 u63 63) u127 127),Z599,Z599⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5473 u107 107) u109 109),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2645,Z6408,Z2645,Z2645⟩,⟨Z3729,(R Z7158 u40 40),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5086 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R (R Z5617 u107 107) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2826 56),(R Z6677 u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z4076,Z7369,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4386 u107 107),(R Z7688 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5231 u117 117),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6822,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4688,(R Z7844 u40 40),(R u71 Z366 71)⟩,⟨Z1373,(R Z5366 u90 90),Z1373,Z1373⟩,⟨(R (R Z2477 u16 16) u64 64),Z6108,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3522,Z6948,Z3522,Z3522⟩⟩,⟨⟨Z652,Z4997,Z652,Z652⟩,⟨Z1643,(R Z5495 u117 117),Z1643,Z1643⟩,⟨Z2670,Z6468,Z2670,Z2670⟩,⟨Z3775,Z7211,Z3775,Z3775⟩⟩,⟨⟨Z882,(R (R (R Z5114 u63 63) u84 84) u127 127),Z882,Z882⟩,⟨(R u98 Z1855 98),(R (R Z5646 u63 63) u127 127),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u57 Z2941 57),(R Z6721 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4134 u84 84),(R Z7512 u28 28),(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4191 u90 90),Z7561,(R u1 Z10 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5697 u63 63) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6751,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4496,Z7728,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5279 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2250,Z2250⟩,⟨Z3352,(R Z6851 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4910 u84 84),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R Z1470 u30 30),(R Z5406 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2542 121),Z6232,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,(R (R Z6996 u28 28) u40 40),Z3611,Z3611⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5041 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1704 65),(R (R Z5555 u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6544 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3833,Z7263,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4260 u90 90),(R Z7591 u28 28),(R u65 Z27 65)⟩,⟨Z1023,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5733,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6770,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z296,(R Z4600 u107 107),(R Z7763 u28 28),Z296⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5301,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2304,(R Z5992 u28 28),Z2304,Z2304⟩,⟨Z3415,Z6878,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4938 u90 90),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1554,Z5443,Z1554,Z1554⟩,⟨Z2620,Z6357,Z2620,Z2620⟩,⟨Z3663,Z7084,Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5067 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1771,(R Z5589 u107 107),Z1771,Z1771⟩,⟨(R u62 Z2781 62),Z6632,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3876,Z7326,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4334 u107 107),(R Z7623 u40 40),(R u65 Z64 65)⟩,⟨Z1079,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1079,Z1079⟩,⟨Z2024,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2024,Z2024⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6807,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7821,(R u71 Z329 71)⟩,⟨Z1352,(R Z5346 u90 90),Z1352,Z1352⟩,⟨Z2423,Z6048,Z2423,Z2423⟩,⟨Z3489,Z6899,Z3489,Z3489⟩⟩,⟨⟨Z615,Z4972,Z615,Z615⟩,⟨Z1606,(R (R Z5477 u107 107) u117 117),Z1606,Z1606⟩,⟨Z2649,Z6416,Z2649,Z2649⟩,⟨Z3735,(R Z7166 u40 40),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z851 65),(R Z5091 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1828,Z1828⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6688 u40 40),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4099,Z7489,Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4416,(R Z7693 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z5241,Z1114,Z1114⟩,⟨(R u106 (R u98 Z2171 98) 106),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6830,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4696 u117 117),Z7852,(R u71 Z370 71)⟩,⟨Z1385,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1385,Z1385⟩,⟨Z2485,Z6136,Z2485,Z2485⟩,⟨Z3531,Z6957,Z3531,Z3531⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5004 u109 109),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1650,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1650,Z1650⟩,⟨(R u56 Z2677 56),Z6480,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3783,Z7220,Z3783,Z3783⟩⟩,⟨⟨Z909,(R Z5121 u84 84),Z909,Z909⟩,⟨Z1861,(R Z5655 u109 109),Z1861,Z1861⟩,⟨(R u57 Z2945 57),Z6727,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4148 u84 84),(R Z7517 u40 40),(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4200,Z7575,(R u1 Z15 1)⟩,⟨Z973,(R (R Z5165 u84 84) u109 109),Z973,Z973⟩,⟨(R Z1949 u34 34),(R (R Z5717 u107 107) u109 109),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z3021 57),Z6755,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z267,(R (R Z4511 u63 63) u127 127),(R (R Z7749 u28 28) u40 40),Z267⟩,⟨(R u7 Z1149 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5926,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3359,Z6855,Z3359,Z3359⟩⟩,⟨⟨Z493,(R Z4915 u84 84),Z493,Z493⟩,⟨Z1496,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1496,Z1496⟩,⟨Z2567,Z6252,Z2567,Z2567⟩,⟨Z3616,(R Z7017 u40 40),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z745 71),(R Z5047 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1744 98),(R (R Z5562 u109 109) u117 117),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2725,(R (R Z6552 u28 28) u40 40),Z2725,Z2725⟩,⟨Z3858,(R Z7283 u40 40),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4292 u90 90),(R Z7595 u28 28),(R u65 Z31 65)⟩,⟨Z1041,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1041,Z1041⟩,⟨(R u7 Z1996 7),(R Z5739 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3114,Z6778,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z305 7),(R Z4614 u107 107),(R Z7777 u40 40),(R u7 Z305 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2316,Z6008,Z2316,Z2316⟩,⟨Z3425,Z6885,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4943 u90 90) u107 107),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1577 u63 63),(R Z5450 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2631,Z6368,Z2631,Z2631⟩,⟨Z3670,(R Z7102 u40 40),Z3670,Z3670⟩⟩,⟨⟨(R u80 Z808 80),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1789,Z5593,Z1789,Z1789⟩,⟨(R u62 Z2789 62),Z6652,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3881,(R Z7333 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4348,(R Z7633 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1089,Z5216,Z1089,Z1089⟩,⟨Z2071,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2071,Z2071⟩,⟨(R u62 Z3191 62),Z6812,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4668,Z7827,(R u7 Z335 7)⟩,⟨Z1359,(R (R Z5354 u90 90) u107 107),Z1359,Z1359⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6064 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3501,Z6910,Z3501,Z3501⟩⟩,⟨⟨Z625,(R Z4982 u107 107),Z625,Z625⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5482 u109 109),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2660,(R Z6432 u40 40),Z2660,Z2660⟩,⟨Z3754,Z7175,Z3754,Z3754⟩⟩,⟨⟨Z859,(R Z5097 u84 84),Z859,Z859⟩,⟨(R (R Z1844 u34 34) u40 40),(R (R (R Z5631 u63 63) u109 109) u127 127),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6708,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4116,(R Z7496 u40 40),Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z164,(R Z4434 u107 107),Z7698,Z164⟩,⟨Z1121,(R (R Z5246 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2196,(R (R Z5846 u63 63) u127 127),Z2196,Z2196⟩,⟨Z3321,Z6836,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4708 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1391,Z1391⟩,⟨(R u80 Z2498 80),Z6168,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3564,(R Z6972 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z683,(R Z5008 u117 117),Z683,Z683⟩,⟨Z1659,(R (R Z5520 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2681,(R Z6496 u28 28),Z2681,Z2681⟩,⟨Z3803,Z7241,Z3803,Z3803⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5127 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1876,(R (R Z5662 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u121 Z2954 121),Z6735,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4166 u84 84),(R Z7524 u28 28),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4228,Z7579,(R u65 Z19 65)⟩,⟨Z980,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z980,Z980⟩,⟨(R u98 Z1956 98),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u57 Z3034 57),Z6760,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z271,Z4534,(R (R Z7754 u28 28) u40 40),Z271⟩,⟨(R u56 Z1197 56),(R Z5290 u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2282 106),Z5960,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3382,Z6866,Z3382,Z3382⟩⟩,⟨⟨(R Z517 u12 12),(R Z4921 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u126 Z1530 126),Z5425,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2585 u34 34),Z6272,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3620,Z7024,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5057 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5573 u117 117),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2740,(R Z6568 u28 28),Z2740,Z2740⟩,⟨Z3862,Z7307,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z35,(R Z4308 u90 90),Z7601,Z35⟩,⟨Z1049,(R Z5196 u90 90),Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R Z5748 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3118 u122 122),(R Z6796 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4620 u63 63) u107 107) u127 127),Z7781,(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R (R Z5319 u90 90) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),Z6020,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3441,Z6890,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1582,Z5458,Z1582,Z1582⟩,⟨Z2640,Z6392,Z2640,Z2640⟩,⟨Z3677,Z7138,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5077 u84 84) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1813 u107 107),Z5601,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2816 126),Z6672,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4056,(R (R Z7357 u28 28) u40 40),Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4366 u63 63) u127 127),Z7641,Z88⟩,⟨(R Z1102 u30 30),(R (R Z5221 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2080 u120 120),(R (R Z5819 u109 109) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3199 126),Z6817,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4674,(R Z7834 u40 40),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1364 u28 28),(R Z5361 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6084 u40 40),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3512,Z6921,Z3512,Z3512⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4990 u63 63) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u80 Z1638 80),Z5488,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2664,Z6448,Z2664,Z2664⟩,⟨Z3760,Z7202,Z3760,Z3760⟩⟩,⟨⟨Z875,(R Z5104 u84 84),Z875,Z875⟩,⟨Z1849,(R Z5639 u117 117),Z1849,Z1849⟩,⟨(R (R u56 Z2900 56) u64 64),Z6717,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨(R Z4124 u84 84),Z7503,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4462,Z7703,(R Z190 u84 84)⟩,⟨Z1126,(R Z5254 u117 117),Z1126,Z1126⟩,⟨Z2206,(R Z5853 u117 117),Z2206,Z2206⟩,⟨Z3325,(R Z6842 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R (R Z5391 u90 90) u109 109),Z1427,Z1427⟩,⟨Z2507,Z6188,Z2507,Z2507⟩,⟨Z3572,Z6979,Z3572,Z3572⟩⟩,⟨⟨Z705,(R (R Z5025 u107 107) u117 117),Z705,Z705⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5531 u63 63) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u56 Z2685 56),(R Z6515 u40 40),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3818,(R Z7250 u28 28),Z3818,Z3818⟩⟩,⟨⟨Z926,(R Z5133 u84 84),Z926,Z926⟩,⟨Z1893,(R Z5680 u109 109),Z1893,Z1893⟩,⟨(R u121 Z2958 121),Z6741,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4172 u84 84),(R Z7529 u28 28),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4186 u63 63) u84 84) u127 127),Z7549,(R u1 Z5 1)⟩,⟨Z958,(R Z5141 u84 84),Z958,Z958⟩,⟨(R Z1920 u117 117),(R (R Z5692 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),Z6747,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4472,(R Z7723 u40 40),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5262,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,(R (R Z5862 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3335,(R Z6847 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z446,(R (R Z4905 u84 84) u90 90),Z446,Z446⟩,⟨Z1459,(R Z5401 u90 90),Z1459,Z1459⟩,⟨(R u57 Z2524 57),Z6212,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3595,Z6988,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5540,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2706,Z6528,Z2706,Z2706⟩,⟨Z3829,Z7258,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4251 u63 63) u127 127),Z7586,(R u65 Z24 65)⟩,⟨(R Z992 u28 28),(R Z5178 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u98 Z1969 98),(R Z5730 u109 109),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z3071,Z6766,Z3071,Z3071⟩⟩,⟨⟨Z293,(R Z4594 u107 107),(R (R Z7760 u28 28) u40 40),Z293⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5297 u63 63) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u76 Z2287 76),Z5980,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3390,(R Z6874 u40 40),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4931,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u126 Z1546 126),Z5437,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2608 u122 122),Z6292,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3649,Z7049,Z3649,Z3649⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5062 u84 84),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6592,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3873,(R Z7322 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4319,Z7614,(R u1 Z41 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5202 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u71 Z2021 71),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3124,Z6803,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z324 71),(R Z4644 u109 109),Z7792,(R u71 Z324 71)⟩,⟨(R Z1312 u28 28),(R Z5340 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2368 62),Z6032,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3456,(R Z6896 u40 40),Z3456,Z3456⟩⟩,⟨⟨Z603,Z4967,Z603,Z603⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5474 u107 107),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2646,(R Z6409 u28 28),Z2646,Z2646⟩,⟨Z3730,(R Z7163 u40 40),Z3730,Z3730⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5618 u107 107),Z1818,Z1818⟩,⟨Z2838,(R Z6680 u40 40),Z2838,Z2838⟩,⟨(R Z4086 u107 107),(R Z7378 u40 40),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4392 u109 109),(R Z7690 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1110,(R (R Z5234 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5828 u109 109) u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3302 126),Z6825,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4690 u63 63) u127 127),(R Z7846 u40 40),(R u71 Z367 71)⟩,⟨Z1375,(R Z5367 u90 90),Z1375,Z1375⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),Z6120,(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,⟨Z3524,Z6950,Z3524,Z3524⟩⟩,⟨⟨Z657,(R Z4998 u117 117),Z657,Z657⟩,⟨(R u80 Z1644 80),(R (R Z5498 u63 63) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u56 Z2671 56),Z6472,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3776,Z7216,Z3776,Z3776⟩⟩,⟨⟨Z885,(R (R Z5118 u84 84) u107 107),Z885,Z885⟩,⟨(R u98 Z1856 98),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u57 Z2942 57),Z6722,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4136 u84 84),Z7513,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4195,(R Z7568 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5160 u84 84) u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1924,(R (R Z5701 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6752,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4500 u117 117),(R Z7734 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5280 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2259,Z5890,Z2259,Z2259⟩,⟨Z3353,Z6852,Z3353,Z3353⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4912 u84 84) u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1472 u30 30),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2547 121),Z6240,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z6997 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5043 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u106 (R u98 Z1740 98) 106),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6548 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3835,(R Z7273 u40 40),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4272 u90 90),(R (R Z7592 u28 28) u40 40),(R u65 Z28 65)⟩,⟨Z1030,(R (R Z5183 u84 84) u117 117),Z1030,Z1030⟩,⟨(R u7 Z1992 7),(R Z5734 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6772,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z297,(R Z4602 u107 107),(R Z7764 u28 28),Z297⟩,⟨Z1235,(R (R Z5302 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2308,Z5996,Z2308,Z2308⟩,⟨Z3417,Z6880,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4939 u90 90),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1556,(R Z5445 u107 107),Z1556,Z1556⟩,⟨Z2623,Z6359,Z2623,Z2623⟩,⟨Z3665,(R Z7090 u40 40),Z3665,Z3665⟩⟩,⟨⟨(R u80 Z800 80),(R Z5068 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1773,(R Z5590 u109 109),Z1773,Z1773⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6636 u40 40),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3877,Z7329,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4340 u109 109),Z7627,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1082,Z5210,Z1082,Z1082⟩,⟨Z2057,(R (R Z5803 u107 107) u117 117),Z2057,Z2057⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4658 u117 117),(R Z7823 u40 40),(R u71 Z331 71)⟩,⟨Z1353,(R Z5350 u90 90),Z1353,Z1353⟩,⟨(R Z2425 u63 63),Z6052,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3493,Z6900,Z3493,Z3493⟩⟩,⟨⟨Z620,(R (R Z4978 u63 63) u127 127),Z620,Z620⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5479 u107 107),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2652,Z6424,Z2652,Z2652⟩,⟨Z3737,Z7167,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5093 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,(R Z5625 u109 109),Z1838,Z1838⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6689,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z4100,Z7490,Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4418 u63 63) u127 127),(R Z7694 u28 28),Z160⟩,⟨Z1115,Z5242,Z1115,Z1115⟩,⟨(R u106 (R u98 Z2177 98) 106),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3317,Z6832,Z3317,Z3317⟩⟩,⟨⟨Z387,Z4704,Z387,Z387⟩,⟨Z1388,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1388,Z1388⟩,⟨(R u80 Z2487 80),Z6144,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3534,Z6959,Z3534,Z3534⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z5005,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1651 80),(R (R Z5508 u63 63) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u56 Z2678 56),Z6484,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3784,Z7223,Z3784,Z3784⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5123 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1863,Z5656,Z1863,Z1863⟩,⟨(R u57 Z2946 57),Z6730,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7518,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4208,Z7576,(R u1 Z16 1)⟩,⟨Z974,(R (R Z5167 u84 84) u109 109),Z974,Z974⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z5718 u107 107),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u57 Z3022 57),Z6757,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z268,(R Z4524 u109 109),(R Z7750 u28 28),Z268⟩,⟨Z1182,(R Z5285 u109 109),Z1182,Z1182⟩,⟨(R (R Z2268 u12 12) u42 42),Z5930,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3372,Z6863,Z3372,Z3372⟩⟩,⟨⟨Z512,(R (R Z4917 u84 84) u117 117),Z512,Z512⟩,⟨Z1497,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1497,Z1497⟩,⟨(R Z2581 u34 34),(R Z6256 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3617,Z7018,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5050 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 (R u98 Z1746 98) 106),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨Z2731,(R Z6556 u28 28),Z2731,Z2731⟩,⟨Z3859,(R Z7284 u40 40),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4294 u90 90),(R Z7596 u28 28),(R u65 Z32 65)⟩,⟨Z1044,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z5741,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3115,Z6793,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z306 7),(R Z4616 u107 107),Z7778,(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R (R Z5312 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,(R Z6011 u40 40),Z2318,Z2318⟩,⟨Z3427,Z6887,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z586 76),(R Z4945 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1578 u63 63),(R (R Z5453 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2632,Z6376,Z2632,Z2632⟩,⟨Z3672,Z7122,Z3672,Z3672⟩⟩,⟨⟨Z811,(R (R Z5073 u84 84) u90 90),Z811,Z811⟩,⟨Z1790,(R (R Z5597 u63 63) u127 127),Z1790,Z1790⟩,⟨(R u62 Z2790 62),(R Z6656 u40 40),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z3939 u107 107),Z7334,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4352,Z7634,(R u65 Z69 65)⟩,⟨(R Z1098 u30 30),Z5217,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2077 u120 120),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6814,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4670 u63 63) u127 127),Z7828,(R u7 Z337 7)⟩,⟨Z1360,(R Z5356 u90 90),Z1360,Z1360⟩,⟨(R (R Z2449 u107 107) u109 109),Z6068,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3503,Z6918,Z3503,Z3503⟩⟩,⟨⟨Z628,(R Z4983 u109 109),Z628,Z628⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5483 u109 109),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2661,Z6436,Z2661,Z2661⟩,⟨Z3756,Z7176,Z3756,Z3756⟩⟩,⟨⟨Z864,(R (R Z5098 u84 84) u117 117),Z864,Z864⟩,⟨(R u98 Z1845 98),Z5632,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u56 Z2882 56),Z6712,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7497,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4440 u109 109),Z7699,(R Z165 u12 12)⟩,⟨Z1123,Z5247,Z1123,Z1123⟩,⟨Z2198,(R Z5848 u117 117),Z2198,Z2198⟩,⟨Z3322,Z6837,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),(R Z4716 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,(R (R Z5388 u90 90) u107 107),Z1392,Z1392⟩,⟨(R u80 Z2499 80),Z6172,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3566,Z6973,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5011 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1672 1),Z5521,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2682,Z6500,Z2682,Z2682⟩,⟨Z3805,Z7244,Z3805,Z3805⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5129 u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1879,(R Z5674 u107 107),Z1879,Z1879⟩,⟨(R u121 Z2955 121),Z6737,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4168 u84 84),(R (R Z7526 u28 28) u40 40),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4232,Z7581,(R u65 Z20 65)⟩,⟨Z982,(R Z5172 u84 84),Z982,Z982⟩,⟨(R u98 Z1957 98),(R Z5725 u109 109),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z3046 121),Z6761,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z272,(R Z4540 u117 117),(R Z7755 u28 28),Z272⟩,⟨(R u56 Z1200 56),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z5964,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3384,Z6868,Z3384,Z3384⟩⟩,⟨⟨(R Z518 u12 12),Z4922,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1535 126),Z5426,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2586 u34 34),(R Z6276 u40 40),(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3642,(R Z7027 u40 40),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5058 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z5576 u63 63) u127 127),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2741,Z6576,Z2741,Z2741⟩,⟨Z3863,Z7308,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7602,(R u1 Z36 1)⟩,⟨Z1054,(R Z5197 u90 90),Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3119 u122 122),Z6799,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4624 u109 109),Z7783,(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R Z5320 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2356 62),Z6024,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,(R Z6891 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4955,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1585,Z5459,Z1585,Z1585⟩,⟨Z2642,Z6400,Z2642,Z2642⟩,⟨Z3716,(R Z7153 u40 40),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,Z5602,Z1814,Z1814⟩,⟨(R u126 Z2818 126),(R Z6673 u40 40),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4060 u90 90),(R Z7359 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4368 u63 63) u127 127),(R (R Z7647 u28 28) u40 40),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z5224,Z1103,Z1103⟩,⟨(R Z2081 u120 120),(R Z5821 u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3201 126),Z6818,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4679 u117 117),Z7837,(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6092,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3517,(R Z6922 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z649 u109 109),Z4991,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u80 Z1640 80),Z5489,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2665,Z6452,Z2665,Z2665⟩,⟨Z3762,Z7203,Z3762,Z3762⟩⟩,⟨⟨Z877,(R (R Z5107 u84 84) u109 109),Z877,Z877⟩,⟨Z1850,Z5641,Z1850,Z1850⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6718,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7505,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z194,Z4464,(R Z7713 u40 40),Z194⟩,⟨Z1127,(R (R Z5257 u63 63) u127 127),Z1127,Z1127⟩,⟨Z2207,Z5855,Z2207,Z2207⟩,⟨Z3326,(R (R Z6843 u28 28) u40 40),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4730 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1430 76),(R (R Z5395 u90 90) u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2509 57),Z6192,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z6980,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5533 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2686,(R Z6516 u40 40),Z2686,Z2686⟩,⟨Z3823,(R (R Z7252 u28 28) u40 40),Z3823,Z3823⟩⟩,⟨⟨Z938,(R Z5136 u84 84),Z938,Z938⟩,⟨Z1894,(R (R Z5683 u109 109) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2959 121),(R Z6743 u40 40),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4175 u84 84) u117 117),Z7532,(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7557 u40 40),(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5144 u84 84) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5694 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6748,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4478 u107 107),(R Z7724 u40 40),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5264 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2247,Z2247⟩,⟨Z3341,Z6849,Z3341,Z3341⟩⟩,⟨⟨(R Z461 u12 12),(R Z4906 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1461,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1461,Z1461⟩,⟨(R u121 Z2535 121),(R Z6216 u40 40),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z6989,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),Z5036,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R (R Z5541 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6532,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3830,Z7261,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4252 u63 63) u127 127),(R Z7588 u28 28),(R u65 Z25 65)⟩,⟨(R Z994 u28 28),(R (R Z5179 u84 84) u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1974 u110 110),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z3092 u64 64),Z6767,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z294,(R Z4596 u107 107),(R (R Z7761 u28 28) u40 40),Z294⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5298,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u76 Z2288 76),Z5984,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3412,(R Z6875 u40 40),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z575 76),(R Z4933 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1547 u90 90),(R Z5439 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2613,Z6352,Z2613,Z2613⟩,⟨Z3651,Z7050,Z3651,Z3651⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5064 u84 84) u107 107),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u98 Z1761 98),(R (R Z5586 u63 63) u127 127),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u62 Z2777 62),Z6596,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3874,Z7323,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4326,Z7615,(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5204 u90 90) u117 117),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z5796 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6804,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4646 u63 63) u109 109) u127 127),Z7796,(R u71 Z326 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5343 u90 90) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2401,Z6036,Z2401,Z2401⟩,⟨Z3458,Z6897,Z3458,Z3458⟩⟩,⟨⟨Z606,Z4968,Z606,Z606⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5475 u107 107),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2647,(R Z6411 u28 28),Z2647,Z2647⟩,⟨Z3732,(R Z7164 u40 40),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z847 65),(R Z5088 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1826,(R Z5619 u107 107),Z1826,Z1826⟩,⟨(R Z2851 u63 63),(R Z6683 u40 40),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z4092 u109 109),(R Z7388 u40 40),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4400,(R Z7691 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R Z5238 u107 107),Z1112,Z1112⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3303 126),Z6826,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4691 u63 63) u127 127),(R Z7848 u40 40),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1376,(R (R Z5369 u90 90) u117 117),Z1376,Z1376⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),Z6124,(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3528,(R Z6954 u40 40),Z3528,Z3528⟩⟩,⟨⟨Z659,(R (R Z5001 u63 63) u127 127),Z659,Z659⟩,⟨(R u80 Z1646 80),(R Z5499 u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u56 Z2672 56),(R Z6475 u40 40),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3778,(R Z7217 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z887,(R (R Z5119 u84 84) u109 109),Z887,Z887⟩,⟨(R u98 Z1857 98),(R (R Z5652 u63 63) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u57 Z2943 57),Z6724,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4144 u84 84),Z7515,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4196,Z7569,(R u1 Z13 1)⟩,⟨(R Z969 u87 87),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1945 u34 34) u40 40),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨Z3018,Z6753,Z3018,Z3018⟩⟩,⟨⟨Z247,Z4508,(R (R Z7736 u28 28) u40 40),Z247⟩,⟨(R u7 Z1146 7),(R (R Z5281 u107 107) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5906,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3355,Z6853,Z3355,Z3355⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z4913 u84 84) u109 109),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1487,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1487,Z1487⟩,⟨(R u121 Z2548 121),Z6244,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z6999 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5045,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u98 Z1741 98),(R Z5559 u109 109),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2722,(R (R Z6549 u28 28) u40 40),Z2722,Z2722⟩,⟨Z3837,Z7274,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4278 u90 90) u107 107),(R Z7593 u28 28),(R u65 Z29 65)⟩,⟨Z1032,(R Z5185 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5736,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3104,(R Z6774 u40 40),Z3104,Z3104⟩⟩,⟨⟨Z298,(R Z4603 u107 107),(R Z7765 u28 28),Z298⟩,⟨(R u57 Z1239 57),(R (R Z5306 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z6001,Z2310,Z2310⟩,⟨Z3422,Z6882,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z580 76),(R Z4940 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1559,Z5447,Z1559,Z1559⟩,⟨Z2626,Z6360,Z2626,Z2626⟩,⟨Z3666,Z7096,Z3666,Z3666⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5069 u84 84) u117 117),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1787,Z5591,Z1787,Z1787⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6644,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3878,Z7330,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4344,Z7630,(R u65 Z66 65)⟩,⟨Z1083,(R Z5213 u107 107),Z1083,Z1083⟩,⟨Z2058,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2058,Z2058⟩,⟨(R u62 Z3181 62),Z6809,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4660 u117 117),(R Z7824 u40 40),(R (R u71 Z333 71) u87 87)⟩,⟨Z1355,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1355,Z1355⟩,⟨(R Z2426 u63 63),Z6056,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3498,Z6904,Z3498,Z3498⟩⟩,⟨⟨Z621,Z4979,Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5480 u63 63) u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6428,Z2657,Z2657⟩,⟨Z3738,Z7168,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z854 65),(R Z5095 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1839 u34 34) u40 40),(R Z5626 u109 109),(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6692,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4102,(R Z7491 u28 28),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4419 u63 63) u127 127),(R Z7695 u28 28),(R Z162 u12 12)⟩,⟨Z1118,(R Z5243 u117 117),Z1118,Z1118⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5839 u117 117),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3318,(R Z6834 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4706 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,(R (R Z5383 u90 90) u107 107),Z1389,Z1389⟩,⟨(R u80 Z2489 80),(R Z6152 u40 40),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3545,(R Z6961 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z679 80),Z5006,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1652 80),Z5509,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u56 Z2679 56),Z6488,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3786,(R Z7238 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5125 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1869,Z5658,Z1869,Z1869⟩,⟨(R u57 Z2947 57),Z6731,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4156 u84 84) u107 107),Z7519,(R (R Z4156 u84 84) u107 107),(R (R Z4156 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4212,Z7577,(R u1 Z17 1)⟩,⟨Z976,(R (R (R Z5168 u84 84) u109 109) u117 117),Z976,Z976⟩,⟨(R u98 Z1951 98),(R Z5719 u107 107),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z3032 57),Z6758,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z269,Z4528,(R Z7751 u28 28),Z269⟩,⟨Z1193,(R Z5287 u109 109),Z1193,Z1193⟩,⟨(R u106 Z2280 106),Z5942,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3373,(R Z6864 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R Z514 u12 12),(R Z4919 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1498,Z5420,Z1498,Z1498⟩,⟨Z2582,Z6260,Z2582,Z2582⟩,⟨Z3618,Z7019,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z5568 u117 117),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2732,(R Z6560 u28 28),Z2732,Z2732⟩,⟨Z3860,Z7287,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4296 u90 90),Z7598,(R u65 Z33 65)⟩,⟨Z1046,(R Z5193 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R (R Z5742 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3116,Z6794,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4618 u63 63) u107 107) u127 127),Z7779,(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),(R Z5315 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2319,(R Z6012 u40 40),Z2319,Z2319⟩,⟨Z3428,Z6888,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z588 76),(R Z4946 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1579 u63 63),(R Z5456 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2634,Z6380,Z2634,Z2634⟩,⟨Z3674,(R Z7123 u40 40),Z3674,Z3674⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5075 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5599 u107 107),Z1791,Z1791⟩,⟨(R u62 Z2792 62),Z6660,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3966,Z7344,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4356 u117 117),Z7636,(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1100 u30 30),(R Z5218 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2078,(R Z5817 u109 109),Z2078,Z2078⟩,⟨(R u126 Z3195 126),Z6815,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4671 u63 63) u127 127),Z7830,(R u7 Z340 7)⟩,⟨Z1361,(R Z5357 u90 90),Z1361,Z1361⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6076,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3505,Z6919,Z3505,Z3505⟩⟩,⟨⟨Z631,Z4985,Z631,Z631⟩,⟨Z1634,(R (R Z5484 u109 109) u117 117),Z1634,Z1634⟩,⟨Z2662,Z6440,Z2662,Z2662⟩,⟨Z3757,Z7179,Z3757,Z3757⟩⟩,⟨⟨Z866,(R (R (R Z5101 u63 63) u84 84) u127 127),Z866,Z866⟩,⟨(R u98 Z1847 98),(R Z5634 u117 117),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u56 Z2885 56),Z6713,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R (R Z4120 u63 63) u127 127),Z7499,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4447,Z7701,(R Z166 u12 12)⟩,⟨Z1124,(R Z5249 u107 107),Z1124,Z1124⟩,⟨Z2200,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2200,Z2200⟩,⟨Z3323,Z6838,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1393,Z1393⟩,⟨(R u80 Z2500 80),Z6180,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3568,Z6976,Z3568,Z3568⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z5021 u107 107) u109 109),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1677 1),Z5525,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 Z2683 56),Z6508,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3806,Z7245,Z3806,Z3806⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5131 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1885,(R (R Z5676 u107 107) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2956 121),(R Z6738 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4170 u84 84),(R Z7527 u28 28),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4239 u117 117),(R Z7583 u40 40),(R u65 Z21 65)⟩,⟨Z983,(R Z5173 u84 84),Z983,Z983⟩,⟨(R u98 Z1962 98),(R Z5726 u109 109),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z3048 121),Z6762,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z287,(R (R Z4551 u63 63) u127 127),(R Z7756 u28 28),Z287⟩,⟨(R u56 Z1202 56),Z5292,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z5968,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3385,(R Z6869 u40 40),Z3385,Z3385⟩⟩,⟨⟨Z519,Z4926,Z519,Z519⟩,⟨(R u126 Z1536 126),(R Z5427 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u98 Z2589 98),Z6280,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3644,Z7031,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z787 80),(R Z5059 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u98 Z1754 98),(R Z5577 u117 117),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2743,Z6580,Z2743,Z2743⟩,⟨Z3864,Z7309,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7603,(R u1 Z37 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5199 u90 90) u107 107),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2016 71),(R (R Z5752 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u122 122),Z6800,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4630 u109 109),(R Z7787 u40 40),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R Z5321 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2358 62),Z6028,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,Z6892,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z592 76),Z4959,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1591,(R Z5460 u117 117),Z1591,Z1591⟩,⟨Z2643,Z6404,Z2643,Z2643⟩,⟨Z3722,Z7154,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5081 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1815 u107 107),(R Z5604 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6675 u40 40),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4064,Z7366,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4376,(R Z7650 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1104,(R Z5227 u109 109),Z1104,Z1104⟩,⟨(R Z2082 u120 120),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3203 126),(R Z6819 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4680 u117 117),Z7840,(R u71 Z364 71)⟩,⟨Z1369,(R (R Z5364 u90 90) u107 107),Z1369,Z1369⟩,⟨Z2454,Z6100,Z2454,Z2454⟩,⟨Z3519,Z6926,Z3519,Z3519⟩⟩,⟨⟨(R Z650 u109 109),(R Z4994 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1641,(R Z5490 u117 117),Z1641,Z1641⟩,⟨Z2666,(R Z6456 u28 28),Z2666,Z2666⟩,⟨Z3763,Z7204,Z3763,Z3763⟩⟩,⟨⟨Z879,(R Z5108 u84 84),Z879,Z879⟩,⟨Z1851,(R (R Z5642 u63 63) u127 127),Z1851,Z1851⟩,⟨(R u57 Z2938 57),Z6719,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4130 u84 84),Z7508,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4466 u63 63) u127 127),Z7714,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R Z5259 u107 107),Z1128,Z1128⟩,⟨Z2208,(R (R Z5856 u63 63) u127 127),Z2208,Z2208⟩,⟨Z3328,(R Z6844 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4731 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1439 76),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2512 57),(R Z6196 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,(R Z6982 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R Z5029 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5534 u109 109),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2694,Z6520,Z2694,Z2694⟩,⟨Z3826,(R Z7253 u28 28),Z3826,Z3826⟩⟩,⟨⟨Z940,(R (R (R Z5137 u63 63) u84 84) u127 127),Z940,Z940⟩,⟨Z1895,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2960 121),Z6744,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7536,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7558 u40 40),(R u1 Z7 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5146 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5696,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6750,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4484 u109 109),Z7727,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5278 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R (R Z5868 u63 63) u127 127),Z2248,Z2248⟩,⟨Z3351,Z6850,Z3351,Z3351⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4907 u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R Z1469 u30 30),(R (R Z5404 u90 90) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2541 121),Z6224,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z6990,Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5038 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1703 65),(R Z5552 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6536 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3832,Z7262,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4256 u90 90),(R Z7590 u28 28),(R u65 Z26 65)⟩,⟨(R Z996 u28 28),(R Z5181 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1977,Z5732,Z1977,Z1977⟩,⟨(R (R Z3093 u28 28) u64 64),Z6768,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z295,(R Z4598 u107 107),(R (R Z7762 u28 28) u40 40),Z295⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5299 u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2299,Z5988,Z2299,Z2299⟩,⟨Z3413,(R Z6876 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4937 u90 90),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1553,(R (R Z5442 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2619,Z6356,Z2619,Z2619⟩,⟨Z3656,Z7082,Z3656,Z3656⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5066 u84 84),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨(R u62 Z2780 62),Z6600,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3875,Z7325,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4328,Z7616,(R u65 Z62 65)⟩,⟨Z1077,(R Z5206 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R (R Z5798 u107 107) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6806,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4647 u63 63) u109 109) u127 127),Z7819,(R u71 Z327 71)⟩,⟨Z1341,(R (R Z5344 u90 90) u109 109),Z1341,Z1341⟩,⟨Z2402,Z6040,Z2402,Z2402⟩,⟨Z3488,Z6898,Z3488,Z3488⟩⟩,⟨⟨Z609,(R Z4971 u109 109),Z609,Z609⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5476 u107 107),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2648,(R Z6412 u28 28),Z2648,Z2648⟩,⟨Z3733,(R Z7165 u40 40),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z849 65),(R Z5090 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R (R Z5621 u107 107) u117 117),Z1827,Z1827⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6684 u40 40),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4098,Z7392,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4408 u117 117),(R (R Z7692 u28 28) u40 40),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,Z5240,Z1113,Z1113⟩,⟨(R u106 (R u98 Z2164 98) 106),(R (R Z5833 u109 109) u117 117),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R u126 Z3306 126),(R Z6829 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4692 u63 63) u127 127),Z7849,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1384,(R Z5371 u90 90),Z1384,Z1384⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),Z6128,(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,⟨Z3530,Z6955,Z3530,Z3530⟩⟩,⟨⟨Z670,(R Z5003 u107 107),Z670,Z670⟩,⟨(R u80 Z1649 80),(R (R Z5502 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u56 Z2673 56),(R Z6476 u40 40),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3780,Z7218,Z3780,Z3780⟩⟩,⟨⟨Z897,(R Z5120 u84 84),Z897,Z897⟩,⟨(R u98 Z1860 98),(R Z5654 u107 107),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u57 Z2944 57),(R Z6726 u40 40),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4146 u84 84),Z7516,(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4197,Z7572,(R u1 Z14 1)⟩,⟨Z971,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z971,Z971⟩,⟨(R Z1948 u40 40),(R (R Z5707 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z3020 57),(R Z6754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z265,(R (R Z4510 u63 63) u127 127),(R Z7737 u28 28),Z265⟩,⟨(R u7 Z1148 7),(R Z5283 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2265 u12 12) u42 42),Z5918,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3357,Z6854,Z3357,Z3357⟩⟩,⟨⟨(R u106 Z484 106),(R Z4914 u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1495,(R (R Z5413 u90 90) u117 117),Z1495,Z1495⟩,⟨Z2560,Z6248,Z2560,Z2560⟩,⟨Z3615,Z7016,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5046 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 (R u98 Z1743 98) 106),(R Z5561 u109 109),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨Z2723,(R (R Z6551 u28 28) u40 40),Z2723,Z2723⟩,⟨Z3854,Z7276,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4290 u90 90),(R Z7594 u28 28),(R u65 Z30 65)⟩,⟨Z1038,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3105,Z6775,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4608 u107 107) u117 117),(R Z7768 u28 28),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R Z5308 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,Z6004,Z2313,Z2313⟩,⟨Z3424,Z6884,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4941 u90 90),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1574,Z5449,Z1574,Z1574⟩,⟨Z2630,(R Z6364 u28 28),Z2630,Z2630⟩,⟨Z3668,(R Z7097 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5071 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1788,Z5592,Z1788,Z1788⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6648,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3879,Z7332,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4346,Z7631,(R u65 Z67 65)⟩,⟨Z1088,Z5215,Z1088,Z1088⟩,⟨Z2069,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2069,Z2069⟩,⟨(R u62 Z3182 62),Z6811,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z334,Z4666,(R Z7825 u40 40),Z334⟩,⟨Z1358,(R Z5352 u90 90),Z1358,Z1358⟩,⟨(R Z2427 u63 63),Z6060,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3500,Z6905,Z3500,Z3500⟩⟩,⟨⟨Z623,Z4980,Z623,Z623⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5481 u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z6431 u40 40),Z2658,Z2658⟩,⟨Z3739,Z7170,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z856 65),(R Z5096 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1843 u40 40),(R (R Z5628 u109 109) u117 117),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6700,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨(R Z4108 u117 117),Z7494,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4420 u63 63) u127 127),(R Z7696 u28 28),(R Z163 u12 12)⟩,⟨Z1119,Z5245,Z1119,Z1119⟩,⟨Z2194,(R (R Z5842 u63 63) u127 127),Z2194,Z2194⟩,⟨Z3319,Z6835,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4707 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,(R (R Z5384 u90 90) u107 107),Z1390,Z1390⟩,⟨(R u80 Z2490 80),Z6160,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3563,Z6964,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z680 80),Z5007,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1654,(R Z5517 u117 117),Z1654,Z1654⟩,⟨Z2680,Z6492,Z2680,Z2680⟩,⟨Z3789,Z7239,Z3789,Z3789⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,(R Z5659 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2948 57),Z6734,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4162 u84 84),Z7520,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4224 u109 109),(R Z7578 u28 28),(R u1 Z18 1)⟩,⟨Z977,(R (R Z5170 u84 84) u109 109),Z977,Z977⟩,⟨Z1954,(R (R Z5721 u107 107) u117 117),Z1954,Z1954⟩,⟨(R u57 Z3033 57),(R Z6759 u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z270,Z4530,(R Z7752 u28 28),Z270⟩,⟨(R u56 Z1195 56),(R (R Z5288 u109 109) u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z5956,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3375,Z6865,Z3375,Z3375⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1499,(R Z5423 u109 109),Z1499,Z1499⟩,⟨(R Z2584 u34 34),Z6268,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3619,Z7020,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5056 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1750 98),(R (R Z5571 u63 63) u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2735,(R Z6564 u28 28),Z2735,Z2735⟩,⟨Z3861,Z7288,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4306 u90 90),Z7599,(R u65 Z34 65)⟩,⟨Z1047,(R Z5195 u90 90),Z1047,Z1047⟩,⟨(R u71 Z2010 71),(R (R Z5746 u63 63) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3117,Z6795,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4619 u63 63) u107 107) u127 127),Z7780,(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z5316 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,Z6016,Z2320,Z2320⟩,⟨Z3430,Z6889,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4950 u90 90),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1580,Z5457,Z1580,Z1580⟩,⟨Z2635,(R Z6384 u40 40),Z2635,Z2635⟩,⟨Z3675,(R (R Z7132 u28 28) u40 40),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5076 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R Z5600 u109 109),Z1797,Z1797⟩,⟨(R u126 Z2815 126),Z6664,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4052 u84 84),Z7346,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4364,Z7639,(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1101 u30 30),Z5220,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2079 u120 120),(R Z5818 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3197 126),Z6816,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4672 u63 63) u127 127),Z7831,(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R Z5358 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6080,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3509,Z6920,Z3509,Z3509⟩⟩,⟨⟨Z646,(R Z4987 u117 117),Z646,Z646⟩,⟨Z1637,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1637,Z1637⟩,⟨Z2663,Z6444,Z2663,Z2663⟩,⟨Z3759,Z7185,Z3759,Z3759⟩⟩,⟨⟨Z869,(R Z5102 u84 84),Z869,Z869⟩,⟨(R u98 Z1848 98),(R (R Z5637 u63 63) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6714,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨(R Z4122 u84 84),Z7501,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4452,Z7702,(R u76 Z185 76)⟩,⟨Z1125,Z5253,Z1125,Z1125⟩,⟨Z2202,(R (R Z5852 u63 63) u127 127),Z2202,Z2202⟩,⟨Z3324,(R Z6841 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1426 76),(R (R Z5390 u90 90) u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2501 u110 110),Z6184,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3570,Z6978,Z3570,Z3570⟩⟩,⟨⟨(R Z703 u110 110),(R Z5023 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1678 1),Z5527,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 Z2684 56),Z6512,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3808,(R Z7248 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z917,(R Z5132 u84 84),Z917,Z917⟩,⟨Z1888,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z6739,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4171 u84 84),(R Z7528 u28 28),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4240 u117 117),Z7584,(R u65 Z22 65)⟩,⟨Z986,(R (R Z5174 u84 84) u117 117),Z986,Z986⟩,⟨(R u98 Z1963 98),(R Z5727 u109 109),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z3059 121),Z6763,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z290,(R (R Z4590 u107 107) u109 109),(R Z7757 u28 28),Z290⟩,⟨Z1203,Z5293,Z1203,Z1203⟩,⟨Z2285,Z5976,Z2285,Z2285⟩,⟨Z3386,Z6870,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z525 76),(R Z4929 u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1541 126),(R (R Z5430 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u98 Z2598 98),Z6284,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3645,Z7046,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z788 80),(R Z5060 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R (R Z5580 u63 63) u127 127),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2744,(R Z6584 u40 40),Z2744,Z2744⟩,⟨Z3866,Z7313,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4312 u63 63) u90 90) u127 127),Z7604,(R u1 Z38 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5200 u90 90) u109 109),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u71 Z2018 71),(R (R Z5790 u107 107) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3121 u122 122),(R Z6801 u40 40),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4636 u109 109) u117 117),(R Z7788 u40 40),(R u71 Z320 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),Z6029,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,Z6894,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z596 76),Z4960,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1600 u87 87),(R (R Z5463 u63 63) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2644,Z6407,Z2644,Z2644⟩,⟨Z3725,Z7155,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5082 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R (R Z5607 u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2825,(R Z6676 u40 40),Z2825,Z2825⟩,⟨Z4068,Z7367,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4380,Z7685,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5229,Z1105,Z1105⟩,⟨Z2083,(R (R Z5824 u109 109) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3208 126),Z6820,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4686,(R Z7843 u40 40),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1372,(R (R Z5365 u90 90) u109 109),Z1372,Z1372⟩,⟨(R (R Z2475 u40 40) u64 64),Z6104,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3521,Z6929,Z3521,Z3521⟩⟩,⟨⟨(R Z651 u109 109),Z4995,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u80 Z1642 80),(R (R Z5493 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u56 Z2667 56),Z6460,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3764,Z7208,Z3764,Z3764⟩⟩,⟨⟨Z881,(R (R Z5111 u84 84) u117 117),Z881,Z881⟩,⟨Z1854,(R Z5643 u117 117),Z1854,Z1854⟩,⟨(R u57 Z2939 57),Z6720,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4132 u84 84),Z7510,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4467 u63 63) u127 127),Z7715,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5260 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R Z5858 u117 117),Z2210,Z2210⟩,⟨Z3331,(R Z6845 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z436,(R (R Z4732 u63 63) u127 127),Z436,Z436⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5397 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2515 57),Z6200,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,Z6985,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R Z5030 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5535,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2695,Z6521,Z2695,Z2695⟩,⟨Z3827,(R Z7254 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z942,(R (R Z5139 u84 84) u107 107),Z942,Z942⟩,⟨Z1897,Z5688,Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z6745,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4182 u84 84),(R Z7547 u40 40),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32109 ok32109)
