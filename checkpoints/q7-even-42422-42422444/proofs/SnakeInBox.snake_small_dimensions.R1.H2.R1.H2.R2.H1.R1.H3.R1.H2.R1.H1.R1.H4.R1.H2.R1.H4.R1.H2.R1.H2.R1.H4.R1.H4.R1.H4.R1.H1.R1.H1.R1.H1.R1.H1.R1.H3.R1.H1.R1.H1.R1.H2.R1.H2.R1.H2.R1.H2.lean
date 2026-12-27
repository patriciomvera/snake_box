import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s23212 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548535836) (lf 90117) (lf 90117)) (node (lf 8707709976289488486564) (lf 125352782102604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1117015867454554312) (lf 7969849206241004863510) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3350935)) (node (node (lf 13422895236) (lf 126450683035688) (lf 13422895236) (lf 13422895236)) (node (lf 136352328261814) (lf 1103492970386636836) (lf 136352328261814) (lf 136352328261814)) (node (lf 57731139018789) (lf 882806693846089776) (lf 57731139018789) (lf 57731139018789)) (lf 3482023)) (node (node (lf 100615985488019) (lf 12885639232) (lf 100615985488019) (lf 100615985488019)) (node (lf 125908377182403) (lf 6125057697579801018376) (lf 125908377182403) (lf 125908377182403)) (lf 13503584176538449985582) (lf 15033524320)) (node (node (lf 11208532131) (lf 8486511180285328752694) (lf 11208532131) (lf 11208532131)) (node (lf 1958095) (lf 738667311682322444) (lf 1958095) (lf 1958095)) (lf 2007277) (lf 15301640216))) (node (node (node (lf 1335431) (lf 1008900880973791272) (lf 1335431) (lf 1335431)) (node (lf 11879702699) (lf 1117009264277127252) (lf 11879702699) (lf 11879702699)) (node (lf 6241869901) (lf 7305658340891777351716) (lf 6241869901) (lf 6241869901)) (lf 3293515)) (node (node (lf 774704907278172292) (lf 116559775957036) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 69823350956063) (lf 118759604838488) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029808136231) (lf 999907981276201030) (lf 61029808136231) (lf 61029808136231)) (lf 3391869)) (node (node (lf 10404098780955983101962) (lf 737356) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8486430125394151096454) (lf 7305676339897124077576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 111830139851395718072385586) (lf 1035927979182309430)) (node (node (lf 1026915284114751620) (lf 8486529200181396406336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916739) (lf 6493929535256949604372) (lf 14295916739) (lf 14295916739)) (lf 3178761) (lf 1026943867054456856))) (node (node (node (lf 9463472261) (lf 1032232) (lf 9463472261) (lf 9463472261)) (node (lf 11879702701) (lf 123153758896224) (lf 11879702701) (lf 11879702701)) (node (lf 6376087631) (lf 972867686445547556) (lf 6376087631) (lf 6376087631)) (lf 3391835)) (node (node (lf 1695919) (lf 94565114150956) (lf 1695919) (lf 1695919)) (node (lf 106115691421873) (lf 5460866824533992112136) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500755045) (lf 909835983359918150) (lf 66527500755045) (lf 66527500755045)) (lf 1138712)) (node (node (lf 10537312397) (lf 15435874394) (lf 10537312397) (lf 10537312397)) (node (lf 119310502125765) (lf 7305793433487435923464) (lf 119310502125765) (lf 119310502125765)) (lf 2007253) (lf 123152416636939)) (node (node (lf 57727112241189) (lf 9150539933640156676168) (lf 57727112241189) (lf 57727112241189)) (node (lf 9002984002601856041108) (lf 882806691967041556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293463) (lf 774704904928591900))) (node (node (node (lf 1237127) (lf 1117002666804314152) (lf 1237127) (lf 1237127)) (node (lf 101717107859607) (lf 134702523580428) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 7969876236634862157862) (lf 1843423) (lf 1843423)) (lf 3539301)) (node (node (lf 14161240211) (lf 1035922479409578028) (lf 14161240211) (lf 14161240211)) (node (lf 15235326147) (lf 5682272789415183171592) (lf 15235326147) (lf 15235326147)) (lf 109412288167125515646877738) (lf 125353654517800)) (node (node (lf 1826975) (lf 16643981418) (lf 1826975) (lf 1826975)) (node (lf 59928551710789) (lf 6124985642184786214924) (lf 59928551710789) (lf 59928551710789)) (lf 1693419988264583272) (lf 85767007469592)) (node (node (lf 783720904639398026) (lf 1035944469373550668) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510288921) (lf 6125057705276382412822) (lf 6510288921) (lf 6510288921)) (lf 3309863) (lf 7822239228152575868956)))) (node (node (node (node (lf 286731) (lf 1035913683048022044) (lf 286731) (lf 286731)) (node (lf 8707709976289488437388) (lf 8456585292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136354476007624) (lf 891795196571336726) (lf 136354476007624) (lf 136354476007624)) (lf 3522881)) (node (node (lf 352267) (lf 123153758814248) (lf 352267) (lf 352267)) (node (lf 104466222563482) (lf 1103500667102363686) (lf 104466222563482) (lf 104466222563482)) (node (lf 107598678076773038304034852) (lf 7305793455477668479024) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3506547)) (node (node (lf 100066162565254) (lf 136352327729216) (lf 100066162565254) (lf 100066162565254)) (node (lf 125908377182341) (lf 7969732104954111623176) (lf 125908377182341) (lf 125908377182341)) (lf 16040911023) (lf 15436177510)) (node (node (lf 11476983971) (lf 8412616123096857378880) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 7969786150348663422988) (lf 14966972615) (lf 14966972615)) (lf 1810621) (lf 1032216))) (node (node (node (lf 1597579) (lf 94566456066088) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 1117015860944044122) (lf 11745452199) (lf 11745452199)) (node (lf 6510321693) (lf 828759099465662500) (lf 6510321693) (lf 6510321693)) (lf 3490125)) (node (node (lf 253969) (lf 126455380754476) (lf 253969) (lf 253969)) (node (lf 12953575607) (lf 134702925938750) (lf 12953575607) (lf 12953575607)) (node (lf 131407143526599) (lf 111063023288394) (lf 131407143526599) (lf 131407143526599)) (lf 3506557)) (node (node (lf 10671595675) (lf 868428) (lf 10671595675) (lf 10671595675)) (node (lf 1646665) (lf 7305703361494888349704) (lf 1646665) (lf 1646665)) (lf 2023651) (lf 123154631229516)) (node (node (lf 88859811084653856798556166) (lf 105561572851776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726248130400632900) (lf 6493992585651732906004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293449) (lf 85767007567900))) (node (node (node (lf 10000375941) (lf 1008906378532012072) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 1117018059967381604) (lf 1466419) (lf 1466419)) (node (lf 15034212510) (lf 7969786164642314584102) (lf 15034212510) (lf 15034212510)) (lf 3318163)) (node (node (lf 3288473609) (lf 954857686116761644) (lf 3288473609) (lf 3288473609)) (node (lf 12953575601) (lf 7969624018563054534664) (lf 12953575601) (lf 12953575601)) (node (lf 66527500754985) (lf 8781650087062056714310) (lf 66527500754985) (lf 66527500754985)) (lf 126452897726488)) (node (node (lf 14832345229) (lf 125359358771296) (lf 14832345229) (lf 14832345229)) (node (lf 119310502125705) (lf 7969885227341442498568) (lf 119310502125705) (lf 119310502125705)) (lf 8121147447) (lf 123153758814219)) (node (node (lf 26940786647049) (lf 8412724213885960978504) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376071191) (lf 101165002719252) (lf 6376071191) (lf 6376071191)) (lf 3195163) (lf 109961632350236))) (node (node (node (lf 22541666230281) (lf 125351037075496) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015642742935) (lf 1103492968776024076) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843417) (lf 8191327237512327004198) (lf 1843417) (lf 1843417)) (lf 3309929)) (node (node (lf 83418980732527781374738436) (lf 109963377180726) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14161633475) (lf 6493929528659879837704) (lf 14161633475) (lf 14161633475)) (lf 7315742797) (lf 11543863340)) (node (node (lf 14966841503) (lf 8412616117599299239990) (lf 14966841503) (lf 14966841503)) (node (lf 100344827939107644646129676) (lf 7010429357724455305228) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 136905708437720) (lf 327704)) (node (node (lf 24741897609229) (lf 123151745499212) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332425) (lf 828753600967917590) (lf 53332287332425) (lf 53332287332425)) (lf 3244331) (lf 7822320292945868685340)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486511165991677591580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 116555346821204) (lf 4228259887) (lf 4228259887)) (node (lf 50033349713947) (lf 999881587628425238) (lf 50033349713947) (lf 50033349713947)) (lf 3211591)) (node (node (lf 1400971) (lf 1117019159478976552) (lf 1400971) (lf 1400971)) (node (lf 1581245) (lf 1103489672657010736) (lf 1581245) (lf 1581245)) (node (lf 1099008066820260004) (lf 8191327243009885143088) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424633)) (node (node (lf 48929945346057) (lf 13422510152) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412670170696942895236) (lf 6494001586253917896712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1941681) (lf 16644104312)) (node (node (lf 1351717) (lf 1026926274868248640) (lf 1351717) (lf 1351717)) (node (lf 1695945) (lf 101164465848332) (lf 1695945) (lf 1695945)) (lf 14093884496544902529086) (lf 1008916274136809496))) (node (node (node (lf 7158066364012550996100) (lf 622632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 126452293746778) (lf 16040452263) (lf 16040452263)) (node (lf 15101305045) (lf 855785095276511268) (lf 15101305045) (lf 15101305045)) (lf 3473749)) (node (node (lf 1302667) (lf 7822239236948668891180) (lf 1302667) (lf 1302667)) (node (lf 106115691372703) (lf 1103500669249847366) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805726941351) (lf 122058139566174) (lf 135805726941351) (lf 135805726941351)) (lf 3408255)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (node (lf 57730333745223) (lf 855785093397463048) (lf 57730333745223) (lf 57730333745223)) (lf 1859763) (lf 1117009265149542484)) (node (node (lf 127005875364007) (lf 1026930672914759752) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311307530389) (lf 6494001592850987663380) (lf 119311307530389) (lf 119311307530389)) (lf 3162383) (lf 85769020833820))) (node (node (node (lf 13221666949) (lf 1026926274868150312) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 136347898544234) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 882806693175001126) (lf 1843297) (lf 1843297)) (lf 3490145)) (node (node (lf 10134659219) (lf 1035922479141044268) (lf 10134659219) (lf 10134659219)) (node (lf 12953526449) (lf 6124985639985762959368) (lf 12953526449) (lf 12953526449)) (node (lf 57731139051561) (lf 1071975465952804952) (lf 57731139051561) (lf 57731139051561)) (lf 327687)) (node (node (lf 4228112411) (lf 15033417824) (lf 4228112411) (lf 4228112411)) (node (lf 972888033719779464) (lf 8191264170624869285896) (lf 972888033719779464) (lf 972888033719779464)) (lf 974951) (lf 126452897759334)) (node (node (lf 10920940888539839889416) (lf 1026930673317609544) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12618104422856315781142) (lf 8191246162823429537812) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3375389) (lf 123155772080156))) (node (node (node (lf 79791760533807327459983364) (lf 116554273030184) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 9076626847213796245654) (lf 1103512759985618956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 7969786166841337839658) (lf 7181492323) (lf 7181492323)) (lf 3441003)) (node (node (lf 116558702747794) (lf 123157516910646) (lf 116558702747794) (lf 116558702747794)) (node (lf 46734412161093) (lf 7305586267904576503816) (lf 46734412161093) (lf 46734412161093)) (lf 7315497005) (lf 12885426187)) (node (node (lf 15101075613) (lf 954863182198439990) (lf 15101075613) (lf 15101075613)) (node (lf 6375989323) (lf 7969660049559096819724) (lf 6375989323) (lf 6375989323)) (lf 136905573990584) (lf 1116987273641295896)) (node (node (lf 95119232770189) (lf 136347495645260) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972287513) (lf 7969759134248457289750) (lf 48933972287513) (lf 48933972287513)) (lf 3522861) (lf 8486403079600620503068)))) (node (node (node (node (lf 1335429) (lf 1035913684658733084) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 9150593983432754987092) (lf 7449468971) (lf 7449468971)) (node (lf 104576584816600607743361050) (lf 101165405372442) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3342663)) (node (node (lf 42334217805837) (lf 100067101294636) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953559197) (lf 134703329247300) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 891820490707484740) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 1261056275853262856) (lf 13422641224) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 98531217785703672605851654) (lf 7969741112153366380552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974931) (lf 1032203)) (node (node (lf 94569074278532) (lf 1008911876090445888) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 8191327223218675843084) (lf 1728595) (lf 1728595)) (lf 3252619) (lf 136347495530520))) (node (node (node (lf 2483101701) (lf 15301640232) (lf 2483101701) (lf 2483101701)) (node (lf 26941055115281) (lf 8486529217773582450784) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510338139) (lf 882795693897973796) (lf 6510338139) (lf 6510338139)) (lf 3408215)) (node (node (lf 1433735) (lf 954857684640301100) (lf 1433735) (lf 1433735)) (node (lf 1581121) (lf 1103503968992739416) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 8191327254005001420868) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539327)) (node (node (lf 1279072873654419468) (lf 136353669906516) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 48933166948361) (lf 999900281473581064) (lf 48933166948361) (lf 48933166948361)) (lf 958565) (lf 136348770959450)) (node (node (lf 1035927981531652230) (lf 954873078205808712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307415701) (lf 747678908983590932) (lf 119311307415701) (lf 119311307415701)) (lf 3326223) (lf 774704902915325980))) (node (node (node (lf 188423) (lf 1008916274136809512) (lf 188423) (lf 188423)) (node (lf 101717107957927) (lf 1103500665089097736) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556802136) (lf 999900283486847014) (lf 193520556802136) (lf 193520556802136)) (lf 3391845)) (node (node (lf 10403111059) (lf 1008900882987483180) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 7305577260705321746440) (lf 5033746499) (lf 5033746499)) (lf 13282196222757367775272) (lf 100064618266664)) (node (node (lf 6375858207) (lf 15301853284) (lf 6375858207) (lf 6375858207)) (node (lf 113263322349706) (lf 999873891047030792) (lf 113263322349706) (lf 113263322349706)) (lf 16712130743) (lf 8456585227)) (node (node (lf 90068884478223274941366282) (lf 1035937873914544200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8120901717) (lf 999880488116797460) (lf 8120901717) (lf 8120901717)) (lf 3162407) (lf 136349911810076))) (node (node (node (lf 9195012228) (lf 116555346772008) (lf 9195012228) (lf 9195012228)) (node (lf 12886417590) (lf 1103478675795738646) (lf 12886417590) (lf 12886417590)) (node (lf 15504007363) (lf 909820590197129258) (lf 15504007363) (lf 15504007363)) (lf 3244399)) (node (node (lf 1237015) (lf 12214845494) (lf 1237015) (lf 1237015)) (node (lf 97926090784102505085681668) (lf 675614717875765256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1957999) (lf 14227767307)) (node (node (lf 15033958556) (lf 8412670160794827784246) (lf 15033958556) (lf 15033958556)) (node (lf 7449862223) (lf 7969669056758351577100) (lf 7449862223) (lf 7449862223)) (lf 1007725) (lf 622616)) (node (node (lf 130304007577741) (lf 123152416637004) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709622493385) (lf 909828289865531414) (lf 123709622493385) (lf 123709622493385)) (lf 3309873) (lf 1008892084881031196))))) (node (node (node (node (node (lf 155653) (lf 85770363306012) (lf 155653) (lf 155653)) (node (lf 8707655931444491223180) (lf 126450951569484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159866671304) (lf 8191210135125922136086) (lf 123159866671304) (lf 123159866671304)) (lf 3408193)) (node (node (lf 1138699) (lf 1026943867054456872) (lf 1138699) (lf 1138699)) (node (lf 16644571321) (lf 1103500666968145956) (lf 16644571321) (lf 16644571321)) (node (lf 107598678076773038304280644) (lf 972878686393663536) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359091)) (node (node (lf 819742003734659206) (lf 125357211287616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125908377215173) (lf 6493992579054663139336) (lf 125908377215173) (lf 125908377215173)) (lf 13503584176538181550126) (lf 15301640203)) (node (node (lf 11476967587) (lf 1026920777712959542) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 828753600296828940) (lf 13893198023) (lf 13893198023)) (lf 2007229) (lf 15435874328))) (node (node (node (lf 1597575) (lf 1026915279751708712) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 1026943867054456922) (lf 11879702695) (lf 11879702695)) (node (lf 6241869853) (lf 7969741127546529169444) (lf 6241869853) (lf 6241869853)) (lf 3342667)) (node (node (lf 85771370446980) (lf 11543461932) (lf 85771370446980) (lf 85771370446980)) (node (lf 11732417495893667069982) (lf 134705074077790) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 108203214782563847118798918) (lf 108864000032838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3416479)) (node (node (lf 85232590831888008332066826) (lf 15033172044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1035937878814244998) (lf 7969759126551875895304) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023669) (lf 1008916276754251848)) (node (node (lf 125355869642884) (lf 1026926275271098432) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916691) (lf 828744804740546580) (lf 14295916691) (lf 14295916691)) (lf 3211529) (lf 1117015860944044056))) (node (node (node (lf 10000343173) (lf 900819985864507432) (lf 10000343173) (lf 10000343173)) (node (lf 12953460911) (lf 1117015861346893920) (lf 12953460911) (lf 12953460911)) (node (lf 8523604059) (lf 999889284209819684) (lf 8523604059) (lf 8523604059)) (lf 3440987)) (node (node (lf 927837191354269830) (lf 1116987273641558060) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12953575613) (lf 5534653800828964536328) (lf 12953575613) (lf 12953575613)) (node (lf 57731273498697) (lf 8191327255104513048646) (lf 57731273498697) (lf 57731273498697)) (lf 100064618266648)) (node (node (lf 12684861589) (lf 868442) (lf 12684861589) (lf 12684861589)) (node (lf 110514274869385) (lf 8191237149027105013768) (lf 110514274869385) (lf 110514274869385)) (lf 8523817079) (lf 1117015860944044043)) (node (node (lf 26940786663433) (lf 954873080621727816) (lf 26940786663433) (lf 26940786663433)) (node (lf 9003002017000365523092) (lf 891813891221798932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3424537) (lf 774704906270769180))) (node (node (node (lf 1368199) (lf 109959619084328) (lf 1368199) (lf 1368199)) (node (lf 135802102669479) (lf 1103486371706159116) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305049) (lf 7969885243834116915238) (lf 15101305049) (lf 15101305049)) (lf 3359079)) (node (node (lf 7748434236364146507923) (lf 1116987273641803820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624729795) (lf 6051207670890045292552) (lf 13624729795) (lf 13624729795)) (lf 109412288176132714901618730) (lf 126452897726504)) (node (node (lf 10671579287) (lf 1032298) (lf 10671579287) (lf 10671579287)) (node (lf 42336231399437) (lf 6272559594774731063308) (lf 42336231399437) (lf 42336231399437)) (lf 1693419988264583256) (lf 954848888546885656)) (node (node (lf 1417261) (lf 116555346772044) (lf 1417261) (lf 1417261)) (node (lf 8120901705) (lf 6493992586751244533782) (lf 8120901705) (lf 8120901705)) (lf 3326247) (lf 864776895462899740)))) (node (node (node (node (lf 548875) (lf 85769021243420) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 136347898544204) (lf 1433647) (lf 1433647)) (node (lf 1117015867454554312) (lf 7969903249436533407766) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3547567)) (node (node (lf 614411) (lf 1035953265466703912) (lf 614411) (lf 614411)) (node (lf 104466222497946) (lf 999890384593862694) (lf 104466222497946) (lf 104466222497946)) (node (lf 125909316706469) (lf 7969876242132420296752) (lf 125909316706469) (lf 125909316706469)) (lf 3252619)) (node (node (lf 819742003734659206) (lf 12885934144) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1026937276696404162) (lf 8191093033839028895752) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 131407076245678) (lf 1106026)) (node (node (lf 12013854883) (lf 9150485886046581620800) (lf 12013854883) (lf 12013854883)) (node (lf 16040714439) (lf 882806691430170636) (lf 16040714439) (lf 16040714439)) (lf 134156258083004) (lf 100061598367768))) (node (node (node (lf 1335443) (lf 12214255656) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 1035953265466703962) (lf 12819226795) (lf 12819226795)) (node (lf 6241820749) (lf 7305703376888051138596) (lf 6241820749) (lf 6241820749)) (lf 3375445)) (node (node (lf 647185) (lf 11543593004) (lf 647185) (lf 647185)) (node (lf 12953575599) (lf 1103490773510832196) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526567) (lf 999917876880851032) (lf 131407143526567) (lf 131407143526567)) (lf 3539325)) (node (node (lf 10537361555) (lf 16643981388) (lf 10537361555) (lf 10537361555)) (node (lf 48933166964805) (lf 7969786148149640167432) (lf 48933166964805) (lf 48933166964805)) (lf 2023635) (lf 125351037075467)) (node (node (lf 88859811120685952419553286) (lf 1116998269160849472) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 102762974726248130400632852) (lf 7231862348601457147924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326217) (lf 1008892084880736284))) (node (node (node (lf 11074117765) (lf 100064014286888) (lf 11074117765) (lf 11074117765)) (node (lf 1499315) (lf 125352782151780) (lf 1499315) (lf 1499315)) (node (lf 123160269275294) (lf 8191147093527231856678) (lf 123160269275294) (lf 123160269275294)) (lf 3375457)) (node (node (lf 1204243) (lf 954857687458938924) (lf 1204243) (lf 1204243)) (node (lf 106115557171377) (lf 8190984947447971807240) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273269289) (lf 1071965570348154950) (lf 57731273269289) (lf 57731273269289)) (lf 126453166161944)) (node (node (lf 8117414155484147122316) (lf 126458870415456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564270277) (lf 8191246156226359771144) (lf 14564270277) (lf 14564270277)) (lf 8523800679) (lf 125351439925259)) (node (node (lf 57727649128485) (lf 8486511190180933402696) (lf 57727649128485) (lf 57727649128485)) (node (lf 5973270551) (lf 7305793440084505690132) (lf 5973270551) (lf 5973270551)) (lf 3244315) (lf 10469605404))) (node (node (node (lf 40133852274697) (lf 126450682921000) (lf 40133852274697) (lf 40133852274697)) (node (lf 7010591510958326464662) (lf 999876090942701580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 972868785957175334) (lf 1859683) (lf 1859683)) (lf 3342697)) (node (node (lf 117108525670547) (lf 12214435894) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235375299) (lf 828744803935240200) (lf 15235375299) (lf 15235375299)) (lf 7315742765) (lf 1026915282369413164)) (node (node (lf 12953313437) (lf 900819988146356278) (lf 12953313437) (lf 12953313437)) (node (lf 12249124504285601103884) (lf 7231790286609372577804) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 136905708437688) (lf 109955994943512)) (node (node (lf 26941055082509) (lf 125351037190220) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769429) (lf 7969741119849947774998) (lf 66526963769429) (lf 66526963769429)) (lf 3309867) (lf 900805693421453340)))) (node (node (node (node (lf 1106053) (lf 1008892085552283676) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 1117009263874228308) (lf 7449485359) (lf 7449485359)) (node (lf 104576584825608357357961290) (lf 828753601236353050) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227975)) (node (node (lf 1663115) (lf 126452293746728) (lf 1663115) (lf 1663115)) (node (lf 1548461) (lf 1103500667773452336) (lf 1548461) (lf 1548461)) (node (lf 1099004218327990436) (lf 972874283515314224) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3449251)) (node (node (lf 48929945329673) (lf 123158724870216) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026937276495052932) (lf 828753600028393480) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15973843120) (lf 16643981323)) (node (node (lf 55528357437477) (lf 105560230428736) (lf 55528357437477) (lf 55528357437477)) (node (lf 1843407) (lf 891789699013197836) (lf 1843407) (lf 1843407)) (lf 14093884496544902398014) (lf 1117002666804314136))) (node (node (node (lf 1089541) (lf 14227767336) (lf 1089541) (lf 1089541)) (node (lf 16040583343) (lf 136347495776346) (lf 16040583343) (lf 16040583343)) (node (lf 15101304989) (lf 882806693040783396) (lf 15101304989) (lf 15101304989)) (lf 3490133)) (node (node (lf 1433739) (lf 900814488574951468) (lf 1433739) (lf 1433739)) (node (lf 12819292335) (lf 134703462809670) (lf 12819292335) (lf 12819292335)) (node (lf 131407143297191) (lf 130854232637544) (lf 131407143297191) (lf 131407143297191)) (lf 3441023)) (node (node (lf 15944730714125) (lf 125358553464916) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 882806691161735176) (lf 48933166964745) (lf 48933166964745)) (lf 1728691) (lf 123154631229530)) (node (node (lf 819750800901554310) (lf 1035937872303718472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117112149942421) (lf 828753600833699860) (lf 117112149942421) (lf 117112149942421)) (lf 3244303) (lf 1116978477548240924))) (node (node (node (lf 13221798021) (lf 109956263641128) (lf 13221798021) (lf 13221798021)) (node (lf 1466515) (lf 134702523547656) (lf 1466515) (lf 1466515)) (node (lf 1585320401457348696) (lf 891813892429758502) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3514795)) (node (node (lf 10403094675) (lf 94565114265644) (lf 10403094675) (lf 10403094675)) (node (lf 869299194305118384) (lf 6493920521460625080328) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500509225) (lf 1071978764487688286) (lf 66527500509225) (lf 66527500509225)) (lf 1105960)) (node (node (lf 6375596059) (lf 126459138850916) (lf 6375596059) (lf 6375596059)) (node (lf 58829979623499) (lf 8191327221019652587528) (lf 58829979623499) (lf 58829979623499)) (lf 7986798647) (lf 126453166194790)) (node (node (lf 10920940892388331913224) (lf 9150611991234194735176) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1777753) (lf 891794097059708948) (lf 1777753) (lf 1777753)) (lf 3391773) (lf 125354795368476))) (node (node (node (lf 79791760605864921497911300) (lf 1008922871206674472) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076653869361651826838) (lf 1103464382010146836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 972878685991010346) (lf 15504023779) (lf 15504023779)) (lf 3457387)) (node (node (lf 116558232961156) (lf 125356540198966) (lf 116558232961156) (lf 116558232961156)) (node (lf 55530505183301) (lf 7453160220494521352200) (lf 55530505183301) (lf 55530505183301)) (lf 1941733) (lf 12886040640)) (node (node (lf 12886196380) (lf 1008906378532192310) (lf 12886196380) (lf 12886196380)) (node (lf 7449731147) (lf 8191020978444014092300) (lf 7449731147) (lf 7449731147)) (lf 1040507) (lf 12214255640)) (node (node (lf 130303739125901) (lf 8456454220) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426865689) (lf 7969786155846221561878) (lf 66526426865689) (lf 66526426865689)) (lf 3178801) (lf 9150485866255372320796)))) (node (node (node (node (lf 1597573) (lf 11543085096) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 8486529211176512684116) (lf 4228243495) (lf 4228243495)) (node (lf 1810525) (lf 8191210137324945391642) (lf 1810525) (lf 1810525)) (lf 3162443)) (node (node (lf 80999653353768227677749252) (lf 105564659515436) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12684992669) (lf 134703463465030) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616135) (lf 909834889216999492) (lf 61029942616135) (lf 61029942616135)) (lf 3187075)) (node (node (lf 1261056275853246472) (lf 136352864600136) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 127007083520195) (lf 8191102041038283653128) (lf 127007083520195) (lf 127007083520195)) (lf 1007715) (lf 1008906381149601846)) (node (node (lf 125355869642914) (lf 1026926274868363328) (lf 125355869642914) (lf 125355869642914)) (node (lf 696403) (lf 972854492306014220) (lf 696403) (lf 696403)) (lf 3318163) (lf 8456339480))) (node (node (node (lf 4630585349) (lf 15435874344) (lf 4630585349) (lf 4630585349)) (node (lf 91880723694654925561987088) (lf 1026943867457142880) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 69825498701915) (lf 8191264186018032074788) (lf 69825498701915) (lf 69825498701915)) (lf 3424599)) (node (node (lf 1695879) (lf 94564040409132) (lf 1695879) (lf 1695879)) (node (lf 175926223028272) (lf 134704670769240) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071983720075411622) (lf 972885278631592004) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9060024344)) (node (node (lf 10537361557) (lf 14228111444) (lf 10537361557) (lf 10537361557)) (node (lf 57729259970569) (lf 101164197412872) (lf 57729259970569) (lf 57729259970569)) (lf 958549) (lf 9060728922)) (node (node (lf 8486322024707295297670) (lf 8265096218100487585864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510330671253) (lf 7969759133148945661972) (lf 121510330671253) (lf 121510330671253)) (lf 3195157) (lf 774704903854850076))) (node (node (node (lf 319495) (lf 1026930672914726952) (lf 319495) (lf 319495)) (node (lf 101717107957911) (lf 1103463281961631756) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321437) (lf 101166210678822) (lf 15101321437) (lf 15101321437)) (lf 3424613)) (node (node (lf 12013723795) (lf 1026915280154820652) (lf 12013723795) (lf 12013723795)) (node (lf 13356277955) (lf 7969660047360073564168) (lf 13356277955) (lf 13356277955)) (lf 61030076604459) (lf 100064886702120)) (node (node (lf 1302683) (lf 15435907174) (lf 1302683) (lf 1302683)) (node (lf 13826089098) (lf 5534689831825006821388) (lf 13826089098) (lf 13826089098)) (lf 16577781943) (lf 136348771008632)) (node (node (lf 10994736874783047434250) (lf 1117002667207360584) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5973385241) (lf 7010456384819777716246) (lf 5973385241) (lf 5973385241)) (lf 3211559) (lf 10470015004))) (node (node (node (lf 109960357789828) (lf 1117009263874179112) (lf 109960357789828) (lf 109960357789828)) (node (lf 136352328261814) (lf 134702523662358) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 8191327239711350259754) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 30238650343447) (lf 109964048269376) (lf 30238650343447) (lf 30238650343447)) (node (lf 97926681115941660810297348) (lf 8781325793804024987656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826438324327) (lf 1106010)) (node (node (lf 2617548835) (lf 8486457137089800208438) (lf 2617548835) (lf 2617548835)) (node (lf 1695947) (lf 8191029985643268849676) (lf 1695947) (lf 1695947)) (lf 1007709) (lf 14227767320)) (node (node (lf 103915460010125) (lf 1117015860944044108) (lf 103915460010125) (lf 103915460010125)) (node (lf 136904298930389) (lf 972878684648833046) (lf 136904298930389) (lf 136904298930389)) (lf 3244351) (lf 1026906483658948636))))) (node (node (node (node (node (lf 286725) (lf 954848888949997596) (lf 286725) (lf 286725)) (node (lf 8707709976289488486540) (lf 126452293746764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136354476007636) (lf 7969876227838769135638) (lf 136354476007636) (lf 136354476007636)) (lf 3440961)) (node (node (lf 106507) (lf 1035951066443415592) (lf 106507) (lf 106507)) (node (lf 12819194011) (lf 134702523793446) (lf 12819194011) (lf 12819194011)) (node (lf 107598678076773038304280612) (lf 101166881767472) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391859)) (node (node (lf 86871553228934) (lf 126456722931776) (lf 86871553228934) (lf 86871553228934)) (node (lf 117111478853765) (lf 828752500516749320) (lf 117111478853765) (lf 117111478853765)) (lf 110621361574202983892762670) (lf 15301959780)) (node (node (lf 12013838499) (lf 1035927976967716918) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 747674510937079820) (lf 14966972619) (lf 14966972619)) (lf 1941725) (lf 868376))) (node (node (node (lf 1204363) (lf 1035922479140667432) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 1035951066443415642) (lf 12819243183) (lf 12819243183)) (node (lf 6510321749) (lf 747687705076613156) (lf 6510321749) (lf 6510321749)) (lf 3375437)) (node (node (lf 94567463469188) (lf 123156845821996) (lf 94567463469188) (lf 94567463469188)) (node (lf 96114251527134608588390430) (lf 16443179112) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 108203214782563847118798886) (lf 1071965575314260038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441021)) (node (node (lf 10404368998033204142090) (lf 15301640268) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1035941177416278150) (lf 8191120055436793167880) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2007267) (lf 1117002668079775816)) (node (node (lf 56628540153895) (lf 1026926276613275712) (lf 56628540153895) (lf 56628540153895)) (node (lf 1744981) (lf 7969669061156398088212) (lf 1744981) (lf 1744981)) (lf 3227913) (lf 10469310492))) (node (node (node (lf 11074084997) (lf 100060658843688) (lf 11074084997) (lf 11074084997)) (node (lf 12953460909) (lf 9150621013826612281444) (lf 12953460909) (lf 12953460909)) (node (lf 15034212558) (lf 828759099599880230) (lf 15034212558) (lf 15034212558)) (lf 3473755)) (node (node (lf 1140957193) (lf 94566456328236) (lf 1140957193) (lf 1140957193)) (node (lf 106115691389105) (lf 6051162634893771505672) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273498665) (lf 972886378143219782) (lf 57731273498665) (lf 57731273498665)) (lf 109960223064088)) (node (node (lf 14832345237) (lf 16643981402) (lf 14832345237) (lf 14832345237)) (node (lf 14564270279) (lf 882780300735184904) (lf 14564270279) (lf 14564270279)) (lf 8121147495) (lf 1117015862219309152)) (node (node (lf 57727649128487) (lf 1008916274136957000) (lf 57727649128487) (lf 57727649128487)) (node (lf 9003002018649834291348) (lf 972878684514615316) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3490073) (lf 100066027552796))) (node (node (node (lf 1630343) (lf 116553870311464) (lf 1630343) (lf 1630343)) (node (lf 135802102669463) (lf 891789699885613068) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305049) (lf 8191246172719034187814) (lf 15101305049) (lf 15101305049)) (lf 3408231)) (node (node (lf 1220629) (lf 94566456573996) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 6124994647185017716744) (lf 14161600707) (lf 14161600707)) (lf 1941613) (lf 126453166161960)) (node (node (lf 12819095707) (lf 16644030584) (lf 12819095707) (lf 12819095707)) (node (lf 51132458688525) (lf 6493920523659648335884) (lf 51132458688525) (lf 51132458688525)) (lf 1693419988130267224) (lf 1116978477548142616)) (node (node (lf 26941055131685) (lf 1117009263874179148) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973286937) (lf 7969732112650693017622) (lf 5973286937) (lf 5973286937)) (lf 3408169) (lf 8265006121918684200988)))) (node (node (node (node (lf 286739) (lf 85770363420700) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 1008922871206723668) (lf 3288719403) (lf 3288719403)) (node (lf 51133398212635) (lf 8191327228716233981974) (lf 51133398212635) (lf 51133398212635)) (lf 3195205)) (node (node (lf 1155211) (lf 1117018059967332392) (lf 1155211) (lf 1155211)) (node (lf 103366039781530) (lf 1103512761730449446) (lf 103366039781530) (lf 103366039781530)) (node (lf 130307497435301) (lf 7969885249331675054128) (lf 130307497435301) (lf 130307497435301)) (lf 3375481)) (node (node (lf 13745439023113) (lf 13422395464) (lf 13745439023113) (lf 13745439023113)) (node (lf 954873085387358340) (lf 738665112659066888) (lf 954873085387358340) (lf 954873085387358340)) (lf 1958125) (lf 868363)) (node (node (lf 15235080355) (lf 105559156686912) (lf 15235080355) (lf 15235080355)) (node (lf 16040845519) (lf 891813890684928012) (lf 16040845519) (lf 16040845519)) (lf 69826438225983) (lf 109956263641112))) (node (node (node (lf 1597587) (lf 12885426216) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 125351439925338) (lf 16040452267) (lf 16040452267)) (node (lf 6241820701) (lf 7969786163542802956324) (lf 6241820701) (lf 6241820701)) (lf 3391829)) (node (node (lf 647199) (lf 136350985551916) (lf 647199) (lf 647199)) (node (lf 12953575583) (lf 1103500669115629636) (lf 12953575583) (lf 12953575583)) (node (lf 127008828350631) (lf 118759604682840) (lf 127008828350631) (lf 127008828350631)) (lf 3359103)) (node (node (lf 10671579283) (lf 1032268) (lf 10671579283) (lf 10671579283)) (node (lf 57729259987013) (lf 8191147077034557440008) (lf 57729259987013) (lf 57729259987013)) (lf 2023603) (lf 136348770959436)) (node (node (lf 88859811120685952352403462) (lf 109957203198024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 102762974726248130400518164) (lf 7305649324896429572116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3195149) (lf 1026906483658653724))) (node (node (node (lf 13221601413) (lf 900825483422728232) (lf 13221601413) (lf 13221601413)) (node (lf 12282388643) (lf 126452293779558) (lf 12282388643) (lf 12282388643)) (node (lf 123160269275294) (lf 792724800862027814) (lf 123160269275294) (lf 123160269275294)) (lf 3408225)) (node (node (lf 1812111379) (lf 1008900880974168108) (lf 1812111379) (lf 1812111379)) (node (lf 12953559225) (lf 5534689829625983565832) (lf 12953559225) (lf 12953559225)) (node (lf 66527500738633) (lf 972888577166475338) (lf 66527500738633) (lf 66527500738633)) (lf 10469212171)) (node (node (lf 1302559) (lf 15033253984) (lf 1302559) (lf 1302559)) (node (lf 13490495625) (lf 891787499989942280) (lf 13490495625) (lf 13490495625)) (lf 1040503) (lf 1117018061242564708)) (node (node (lf 57727112224777) (lf 9150593976835685220424) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375923735) (lf 7969876226739257507860) (lf 6375923735) (lf 6375923735)) (lf 3277083) (lf 116558702215196))) (node (node (node (lf 40134926082057) (lf 7114162216) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361651925158) (lf 1103503963892465676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 999890383721447462) (lf 6913040483) (lf 6913040483)) (lf 3359083)) (node (node (lf 117108525670533) (lf 116560447045686) (lf 117108525670533) (lf 117108525670533)) (node (lf 8338874188302428700867) (lf 7010438362724686807048) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7315693645) (lf 12214919222)) (node (node (lf 15100797085) (lf 9150485880549023481910) (lf 15100797085) (lf 15100797085)) (node (lf 1695823) (lf 7305577262904345001996) (lf 1695823) (lf 1695823)) (lf 1121531563521802424) (lf 125351036780568)) (node (node (lf 11068532859376786243596) (lf 126450683035724) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53332287332377) (lf 8191102048734865047574) (lf 53332287332377) (lf 53332287332377)) (lf 3326251) (lf 8265042150715703230492)))) (node (node (node (node (lf 1138821) (lf 9150593952646429409308) (lf 1138821) (lf 1138821)) (node (lf 3154468903) (lf 8412724220483030745172) (lf 3154468903) (lf 3154468903)) (node (lf 104576584825608357357961242) (lf 7969786158045244817434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260743)) (node (node (lf 1155085) (lf 8456585256) (lf 1155085) (lf 1155085)) (node (lf 1548445) (lf 1103503966308384816) (lf 1548445) (lf 1548445)) (node (lf 9003074083391570215076) (lf 882809992917844030) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473785)) (node (node (lf 1261056275853262868) (lf 125357748158536) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1026937276696404100) (lf 7305658325498614562824) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1007735) (lf 16644137080)) (node (node (lf 125905692565667) (lf 105561572606016) (lf 125905692565667) (lf 125905692565667)) (node (lf 1843401) (lf 7969903243938975268876) (lf 1843401) (lf 1843401)) (lf 3187075) (lf 109959619084312))) (node (node (node (lf 872488965) (lf 737320) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 8456585306) (lf 1450033) (lf 1450033)) (node (lf 14832803997) (lf 972878685588357156) (lf 14832803997) (lf 14832803997)) (lf 3539285)) (node (node (lf 1695883) (lf 8486403088396713525292) (lf 1695883) (lf 1695883)) (node (lf 12819292319) (lf 1103512763877933126) (lf 12819292319) (lf 12819292319)) (node (lf 135805189808295) (lf 7969885260326791331908) (lf 135805189808295) (lf 135805189808295)) (lf 3473791)) (node (node (lf 1279072873654468620) (lf 126458065109076) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 57729259986953) (lf 891813890416492552) (lf 57729259986953) (lf 57729259986953)) (lf 1108019663920054450) (lf 125351037190155)) (node (node (lf 1035923583015338118) (lf 109958276939848) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510599237829) (lf 7969741118750436147220) (lf 121510599237829) (lf 121510599237829)) (lf 3260687) (lf 85770363011100))) (node (node (node (lf 1105927) (lf 954873077803057192) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 1103489669972656136) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348696) (lf 909828290939273254) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3539297)) (node (node (lf 12013707411) (lf 94566456442924) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 828743704423596040) (lf 4765294659) (lf 4765294659)) (lf 13282128667113555558440) (lf 327691)) (node (node (lf 4228112407) (lf 15301689444) (lf 4228112407) (lf 4228112407)) (node (lf 99739700883462732043010058) (lf 972852293282758664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974903) (lf 1117019160754192486)) (node (node (lf 1400875) (lf 1026930674659786824) (lf 1400875) (lf 1400875)) (node (lf 6510288981) (lf 8191327227616722354196) (lf 6510288981) (lf 6510288981)) (lf 3440925) (lf 126454307012636))) (node (node (node (lf 79791760605869319544422404) (lf 1026937269984591912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9076653868811560468630) (lf 1103472078591655956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 101166479114282) (lf 15369789635) (lf 15369789635)) (lf 3506539)) (node (node (lf 954848892909928580) (lf 12214681654) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042054213) (lf 7969669054559328321544) (lf 55531042054213) (lf 55531042054213)) (lf 1941677) (lf 13422878792)) (node (node (lf 15033680028) (lf 100062672289846) (lf 15033680028) (lf 15033680028)) (node (lf 6375989319) (lf 666609717644263436) (lf 6375989319) (lf 6375989319)) (lf 1007723) (lf 12885426200)) (node (node (lf 103915728511141) (lf 1026943867054456908) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526963769417) (lf 882806692101259286) (lf 66526963769417) (lf 66526963769417)) (lf 3211569) (lf 954848888547278876)))) (node (node (node (node (lf 1138823) (lf 900814488306286632) (lf 1138823) (lf 1138823)) (node (lf 7449468967) (lf 1117009263874359380) (lf 7449468967) (lf 7449468967)) (node (lf 6510321755) (lf 6494001601647080685604) (lf 6510321755) (lf 6510321755)) (lf 3244363)) (node (node (lf 81000833945388945089052676) (lf 109962706092076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564735) (lf 134703731900490) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 972885284000301124) (lf 61029942616103) (lf 61029942616103)) (lf 3219847)) (node (node (lf 1269787) (lf 13422805064) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 747672311913824264) (lf 127007486189767) (lf 127007486189767)) (lf 1007699) (lf 1026920777309929483)) (node (node (lf 1026915284114751620) (lf 105561572720704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107603027) (lf 6051207677487115059220) (lf 6107603027) (lf 6107603027)) (lf 3514795) (lf 1008922871206674456))) (node (node (node (lf 2483134469) (lf 868392) (lf 2483134469) (lf 2483134469)) (node (lf 11215841098488869093392) (lf 1026943868799320160) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510338127) (lf 909817291662245924) (lf 6510338127) (lf 6510338127)) (lf 3490135)) (node (node (lf 1433759) (lf 1026915279751970860) (lf 1433759) (lf 1433759)) (node (lf 21475369022) (lf 122053643272286) (lf 21475369022) (lf 21475369022)) (node (lf 1108012517094375590) (lf 999906876395864132) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9328459800)) (node (node (lf 10537361549) (lf 15033172058) (lf 10537361549) (lf 10537361549)) (node (lf 57730333745161) (lf 7969849198544423469064) (lf 57730333745161) (lf 57730333745161)) (lf 2040053) (lf 8456454155)) (node (node (lf 26940786663461) (lf 8412670170690432434248) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834406084) (lf 7969786154746709934100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162391) (lf 8264916049926136627228))) (node (node (node (lf 581639) (lf 1035937872303685672) (lf 581639) (lf 581639)) (node (lf 105015777091751) (lf 1103466580496564236) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321433) (lf 1071957877524906022) (lf 15101321433) (lf 15101321433)) (lf 3457381)) (node (node (lf 14161207443) (lf 9150611975841031946284) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 8191020976244990836744) (lf 13624713411) (lf 13624713411)) (lf 109412288176133265261609034) (lf 109960491499560)) (node (node (lf 1302679) (lf 136354877866086) (lf 1302679) (lf 1302679)) (node (lf 13624688778) (lf 5682263784414951669772) (lf 13624688778) (lf 13624688778)) (lf 2039929) (lf 10469212184)) (node (node (lf 11745468587) (lf 116554273030220) (lf 11745468587) (lf 11745468587)) (node (lf 6510288969) (lf 7969687076654419230742) (lf 6510288969) (lf 6510288969)) (lf 3227943) (lf 7379517370382741323804))) (node (node (node (lf 109960357789828) (lf 116556688949288) (lf 109960357789828) (lf 109960357789828)) (node (lf 136352328261814) (lf 134700241584150) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 972870984980430890) (lf 1876069) (lf 1876069)) (lf 3309935)) (node (node (lf 3691192343) (lf 12885524544) (lf 3691192343) (lf 3691192343)) (node (lf 117111478853827) (lf 7305604282303086018568) (lf 117111478853827) (lf 117111478853827)) (lf 69826438324303) (lf 737291)) (node (node (lf 2885984291) (lf 954863185017077814) (lf 2885984291) (lf 2885984291)) (node (lf 1695943) (lf 7453178237092054122508) (lf 1695943) (lf 1695943)) (lf 893021) (lf 737304)) (node (node (lf 130303739076749) (lf 123153758814284) (lf 130303739076749) (lf 130303739076749)) (node (lf 136903762026697) (lf 999900282413105174) (lf 136903762026697) (lf 136903762026697)) (lf 3277119) (lf 1035913683047907356))))) (node (node (node (node (node (lf 548869) (lf 8265096193911231774748) (lf 548869) (lf 548869)) (node (lf 8707709974640019669132) (lf 136347495776332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136354006204616) (lf 7969885235038023893014) (lf 136354006204616) (lf 136354006204616)) (lf 3506497)) (node (node (lf 221195) (lf 1117015860944044072) (lf 221195) (lf 221195)) (node (lf 104466222563498) (lf 1103490771497566246) (lf 104466222563498) (lf 104466222563498)) (node (lf 107598678076771388835266596) (lf 7969849220534656024624) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424627)) (node (node (lf 100065692762246) (lf 12885770304) (lf 100065692762246) (lf 100065692762246)) (node (lf 125907571875973) (lf 7305649318299359805448) (lf 125907571875973) (lf 125907571875973)) (lf 16040911055) (lf 15435874315)) (node (node (lf 15235063971) (lf 1035927978309894198) (lf 15235063971) (lf 15235063971)) (node (lf 16040714443) (lf 7969759128750899150860) (lf 16040714443) (lf 16040714443)) (lf 1941693) (lf 16643981336))) (node (node (node (lf 1335435) (lf 94565113888808) (lf 1335435) (lf 1335435)) (node (lf 16040468655) (lf 123152416637018) (lf 16040468655) (lf 16040468655)) (node (lf 6510321741) (lf 7969759141945038684196) (lf 6510321741) (lf 6510321741)) (lf 3457357)) (node (node (lf 94568470126730) (lf 125355869110316) (lf 94568470126730) (lf 94568470126730)) (node (lf 11732696719070564040734) (lf 1103500668712976446) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 108203214755541699262988326) (lf 972888582535184458) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473789)) (node (node (lf 10404368998033136959498) (lf 15435874380) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1035941177349128326) (lf 828759097586614280) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007219) (lf 9328869452)) (node (node (lf 88858040197222780681601030) (lf 9150620994035402981440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972254741) (lf 6125057704176870785044) (lf 48933972254741) (lf 48933972254741)) (lf 3260681) (lf 900805692213231644))) (node (node (node (lf 13221568645) (lf 954863182198259752) (lf 13221568645) (lf 13221568645)) (node (lf 105564995961004) (lf 1035953267077333092) (lf 105564995961004) (lf 105564995961004)) (node (lf 123160269275294) (lf 7305703377987562766374) (lf 123160269275294) (lf 123160269275294)) (lf 3490139)) (node (node (lf 3288473613) (lf 954857685043019820) (lf 3288473613) (lf 3288473613)) (node (lf 12953575609) (lf 7305541231908302716936) (lf 12953575609) (lf 12953575609)) (node (lf 66527500755017) (lf 999907975907491910) (lf 66527500755017) (lf 66527500755017)) (lf 123154362794008)) (node (node (lf 12684861581) (lf 1032282) (lf 12684861581) (lf 12684861581)) (node (lf 13490512009) (lf 7453376393276635529224) (lf 13490512009) (lf 13490512009)) (lf 991351) (lf 123154363039840)) (node (node (lf 57727112241161) (lf 109959619231816) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376071239) (lf 999900282278887444) (lf 6376071239) (lf 6376071239)) (lf 3522841) (lf 105563585773596))) (node (node (node (lf 1122313) (lf 123151745384488) (lf 1122313) (lf 1122313)) (node (lf 105015642841255) (lf 1103490769752735756) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843421) (lf 891803992664358950) (lf 1843421) (lf 1843421)) (lf 3457383)) (node (node (lf 46731190542357) (lf 105565330604086) (lf 46731190542357) (lf 46731190542357)) (node (lf 15235342531) (lf 6272568599774962565128) (lf 15235342531) (lf 15235342531)) (lf 7315742821) (lf 136348770959400)) (node (node (lf 12819095703) (lf 8265042165009354391606) (lf 12819095703) (lf 12819095703)) (node (lf 59928551710733) (lf 828743704692031500) (lf 59928551710733) (lf 59928551710733)) (lf 136905775325369) (lf 94560953106456)) (node (node (lf 26941055131661) (lf 116556688949324) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901657) (lf 6494001593950499291158) (lf 8120901657) (lf 8120901657)) (lf 3195179) (lf 900805692481929244)))) (node (node (node (node (lf 548899) (lf 8412724189696705167388) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 1026937269984641108) (lf 3288719399) (lf 3288719399)) (node (lf 52232909840411) (lf 972859989864153110) (lf 52232909840411) (lf 52232909840411)) (lf 3162439)) (node (node (lf 1269899) (lf 125352782102568) (lf 1269899) (lf 1269899)) (node (lf 104465551409306) (lf 1103486374122078256) (lf 104465551409306) (lf 104465551409306)) (node (lf 1099008066820260036) (lf 891809490222497840) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408249)) (node (node (lf 48929945346069) (lf 116561655005256) (lf 48929945346069) (lf 48929945346069)) (node (lf 1026930679425286276) (lf 6272640657369000624136) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1958065) (lf 1138794)) (node (node (lf 15235113123) (lf 1008911876090331200) (lf 15235113123) (lf 15235113123)) (node (lf 15101190345) (lf 972878683977744396) (lf 15101190345) (lf 15101190345)) (lf 14093884496544902529118) (lf 954873077803057176))) (node (node (node (lf 1597603) (lf 13422362664) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 125352782102618) (lf 12819226791) (lf 12819226791)) (node (lf 6241755165) (lf 792723701350400036) (lf 6241755165) (lf 6241755165)) (lf 3424597)) (node (node (lf 81605370723245044590002182) (lf 11543756844) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106115691372719) (lf 134703328591940) (lf 106115691372719) (lf 106115691372719)) (node (lf 135805726941383) (lf 1071975470918910040) (lf 135805726941383) (lf 135805726941383)) (lf 3383707)) (node (node (lf 711654513434574986) (lf 14227816532) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 40136939708425) (lf 792708308187611144) (lf 40136939708425) (lf 40136939708425)) (lf 1859795) (lf 8456339467)) (node (node (lf 127005875298467) (lf 1008916274136842312) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311307530437) (lf 7969732111551181389844) (lf 119311307530437) (lf 119311307530437)) (lf 3244301) (lf 1035913683047612444))) (node (node (node (lf 11074183301) (lf 954868679756480552) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 1117019159881777254) (lf 12282388627) (lf 12282388627)) (node (lf 14966964382) (lf 855785095410728998) (lf 14966964382) (lf 14966964382)) (lf 3440993)) (node (node (lf 1812127763) (lf 1026915279752085548) (lf 1812127763) (lf 1812127763)) (node (lf 12953559217) (lf 6051198663690790535176) (lf 12953559217) (lf 12953559217)) (node (lf 66527500738601) (lf 999917871512141912) (lf 66527500738601) (lf 66527500738601)) (lf 94567328481320)) (node (node (lf 2080595991) (lf 136354475212896) (lf 2080595991) (lf 2080595991)) (node (lf 14564270217) (lf 8781541966586139164680) (lf 14564270217) (lf 14564270217)) (lf 8523800631) (lf 125352782102539)) (node (node (lf 57727649128457) (lf 8486529204579442917448) (lf 57727649128457) (lf 57727649128457)) (node (lf 12618104422856315781190) (lf 7969885233938512265236) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3293467) (lf 10469720092))) (node (node (node (lf 79790579942186610048679940) (lf 136347495530536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 9076653869361651925142) (lf 134699570495500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 8781650069469870669862) (lf 7181475939) (lf 7181475939)) (lf 3391851)) (node (node (lf 85771907383428) (lf 12214550582) (lf 85771907383428) (lf 85771907383428)) (node (lf 1613893) (lf 7231799291609604079624) (lf 1613893) (lf 1613893)) (lf 7315693613) (lf 12214255627)) (node (node (lf 15101075615) (lf 900819989488533558) (lf 15101075615) (lf 15101075615)) (node (lf 5302214727) (lf 7453151215494289850380) (lf 5302214727) (lf 5302214727)) (lf 1121531563521802424) (lf 11543085080)) (node (node (lf 97318390292645) (lf 7114276940) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426865737) (lf 747680008495218710) (lf 66526426865737) (lf 66526426865737)) (lf 3457325) (lf 8412616103305648078876)))) (node (node (node (node (lf 1204357) (lf 1008892086894460956) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 8486511196778003169364) (lf 4228243499) (lf 4228243499)) (node (lf 104576584825608357357895706) (lf 972878684917268506) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293511)) (node (node (lf 24740957921293) (lf 136347898544168) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953559213) (lf 134702926594110) (lf 12953559213) (lf 12953559213)) (node (lf 1099008066820014244) (lf 891817192172601406) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506553)) (node (node (lf 10330573011789929414664) (lf 126457259802696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 6912811079) (lf 7453232278088559411208) (lf 6912811079) (lf 6912811079)) (lf 974947) (lf 1106046)) (node (node (lf 125905692565637) (lf 9150539929242110165056) (lf 125905692565637) (lf 125905692565637)) (node (lf 15034073288) (lf 909804097522712588) (lf 15034073288) (lf 15034073288)) (lf 3195139) (lf 116553870311448))) (node (node (node (lf 1409359877) (lf 15033172008) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605737) (lf 136347898544218) (lf 35737416605737) (lf 35737416605737)) (node (lf 123160135106716) (lf 101166076461092) (lf 123160135106716) (lf 123160135106716)) (lf 3359063)) (node (node (lf 1302663) (lf 900814490588217388) (lf 1302663) (lf 1302663)) (node (lf 864796144030826654) (lf 999910175803162698) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108016365720846534) (lf 891820485338775620) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506559)) (node (node (lf 10478164980977407000588) (lf 14227947604) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57730333745221) (lf 972878683709308936) (lf 57730333745221) (lf 57730333745221)) (lf 991349) (lf 7114276875)) (node (node (lf 1035927981061849222) (lf 109959619117128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510599237781) (lf 8191102047635353419796) (lf 121510599237781) (lf 121510599237781)) (lf 3293455) (lf 94568469331996))) (node (node (node (lf 73735) (lf 109957203165224) (lf 73735) (lf 73735)) (node (lf 34638307581975) (lf 1103490769484300296) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556818524) (lf 972878685722574886) (lf 193520556818524) (lf 193520556818524)) (lf 3375461)) (node (node (lf 14161191059) (lf 8412724198492798189612) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 7231790284410349322248) (lf 5033730115) (lf 5033730115)) (lf 108807751456828358694338600) (lf 1138728)) (node (node (lf 6375596055) (lf 136354743648356) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385788735498) (lf 8781623031379431981064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130791) (lf 136348770959466)) (node (node (lf 10994466657705893576714) (lf 9150620998433449492552) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5973385289) (lf 972858890352525332) (lf 5973385289) (lf 5973385289)) (lf 3522845) (lf 10469851164))) (node (node (node (lf 79791760605869320014209030) (lf 1035944469373550632) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 136902151184567) (lf 134702523645972) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789603) (lf 891806191687614506) (lf 15369789603) (lf 15369789603)) (lf 3162479)) (node (node (lf 116558702747780) (lf 136351656640566) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042086981) (lf 8191029983444245594120) (lf 55531042086981) (lf 55531042086981)) (lf 15906676909) (lf 622603)) (node (node (lf 15033958558) (lf 8265096208204882935862) (lf 15033958558) (lf 15033958558)) (node (lf 7449731143) (lf 8781316788803793485836) (lf 7449731143) (lf 7449731143)) (lf 1007707) (lf 13422362648)) (node (node (lf 97318390243469) (lf 1035951066443415628) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426767385) (lf 891813891356016662) (lf 66526426767385) (lf 66526426767385)) (lf 3244337) (lf 85767947386908)))) (node (node (node (node (lf 1204359) (lf 94564040146984) (lf 1204359) (lf 1204359)) (node (lf 7449600047) (lf 116556689129556) (lf 7449600047) (lf 7449600047)) (node (lf 6241869909) (lf 828753601907441700) (lf 6241869909) (lf 6241869909)) (lf 3260747)) (node (node (lf 81000834017446539126980612) (lf 11543347244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823350956087) (lf 134704671424600) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731273252903) (lf 972886383511928902) (lf 57731273252903) (lf 57731273252903)) (lf 3375485)) (node (node (lf 50029859676187) (lf 14227767372) (lf 50029859676187) (lf 50029859676187)) (node (lf 927851487757353094) (lf 8781397851398063046664) (lf 927851487757353094) (lf 927851487757353094)) (lf 811091) (lf 1035927978913873974)) (node (node (lf 125355399856260) (lf 9150593972437638709312) (lf 125355399856260) (lf 125355399856260)) (node (lf 745555) (lf 6124994653782087483412) (lf 745555) (lf 745555)) (lf 3383707) (lf 1117009263874179096))) (node (node (node (lf 4630683653) (lf 16643981352) (lf 4630683653) (lf 4630683653)) (node (lf 11215908654132681310224) (lf 1035951068054077536) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8523620447) (lf 8191327236412815376420) (lf 8523620447) (lf 8523620447)) (lf 3359067)) (node (node (lf 1695903) (lf 1035922479140929580) (lf 1695903) (lf 1695903)) (node (lf 21475369008) (lf 134705073422430) (lf 21475369008) (lf 21475369008)) (node (lf 1108016365720617126) (lf 7969903275824812474438) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1105944)) (node (node (lf 14832345243) (lf 15301640282) (lf 14832345243) (lf 14832345243)) (node (lf 13490512069) (lf 8191210127429340741640) (lf 13490512069) (lf 13490512069)) (lf 2007269) (lf 1035951068658057312)) (node (node (lf 22542605918217) (lf 8486457146985404858440) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002018649834406036) (lf 792714905257377812) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277079) (lf 8486276978811053899804))) (node (node (node (lf 1122439) (lf 109958276907048) (lf 1122439) (lf 1122439)) (node (lf 105015777091735) (lf 1103475376589717516) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321433) (lf 7969849215037097885734) (lf 15101321433) (lf 15101321433)) (lf 3506533)) (node (node (lf 12013756563) (lf 1026915281496997932) (lf 12013756563) (lf 12013756563)) (node (lf 14161584323) (lf 666607518621007880) (lf 14161584323) (lf 14161584323)) (lf 109412288176133265261609002) (lf 123154362794024)) (node (node (lf 1564831) (lf 15436071014) (lf 1564831) (lf 1564831)) (node (lf 113263322349706) (lf 6051198665889813790732) (lf 113263322349706) (lf 113263322349706)) (lf 13872496543863466164312) (lf 900805692213133336)) (node (node (lf 11611234467) (lf 1008922871206674508) (lf 11611234467) (lf 11611234467)) (node (lf 8120967257) (lf 8191048005539336503318) (lf 8120967257) (lf 8120967257)) (lf 3260711) (lf 819740899189112860))) (node (node (node (lf 13422895238) (lf 125351037190184) (lf 13422895238) (lf 13422895238)) (node (lf 16644513974) (lf 134702523777060) (lf 16644513974) (lf 16644513974)) (node (lf 59930430971973) (lf 855785096081817648) (lf 59930430971973) (lf 59930430971973)) (lf 3342703)) (node (node (lf 84022336846697872777953286) (lf 116561118134336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125907571876035) (lf 8191047997842755108872) (lf 125907571876035) (lf 125907571876035)) (lf 13503516619794991923246) (lf 15033491552)) (node (node (lf 2886000675) (lf 1026920777310224438) (lf 2886000675) (lf 2886000675)) (node (lf 1827023) (lf 7969732107153134878732) (lf 1827023) (lf 1827023)) (lf 1711434936395595868) (lf 15033171992)) (node (node (lf 6936768500368374268044) (lf 125351439925324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136904298930377) (lf 101165136936982) (lf 136904298930377) (lf 136904298930377)) (lf 3309887) (lf 85769021128732))))))
set_option maxRecDepth 524288 in
private def p23212 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6d20dcc0630371078604881e0877f15041df432180ca0c82085c061021501fe02f807e8143023405040a7811a029a082c0610209123e29f848e892f14fc24b44938a7e124a24ac53f09290f162a083c4878315041e043bd8a820ef21e1c541078515ae29e856a8adb14f42b64cdf811e337a097c08f025d0c8e0328322864b01941924def8aae34ea681c2e31a05335e0318cd68bdf1a042f74ced819233b26f2c297040136ae0ae81088beb01840ae8de48bcf17d42f3467b82a2016c12b8daa8883110c220867b054d357e0b0845f02e90c9e03283268d17117c67e45ff8c9217fa2eec21b00b605441518d5f0bba1a2c2fd46238c02188a6f6c02d0625040e031815d04c2040a6f5c15d018501e6031804500f136f61c58dbc8b6b08b4285407d80be011403e44118822103434140af8b6a02ba6f4c04119f1379e1bf80c29bcb040c00b80788103011c0404de38466030a6f0c58d1125183e30785a09a2b015c68a4dc785b2371a6efca35087e289a2ecc5d9015d377610a8d5e9ba708846e945b180ae02bc2d8869b0b4201cc00281a286bf024c1af4ddb80c6088c0614dbd846236f21adc093070a0d6a2dec2570b7937661bd8d829baf11f40ce409f806a027a2dbc0af0b6e192433e85029b8b03241b78dc49a2b070c68a8d5e9bab03241ba849f1b8916ce2d980ae9ba702440614dd1812208b46c54dcf86fa030a2d9c5b30b4a01ca6e6c469072d372e1a283968b7316e40574dc98b1a0a9a6e3c4db06ad37160e783350b33015c2cc4dc38b6202ba0d1c1a3035119ee33d80ae9a2b345411f46858d461a142904dc1809e03ba6dfc5a50bed36f6259850a9aef015c01d833b00e117862c685028b7b015c6bb86490bc2069c00680050b7935de02b85a90b8235da2ecc5d903550a962c682a48cf716d42fec67b0bf917ae32485ea820f01840834db780c203446db4dbb830608126dcc0611b6f057408246198c02186268cc1411a3136d60c181989b670b441414db18c0a0afa6b5c1811ad536be2ae827e9b5b16942d74dab819e03fa6d4c41d073e10e420a4da7887228f26abc0631aad075e04481d69b2f14dc6cb4da5846e0afa6d1c05f008601e218fc06506fa0b6c18f4d79811a07dc6bc46058d2218126d0c0e70fad367e11181b29b3b15846cdc57f0d1e1a8c3504d9980c203440834d578446355a6cbc5430ac1365635886418d4619026c9c4f90a251a4634986909b2316dc057463d8c7a194c35b462d8d4618b22c9c54d087e164a356c6af0d5a35226c7c04519f1363600a8cf89b170e040614d898302066212fc06102ce097a6c3c68b0bb9169634585a4821301840844ced80b6070c6764d8588d205da6c1c09306b5029604680a49b03179c2fa823c99db00dc03745ad8d3a16b2341c5210afe33b43414d7f8b3e164a6bcc04b014135c62ed8d6f8d3a179a2eccd710bb9166e02d8d788b2b17642f085950b36168430b8d6e8c2716cc0574599815e16c42d985950b3216843098d6f9ade01ca6bec68b0c2535ee2f086490c2d35e60bf81a89aef01bc00180fe9aeb026c11d85ad0beb1a742fa4d7381260dec0614d718d1616ca2fcc59b0bf135be00383189adb13ec4544d5b80de02bc6ad85a09ad708bc031825d0365173633d85cc814702340514d659aca17626b4c14f01fd359e34d85d88b931a742e4460f8d36183a2dfc5bf0cf6177a2dec0ff00de16f46b2c69b0b4116ee34e85ba9a03024c6804d638b3617826b0c6b10cdf1a8c337425f84be040a0d1c5e1015e166c2db419b833600640d14d5f82fe069a6aec23b015e17cc6adc69b0b613566031822f1aaf06040d94d5599c6157a6a9c06505b60c8a6a8c01b1a9f00bc0cc407b808e01ea6a6c5910b3f1ab42cf869f8d3e15fa672c54319c906360c5818d0a6915a629e83fd0ad1352e21484549a93150c31f46878aa20c5c1e744578afe115c34386a09a8f156429e82770ad9351668280309a87153c2c94d418c5a1a1e351864c8c7f15cc2c945638a6e158a317c6870a411746349862e8b8b18fc35785d08b3b16742e24d3f8c5634f6357863e9a7714f42b44d39879e34de31586378d5e18da69ac243018534ce2aa83e11a6303f41e84d2f8532162a696c22903c134ae2af8d2988a61a44349864e9a4f14fc24785850779349629d83d707360ea2691c017005a0c32690c18503060a3268fc289051a02440c1822b03c1347606a80ee9a37024c1c182e306bd346606880ee9a2f03bc015819e9a2b176434d85f29a270a4c1464d11852e162a687c0bf02e93436032831e9a1719ec2df4d09816a02ec0184d078afe196c34986a49a0b06140c385349a0701941c1831e9a030e141af4cff871a030a67ec161088d15be2ab856e99f705740ba4cf980be01e22b8c3ff0ae133de29e857099eb017c03e4cf388ce162a1acc09305ba0d62224c37d00ca0cfc16d8320888b112405f844488970584230834d86fe112a03dc05f069a01ea1acc37b06b133c61be8347063d33be210857706a613a4209857f0c7e33b6357869e99d714dc2b0848519d31a3c32cc6a30cb1339e2bb842106a61062672c5610b22338e3468ce18d5e1ab266fc0e1025d3376297852b097a12dc11881b299b714dc2a4856299b30e841d1803099af062411481ba99ab10742bb8439073e104a2afc5370abd) (q (ReplayFast.packedGroup 6 0x81e71382069db713d41024ed98d1219742414e2986de38a276bc2071dab0054013819e9c8b391426f4ed38dd213ac3874dad8876105204fc03500e236b404f4ed18c5e1aca72bce570b2d3b3e73583a89d9b08a40c481b49d970cec0e6848110b53b0e1118ec29d9321d443282f310a93b1e3208e5c9d8b02241068d909d8706040da4ec1814a0a6c0514ebf85a2091a75ec08b06e2194a75dc21b02b2184a75cc54b0b213ade0af80c287730ee423484029d6b0e2c1924eb3844207826ebc1e31bad1ab6356868c9d6311bc6754eaf99d21582756c46f090d3aae74c80c3011e0a32754c5371d4f366c66d4ea596e204445ad4ea39b2a10522b6c2790ad93a8602780f2824312cc0dd40cf829e033c0904e9f844a091a74ecdad01353a6e32886a481d311841cb403f807e03a2280c4db0a013a66048822b01853a5e27a80a4802300442d14e9580a600c2749c17d03d2075a748c4790bcf156c29a423b841a08ec2f381d69d1f0ddc24d83189ceb0e0c73a4e8d89be0a740ea82869d170aa412582869d1311b42424e8787360f541d54e858cc6195a741c43f1d03164c73fc4551cfb194435b4e7b8862162a73cc431077903de2ac856a81e303dc00b80f09cef08ac15b4e7585c60c82739c65b0ce139c6279858a9cdf14f418ac29b09ea162a185c30b00360c52736cd3b0a521242735c6330d4939a621d8e67883a1152732c4e71c75398e31686590906147c1d44e618d1219cc27042df8a5e1244247805305be0c3272fc29d0511189633686249cbb19342294e5b8606349a20bc43b082d396631986970ac5395e2e883aa9cab150c2b14e5381da0f0a728c47708ea00c2727c24101853936149858a9c63107c7184e4b8c0a0af2724c16d0185391e1ec8e389c8b19cc3444e43853a0af2720cd9b0abd38fe29c85750d3d38f60c181e09c77022c0448e329c73366c2b14e379b52190c71ac6910ac538ce23784e09c630e7420c461780b6185c6be8d630c2600240d44e2f81160dcc3294e2d802e066260dc2db06823432601c04d01452f7e027819e97b72f6c0a78c0297b72f7c5ed815718352f7e0aa815102b22f7a601c15302a2300a715c1cf1c530b6419a860f8632183c0394de782c2379a713c53f033d322e01d80c9039e0cec0394c899916323419c8c8899170cbc1998c8a9c4b055412b80fe9c47013405244af869e01fa132c345020e09946fd44a9895212bc29a4d65886a162a132c25b04ca0b9e17382e50a6919ee6b281a88b7f095c33d85bf034d3886167858a83f307e40524e1f8c5e190c2094e1d80c2059c0614e1b88c205da70cc02b01dd385e165858a9c2b0954084425f84be005c67c4e09856e0a547044e13883a165a6f5c0611bd5384605e81728a2314442c54e0f81820e5a706c3970a2233ca702c04b1c09382e0af81729c13092c1464e07855a030a0b4c22502d2379a702c1f7014933fe0b48cfe9c07014c1864e01820a00b46864dff841e127427f4cff846633fa6fec2db071234326e7c2b91b9d37ee1be8d0c9bf30df41cb4df785b60c322edc53d0b15135e0d485db0bc6183433582fb07b2135a074c3a701d137d669081989be700840cc4dd589320c9a6e7c25504f1371e1be83269b8b01040514dc38466080e1c580c283ff080c2c381fe83f7012c0fd81470141360602580a29aff01240504d7b8afe182415e4d75828e05242c542e185c20b7c29a4d43841a07940be8d8103b1345e352865108a5345610781bd007b031c01e81eb0d553396068810484e701240a080a284d709ac29682728d5f35ec18c444182b211022f0c3790bc11aae0428d748347016c0d145d980b61762354c5731afd1a9e0458dc48d47083c6ea46a1841e34522cac05d0b291a760458dc68d3715cc6724693809e345a340c0651b9d027e042809e8cff013c0cc467d8ae6350a2b8c53d0ae101ce02b807280df015c037407580ae01d2038c05700e101de02b807689c715d427144e18aea138226fc57509bd13762ba84dc882f15dc20b44138aee104a243c539090d04860438120834f016c0d341d981120762091c0870245049e04381268633017418c409b810a026a092c087024906b602d81ac8353016c0d441ab80b606aa07fc05901fd0d560458354813b021404e43ad8a760eb21d5c53b0755076e04481da86af022c1ab45618a6e15822c7c5730b1d10662bb8418882b15dc20a45658a6e15921d4c53b075116462b98590891314e424444838a72120a242c539090918be349862e8c771a4c31d45c38d26170a32dc6930cb519de35186a08ba71a8c2e946538d36370a30dc69b0ced182e34d861a8c13182c30445f18c1617c22ebc60b0bad171e30585c68ca3194c32846478ca6191a319c6530c6518a632986288ce71a0433946678d02199a313c6810c4d1976340865c8cdb1abc33646638d5e198a300c6010cfd19ae300866a8c93192433e46698c9219a2008c69d0021183634e860c8aff1aac2bf46a58d5215fa350c6a10afd1a26353857e8b2f1a942bf45218d121482008c59700210a8e0a882170545377602d8ddc9ad3033c02c8d689b3f018c6cf4da98aee36a22c9c5730b2537c62ab85689a5b0244696456f8a7a15ba68ec04f1a3933c60328cf0892314fc24841b380c606ca1aec09306b906ee03181ba836f018c0db41b580c6) (ReplayFast.packedGroup 6 0x13b4241405589423ca2009c06117a2015400984bf06660cd460744bf80c2017c57a833115f10cae20f839d07510156194832b00a911962c78ce30ac50c4674d845881eb118c2c540e98a8214f4200405581ea015408686be80ab01541e5801281770afc22c80b78ca2181a02ac0130652017c79b8461079a2d4a009cbd100c201940098bf70652327c79b846107923282009c4bf01ea01940098bd100aa323419e8c8e80ab2f4405b80f5097e0c4408680c9065202ec032806300aa0d64559833d18ce33041078ced0b4203a42328cc69567043406480bb00ca018c02a8c63197e083c67685a101d2330c232c1571d790c460328061180d02de25f806506520cac5ec4013816e0c4400940b786520cac19480651681004e03280e5065202ec0118013016e2f641cb8e0d061a0c3c23383bf0a5e12440fa8bce816f0b447a0846505a202e405b81730b160a6c75f4311865201941888ab306762aaa604c1bf18552f3e0098df2979b05c414142cd859a0a0a25fc4bf00be01940308af108c211a45a583c916912f2e29783c288b713cc7864337852a04ba07ac32901ea0cae2348f3681eb0cdc1948023003e004c25f843308620c3419580f508b52b6e2a385628657007c00980f500ca017c1958ad906722f2a195c33306562b5a22dc06500be2b6c5e7832f17990cde1948337097e116c197833506663d2c65d8bd718de3d14679445b866e0194030845b180f301c19e8c0888b70cdc22d83c9065201945e78ab11e8a162c5a0cc6f17b10cde22d806500be0cdc5a48061079a2bd219bccb51e8a0ca419b8c6f06520cdc188858a866f019402f8efd06620cdc5a04cb580ca017c65a4cb7859a162a65acad915b60cc456f4bd997b232d419e8cb697b30ce419d8cc48d770cbc19a83331975116e19486bb097e2f445ec8f47065e0ccc7a48ee508b632e27a4c6bb17a22f647a38f451e913d3e0bf81a29e9b08547494f4986520cbc1998f491e970c445564f4986660cd419783290b1631bc65d4f47897e2f445ec84611e8d166e10a859a9e8f0194661833d198d1ab63568d969e8b007c009814301dd2f6625f8bd108c22f6277ec06500be2d165a6832b16890c4601180130a8214fc1884ee58046004c1dd830c97b3017c0328b4b16a60cc45ac4bd3883e3b925e8c469097d1aee35d805f00ca2b645e880bb016e2f4c19e8bcf08ba113235dc32901761aec19a833317ae2f6422e83968d77017c56e832908c2143435d840915b53be623784e7090939c62398490965f2cbc58e44bf86523cda25dc4bf0a5212ea6dfc3331945334e29f8e709993150c2c74c6f8046004c279830e98cb109422a460f801e00143074c2189e6123a5fec60d0b452fb62778efc976f1074354473f8ab209dc2b5472389ee162a38fc5591a751c6e1cd83a88dbf0f2c5f046d99842072462346c9837a06fc59546c79b7e08f2362c1c302262ea2361cae9021e2b4a286c71f0a191aee35d83e107ca1c8a35dc6c707ba1b12286cbb70a1a018c0308bfd0d7630346348f4104ee1b640e38cce8d773d04031806118ca2fb42868bb704ee37bc35d83e10e361cfc0d286de8d771aec36486c298cb0f2c2868bfd02221aec031806518ca071c6634bfd80ca018402f8b5315ee0f2c5a54bb78a1a1c7c0308065195632841e58bfc8e3f02ec05b844c8a1b143479b46d382ee0a640ba450d8d7e02ec05b83fd089a2edc286817705a209dc637871f0da531be030805f15ee2d6459681c50db11c7e5db806118de071c608450d8d7e0ff405b80bb089a2edc29e806501ee3bec38f8cc90a1a017c05b806102ee05d414c858b028a2f1e59c8bfd021a2f1a38fc0b7017611340308ef90e3d31be5db80b7021a05dc00f801304ee1b6407981c717b12ede031806100be007c0098b1b17da04340798bb698db33246368c65093631ba664ccd3198e12746644cd3893e128466946b98c121ae2597c1bd165d3d0e79c8d328d9306943644f41816e05da5dfcbbf15a6071c5d846d98d7603f436c4f3f838606fc6144f3d80ca018c79dc47309793ce631b864a9e6f02ec1cb42078b06081a79ac019036516562ca81a89e670784798c24b1e5f0a4c1444f2d82c60412795c17b1e5308740d44f27808233d2792c0bf02ed3c8e16e835e8247033409981229e4306340d94f1f881e049a6e4c159043e3722777c2c7059a0a1a2f6c2eb0a6906b610a81ac83b3022c26d817f03b206a411cceef0bc5076611c81d90bda3bbe30084fe847308e477784fe9e3b19cc3224f1b820a09d2745c2911d152eb63c087d301ce24ca5cecbad175e0f2c5ce45c58b8a04d278cc2910b153c462768f109e2f371c1a84f1585ea3c4e23784829e230bcc26684829e1f150c2af4f0d88e6123a785c6290cbd189e27880990d12189c1b54f09883a10ec2094f0785fe0c1c0184ded802e37b2782c4ef032608dc0f64f03853e0af2050c04d014119ee33d80729e0314dc1fa84291c713bfe21680e71dc53bf60c984889df7155c2b54ef981fa2ff277bc027036514862908ef58c660ea2779c6770d1e0f7c2b14edb852e023404882451db53bc61ef8cda9ddf19246c84eed8dae064c3824eeb88de1212774c35309b93b9e1a984129dcb0e741d54ee387360f6c1d54ee1884e165a76fc35309c13b7600a80270331389e05880250215))) (q (ReplayFast.packedGroup 6 0x408a7bcc41f1ef13d1e80d8286943328647a383df0c0e1e7a50cca1907b240ea50cca1907c626ea81dc3d71399261e2a185490a8a261a81cc10504d540de1a98944a06b0f7c4a250338f0a23d4817839f1a6540c6814894f07c21e1a817c439128540b61ee83e10eed40ae21f8439128d40a61ef83e70efd3d5629b8f54a04f13c44945025884e1074490502385120a2c048901aa043023c048828a981703f4605501f816205da80ec3e707c61e4280dc25104a600c280cc5770d3e34f46d45017887233ba80ac35313f5239647284e909d62312472c8e509e228227ccc5771f313b1e21c8ec719a93ae673f858e9d1b11c427d8e8d1d71404e80984e909d6230a809c8e309e2281a808c435201f0a54669500d887e0f7c73f8cc8a0170d4c6b0500989e6176a803c11d0511401629583af1a753ef62478fbd092d400e25e84b920030e2c6864fff853a3c6a4fdc41d0aea1a7c69e86890ce610ec20b8f09023a147c28c84e10d5207544fd4f9b873e3e6a78dc55904960a5478d4ffd8aee3f2278dc289050e04a40958bcf1e35302601882511811352e21f8d4a8c77190c31d8d329ff718ec3214ff987a60f027fbc427083a27ba7fac429083a202a7f9c4f51c993fc6213841d13d53fbe14f85929fdb088c2894feb88763f2a7efc54f1fbd3fa6491842112793f9e267883a9fcb3c946c14fe389ea123a7f0c94b083a25027efc29f0d5126661468289045607824c7c5371c7126364c6898f084226624c6c41d084e2632426c4cd1099390629b8e409fbb04744fdc29d051527d66948562902b064c418480f832620da3fdc7fb1002109c40a47fb885e10a44fd47e5901e109c21487fa8fc71f8c4c7842f0fc91f8e21384290fc51eae21787aa901f27d4217880e902f3f744fe842f102d3f76213842910053f6e7ed8923085e1f427edc42708521f2a72fc925085e1f4a6a4cd49023a397a7dbc24b051d3abe2738eaf1e2535867db8d611f953f6627786769e2b0bd478a8ef59dea197a7ebcd071e253f561e98ece9fa713b47e8c2f71d9d3f3e20f842b12413f3627586a49f9713ec2a5858e9f930e747674fc785ee398a7e2c19319d527a620f842b084a27a2719c1d51c653eae7d5865e9f87092c74582a90ab209dc5e7826c9f8310fc2c74f6f88e213ec7b74a1587be28527dfc43f08a53ef62988d1e9f77156c1384faf8c1236927d4c559080634ea767c53b1d9d3c2e07e81158c6a171c08a4d6d9f5e242a243cd6d115d0da61b48f0b090d39861ff8d3a8c5315147d445ed85ee13a429d86a50b2e3984314865b06d207a45ec42e985d217b27dcc6890ce63eda45ec4e711793ede23884fb09b93ed627584e9113d3d76217891e93ff0a4412582a90511236e46d88c189de13b446048db91b613c44ff48bd89d613a445e480783c208847ae47f98ff23ed43fa8427100d3ed6214842f13bd1fe62158425085a1fe27d9c2011f6336041024faf89f624127d6c4e909ce27d27d5c63307591bd673186f49f5313042b04e6b9cd60eb27d3c2f70e353e961258e909f4710fc68b4fa18aea11bc2738f9f9a0e1212445c4d3098e222a7cec09319b20ef41df82dd01d600c27cdc44308253e6621c8d169f2f153422186a89cfb39f46a547a187ee1e827cac0bf056d38d62a18e349f270a5c2ed4f9181a603ba7c7c5370a72255a7b5c29f1ed53bce2a38ef2816f02dc15f4f8d805a006c0794db19b62158a719c4e71c653e2e26788949f130a0c53f4f878a9e0a7c2c84f858c66197a7c1c16301b204ba7b2c5731ec93e0634785649eff11cc7bec557096d3dee1ce8f089ef30e747188d3f07513dde15f86050ac13dd669e864a9ee7006c0cf4f718a46162a7b7c3170945138e23884fb09c53db617a8d249ed7392c66d4f698a6e14ec49c4f6782b6030a7b2c6770d1e365a7b1c5730cee1bd63478f0e8027004c37a4f618a8633aa7afc68f0abd3d7611685129eb70d1425d4e618aea139c2378e609eb315cc7abc5431c713d566cd85649ea7150c2a488f89ea3255c27389609e973c3c66d88f89e9309ec54f4f4787d20fac48d4f458ae638ae2ba89628c4f10bc31346ab86de38aa063c0c70d55081e2c082069d77016c75d43b986960ee265fc217054d16fe10d85be8d4303243504bd989ce32fa35dc6bb17b13c7e0a98f1e9e2b139c78a4f41844a3ada20bc41d082d075e10b81d68d3b0dbc34e469b8a6e1a6a74dc18b1d353ab62738eac9e5b036479641218462048279bc29f0cf93a1e2128e869e5312842ca4efd8712306a71fc5730d1138ee0c081b28e1b092c1364703873e106237bc3fb1bdd19b637b866d08421bf2336c4f30e0613943868e3b0cda38fa772c52b1a753a26262819309de3a2275fc223037107460e88e890bcb19642f24e9d8056005c0cf4e9b84b206da6f9c181036d355629884bc9a5b03242ca4ced85a21afa2cac60f0b2906b60bf81ac8fef107c3fb4c75995232cc26d8c74997f0bdc75647f7885a10ac3fb4cbb88620efa65cc5510a8e15345274cb58ab611cc25b4c8d85ee0bd44294b41806a2d02637c17b0436069a604c53505c2301e23d803097ef150c6aa858e97a30adc148828c979f06246964b41818a3a7403746d98db2070c6044ab38f4a1edc0c987d28d7f05cc0bb8247062b10cc18a460787b60f841f38a18897f) (q (ReplayFast.packedGroup 6 0x14e414a8a2113ca26145094411917a05c446d8539052a3d142088643134a258c29c8660934b278c50f88cb88422612321cf4513de28442c7c2f7085640f2208c8db10fa10447a2811d0a720a5432186610b1d1ade2ac8e608b1f1adc78d829d1162163a35bc443073e14e447f86b71163108448f46b7882a191c35b8f371f9a22c2321c39f0822047445e8295134a190a43ecf4511b624bc7e78ab68c87232c4f3887d19ce190c32d8ead05e60e544e14411917a0a5421984108cc3107c4c241ed8cc207b24f8c5571cc127964f8841f084227924f8ca13085627c250eca1d1fa2281a68fd05913e12ade82d892e933b10d41df498588862ada45ec9851a3e252468f898512aa347c45e8d1f130a3fc44ce8e358aea365629b8ef2933b347c4c2899c9b072474788892c9ac31e2c41a46ed9d4e1bb2699c42113f1301e23c8c06956f0e7c3528f970c8e0a7480384149323110c6994985932240a44c24991956e26444a64889899e22224c8c985156e22942a38990930b2adc4c2463d8a9a03f479b863d07a135261ce8d338d1e1a343208ce11a9210523c5c4e703261e2a4d4c46f09ce26a266ac62d1be92ade55b82eb20612ade66a8ab70a7234cc45584ef083a15dc7ab89629a673354273841d0a723e62677c11d13f533a64908f1112211ace2c98e350d65335655b853905d6228c81a84ef204a412a55bcab705d614e44b0843918870e7c677892a956f0bac4a249fb87be38da43ec19310f926a62678fc4934b38cc49649a3884e279a4d0c2f71f562f62471c4ef09ce238a33ec425087636b46ca867c933b0bac4ab499b89de14e47a28ea711dd265626084cf110926462738837101e1e2e267878a930b0bac4a749838aaa14824bacea711e91e6e456894512c217b4495478b8abe33a477546838c6e1a32175c68305d6347c4a4468385d61a0c4a646a9853a163a2f6c5750bd91a0e1758951127a14e41cf844319de248a2c7c54d073e110c751863e88d70a7c7cb438797da20f2175c2eb1f86347c1c38959087e11ac49f4411a08a26621c3c53905d63f0c29e8d1f052a163c2b9844520560e1c21a8f1909ca409433b86390d0614e42b990250cee1ac43548fcb082225021c3c5730a723f0c14a904911b619dc2cb86390ba20e1c81986a98ae614e43cd4683a066250a2c7c53912c6251c815839f19de24b2235c95511e61e041cf8d330c7219047848353124910464518df11222066c41a819309a2310a1c3c92f12420f547d342eb9a3e10447f888db1e8a0a5422282eb127e256421f8925070e25541a98dd9156d0e1e14a8677202a1ac479b89830b250bae4d189a51322266c1a9843f202a2adc6b08d831a360d741c382eb1efa2682208cd1f0f16107429c88db1e8a0a5434186a912ea10ec80a86770d623cdc20e85390d3e34f433b86b108760a542a68593133a33546d4858f053a2f3c208811d09f23c6c235846d0512261429684b892eb107429c8f450d3e34f44b1835319a91aa646d8683083a14e47a282950cee1ac4354843b1e6e25d43cdc46f13f6104620e869f1a7a19dc358854d0b2636a44d484108d5314e47a2879a8d0714e47a28295132a1a0c29c8295202a241a341c43b083a14e44c9846f0a9a0e7c35490190d0626a614e811d04920a223c5cd1f1e8a24044a38921084e14e446d86770c0610fc7ef878b1c863c6a2f6c3530bd91e6e20e879b0872418a3c5d0630f1526766d48fdd0b2525d64ba8fff0b2526564ca899d202e26a2832c10d17e5260e14e8f1b1305418e1f08d16a0c311bc26f4fd78aea3f5a330c5f10cc1283e212841d141d28b62bb8575145912960d284a4a0bf3c7426e420380ca080a82ec0fd02313de617a890c9c670d4c17b832b1ef218c408e86731c660a3282dc93f1242416617b903ca02f0e7c80b4ffd92aa0bdc7fe48db917a236a31dc39f087218ec6d4505785ce0c9a7d0c5391f4112267c28488a08b006401590449e4308c47905055891e014c0cc505387ba0f843c7479187ae0f6c3c84fcd8aea3f32828c56319c6164271bc5471c6d3d0e05f839688a73d0c2294ffb9ff633527dfc5371eb137d63268fbe9a3f347c14a9009027e37d27d7cfaf0afd413e2018cf6a08b03cc822504d8c861744195503f873e10e46994d4f80a6353c1864fbd84ba0a1a73bc28d1cee0a226fad03f09e63ef424880531be941262138425123d40462b9857514a134961788d249a3f40444ef8f691f6a347c4a29011209224ba825cf59128d347e8088d1f127224ac4a78f69073a405c4b04d1fa0223da48258fb513be0a54826904f07d6347c2988ffd05de308268fc29520223da47da904f1e8a277c35286330c8e347a827c91f202a24ea826c93712c60fac7ac504ba022277c4988fb520933d14723504783063aca813c4730925391e2a38e4693d313cc73849df93d2277a718cea711d523262798496917322e427884e9119122e64f184eb1171347e7da8295073a38c47fe83ab023a0bbc072903f1a3e266424a80190b0a41127dacfb5204e22aa718cdad1c6224b41a98962a08b02940a54a0d803200bc18649df93be109c20e89dc93bf277c2108a0ca087146476745e78a7e11cc2f34dad873a36b24dfc9bf098e132442a49bf937e134c43b50418a9215144bd503f8a6211dc4cc503d87363b3a81dc08f003a) (ReplayFast.packedGroup 6 0x185c18c800b001e068a6f2c4f51bc93f6611881b89fa3032436380729ccf10e47334fcf80a606827e6c05320063b460d781988d670f7c359463f9da218fa7e2c62d0c9a116235ac6670d693f0e21186769f5714dc2178f649ef711bc32e86731ef6121216ec05305b93d8e27a8f189cab0f647b18e549bfb018481180d9006134b6250849d19451cee1078d2c8e2f077445e45b380ae16ca131ce9b064e415c0178263036d1c46048822901851bfe19f8dfc85870b0c2c546fb819201ca286c7170e76153428686ff0e221bec1ef841d13e93e9e21386769f3b0a541444f9986ee05ec02a473b8dfe10fc39d4f97860630827bec42507d627d2008c01100e53dee789819103aa08027bcc4f5048a144a7b1c68f0c5a1c6a7acc55b1d5614c413a4f5789ee2f2e5e584949e9713cc79fc3031e193cf62598a1c997f054465f44dd89ce1372789c4e720c13a8e2738f128d8b13dc751444180b211022f0c21f0bc11abe0df86c480ab128435780549e3714e47ec4f098a7639aa725c4210b2d34962158d2497f7392c2b04bc5978a2cdc0868bfa9de7290421c8a3481c714ac29680e29c130a540478091016202cc704903a9dd740947f44ead88ea0c0424744b1896214d2755c55b09793a9e2138d949d4711dc0ca84909a3f403c68f84331cef3c941cb4e4388ee358271cc0310256408a71bd04d1ef538ce41a83531061309e1f983ef0eed22c67e788b1125d2e2614a856c970f20cc41782f110612dfe047809105190b7604982dc83cf079c6388b8903d230b20f3c1e703ca07ac5c341e796fe079c6134e318166091a716c91d09a6131c4494e078182091a6c1c4f308b6353c73841d3846e074a6b6c0bd048d358627984909a3f05c468f4d31886a3c620c2c531030a415268fc4f3189622f2684c02b1c5933a6029848e85bb0b740184cc387b226fa650c5371ec531ee1228208989709145094a29888610fc5144c4389e614fc5c7c2950ada22f2596c22f03692c9e119850a9347268c4a846a196a631ec64886a118d12c6e6848396956f14b479e901a916b132445a4aa18a0e0e5a528c55b104214d2461c8c3160a3cfc60f4a3387be40724f2c27101ba14d246cc537130e38e2410c24d1465207e410843b103d235646c843911a9230e4f288c29467093c0184a2186fe0e5a50fca1f1896073c58d4a1f838a071c5964a1d846206d2509c3970702144a508c54320a1076610e81d8941702f428544658a861192503c42708b12256264889493cf35b448349a3884a268a4f2c1c9037a2c4a3a3cd3b19ee156413c473b8e8e10e439d49c19986127c634499b967632140e18c5a8d0f0e7c2218686930b10d466c803101d60efa4bac4c7105d232e1ea90529187311479f8b2681e70144079487d8866176a06ac0d501ae14d23cdc24f04d91a163428c45038e2c9a3c5c31719411bb614190388dd3151c2b04685838a073c5894643853e19f22b6c4330b1510361558e0687f310341ed83f88a430f8c48c441187c62472206c79f07ca27021fcc3d70f25094e290878b04a2104445e84330a660fe41df80ed034215b42ae824b04fa092429c8c350d0a236c32188bd086614cc1de855d04960efc13e8aa101da094c12882fd0276406c684835f182e1bec376840d194d1a16048808d0dd231cc0f48b8e87f31e2c124856d082222f41fc88db0c87151c7a285390ac6190c347846f0cb233a41cf86848f17104445e88db0ada14e421982950f16230c43e85650d1e19643cd813b078a0bbc789899a8f3722f40b6829505122664159879a918721f47a5868f0cb222f43c585390866151c4ba83c50c860bbc789487d899a22f47a282950a720e5443e478b9e8a14e445e829507f221f44cd84cd0aca1a3c32c846f1b063c442a1889f0f1620c243ec91d1222232c48646439e8a250c43e89288c7b133c417456d882222f4219863d118614cc296825104960efc076856d034209f461a87110c863e74653903712c1230e46d82950a72230c45e863d082210cc4c28cbb200a0f124cdcf451252250c4658962930b22f438f8975852a05b409d8e768c7b18f41258295082222f41fd88e30a72230e461894512ca110c62189448c7b104445e83fb121223dc3c3894512ca110c1cf863c918740445198a511196281a3cdc0210f35190e32188c28f370e4c75544dd88de1372235c44308d514860b888bc882314844c2824b0822250c2bb879b126d14864ba898504960924208857509ce11bc29c8fcf1c620bdc4cd88a311320e742a48520933717b44cd49a581fa2fea4c2c985126e26944e1c41f085627ba4d2c8db12863ff44944985852a25d44c288a31c66227a4c2c97509ce15d429c8295134a107c71989851259269620889470a8635824bac411125e139c29c893b123e10847ac487d884238e23cdc41f115614e427789748cc3156c25c42bb853e0aea235c39f1a611046208846b13ca1e6c49c458f84f215aa235c8bd02e222f414a84330bb63d14272846b1252163c49b446b917a14b47308f450496092429c846f08d621f47e7839d0cc21534290898385ee3de2330c539125a23e417b898288d722f414a84330bb61394125891f10fa108429c88ff11da11ac49d4643832621ba208c8db0822404414a864313ca347c1cf90110a7219847198a1c8cc319845054643a022)))) (q (q (ReplayFast.packedGroup 6 0x1b2c0e381c116091b2e60f81cd16251af66898165050d1a16342899a8d7313c433b469d830a066a227cbbf089e2b7c0e18bb8889f113c0e28ad0842f2cbc35c82170d3a2cbc35c821716051ae659781cb039a0704588469d838a2c02311c913084e2432310c4ed116502de05b8454882b0a640784083885a10bc4f04027802a009c04184148c3f0cfc24743ab87360f641d5400d816200340bb81751db622f230ec61d0e521074393461d8842109c399400d8c3a003436b84cf0e09187629f84f30c3a3b6c30f82cf19e5187e27980b50166005401385130a1606644f4461d816205cc2e4c3951a3d104e35c8f36801b003438a401d86a613a482f8412801b003405a8029003a0c9a227c1c7039e2ec200ec01d00520054047844f1df60a441639022889f407c00680b500521c5468689f1064d10561488b7e877314b429884b6848f10a46bd4123806a031a006c00d0e2a1b5c1dc8559024615ac02e8091011e091c12e8fb687730ee40918278848f02cc00a8027048e066410b43b9816202cc0918091011e0adc2b5852d051d0d5e1e68c528247007405880b501661cfc77b80150122009c04786cf17a214b42b582c50246066436b8217838e073c0e68c1c8247023400a8091004e07fc091819e83d30e7c20a400d801a1c54058873f0ab2361469d412584962dfa02ec091011e092c689400d801a017405a80b30162007477b8f3b0aae1c5202ec125001a017405980150122009c047824709e61b3c160828d01070664298849080bb04946c68091011e020c36e8d13058a0174296856b0ea9020e38a80830b1d048e046809109ee048a092c1250e2906862148310824b003405a80b3024a142c279851280bb02cc05a850b004e06ec02e8b4e824b02cc279812480bb127c02e412588e6155c25e8e3b1ce1048e1498204819f14b46aa409796be12045b5400d9b1a025c00681e9016600540488027011e092c68981a10e12127c06786eb1dda06d458040cf898a1b5a04bc00d03d202c40128015004e017424f87210d96042c372819f01fa0704571405d816602d428580b3004e06ec0498b170122017458f849b0ea5020e29680b3016202440478bd1051d017658784db163d003605980b10122023c006805d0a5a156c5e8405d889e017400681e9016602c4048808f010614c45e880971bde1cfc35e409781261ce43ab83cd16a20d4c3964083801a02cc01384bd185e12f400686db0ad6113c3a6875b0e721b9c2688725072a1d1421d8b3880bb113c02e80b1004a041202ec1e915ee024c57982d9011e2b841ba840f011a2b0c24c808306ae0d5402e90528107054c1ba861d0c3e35f42e6831902460f1c1968acd15ea0ee4577405d8aae024c579808d158600a400a836315de0c3c2b48312801b07a402e8093011a020c01480150122023c38a86e11c4e295c2278bdb019e2b845618ae715ee2bcc207837505b2003434e835515f60d8c7fa8aef06960c3a006c217081e188430f86230bd617342dc8f1f024a025c00681d6819f1b847138a57093202340128091011e0f345658aff164a085c56386111ade172474980cf161604c40998dc115b92b1e0498b5105b20dbc014801506320ca4196830f1685295e52b8aed079a2cfa52bc55714ae117469d4a57816a02c422646e1811e02447db46cf8122023c36746dd8122023c149828a8d9f0a4414546bd816236120f4c6bd03d21b3c227c0b50162113a36dc0b301620244047825d17a11b3e0478afd01262d1a0f4c08d14ae02cc05880150122009c36d873f033e2c1c0f486bf03fd07a60468ac701222c840f48e310d9e072c59446db893202cc01381b3162a00547fb80911642070436d8d710b351b6e0488b21011a3d3456346bda0a2415437084c5098602c401286dd072a413408586db15e203f435e504d81621cfc0bb46e181660054013904d0dc141563a684c50dcd414e39683530e712d1e5a38738969f2d3c24e8b14a0a31b940598015004e41360da8b1503823fde0cf8b069feb02d40598def0a15176e27a85da9a6715d4274842f0ced289e7fb8d33144d204e7fa88130846289a825c4290ced412617b8ea2a08b20dc4a48193114940f62a08930a07716840375039867e2aba81bc46d1db13f5e2738fd6a06b14246c550338a12144a2a9c55b04e912962a984a49fb33f6475f85129ebf150414d8d649cc7064c77c49e584da09c40b389e5020931367318f5e985f099c0d94c25832233aa37ac2f1085613b426686f4965f30945978b0c984b30940e181bf185d309661281c91899008601780270042006414a8f46a06306045ef4d2b8a8e10e46954433886604ba812c5850b120812020c0410149014602883bc9a731c6c1cd8d389dcf0e7c773501d8a761dea80cc4350785405e10d81aa9e530ddc7945015818a01ca192c37d064930a661481cb03823112614cc29038a307a781c2f3097d1ae635c8f02a01f0fec69d405582fe0ddc02a50078326255a7ffc8f30326226277bcef701852d2e0e78076968f2d2c2078b469ffb0c3c01680ee9fd3071c24f85949fbf0cfc18f4fcf85b20dbc18c4071806a01c23b8c0990ee108ee029803106023f3a0bec17d03ca08ea7eec77f087e1e22795c189045206ca50dc15d02ed19ae51c8a1b07d6291230bc38305c60c9a007c49d1e56178c33584d48017) (q (ReplayFast.packedGroup 6 0x2dd2005c6e116ea017c5b081c702ba056c0af8b5b16ba2da412b800b031216fc2e08d0b000a358c2d3825d0932405a005c00b01922d94034850f16ed002e171805f16c2071c0a680f916da127c19a800b0436057c5b440f980be2d840e382e3029a296c0b18b6f01162784106806901f22ddc0af8b6904322d6c800802d04ca2d9a10cc21b04ae176424c8eb4841b058c5b7808b00be2d840e3816116e60b8c0a680bf041a2ddc4cd8b71043235dc60d8b6a8433017c5b0805b029a168410c8ebc9337017c5b081c702c22dcc19e899a93c3058c5b7808b00be2d840e3816116e60b8c194834516e203e44cdc0770b4a3aec5b4816707922d6a0b1c05f16c2071c171814d1a060ca41a2833f16d600ec0048b7702c60866107821882c703e402f8b6100b605346ad808716ba058c0b2899a8013071c10e800885c702fc0b08b7306ea0dc45b68b6f05c60d7a4cdc5bd16d123161a2832490c70324370c00f15811806109823e84bb01d419d833516d611245b6418982ba056c5ad8d6916b9017e0c480bd00be2d9a0c4c00f0311062e12e8b68831306245bb8b5b158201a40c5418996b6062479e8b6d02c217861e68b7289af056c0af828e8317057c5b4816116e6056c5ae80bd031206d40d984d7093209545bb8d690b8219242f0418982be056c0c58189051d16e61e68b6c89af02f479e8b6d036605845b986e7079a2d6a07cc15d1d4901a65ba8b67017a03e45b0806916b6017e130805e83570ddc1b98b6d16de0d1468140f9893a071c07c815d16b503e610e816102be2dcc5b482570356178c30085e080d3057c5b4816116e6163407c8ea500b2135c03583cd00d2218c1a28b6c89af057c5b4821f02c22dcc2c6837902b62d74043814d017a02bc2dc85fd0c02140c24c81b91d9a095465f8b628433143c5b2420d80ae087424e81a30ca6001481d41ff80ca00340618e99041608bc1128b6316c22d940bf88c50352178c3008dff09b619ea0e0ccf9158105ee006817b16d207043708b6282f7084410f817a8383083410c817b96ca2ddc1c08dda80bf06cc0158106801f003c5ad805f16da12bc1e58b70801f003c37385f480bf0d1c03f400f96c22dd402f8b771b1e01fc67c8b5f0652011c0e0800e812f2d7c007c097001d017e5b08b750a1e2d940bd8b6d00be01fc6c78343012e23240ff417b96ea07142578b7100f62dac16a8331093e083c67c8d8f00662d7c04b817b09ad0d26194833b06420b6c5b5405f8716017c048822d018637ac0b08b5b16e60f245b8834919ea006c80048c5801a127c24e8b6d1b862dda226cb7308c211320ecc37303b11db65ad826916d1079610681e504791dae5b7861716d91cb61e6872c8eb700345ba4333866611745b84215841e08545b28dd316c51d4e1718cf085c30b8474a475196ce09845ad474d96b61d167968b5c8e73127c5ba472d82162d6a0ffcb6316be2d940ff81e50396208a394c15f0d7d1bae1688b668dcf09845b346e19e56097612e8b668dbb02247a746db838a2dd233dcd1b16dd002624e86e700030004004867a8d7b01945ba800d0a12379a2decb5b1d4a16f22d7c3f707ea1e72291c4ef09da2312205c2930d79081e3b787b701ce228204fc245013e1b74122840b040e12bc3824207848a14f4205827b0bea29ec02f83cb07922a6c5518161040d102e29e82450506102c2578a9e8817017c2d78db90a46149c53d826f07960f240af8a9b1546081e1c486da83ef0b54747409f8a7a0914141809f0a7a15040fb86d7080a2a7a0fbc3950a7e1504552830b1d962a6204fc1f70e5a07bc103853f0a821ccc20581f70e5a07bc103809f0dc20d7453446e18a1e29c40f7852514de297c29f8ed50a46090426d86eb0d02299c25b849b1d861d4437083910db51bae538815b02be058452e8a6314da16342078a34813f09142d7872d0dd6078c0628739013d1bae29e854105063a843758113021a1ca454f473983ee091439c853d0506298239cc1f70e5a07bc103853d048a0d7439c836305062a6239cc53d05062a7231ec63d12291cce02983128e5b091439041f7848a07dc390c53d1f111b8629f853d0dc2275c42e84cf139d1b9e10e81c70b611b6e29f858309ea393c6e9808d1dad16be29e82450506007c01285af1c9e09141c981768b5f1b6c29f8e9d14fe00e437380d114f6007c012802b0a46149c2a0824103c602fc07881311e8205041378a9714c206cc062809b150a16bc0df82571b0e31ba373c6db048a14f414186eb0a7e3a7453f86e7153e091429e828308162a940e68721021a1ca653d872782ba3612390c53f0eda1dac240834b15311c1629e8f488dd714f41418a768dcf1b6c29f8e9d0a7a09141418aa514fe29dc0e681130ed11b6e00b82450db51b5e29e85410dae0f541ef89388daf14f436b903c8dcb0e2c19346e18dc2127424f8ab48dc32a3424d8a868db733e436e46d787b2253a205c6e108161b5c5578aab06620cd455684af14a91b5e19486d688171b6c370832908160c7c52a440b8dca0cf4194824508151b9637083290a7e15041858aae8dc314f412282830dc20cec55246e1848a1b6c36ec53d0506294a103c02f0036081a205c53d0a820a0c54f846908151b6e194807e8daf14fc2a0830a8a03086428040bb885202ea367c6cb186e316c0df8b3a8d97) (ReplayFast.packedGroup 6 0x2c2d28d8700ee049c75282550215037e5ad81550b7902ae5b482b90549019e5ad800d0016019c001868116da02ac70d85e08157218c3758b64800f1bac6c240039582218c5b280ab003e002c0608227044608845bb8b6116c612740e3859b0bc618640018b6d066a017c00382d516d604147528469015f0d2c1cb40039582000c054c01f02c5000e4318b6500162d6c5b382d100063614752400390c62d941118b61044a2da412b81c7044e2ddc24e822116c6166c6b385a10bbe342c05480ff000601d4194833b063e2daa02fc3351d1d016e00580630e222d8c2d485f90b42186c02b800d0186376c118822f16ca2ddc5b48863039e0dcc71786010542140200fc05f16da016c5ad83cb16e202bc5b9801f004a379c22f80c119f902be02d8b5b00be16e204bc0df01c212b202fc00f158205a424c809700b62d6c0c5802d003e009402f8b6104ae2da405780a902ae053c07d8b7316ba0e241428f4116c62d940bf81c30352359c2d084d4815f017c5b0802500b62d6c04b825716d2062c0b48499015e003c5608121035b002c3404121844a08ac5b28b6310c6070c36e405f812e09540158d9f1e5606cc5b28b63045e218c02f8b68815f02bc560802d19e102be1b6809704aa016c5ad801f004a00ac00581ad015e3a940d58b7702422d8412b8de316d106b61b6802500162dd40e781c716ca376c5b040af815e02ac1b6802d09a902be016836d00b62d6c6868097068a2dc45ba83c916e602bc5b281cf0b42359c055836d003e009400580c3035a2d84117871116d2017c5b141ad82d2126404b805b16b6007c00582570b36069e5b48e9916c502be02d8b5b003e009400580ae82d300b46e340af82d22da46ed825716c1025e1be802d1a1a016c19480af1a16169c0078ac1012e2d940d38ea5068207045b541a790c62d2c5ba414d868a0cfc7528b751aee2daa093c1c3029a00140d340af80b62d6c016800b14b6049c5b480af015a053c04b8b5d16ca003c06f80e1158206b45b081c3064e12a410a8b76835b08bc17140af80b62d6c06580ae824f016c5ad80cb02aa02be07f800f15820d147524001838e00042ec409780b62d6c065802d05c6089c111822504422ddc5b08b6916c634341a28b75093a06b46b183470b822b047528e2480bf0094005805f16ca025c5b08ddb00be2d9404b8b610446016c5ad8155011201640c5802b06da0e241c1838b015e36445b98b6f16ee17f432484db1b92163412a8505093206ea04bc05b16b6055404480590316095c04b836d07120e2c0578b7316ee17f46e4409780b62d6c12b817f00be2d940aa808900b2062c016801f004a002c09385e90bf6184c0ed82a709fa2ddc11380c280bf016c5ad8155011201640c5802d1a362dbc02f8b6104ae025c093861306e2075e2258b72812f0db41c4838b1d8a2dcc0eb8b7680bf017c5ae80e101be016c5ad815500b200ac52d84ad012e03041b68389071606ec7628b7316ee09540ebc5ff1b91049e6c38dd50359017e33d80cb00b62d6c0aa805f024e062c04481d7012e2d8412b844116e6016401683270932076435e8b7683af0e241c18b73081e2dba04bc18b00b62d6c0aa8059012e3b14324802d03ae2ddc13084991a362dbc26d84fe812f00b41b6809703af12cc193409796ee0dcc33d405f80b62d6c0aa808900b2062c2e585cd0b4a02bc02f8b61012e1d320e0cc8b16e9025e1188b7703560db402d802d16ea33c46868ac106523a945a5405f8b9e17fc2f585cb1b0e05fc12b81d7034e08dc151405b805a025c5bb83330dca017c04b8b7704622d8402d822d16c6005c1138b650382377412a83188383070c0e0405b80be025c5bb823116c2016c06c8b5d044e2d94431825f0182021c0c5802d1b0e1dac309433380be025c5bb823116c208b45b1822716ca218c1198b69018203645ae80dd01b6296c24c84a916da2dd40e2899a812f017c04b8b6501b2089411080db051d09860168326812f025c5b08b6704c20c6204bc6db10c6025c5b98379066500260048b7489ab01dc1948d0c812f218c0c5802d002e00ac2d8837706e61bec5b68b6f093237ec37f875306522dac5608b751916025c2d485f90cd208f46eb84d48b63218c199c6e104be03645ae80870316017c060802d00160ccc5b684a11c2a1762199c3271a1a126419485b084bf017c06080d916ba062c00f8025015202b40a9815116e62da467f800f1e8208bc5bb8ac116ca2d840e1825f16da3ca419483331441097e005821583fe2dd202fc01f004a002c06186e716d208545b080d90e8a017c5ae837b16de0dfc5b9840f06fa2ddc25d8b6106fa2db4250888080bf017c560825f16cd266e0a8818b005a1b743b5c36f06be2dba372c6e516d91d36012801f00160db40614745803e00940058d8a8df70ddc1b9876a8dcf036414e80db005616fe258828e896b0ddc1b9867b16d912c679781e0842b1b9c10a44ad895a12d429a43198016042210ac02b0365062e10a820b005606cc10a831916ee087c0c543198702082c171c01f004a002c0614265895612c212ecf2f179e0a3a10acb61003e08745bb800b0702085210cc15702a61d32106c10516b506265b4815516b605443a24163801604120a6c1c30df503e61138d8a800f178c6b386190b420c64003807480d3040c5b3405f838e))) (q (ReplayFast.packedGroup 6 0x80e00384b883ff0f7c56d41ed87aa003a0f2c19b033e13d46dd41d78a62093c1268f07184107060e081d710d1076e1738d0c83b3243417b890e83af3b240e082f110b507066468ec883671f5449a80e70f0506b60e6848100ea2ff417d41ab809e012c0a541a9881e1df20d3c5970a36120a0d1c5b5164e0a1a0c5c4ed09d2292a069c0d3025d0626173832282ff10ec75c417b9452290a0b4c3eb1c81058e0f6848482af13b427389ee81b327fc74582a901b23b3413a414d85ee12fa093c51b19d5037e21680de82433cb45e7855282170cdc14340fb885a1faa06fc0e71cad02e6016801b01dd02ce07387d0815b24bc07387ce815710fc512407780ee1e8c1ea879e81532f140548ba302262baa054c111021e2b5203bc3df07b21e72037c52b0a6609ba034c24505a5019e5a98b570b1a2cf2032cf2d04dd018e0ad81748007018c001406186060f042978c2080bf13dc24a405b873e2642011c28d050e0474354401f87b2003e1cd82f708560ea2005c8891479002614a85411ac9001e298852904d900161198eb6800706041704001804600145b680650002000c5b0820f001e2b040e1886300ae002c1be800716ea0034061822d16c6022400486130dba169424c8c8b08922daa004c007000a2db4032837d00162dd400680c304660622003c009000a2db400f805b16de2ddc0028b6d06fa002c032800700be3a645b184db00062d840118001041e003c56081c30472166a003c05b16de022c0028b6d06fa008c032800100062d84107800f1582070c431800b00c21b7400381a680c300145b68009003f12641924007804600040018b61041e003c56081c310c6007c00580070bb1017e5b4837d0016019a004cb77000a2db41be80230002000c5b0820f001e2b040e1886300160ca41a280fb00122dd42fb8679093a07fc300850305422da202dc00500b5008e0028b6d00ca00040018b61041e003c56081c310c6002c1b680a90046037c7528b691d322d8c02f806116ee11245b5803b00de16845ba8d67093a166a030c00b000a2db4032805f16ee0dcc5b7836d0002000c5b0820f10c6003c56081c30152008c06f8b691d322d8c24c859b1a06359c2d0814c80bf017c5b9800100062d841078863001e2b040e180a90046037c5b4800516da01943ad8cfe80bf00040018b61041e218c0078ac1038602a401180df16d200145b6806500160de41b88b7716de08cc6b94023800a2db4032800b03562ddc0118b7306e22dbc1a28d730a1239d2011c1ab16ee00145b683450d7a3ad2002c01f0016008c05680048047000c5b08739001e2b0400081c3041e218c0b48b74800b0414000800316c2083c0078ac10386218c002849916ea05a41ba81d6800b2d6c000800316c2083c0078ac10386218c02b802316ee12841bb870703461764329800501fa40ea011c00100062d84107800f1582070c431800b16ea0e0424f83350e0e1a9c3518b6f16e611840118b630b36359c2d0807719163a940578b6a804737440118d00800f095c1064003800600040078ac1000e017c105822916c608bc5b483290182218c0078ac1003e002c03080690b4217cc03b823f16ce0ae46c281031d4901a60448863001e2b0402b800b0ca6019e0ac844c80c308c425a8b7680b7346c5b64007800608a45b1823116ee0004431800f15822dd40e7800716be350c0f284db0bee2dbc2d2835919162daa003c00100062dd40078ac1039e082c060806310c6007c0c0800705ba2dac64585a90bf208f40f18d5106bd001e0c08001001e2b040e7800304522d8c1188b77041603040598063003e2dbc26d805b19162dac029803105b62db419a885e8007018c0058d7316de001c0018b6c80bf073c5ba400780c6002c1be80068007018c005800316e60dfc003c75b0185000e0318b750002003c560800b001a030c1c08b770936084c10c86a680032d945ba801f00160034000800316c204841be8b6d09362ddc1c681a880070004006800b093a127c5bb8b6d044e080a000c00f158200040318b61038e1b8c000806500c6018406780030ab609c405c800b14b633b2001cb670002000c05c800b058a0ada001c00f1582018c5b081c700c2019c0058b690436001c06f4001801e2b040058a5b0002071c5b08b67044633b2000c15716ee00340078ac1001601a402f8b61097608740b18dd301862d8c00182250112166c5b48d871ace1684055807701522d6c752815504ae06ac00040ab801e2b0419d833d16d62dc477e81ab1d762dca02fc15716ee00340078ac1003e002c6ed836d02fe2db41bd837f02f62dbc5b9805f1aae2d7c0d9810b00cd017e0078ac105b2017c30a85fd01160cd4111800b14b60954093859900ce09a405586be82ff088c00681ac80d30034005818b16c204841118ec316be01a40d9817e80d3003c560801f00d2019a0c6c18d036906ce0078ac10072007c0058e2916de0e140d4cb73079a1d44396418b82ae2ddc006800f1582002c10e81631ba6030c5b180030b36359c2d0818b16da0ddc0b4418b801e2b041a4800f158201dc039803b01522dac75282db06820c820b1c21d001a003c560800b01820db40b1816902ff1a045b64169866a16520b1c00f158202a403341578016089c52d8ced16cd049e0ab81590ed904860058dda81f7070c1078863003e) (q (ReplayFast.packedGroup 6 0x223426188908a5b14c42968533097a3c841dc45e99fb2069458e45e3886a0f122f0c5290a560ff472d45df885a039c1d545d988ee060424844dd9ce613722ebc08f1ecd169e81585a71279173e042808b16f9173614982868b9710c41e245c199b20f0a03bc60700ed025e18d8097006116f63fa88010fee0eb22dcc04b033d16de21387aa8217042c14745b18192073c3638c8a8b4f110c4a845a5888628f22cdc291050d166666d8ce31f0d16560c988ae8aab10bc3cb452587b224ea290ca33139a0f843c944ad89ee12b43628f0682c713bc11b819302c5146e29685310971141647188dd09d62922281c4ef09da227a280c4c308da3c0a27fc5391fad135626a891709a620ea170c4cd09da0b8227ec7f109921e9a09ac0950269135e23884a489ab13244ba4229980608a215ec2bd0c0a365a256c4ad091d12d625a84cf09a6262225ac84d10a112ce2748faa895b39440cb849682fb03240be415182a2053c60040ad815a1df2254c7870fb2039c49c421b8506086a1e7c547073e10e42af8683079d12865148a3684d313b413440d9849e0362235c54d1f81117e2108ee6889b058470d425388fa094a09ac42902690d861a28360854710c415141898a4a0622038c0c500e111061228de487f300d480a4015805200521f6c55d19710dfe27a837e875b14ec723438d852a38e21c5c41f0bd90da62768368870f15342354385885626821c1c0c90d55005600a8e0886ff0a5c63d422184420fe21bbc41f1b590dce266888a86cf0b6c17283c286c30df46e64359938e10fc4e243378a6e25120aac04f1a89016602c81551b210b06160858a83ef0cb40fb431182b216342db41898a5214c40c442eb81da03ac603422f845e06e2171c42705ee0fac62642e18a6e165c720865b0a2e3c42153cfb50ced04e649482a7126e3d141758139129a109c17182e11f8a1c6a175c2a7126e14ec09c894d1252109c171831085c304e44a68929084e0b8c1b08ec712850a9e15389070272253417087d71252109c17184590c9619546708609107a02ec6d28235115613d44b1854d1b263f02170c92905c604e44a68427054e241c22c86550c1220f46d288ab05bb13d47af42a792c60a9c47a854f05ba13e409c894d05d61f5c171843f1cfa3f02153c73f12c20b7427c8139129a258c153900c85bb258c16e895505c20cdc4ad854b107a04e44a68f45054e1c2c3878f790e7e22ac4b0853709920d9c684835918423ed42978e5102d239040278ff9126d0d667bc88ab05c21cfc4b085371e8a0bac1ac87d686cf3d1416e895509e60bac3eb849706b30bbc3138928869306d4761847709210cde22d89e908e6156c0298f791b1212e2170c2dd12aa13cc170845b13d20cce2898d57063f3f7c25d42e191ea0b744aa883d09e6256c0d28fd91ef204e44a689631e8a0a9c7da82e3087e37d41708a8b0ced0b7617182a70272253416e89611e8a258c21f831f11563c6c6fa42dd8a720a9c09c894d1e8a258c21f82dd1182345a175c139129a40bc17542dd854e04e44a682dd0e7e153c47a431f92c60a9c09c894d0a860b72175c13905c60bac14e82a7129a3a044b142eb82720bac03488bc85d70b8c1538139129a0c844b0831f05d50c866948ada863f0b8c1538139129a09dc47a89630aaa0b7218cc4f5048a079463d42fb8aae3dfc79d8e71046238ea173c5471ef90b8e09c894d07c21e12170c13908890b767bc84f91d710a9e09c8a26854b0fb463242a387f60efa134c42b1f8d037e29d80de84c314dc7b242398a7e1c8a115c381000905b61f389a482731e144b18f4502da098409c89370a8210c40048ff30472258411583fb12aa34ec7368e1102e614b471e84d684733d141308139126e00241ca8269123104e64b18929072a24641f8813912c21bd411c8d1f12a904e61ca891907e224a421582f10a763d144b182610a7a2e243eb80e7075a39ac31586351a7a175c09c83671f36250a130c929072a246427284f309ea09844aa896105e608ac49b842b07e23c241298da0845724a41ca891907f637bc4a1895b08420a820b6c929072a24640b887d702da13cc27a89551156026441e819b014e01fc115416d82e21f5c0b689610a7a0a441ca8919089639ec49b80f11286039c1f880f508862f52150c539098611b42768d071e0509a61fb823992521f5c4b185431e8a10bc11c823e82db0e5448c8f4504d2106c21889371252250c1f782f1073a3b3c7da824502d909a61ca8919054209a4269883c85430e54290426982e21f5c4b18f4504c214dc7878691125210bc2cb8fb509da344429f895484c30e5448c84f309ea255449488ab05e61334130868f0cb20e1a130c9630a8613341f1855e847313d41498239126e097e2a08e7a8473258c2a1823902db13d40b6896304be3c3c347862d125210ac130871a84bf1c2c38783950a2624641c984c7018614244ad4239846a091411c416d84be24dc218854112c624a40b687d7085e3efc7f98fb484bf097c494826185e20e5448c425f938639544b1424d85de189a11fcfb5131d08e66d889068457064c0368ac480d30a5c03441bb8376335c143422985260822113c405072a101a110c3e307ce0f643c7421d91961e444dd83e50f39086e1378271045e06320ddc22f03750866236814c842b1524106c5371b39) (ReplayFast.packedGroup 6 0x3de4115806884df09c4186826e8643134c2638884861b1764596426780b6347c0bc845b13d2014c239855b09e600341338ead200606bc18d426788b627a4029855b09e60c3416f82db1e76179c133825900d206120ffc4e906a63ee2031c4ed09ce280a02dc06302420e5412580630956196c1b983210992171414a81ff1456107402d432180c6196c1b984ab04960c843f6829503fe016c43f432180c612ac32d83730f5a10a419044578ae614dc22b432186e619ac190465b80c612ac2b988751041130632d84c08cd719ac21f83728cd710fc4ca44c18cd6265426089f48cd715741b989f507d61bb433544c18982133c4ca83eb10ed196e32d8a0f06e50676017801b033921d626084cf09da21aa42dc3810bad1bd638b85d68b8b018c2e284ab0a861bd41b983df087e27d2376c4c910e912ae25586ec909b20841b987e51b29208626084cf132a3a9c435437386e6220a402c6f512a6132441c46f589823f9a2d2c5a514451bb644784c9148d196e26084cf132a109c43545c58fca130426785b710d512ae26084cf11250dce2648a3882430dcc32d83730b8a216a032c00d0d4640cc061406380ca156c12582a913fe3a2c031839309561bb2031c06500c60482376cbcf1001018e1488e8b0552092c0068f7909ea077c37a816b00c512ae0068f790a120c660b780c28243092c15489ff02423a2a17ec42110090bb614b831885d7134c266883884070ac4157888880c709147bc85b90a12018c258406f8886377a032c065040600341154065801a0194101850911120e542ad855d05d60a0c3768dbd09563764410806f109a0bf4176482184061424283800d1bd51bb62ae82830ab609ac3cd86ec8407080c03282eb0aba0a0c41081b1001a057c44448218ab612e425d851b0a5e09c40b3810501a23d6c19f83c08637150434186fe840715741418203036201942ad800d11120c6c1dc888c863715740328395001a0a0c10181af05d60c6c1a2833f02f220842f1484d82f20574426826e8407156c101400b8a8e0e543d084650016268c4fa48898722030a440c2350a25218e31681ec8f430f643a984cf14291d4e1ef887285d701941c8875305d633f2376c15d0dd91d6e2c3851286cf0acc1b3475385d6157403b86a9880a0a0c23cc5a719550d9e15a80c285d70e54032c2eb09f2019442885730a6e218c66484650d621e8425f89150cee133c3a942eb84960194440855b0aba0d9c2048541001a05e4175875b096d0bae21a852f05d60efa1b3c06510c615741418409146632aa032c55d11160a0c1b3824b10a20f4c27c8a11053a156c03243678ab611e40d88393110210c40068889077237ec1b386a9017122262ad8479036222240af855b0aba0a0c23c81b1111222360ae826e911722042ae84310ab600341c9888b0a1208ac3548deb050609bc037824f00a203bc1df488b8726156c00684790362030c6f5815f050609bc03783b91fbe39e2431c85106b2134c266843f11051c3612580658e1a019412e45b9840216e410247dd90c6222c26787dc91170f6442a4479897612e423c8dfa9103157411084071101222600680c291030c2c2ae8283193a070426784d31229014602883be90c7134c26683ef10e91e7e2a1841d0f3d217e0aa83c290af0f641f3877a90a3247426689588f430fd426687a083b70df40ed447f8a8e263c23f8e5485cf10fc173484d886a14cc37083051ca520f60758154904303b437148019e5a09d23fac1af1d551fb62138868802703ac00947eb9e8a091c4c447e98ae635323f3c2b101851d3621f83df08c91d163a687450fd51f761ec89bc8faf13e43d5c5850a251e7e21d89f48f3b139c7bd435988860d623cbc43b176d03ee07d87e9085a108c4dc47939f0609d23c8c5391db11e3e2778fae8f0b139c68b476d8a8234c23b5c2dd11791d6e1c481da897f12fc4d884e913a11d4e42c841d10ad1d467a28d951225171626489ce8833171420c474d884610bc4d6474588421f9a39dc7dd0852259a39cc739085e10a44d747398fda109c3f3472d85b23e62394c2ef0bc51c8e20e8d2a8e230f7c4e5470f89ea33ca06fc39b01bd17062a3820c8027004c2e045d78026175a04bc013012d05560098154895b004c25642eb80260baa115c0130455075e00981d68e17004c60340f9802603e2002c01300091bfe0098a508df7004c728423b802608ea37ac01320691bae0098dd08dcf004c7a346e58026362a1c6c01307191036009840c8dc7004c4c246e18026208236ec01320351b6e00990228d8f004c60446bf80263c1a35ec0131e811aae0098e4e8d53004c72446a78026379a351c0131a69030e00980c28063004c018468380263362340c01319b919ee18a82528cf3039c3bb465583223e8228cc4031bdd12fe27684e713690b8e21582f705c6145c28c8ef5097d0fce1f986548c4313bc31040fb883e03ea330cfd51bdd196e26784c110b919561348f808c930534315cf85001d186e16487288c2706bc330450d89da17ca009c50d0025181e2748ee88c0b10a44fa450d872a14320dfcbb115a606fc5d44601a0ca2ef22ffcae5037a2b8a2fec1bf17cd17ee80783fb0a5632ea2fbc36f0e7517ce2bb8e4a86430f7c19042e389da0b8a2f6c1c9163117ae2f585ed148a13444eb45ed899613144e945eb90c2))))) (q (q (q (ReplayFast.packedGroup 6 0x219c21487a886230de418842678216099c7a5845b05de115c263c7f71eba1f3225ac4b512e210bc3f044b5885a10ac3ef445780623d4c085813908ae1f6c72a87cc88af04041ec83df072a24c2133c26708ae133c72f44578f4a0bae217883084cf236c13382eb099e0f9c3c042eb87ce1da2133c2eb04ce3aa2175c0311056133c47942678ae615d47c58a2c848f13c427488e08217042c26a41018a6e158c080868e8217099c085843505d615047f9410b82161d14175824704ce13dc22b829304bd115e0858139121a13a43a8430d8aba09aa123c03104ce042c175830d09ea0a4c12f8457097e091a22bc2eb09ea099c149825f15423de2186c4f50526097c4b4896b0e76259c4b784e7087e115a175c10b05d611fc4f4845b09e6347c018830d096a0ccc27c87451e8a14dc34f8ce111f63e1c48e44b5806223a2186c2eb04ce13cc2a0830d05d6347c085847f0e721d4223fc47f116613a445b447f89d613c44da4479921a108448842479e8a14dc42884b5053e11e42678859048e1e9a23cc7ef0fd62722175c63d0217099c2a0810b05d60d662188ff285d70bac1ac84659a3e05e21acc26f02150c8664f8335166d042e133803105d613cc22d89e90666142471e84f31d5a00c422d89e9066613e4184800d156e0f8c2698d091082284414e828f02b6042a18dc54109e60c362188f1885bf150c2c842b181e20002133c2671066134c4874267984e099c01882b109a6247447d8f6b11d10ac60188841105a3dac41542718a3a0ea2133c26f04cd09ae13f827084cf360c3ee80311ea609ac27a82b105be27544b4830d1312158c34c860904cd0c360068f7909f214243a689c902de1b9216fc2b109a620e2158c4cf099a2154428826b056200c426684cf108613d47a985630d1a338416f84b50b323cdc27c8359062a027c28942df899a3d1407d847e856309ac137c271006236ba135c26b05d62452135c4cd099e18841298f450a6e21543d3842d1c8d099e2cc84f911020aea11fc53f09160c82068cecd01a108a62398f3b05b6400a032c30100c9075e213859f08d506d61258e8c82cf15cc2ba8a4c81a306d4111820081070f643a9406588e60c2418d405b8f6a132440c403180ca0e5402d80650106075c27984310436157411f853f1d5a0e4c688800d0d8a1a0c71687f119ea00c4141825f02ce144c34284f91416030c119826b01a232ec1e989750451059e279800d0d5607d40b38490847f13cc218821b001a1b143418ead0dc2179a10dc0170612086c2e2422988ca110c4a04203884610bc4f641d780ca016c68f84f3010610c41018e2d0ae6075c17788c91a12086a0ebc53703ae13f41148627116a2072114c853099226ca10dcead0a7e0034247852f0a52217a101c4f31d5a156c22d89e908e63f32080c5750cee34cc275889e81070194080855d00b6347c101821b09e61b143f88393047e144c114819704ce0bbc7168543010626fc66182b084cf13cc006848f0a521bec59382830f3508a61148496847f01941c9810100b614fc11f81f51c1908fe0328393001a0404355855d00b6080c10d84f30d8a1fc4248828302cf001c0b3826e8437016c29f82970e1d080e02d84f305be14fc2398fa50c09075e29b84d3098e20943d7862710d5040602d8d1f1b06020c7168cc30201020e07d84d3098e020c3d741018ae60fb411f40e3801a1afc37d848e80cb099c02d84f30a7e0034071810100ca0c0c7cb8ead0a5e14a441e901880cb01940eb855303cf15742028283088a11e20ebc0e304ce016c00689ff117a04ac256410181c601942ae805b04ce13cc24b83030aa6111435484f3092e0c0c3f6849108ee14a4183800d03ae14fc3f8840519f20e4415c844504aa0034101827502021a8c28982171aea1bac1bf81e70d42207c41440e381c6099c02d83031f2e14bc279855d00ca3ab4464852919f600340eb853f061a086a071c267072233ec03281791022016c1338d8101e200340eb84f310423de41228297095a1b143ad8203040a09d411685d701c5208603281791022016c1338d51061a14a461083071b6a3a2a408c05b09e6124429482670fda019406c47f1836a28747f647ed89e6003424b8e430d7d0c3600682030619154e1ec83df0aa51d6e7668a1d1d861d6c7d847ad827213a448f4553942e132443942b1873639641d4406580b6099c2798f0d0ab627a41a184731e9600340eb853f0aba0ac403282830bce279420280770006035406e844501523f74655406589e60e440b58064856305e402d84730362099c2798f0d072200340eb806518060ac42a984f31ef2091414b86c510b612c4102455389e63c3418389e90332176467d85528363156c28481b109710d0e1a180791e751c4627481388ddb1bb4408842f13ed1bb62be8f01084e1ff232dc7bf09e21ff2302c4f31842380c2484321875e14d2133c26700b6347c71683210a86158c30286970ca2196c26489cb1a961fc232dc7a71a962162190c3210cb61324388465b87be2162190c3f5064118162a184d3098e0c843d7843f0c090dce6878396861b00341868c2100a61b841b98274861b13cc298830c84df14c413745c5801a125c24883090df50616298818486e713cc2ec8a1d1ef20662186c47704ea2874761851284df14a41374185830a1242138c00d00d3) (q (ReplayFast.packedGroup 6 0x12966df8b3a8913332c66084db18ed0f761ee83e50f45045e036811688af3ce481f4449994a317424f8cb284370bd42448f6c84071d142a384490406086c7b7842310051126210842f101a3dbc404420384061ff210dc9f3135a3dbc4f64215842a10bc10d43df87be10bc21087ba87bf1ee421188ba879f3a4438586fe8773108440541a78ac21a3c3488659034d0bae2758f54857711c427d84a48503109c106405b8afa016a13ec5890b0e2f2a10ac7cb08421f3a109c3d907be24c2094c5750425004e09c81290ee604a40098549001614dc2b086910efa3ed42f987788027004c0948549001614dc2b084490d1d05b61f1878c803f0f8c3af4013803e157413e812910ae152481486c102da004c3c0416d80161584347864107a63abc17785e31cf236641d0877d06ba1de422f835307922fe2094c3e7003f04e4094801f0016239c2b286990c1220ac6d288988253007c094800b0aca1a3c29b87c51a6623aa094c01f025213a44754129803e04a400583b9203e004c22b840a8253007c005812911e6159434788ed04d223aa094c00b003e13d42b286970ca20a6c12f88f111f239a4477401f8252007c00583cf02da0a0400585490abe1a3c10a86990c1214dc15d8d331b4a227a15dc7b7046e0aec3ed42158aea206c3d284eb05d60852140c82d11f61dd403685490abe1a5c2ce905c82db05e42a4855f0d1e15741408537080e05b4224c75d1a661de20b6c55d02d9101e279853f086239321e7c39502f204a600f84f30a7e2e24094416d880e05b21dcc53f062904a600f84f30a7e04a45c742bf81da03ac37d41699c1e06e2094c01f203e004c005855d050204a2009c4351a3e015425683030d8a065c009401f803e002c2a4855f0d1a18dc3c0893f070e256200fc00b003e05a415f800b09ce15d42638f54857f15242af868f0cb23be427385750a8205e42188ff315663d5421182bf06b31da40c9876e857f15242af86990c120afc2a4855f0d2e167407e8119039220d20b4c35902d2094c2ae8227079d05a62a4800b09ce15d42ae840507721dfc0b4877a87731574140816c86b30b74129401f9206002c2a4855f0d1e007c31683590f8e1dd42ef88fe86b3002c2a4855f0d1e19641dc854106b2007c3f1800b09ce102e2ba8f54803f002c2a4855f0d1e196400f83b8879f1c1418a43b992063be41dbc82d0326226a00fc549076e240c27a829b0016157c347862d04be23f400f88fe876f240c00585490aea139c4c6820c80c310b4030416d9b5605b2109c4eb20950096012821285c70fac1714121824217aa1afc3df079d049e28a812686930f7c391433388f6184a186c0870b9d0bf60a283b701e10b662ba8e44834f14e40d341ad8ae618fa008c057002100e601c81ac82ff10740bf4169884a05a2137c3351fd1088e1118348824f15e4093401d88420072135d0211bf9099e81086e684cb3ac409c421b88462482100c4f504bd073665e8cc7065e2d620d5c0771959067e0868c0e82531014656410b924e10ac49a4101820e36641d18cba80c310ac3b0405b8fee3d742bd87f705fa16f202ac3031191002e08583950016016c137876b061a042a00bc43f0b49002e02d80310aba09ac085805b001a002c256802d07220d7c018855d04f6018400b810b00b60034256810b0722016c0068b270425005e02d800b0d8a00c4085800d095a00b41c8835f072a157413d8061036e005c19481010aa604a40f78cf9064e101464f8ca7166e32bc62b8c7305b2071c02a41298652232403d844906961b3c64f8ca7195e315c3968c3480c31b1429f839509ea0ca4018849908e6116c4f4861f00f60d2c296868100c2143c13286850106327c6538b37190617dc62b406189ea00c4199400b80b600c42ae826b02160e54005803100c1040602d84f50a2501864c384ab0cd61302005c03102160e441ca805b0436003400586ab0a1e1e840308d570a36099a030cdd900b61574018827b02160e540308129068a3f7c1a38445194e2cdc61a8c17193a32ac0e6840f090221fa005c05b0436042c080810b09f20e542d3800a82030e543d084f505360e54018855d04f604041dc87ab07220e5414d84f503c600340d581e5033e07c4017825103020c4c2058f5b0186320c59b8c9d041616c20d5c29b003206ac37a85b88203078c01882011e563d6c25d8c291fbe0d1c041810087730d1c03c84ba86f33eb451d421b8216086c186c39502f1099e35581ef0815086e018830d00b5084e149802d002e1b9c36d81dd025a030a080ccaf1906327459b82130b6101861dc84bb1e56102a02dc05b18860182055c44301550186133880480b7042c1ca810102160de403083d30436099c40b805a86f3086c13384aa84370404133810b04360f4c1bc80619f2e0c0c03084770cfe23221bcc57311b6213210dc3790216040418188c91f2e11dc0188267130e086c20d84c8843713cc10d819886f3099c1bc8031130e132226ac4fb0271040627e810082cf26041f5897a8203099c26a87f900b7016c4728031130e2364080889502cd13560188267130e1fe4264cfbf09aa132428e810110da13c4413451d8f5213a43d844fd84ce154a26ac65b048e0404501426782160e5445e8266899b13cc29f8d2e88af115c4b9842b12ed115e213842512e10de63f284cf0b6e) (ReplayFast.packedGroup 6 0x79e00581e7003e14dc14085ed04f90a0600f81e7057e0a044578f5304bd0a0600f81e7057e150c12f889f003e079c15f85030a8615cc14088a4857f256449285430ae60afc278828112910afe46b842711b60982144c93b125a0b8c4a841e78512007c420817103cd0a26144855d057e165413f8c36857f0a2400f8958851305c41448543003e097c30042a9842a3c6a144c171003e229c281820284fb21042b98d970d1e09c625a883684bf26a409c424789e224920f3c5ed1b2e1a3c2b981e7103620c429087a484070f7c13041e79cbe09820b6c019036d036621583ef05e2097a00fc9e9000f007c00380d902da080c0f38303203e09f20f3c0d90aba01dc06c800703cd080e621801e82db0364519855d000e0a0c06c800b0551059e1258801051103662e4801f81b2059c02a841101b2059c02a816d0016059c02a80d90e22007c13040d982ce015400583ed0abe1a5c32880d90406205c7a2820d048e27f450289b7062e0d7c4f9424789d21164520420381b224b406c8167086214fc7f988e500160fb42af86950cce01547a282cb0419036600583ed0abe1a5c328820301b2080c00583ed0abe15cc34a866702ce015438882610c42204c7b786ec8407059c203800b02ce01541f6855f0d1a18dc34a8667048e09841658202848f11fc12382bf04e1091e12384e909e21a1c4694203840609c43a242cb84060ee215fc4eb1ede22fa138ca030d0e27ba12fc53704be1a3c2af85152085097e316827082cf157402d800b02ce07867a285c082cf1eb42ae805b07b2002c2b2868f0c5a1c6c17788c881b3248c6a587ca80bf11fc106400793d2017c02a800681a314bc15f9018800f0fac00382c901a1001e068816705a2001a068c0d102e204c4005855d080a01dc15c84f31192390c3f88c9318d631047118d15173503460b3853f09e60362003c4f31ac2390c3f8800680bf347c02f8a3300be059c0f083d3086227fc0b78cdf197601447c8405f80be0914005805f01a2097c2ae82a9881232b212fc4f30a7e0b2c7a2858b0836097c2a1860481a3078402f82cf01a1078602f824503c1097e7da8e4083c3017c0b38e8b1d6628342bc405f93d2017c1fa83730636017a06cc29113fe056c28d40d189e6097a02fcd1f02ce036427b8297041203442948c0300bd03660b380d905220aa416940d981b2059c125829105523a2c4ff86091e5a09d42948493141a13740f040d19d16077c27b82910552092c068861281b313cc263853f02ce125429480d90865131e691816709e614fc219c4331e31007e21783e7003d05b61f3816c886727fc0ad8432896b3e9c418440b884e09821c6c30705fe0e321f5c9e907d509f621a805f057e3d5a0b3c27d02ce0fd602a8d1e82cf27a4009816707d711047bc8349870216d20b3c00b13d209f400982990692277c7da81390aea059a1a4c4f30a7e15b213ec01304fa0fac1bf427d84fa0d2448f84c713d2410400588a109e2189a1f5cc0311910d261a483f507de0fac474839511e10fd61a488eb027213a413e84b507e90d2620589e91c8606dc009855d1f6a04e4122837f09d237141a4883087eb002c1fa440b8016004c13e89e91c8606dc205863d098e0fd231ec9e900160fac3e88923106e252c46481a518060dfc5c280991149102e005827d098e0f641ca85490abe1a3c3168ca1125a349448e427d80aa09f21fac40b027109f61fa80130aba09f41bf8441048a3c9c795834984fe230a13ec27d001620dc1a4883487eb09f431e8fb513d2002c1fa85451fb6189a31ec53704fa3ed400585650d1e3f6c7a286768c4f3d14106427d80aa10c4009827d052e08e213ec07f13d209f4313855d1d7e09fc367462784fa10c4009800b0a7e13cc053881b0f4a20c404c8e17172109f64f4800b0aba09fc03f827d0142189c2348cac84fb10c42ae827f00fe334c2bc827d092606dc6bf8189118620bc40d883b0f4a20c404c83171719189e5c88c37190a2cec0f581c90ece0fdc40e43b9885e0ee21fac91707ea252a310cf450e723d52138c2710ced184e3c98f2e8c133b347de460591ca3d52300c5430ae6397c46d820c8bdb140c2f645f787c2352a2f6c82309e221a22f5c6d9162a06f459445df90f2219422f887082cf059c7aa436986a60da20b3c1670419148e0c9859e8107020c44383d510f5122618b8488835710140d5418f8a46063a2e7c5170b3d059e2a2854902cd16f611a8d928aff13b42bf418f940213c446f40d38b7a063c06945c58a7240da069c9990b72034a2dec28d02ca034a2dcc0bd03c205922dbc42b1fa5037e1ed80de82cb0a1c0b2828c8b4b03047ca448588da128c742848489433c9434540ab815612822cfc5391f3d16766d38a2e8b3311140bd8caa815702ac21c8a30894302ac51f417b82f610e4250419f97ae067c5aa44db999a136c63e4591959e06f4568457b8f5608ac169457989e611dc24a4521885e3c6a252c4a519590f762908a3307b9127e62b811117d112762bc849d093e32922bccc53093631722b1c243058a07842cd45538aa61b2458481c31859154e62485ed184514b661f8c9103922d4a28ec51d0386180228ecbb5021a2faa28dccf302e901a676d806889b7136c66844fd9912070c630832f18c5137605e8174899307bc82344c189ba3be2255c6bb1689))) (q (ReplayFast.packedGroup 6 0xf1c62940418082368c5d9404981e203bc06b83bc8083315c03d8c5101ca043c1d38be902ba33ec50d86d30bc6010409f8c1300923154049837b0d4615ea024c01117060d8c4ee840f0a4501060728c57021e2fa467d815d0da60044796814a802309cc02481411766051c0a48a8500822c4c089803718ae0d846298011072e0dec1c0851118aa317462d8c4509360e0a008c04902822ecc0208b13021a2fa40898c5704e61c9c2228c5906c205740468c5b002203e41648e0518ba12747ad8c4f0d9e3782008c04902822ecc0208b130226315c1b08c530696314416a8c5b065204345f48273088a024409e8c1302a6057401b8087019a02346228685019200442d9860f04161b9424e404184e601240a08bb31e4e01041a78c57021e2fa40348a1a84e701240a08bb308d2315c0898554809337a4589827302ea11a462b849f022601245d942739bd22c4c0ae8be9021a09ca2aacde91625054e0a98523888a3162024c0491a3109ce1398bb28a43315c24f81131b6e2eca26cc4990016136228dcdb717d107c60f88e3c83570a0c0d5451780621ab2102c1dd04090fb61f083ec88ff11fc6cd45158f9219e448741bd837a154a1dfc43f077d13be1ed83d50efd102e29c840a898f006470c4441907e401c456440988123e5c2024097873e110c04b423188e6155c8018e3b018208c46868f7e87b306440c7416789e60a4c36285590fe2059a1dbc24b0b990ece00582608763002c7b043a18a722452144c5611b2e15144ec426f87ba3e5c03b41e784f2156414141c583ce09bc5a681c5162909be0e781c318cd079e6478b29038e311a0efc37504dd069e610847506b9050e1db8902824b321c62f81c3167903ae00580b585ba11f446d80b501d6049409c8575028610841ec4143834e079c7aa4125902a227a075c47d0336063c2ae8283186d02d60a180eb01da10942a080b50766049205ac42508fa15740ef8289016906be16e819a816b10d41de83a10a6603b42a08283016a06bc5bf86e283bf150421280ed01d60ec4092c12503bd1096138801287d70fac417436b9886066a106c00b0a86083204ac4ed05ee2f640c88f7908820dfc27c81d5012a3c4c312836a83ff10840ff43cb87aa10fc21283bf9cfe11aa137c0c9041e09ba00bc0170b3906f61df84c709de06f42f583cb15c913be58383cb15c5131e36c81c903861b7a25ac1130d5e04445cf44b3987e32440de8c68877f0efc1e58be30bfa2ba2249cbbb164604345f8419f889e067c249810f02262ba40e28ae48927147458c81c51655067e0cf810f02262be2244c0fd10910f0677283c088b316e40978998877f17ac61540b58a560efa048cc5306ea3162014c0b500520c9c006809301221d5c3aa84890e490eae4c58997133e269c1d589aa88670c0c068848e884713cc29f8e20883f0c0c4ef44198ab6116c4f4822900a63b42208cd3717a506260c48d53091d102e29d8932880f0d4c61d43f5912e131452743ed9b523dd473343b9877204e21f5c19311390fa67438d410bed0f7e767851f0f210f6641a819311450ba6174835c879f0fec6a343bf8a5e14cc4f242f585ea247a1dcc39b07ae3c521d6c5731f450eae1f4854b062e10fc69c41df84960f3a05fc1df004102f605e80bf0a150d7e1a58cac84e3002c13842e3805e3dca165c4f5189509c609a847d04e20a262a084351ec60af2138c18f03220b2c14482711b2d0b2e0b88134857b066c0c7428189de148a09ac135050204d4475854900b6064413885608503133c41842718d1e19641384135801613b402d8191042a0a0202dc05b003e397c00f805b059600c409a8547145a083209ac05b003e0afa00ec4430039016e09a82e300b63f6c4918e35027104d6165824b00b60b8c018818f003e139427388db13f2264c3ff8a090526150c6cb82bd1eee1a3c14e82350ba63cbc104811d0269016e02d84310a820b2c00f835f063700c409c857506350d7e7f988da863708542e0405b8aba016c171891f027215d427383ac8623139c09c42e781323c12171c2150596078601884ed03c10b2e0c78012834f14dc0d385170a2a3b6215fc7111249018603085550ec501461df80511ffa0ef2154c5e10ad109f620f8d4883ff15d40ff40978aee387a047c08f012d091e2118418843f087c1884225844a186a056c131015900e619d80388407081c2778bac803b0e7c00e41e787a61ca20c7c1e7031e007c4ac8841125a133c101824712a20b8c16e893a848f05c4101c1e7125a1f6c217801f12b213b442084cf03c1079e005818f03ce365c34a829709ea091409c8d930f39079e005818f03ce0b7400f89250fa612cc09c41e7803e24cc0f382e71291079e0b8801f124a24cc2158d970d1e18b45d683aa831f007c0f382470406063c0188841125a165413e8951084e0a0609385cf041909f60b8801f03ce091c101803110821654093892d031e14dc3ed842f1a0e09c677c81388407079c1238203050213bc0188d970d1e15cc29b827d04e10a060b8828084fb00c413e428183ce091c10180311b2e1a3c2b982a8840700c46cb86910ae614dc44f84ed04063b84452420382e2227c2768031040509f66cb868f0cb2398c09c4247803e25640f38031003e091c46d8171124a102c4a44247803e079c45380310a8615cc1238e5f0419) (q (ReplayFast.packedGroup 6 0x2c0fa40618ef20aa4030409d8eee1e2404e877f00521e04049809b0f061e1c2a5846d0a02130c32b814b0cc60c5c1e784a70ee606943b4409d8f1240b43bb809d0f02109c134878701f2086a134c77707c6026c3c080290efe002c78786970ca2281c3bc4265805208e64ef877b0efe13bc1cd82390f02099466a83a884cb0bdc3bc423989e637d4316871b05de3c3410dc783027213ec1df41f589aa2fda04ec779084e11f42b9809d01271e043bc84ed01361e1c29c8def07a6024c3bd83fb0efe109c1d640938f02026c3c385570ef210ac0498e610eee1da426883b881271e04215809b0f0e37bc1e984ed0a72024a0a5c14b034339840f385708297052c3c187810f1215343bc87770a02130c32b86631ede04e20a5c78113e21ddc0a586f70ef5052e3bc82f30f1215cc276839b07ae10ac76740f980521de423985570efe109c8168d6108b613cc6f7805304521e2420185d9077e0ed40cc84f9047207d4289409b8aba026c09c846f09ce1e24062c3d907610276150878281371e1c04d80c50f05026e09c846f09ce1e1c21286290d1e1a343378ce10f12026c27d80f881371e1c2a1814b0edd01860308783027213ec3c0846d003a1df2030c7690f0213b429c8061099e13443c387770aae37bc2b489f107a6026a030c573013a086c06287871bde14f43c084ed034201842318ff303f106861e987810eee0bcc27685390efe109c0d0875d0ed60f7c3bd421b813a1e04276829104ca37bc10d81f90bb613d41228463142502763c0826909da03143c38557013a163a134c4ed04ca155c6f7856913e20f4c3bd89df0efe3f741348e5c84371e04276878904ca1cfc3b9876902723be432b866305761e0c3c4878102723be432e84ed0a7201843bf84271c7d01866f783d30aae14f44f8900f0cf61ddc3bd8061043509963c3818f0a86064413241b5852606d2161c45f02710a3e2068367002505864ae8f6902c10a1627d82bb0d6a3e1a12dc25b020d08ae28a8317036507ee6748490835313ac1d941738496184a014c46908ce0b540b98029045614fc27982c3053a0b3c3798715001a151c5fd402989e6119c29f82d502e60b0c014851303ea3a7a0b9c4f30b1214fc78c80290b120e5403e82cd072607ec16784f30a7e2e247f98e1102e6090c2eb815d051e3edc2998d1d002632ec054828503510b3616682cf89e614fc234846719ee34ec65b81e6805300a427984691cd90b2623a849482c324ac4b28161128900a616782c913d213cc1ca83930a1e007c248853108ee347c0148e110d7a175c2df42cf85920b3c16ac53f09e633ca164c2c909e614fc2338f18859313cc28989e9072a347c05e8172856310bc278859682232b2c0888b7a850b1e643b88764806b09ec01a427392ba0c5c43042438306201a112cfff1055087e2208a7e83f30d643c04035802200d44ae41f78a7623b20d4c4a90561069e07388ec82eb04e40058eae82c307fc09c4153834a00420a5c13913521da204ec5590d6e15a469d83d30139051e239848f18360bea062c013027203144f48781001615741418c3706b2139c23787891b2e1a3c337868d19c203e427c8147053a1ab46ec8ca918ea0a140d48c18828f156c38640f985be137c06bc29d03aa0eda062c139032203143c084e708de0ec43c440c58aba002c14180130ab61e246cb868d19c2031427c82df053a1c32062c45b08e6156c7ef84b6813b407404dc9df01271dfc1d687888123014c18783fd0e6501ee18b87f280eb14bc24583c280973c3473882fb00a637da020c5570b1d00fe294858e8073002c2e040359a5a1122008c0930122004419f8c50802300d462b8093065201ec5d980f9162600dc6ec8c5500222a1416b83a718b600e460f803f0b4601c403a804117061a1402580c4807f01ec5d9803518ae0e9c00880f91626376462a82d7012600dc1948c5b0072307c30685bb05f20d8c5c18d81026204f404d803e812702440a58d0d05ca051c04e8c5902c2118404980d702e9051e048814718a203e4589833906c2315a04ec0910296343400d807b176603e4589803700222a1404e807117063a5c6ba8040813b376462a8371013a051c62882d700221684305835508861e5204ec0910296343400d814718a2376462a8a8506c602745c1414b86fa02420a3cfdf012103e62578091068e0df407c8be902ba380207ccc5701220d1c1e480cd18b10246048803588d200d206bcc5700f6267410e409198a6315c1e38090819b118451040c583f235d204ece971bf2028c760856c813703346094093871211746e540918896316203dc0350a3611842348c590792315a020cb13002201d403886850d9e35e45c14035802211147ee8c5880230104589852108d200440ba8d5f02ba31645f48035068a0d5a01ac46906e600460208b1318b6004419d833518a23f7c6294011806a11a403d836118ba316c00680111706010458980c500ae021454284bb093a21743428225189e087c62c844d04861a9a03dc381072d00d60088b8300822c4c01a8329068a0d2c62d800d072201ec2878005188a1a1462782111fa2078c0f5836b183d01ee6288c5318b60ca40988011170601045898035018a31740fb86110c3216b42d5809d01360fe41b181e30d9631540d3819d06b90106257804108c2316462b807f068e) (ReplayFast.packedGroup 6 0x29409e803305520f041828c0305d904f66a3882b1a8e00cc09d8dab00c203f440d813d014e2de209ec099106104ee01987a4814b0184019823101e2351c052882b01fa36ac5d241239a8e36aa052c06107b620ca019c06100660f840b88094806700cc05284350999029641888330856351c0198171012a07fc420403d9a8e20aa019ccf7053201846a3853d05720b1c1688dab02d605c4052803d01fa00cc1bf80c7829239ba019c1e3026214f46c7813d018e00cc564810d0002051473740c79b1e070c5de8c87027640c45ef8c151892060c2ee8c70806700cc105820f042238ec62f4033818e00cc0f2403d83c604c46008bf3042200f45f28d8f15ea04f40918b78827b07f46ba403d842204c4030803d16f237a40a08d7503e62bd40be8492814b36ac098806103360cd45f28c0117e64114108803d16f237a40a48141027a388c0528af517ba0f1460280330192021c0a881c1065216cc1b6843d088e303219ac5ed054203f42448845084e0eb4425430f83362e945d780fd04490116022819a83a313140e842f9805210da087c2d1021d0bd6168821685d7335c74d822f0b35069e3b981a70f89043e087855285cb0b8c16fc7331e2d0b6e6f48d8f04110b5e1638cf685a70b4c0a942d5852e176a169c22f1d7e0b4a167c0e700c101166f4804505d90b366f98323048a13f457a8b53079a2d22054c0a900c10b0e7198138854314e441c426986f23eb427689f8837f0f9c030406f9fb6002c0df843f04d23284275806e84d3110c46641bf9e8a002c46a82eb1de5043e0df84b504d2043c2ff41c397e6043459541bf837e16440e481c3174d09a625a86c284cb287c608425b81fa2bba127c3e108a5090609c800b1df1012602483c4847300a4165420d89ce0832118c83301ce1e9210dc2f305e906561ea8cd48097012c8134053908213cc29e821b08b627a42ab847300a608c47a58ead075e09040ca42318436116c177843f07a6277c6fa862d0c821c6c2ef421b87a608c42ac821b13be3ea41a584f3092e123c29884770fe23a0c1df829d09f209d42898f2d09923eda10dc21b0471090629a8d05049e2c6a118c21b046208e61fe8f431b0908c6279821b07a6277c6fa862d046208e438d82ef007f00fc2474239908e0a7c427423187a63a0a10dc73f105601844188139106a0d4c04e41ff887e20ac13288330736114a06dc0db04b507be23d87f481a714c406941d78ae6075a0e5c3d30955012e1188d5109ee3ab4025419589e6051a0a6c0311b2d051e22d89e905f60b6c11840d983de0d24289402587020092062c0b3001e0254032827f00d1019604a800f018a02544a780310166003c3808065095a3de427c8391028e0092032c065129607fc3bf8095129e01944a585450062244c1fb855f0d1e19bc09c893d124611c43034065812a253c01880b30e0225446cb868f0c5a053422d89e905de065403280d8829b025400780c5818a25220a3c095129e0a7434d8950812b1dfc04a807f012a244c41b806d012a244c059800f106e051c4a584cb09ea1cfc2f488f0828f025448980b3001e20dc77d806100da37bc2578f790a0e09dc47884f51b56051c07e894909a22be204ac0b3001e13d439f88f100c236ac49180fd072205344a58def1be2051c09c83d313be24c44a4862b0129053647888370166003c12284f5093206947ec8bef17ce13140e581cf12922f84572819719f1036649889df04261c6a007c139001e244c0a6894f0016248c274821b01b224c210dc139124613a40a6894f0aea1c0410d894904be08e44a8421b829a253c00581390482252c075821a829b05e405984f5029a3d7c498414d8272248c49e8eeb09d209044a58def07a6003c489857505e23f22007c1390482252c1348949029a37bc6f883d3126224f42d3892308be34fc007414d8482252c4a8813904d22524273846f129e002c6cb83b10d1e064432c8923029a016c075893084d315d449184e90482252c05984f51e7e24c422d841f05de254472a839b0cc2253a120c951027211c427d81391246007449e41ff89aa25420c4c4e91dbd02ce0c4894b0166252422d82ef03fe253c279847303f61c044f48def07a6155c452813909d615d429e8d090d3a3544363823f0732277c7678930816722f40c4894b027222943e88923013211f40ff894f1bde0f4c41b880f033609044898df112620184059838484830bcc2688b81014230e20c4c24104d213cc41b8913099622f40c44269906e090448984cb027225248228268848320dc09c824112924114262826984d23e82120c1ff129e04e445284eb0aea0aa44ef89310a7619dc35889510b4e3f2a0c4c913114a248c3e880990932062418b80a7172507fe4a88241129614dc09c893d03fe248a12fc4f30866347a120c241106e22944a489510a86097a120c24108b509a645e8fda848322941208269083e347a134c13909d60ecc4a84241914a04e427589510ae608e67ed820c818b248c09c846f09da253c062895084373f6c32a805a840b0a4c120820483eb15642b4414b9bde13cc22d82fb06820b6c1188e7081f32514161892a813b3fec81f409389f20efa030c0610ef61e243bc82650f02024c3c18239013a0e543bb409d88563db47c2850080c31e243bc809d00c21e1c04d878100523d2c7ee90290f06)))) (q (q (ReplayFast.packedGroup 6 0x3c5198229205611146678cb104b208fa06ac02909e6312c20c408f8052277c06086910a6e023c27280a99e8a165a047c031018200a44ef8213018a1a3c31680a908b611cc0fd81b10a7e156c3468ce10272164c3a6829d09f2376465a8333097237dc04783411e66136a065c283000502a6292893b0e360bbc786408d81821a3c01885370cee098471540598336016a024c04900b101e602485b280e30124329400388e630842ad856b0ab601c44f48343001a000c23982ff060e1b842f3848d03de038c29f80a906060e542024003863a01c4006855b0a7e11cc1a089e906860bfc18386e10bce02a435f8333000609b41198e1d1f7501c62398d6108e603547558ca301ba03fc194849900f22cec1c0845b06060d2c1af8f230ade32a47e786190b56032c046873117220f6c03840cb81aa328c194849901ba0e0422d8f2319523f3c30a8d0b060e0bfc2398eab00f22cec0f7853f0ab61afc06586fe81ab11cc06a40dd88e632d406ac33f184102a606e80d5015103fe23981bf195a0d2c61040cb84aa032c06e80e101aa2ffc60c8bc9029e043407f40ed817203b448e854302ea016c07580be81db00c4144868d19c2247409c89171f96110c48840b9832202e434780c0819b19ec45e40c785221a7414340bf84360762052c3fb0001028e014893e8117057437540899e3a0622043c92b0fb20264456408582f631b44ae40679a3e1f6a024c13900ce012400580851cc9019e02480a30572004c03380870eb2053434786410e96022c0148741082e1cda033c0490016019c042c6710d221ba2033c04901460ae400980670e0e021c0458089010a1d3c395814d09d21a3c27086410a3e339c39a40858092028c15c80130ab6002c0458085011214fc23989e90362092c1748c7903e22e5a033c08b011211c4271806709c1028e05280490de2031c138871d0a92028c05f40c7814601240a68718814b00a40518049014a0124043873d13f61d22060c0310dd102fe0058560814b002c6cb40a38de2028c34786410cde029404380890e6a1d2c3958ce70a3e0622052c049014a064405cc659048102960c7804881471a3c320853f09e63c6420d808701161c0c37e404980921b34043808b010a1bf41cf8246813b14e42bf405180520312024c7130092014445e8fe5018e0c3414d813f0bb5014614a866d10f90126024871300020fec37c805102e21b32028c0510baa174477f806080a310b4043808500a1012602487130dfa0184045873f013a1bba035c23100c1019e274872e80a30b3c09b4049812a1d0a022c2af0fcd00ce4b6898b0826276a017c0bf117900b623684c5050100660fc8bad040e064c11840019bde00b403f8d47005a01440248cf9003206dc0008061005e00cc1a38045098a111400b89c0808b33dc6a3802d19f200640db800100c200bc02880450066111405582d10965014601684f300a101260008061005e351c01685f5009203f460740519b1e39b2024c02d008a0004030802f005a37a40198d4706fe3ffc620403d998a318c0e38b48805b01846a3803d005a13cc6d58fd901461054078814519a500be1f08094805b00f40198cf71a8e00b418582e5009200bc0354049807a00b46f680f31a8e041c1898019036e043a016c03d000200cc6a3802d009208747078f43037201440528e9d03363b54750824500c20b5c28e80cd0dca04940338af516320b3412b896e814b351c67b8001005a01241928e0f037200cc16881bc80a333dc01e80331f1a0b8c05c40499a8e33dc000802d007a3c5c1a88f8d0092043a016c107021200b478b8f42807b000401e80510182178c0768cf9088a0292060c03d200a26746d18001007a01440b5834d014901ae0db82f480a300f421a829900a23b941de848d1ee234ea028c1af007b00f46c7803d00a2351c69d85571be601ac0608e9d02250306028803d1a7601ac6a385571be60aa40608d090227041c087c0a300c1030600082ca814700cc0608cf680d7131c34983bb0cfe12347c94051807a34ec1e0852b0a52349c349403d807a000403580a4809314f46f780a280870f140218048807b1114000c171007a10c400080291dca014201ec1711a8e36ac6f78001064a018467b800100fe03c40198d4705a2043c6f9803c821f33dc078800100fe00cc6a382eb021d0306168819e8173043c0304001805202e40008060817305c467b82d11a8e27c40198da3098e1a4c0db8216800333dc6a38dab13e214f400080a301720e3c19340b9806633dc00d82e319f2043a051c1b90182098a000c17119ee0b446a38dab13e200cc0008de91b02028c0b681bc800317ec000837f13e2363c172400182e233dc1688d471b5627c401980a70bf6066c0008b9d0406069c0d98bad01fa06940e8811317c900067ff80fd017200041878ba107b607ac45040b9840e064c5d640a599ee018406283e100660b442d3852c80d733dc03080c507c200cc6a382d109ba363c67c85a71e6a12ca01ec1c50456113a019c06100660f8404a83e5072a20ba019c03300c2351c01e8d9901720d7441582c3181500f609180a5027a078c09d803319ee018415c803d01fa2e9416382d118022fcc36886d5106a08440a0882f00fe2bd403581510266047c5bc8d5d18060db42e5839682a303f45ee863b02b6025466f82a28283) (q (ReplayFast.packedGroup 6 0xb6c15e8282802f37a4002c017072a11140024017810a005c52c800508ba03a200bc005002e117422240058132001404480178a7e1504185800900d20172002c53d0a82089c00283950dad001600280170652027c044805700a214fc2a08ab915262a9c55880c9042205641ba80710b420d4455d8ded039e077c0398a89006e0f34079810314e500162a083950a7a001403b8aba802f022c00b8005157600ec55f400580a216042898391001a001200bc3950112014429e8541002e2a3c55380831551005e028833f072a022429e8541002e40e454880831559005e044808b015e005c55d803b879229f200bc089011602bc028801714f20f245494017811200ec0578159072a0ca429f85410192073c1088c8b0b6201e42d481e306e219a426c80450c2e2a042408016815f15041ca80510a7a2a5455c8abf0107073c041408b80a216042898395013e149c0ae808b1dde05da04fc0850a7a15041138a9e813314f42a08226811314f42a08085044e2962042c53d0a8201dc1ca822080d30cf419c8aae80bb2ab419d8aba80a314f46d9805100162a92028c53d0a7e014404f844080a3027c29f819b00a20b4439040518a7e14f40cd821e808f110453a404181120dda016c0e707d10026004890f00a201847a2839b07b600cc48a85b712190026016891700a21bdc48e804700ba00243e480410e720214028902d00c220bc47d853d087e17dc05b864b046a08dc670889d08d61f5c726404180d20102042c09500a1011e023851900a10106028804700ba01040a389148083018402e891d018a23a402080090f92244422b85f680830104062891d121e014400083d31222243405f8e3706a604e202fc53b0876017a020c0510082011e48b802d827201440198915008e20bc2628665005a247415d88e8808f014401989150a7211e47a28046805b24742a5802d08f201440198915074211b4042813909ce0b6406b87e8810b135448e407b852e000429e80f480bf0e740d6402d80a200cc23c8f45122a20bc016889c80bb0144019891d0272017448b84fb08e201ec47d84f5113a243448a8f45105e0fac016805f09820d940b1405d80a237bc29e8033122a13d41e980cd00ba01ec7a288fb121a22743e4809d013217c4782882e80bf161c2c28051098a017a03dc05100020f4c2c2853d00660b5448a819b07d60334042807b1239021648a805107f60c2c28a80f1017e2eaa03dc0510b0a0b542728051000201740288033074200041e983ad016501a639f805080bf402448a405d80a203ec1fd873880a3246c028891501da1092029c1bf04a5014601486231236014429b8f4500a611fc06040539236002c7a288e90a92017a028c05100062452028c91b084a0304347847d0a6e3d1425f86230ced01361f785ae808f0c4433b4045833a0b7a01fc00b027200e426b8898807b15dc7e140338052111401f8033084601140428047007e00cc0018045000200f476e816b0d45011e1c8804589e600fc02280290eda0dca022c03f01aa000201fc03f0066000c27980450446176420c8f0d13d20c1c0cc4045807e156400184f3030a00cc6b680451a12041474f8274808b00fc2ac8d3b0066000c7038029007a0e5a01fc4f3007e00cc0018e07005209e40578cf6807b13cc1a58496806700cc01ac0010e8d00ce00184f30a2600cc1a5845b092e123c0c387f10a5202f468481050a5e3b7429f8d5102aa00a42578053089e169c0308265143e04345ac4033806a000c20c8032806b052c019c4f30a260e040148e0f0a150056014802502f1000e00180290889000e001802500521192001c4f7006607ec7f1849105261b1417f80150006408436d8267095a1b740708ecd0bce3caa001cb2d1ab235ac0014015802a00cc0148f97008900560198fe3006a00541c885571bde306c25e401589ee0a4c7f182ff03f6009400a86dd095a04ac14681dd0d8a0e341c88029007a0ad4147827b04de10242cc403d804a032c15b403580663f8c17f84f703f612441498025006a005425686dd02560364146403580663f8c17f8f9709ee07ec14986c5004a00a401a803d0b4a0c9c6018205056e02c436e80dd00d100f6019803500ba0acc15a8888806b3f8c17f84f703f60a4c81086db04ce12b40ee812d111100ce27b853108e600d42e680d90a5200d407f853f08e614bc29885cd03ba00cc0c6803d00aa03740b040338a6211cc01a80ff00a2009429484750a7e14bc2e681dd031a00f401981670b1d00f60128173002500ce012832305261b1401484f712ba00cc0cb84970ff60bbc0238309009a0eac2008a19041208d405d87b300f600f2019c95d06460a4c135827502f609ec3c5803281ff14c401a8f2f05262dfc09584ad1a3d00d6012803500523c92042c029055210da01ac53108e614a429f9057006901a60d18b7f056a0a3c0dd8084806b11cc149853103462dfc294802509ee144c1118367051e163c01a40538052014c06240458a7e10dc7f9402580d23b6c7bc8381047212b4022802480d308e476d84f7095a01a47bc8381004a2c9c239861f05f609fa01cc139115213ac07f81390aea00e207fc02901661c244ef842904be1f52071c5771c25037614982f90bb50356014840281530c04164408f8a6e02a2007c473011e3e5c06a808f003e156c018802908b6) (ReplayFast.packedGroup 6 0x16e003888680a3001c44b403d800e290a01dc00712c900c6003886e804f001c4564021800e1f6200fc007107d004e2618008801f001c7a8400b9e5606dc1178020800f00c4003800f000e00c4009801f007601941d2800b008a107401280510119007e0058031004a011400380c10d1e007c29b8fb50079007e022800701821a34670803b004e016c06086910a6e04e427580e300c9001e0058031004a00c4009801f000e3b7412f400780160a440188013000e007c18184f3184206140698052802700c400580250025009e00580250061004e0058013006213cc003801f004e090c06382ab055a2222009c00b00620094060868f0076277c29b8f45054d002e0188013001600547da405b8f821f0c3de8feb0f7d014e684847700ea162422c400b8062004c01d800b00b21eb2028ced304be22e2005c03b074a157400581aa8027004c01d803100a2014c0464059a03e097a029c9df0c3a097a028c31b002500ee0148031807600c44ac403b8016365c348807300631094060869100b200ec028813500b600c406081910d1e196477c89930106014c1498051026a00c402d819101821a3c32c8ef9040227fc0228cef13f1014604182dd00a500ee496808300a60a4c100800b0572004c6cb868d19c21a3c337808308fa014c0448517010a014401d80b50155022604180530572004c1258d970d1a3384347866f0c82196414e8f310b9a04740ea80891df2014478981910b1a016c05a80451fc207a2044c9f91b520112042c6b313f1020e21280b900a6016c02680c10d2214dc02280830a1a139c029805b0536030423e824b04d2282421d827d13c5016627685370109014e0298058810b17cc022405988fa0162041c8b1011901f6178800880f30ffc000407187ae0022037c0e71dfe0f6c785406780660c2a002c00503b501360028314808f00142b6403f800a162a01cc5390f1d00de12c80ce802f339408283a30785001e0098037000e005c01b80030016001c68f80090052013429b89870abe1a3c34a8667018a04e401c804700ce04a4243803e80cf347c03382bb0f89011e40d81290f49001e01b80710052001c4f4845b1dba342411d818115420c7a003c03709e63ab40388d1f00520024003800b0646011c03e848b0396288403781cc808f00dc2798071000e004c1218ead0646002c014848f1426031c00282c50582011c1da8cac80e3000c01b4047806e00241e98071008d00de21288f3006e0024138883909a609c44ac8d970d2201ce0228537124a0afc2f9407180fa007a023c4a506420cc419e8b34808b01c4480804700e6011400080790ed6100a03cc171008d01ce039804500f20ffc67b8079008a0ffc00086b704f101e649f8947008a01e4041800107a60ff404a85a700c224bc2a688ef01fa0e6c1e8863910c62482041c071120101e603889010e7e0112038c07900e2011203cc079008a23bc04186b7000a0184004804707ca19ea041c047117a001403c88ef00ca251c0238ff30ed6106c490892f032a07b203cc835128e020c03c8138810725040228dcf1df501e6262828480e700cc022c94700e625140098945008e0304347868d0d2219bc6708139008a13ac03c808f052a092c74688b101d6250203cc005008a078c0238b8f09e624fa022c0790272251400180830afa139c0224083800a092c4a280c10d1a3384347866f008e0a6c09c8e8d09ea2e240418fe10119020e002804709ea2e244a2808314463fc40464083827225142b9804701d6277c1064079800a04e44a280c10d1a3384347866f0cb200c4023829504962e3c27284f311763a34467904911a203ac463407380e601e4236894504e200c44a38543031e055c6124079928a01cc1388031008e2504075892f01360fcc4904073927e25144a3800b1b2e1a3c01285730a6e00a403988d3144e1ae44f74073804a2514014894711463bac0d4405d85e60e54004404780c2011c0518078808f011c0398134808f01740048079128a011c0d04069800a3fca02ec05d128a0fdc041893f00d200c402d82151242064409382e0810700a403c405d80f21f3c04283fb125e3bfc31a85c700ba020a042c71f07ca1f3c03c88ef01fa02141fd8101005237bc49f89410986303a042c92f015a045477f4083925e02b41f8811a80f3011c0bc4069808e00dc09a897e808f01e40238069128a03044a385730d220cdc3e788a30562248203cc025127e01a44a2804700e708540f0892080d31cfc023c047128a04d449f833711de00a406280251146251c2b987cf12420ac43488ef0808f00041e98047001201a41fd87cf11de018449780ad1dfe03f431a88350b8e045a034c069128d01c6019893e80d3011c004800107a602543e788ef00c217dc07e864f0b86046402ec06d1069011e4a380470f9d015e0c981d280a3139c0da404780020ff41ff8061125e00b406240458016098427488bb000627aa01dcfdb011a016c0c880c10d1e1964018803b037e09a43cf818b14023be4504403b82ae24fa01bc2550025005e22d89e9004a353a002c0051b1e00ec002834f002e011401b809f0a7a150425480770a7a2f32022c037000a014429f85830a7a160454184411bd2082200bc0051b4616040288583002e082401b853f0a7a011a01dc07f000900de04f800500a214fc2c1853d0b02))) (q (q (ReplayFast.packedGroup 6 0x11e1fe80028087000447f403f800223f201ec001056d00ee0008178806b00044824033800220b2018c001120500be00088e680571adc0014005800600cc00289788053000425040278b6e20c2012c0f70005008e67b800280430004485401b800607d400183fd19ee005e0008278800b13b44b840018006006c0028079018a0184000891f125a00b43e5829900423bec00b89270ab223ac16988308043000c000800500c201e4062801b123e24b421f839b13be09dc12788ea802f15ac00140018006001403c800100662564010802311790006001813909d2001403c80c50036277c00083d30a72005c1d6893a8047000c0028079018a006c4ef800107a6024c7bc40178272000c00083d3000a01e417b839b09d215d400d89df1d9d004e0098218800b000c00d8067000600a413b801b0002100c00b8061000a20cc420882b00460112002c0030002006c01380f10806005c030806d000a12bc56b4005800601840368001005209dc2b3801b004e03c42018017095e2b7c03d8ad9118a001406d804b004900a6001801b004e03c40008403002e01840148bc1005601b42578ad48057006c5c340298006006c01380f10002100c00b806101022b5477d806d1076354c0268bc2804f000c00d800102e2100a012c01b012e01b4492893311e601f412d40218006018400d89330fa601bc39f88f2803f025c5f6401b8006006c00083fd014a0dca00dc003014a1daa00ccefb000500565988c31039231fa007c035000500366f78002800f00cc001c003003601d4022808b000e0054007800d04be00bc0038029007a1114041803b010e006453580a108b500660038029007a028c8058138801f005401d8443010a001c014825f088a2af401740078032000c01380070a7202c4007803b003e15cc010401d89da007200fc07500370114012801b0052001c0b880b1027211bc04f8043010e0da4041401b802a00fc00d809f033604e404c80831bb2111420380448037006c2798015007e27a47a58d1f08e607ec0158198803b02b42e2401b804a006c00a801d003e3b74684804f04be03ba00fc01b002a015468f84f301520c8c00e8f450052028c6bf804d07ba020c01380b109e203140438a651f4600ea00ec01d1dba00c200ec01b002a13cc00e80290606007c18481851ac211dc3f88cf51426158c36740318036005400e83031a3e342411d802b852200aa00ec01509e606144648c211dba0344029401b802a00fc04a81390336027c0518551000e018400e801b0062048467a8b0d00da014405584fb090900c600a808d007e025409c80a3000e3e3c1ca8031015e020a018c0a3098a026c018805b09f6075a00ec015007e04e40cd809f0146001c2368047098a026c01884fb003a0112023c083027201141ae83531879008e1ed8411070d005602389df1ed20054011404780ca011c041402180421a242f780b50105002664a8009192d00ae01582511a42060c0b2812e808f000c0138029000e04e41c58044804700ec06280770759006601d8045010604e41a98421000e11bc29c8295008e3e6c12486450ce606240ea8022802f05c400b80590031010603e8ece8033006427a8040803305c400b806b00522eb404b801903362eb418580bf1871016603c808e802f01840b8839500be029409c80291f1e00940418087014e005c6af835b00b22e5201ec443087200f2021c083005201740034017805e01d405c80610006029c043808300763d14013802108d205bc12684310086005c022844302222e6205cc0651e8a008400a80df00c102762218044805f000c041802f004e02c401080290076001c2b9809d0be202d6173801e805f023400180270042031400a904b0c0600ba004c32f001101b603680088167132c004409789a2002203dc32d001101ce1f8800880bf0f94004404d862e0022023c54d012d010603d8024805f369400f4015827213a40414003827215d400180071f1e139c237801501621a24339802f03aa01140c48082805f00947c78575000e139c058859708de01d401d804d05260a1c124824b00e6153c14f862f008a00ec1498797073a03141008064802b009403a803b09ea01341498047018a00540328045005e0a2c143811d0496190c039402f809a01140128075052613d4023801500ca00bc06281390006001c237803b03aa1c5c02080730a9e0a7c02f867d049204742584041809a011414984f5008e005403280c50272000c003846f00763cc408e8041010502c6041842f004102be003846d013e167c21380c4815b0bcc004408991fe228401c883280b30d4c022404d809a057c0128176809b00940268e0a804b13d414b802502e23b6c1228f791f660e4c1168318807f0a5c1008025859604e47bc8025052e091427a8391007e16d47d9403f852e00fc0b581490dd64092012cedb1ef20e4428480c302d613d47bc84f9048a0e54012800708de139c14b8fb303aa137c02c8674802b04e400a8f8f000e139c3b581390aea022435280598c8e02640564015804a016400a4007800e255a043c007010d02b600380f88157001c13940a3800e257204fc0070881026e00383f48133001c0bd4095800e1412047c0070951023600390108117001c8094089800e1fea042c0070e29020e003892a80eb001c4844073800e23da032c0071271) (ReplayFast.packedGroup 5 0x5a004c0150002001c499801112b1000e00a8001000e24cc1ed8060800300540018001001224ec4af898300c201cc00986310cba002a009c015004a24ea005c0131259002600a8001012e000c00d806100da002400e88a1126a002c744401d80120004030806d012e000c00d898300e60074454846d003e140c241401f8cbe18cc012401d812e007c005c5e500ad002600a8001012e000c004810b002a018449a898300e615cc03183de801300540008573012e002400e891f130613fc09c4009883601a2000c00b002a00842b980090006006c01589df018a000401c88a9002313541e540098012004402880210a9a0f4c00a801b018a277c27a8045087205fc2de80b680430054008805107a6000c49d895f08da1314324892c8037001c00a8031027200cc00d80970086260c751865f0c660084014800d006a016c0114029802a010c1e9802586560112011c015006200cc04b804313063a8c32b866308de152c02684a2803700c4010800f002a010c1e9805313be03146fa862d03da00fa00cc42b073601c402040058496001200bc07f1699005600d80150016013c03280c4802b114403c4011809e002a001c003001a01540af806b00160d847ac815b006e0972005c0170005002602f8003804a36ac00140059f3a011408e83ec8007006401d8003005e00cc0058034800701dc0018015018a008c02389df000a20ac01183d308aa192c6708f371081001603b8003002a0314011804713be00a4002800912690016011804707a607dc4be8573000a345a004c07b00120042014c07700f6000c00a80c50046011c4ef8061054a19343168ee301ca00a45e3401580ee031421f8841002300ec47c895f0017002c0a94009834a0a7c00a8010800701ec01d8077000e01bc15088410ae6000c00485ed007a1dac4ef81c10cee30cc3589045044a3fbc033403d800e00ec03b876b06150026003802305ba01d418581c105fa2fd45998bc1021a0182001c06f00ee00ec03d800702d20044098802303360b8c74e81e305ba000c0e08b3317ea00247028b8b168204347508bc080132ccc640820f019208f42fc8e0f1e860c8c1ae803d0012326464d836f009101be03b803b000e01f40cd82dd00dd01f603b807b02d21b3a03dc4af004500561178ebf1be6005201dc077007500260048b3080ef11a4011405f80ee017a000c001011101e60008e768007024400140778002079a03ace6f000501be827800280d7000439340678002050a032d00f0005017e730800280bb000c000858e80b700044f3405993e2000a02ac0011b09014e1ff800280a334ec001404f8ab2000a025c5570005)) (q (ReplayFast.packedGroup 2 0x2742094005802a0004420883307960312001c015000221042b98059001a277c062813907a610fc3c24001802a000400180090016001c4998953009601644ef80c500ba2564030802d1d061f4c14e8004801700540008007126625642b98925057e0062004c49900120314007805301660184036804d064a) (ReplayFast.packedGroup 1 0x2a001c0018001106620e4420857300e20e6c0134003800e00542058001003620e4420800310761354002802b1056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23212 : (runProg 6 (evenMask 217) (s23212,get4 s23212 0) p23212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h43 h64 h76 h80 h84 h90 h93 h102 h104 h107 h109 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23212 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5010 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1124,(R (R Z5742 u102 102) u127 127),Z1124,Z1124⟩,⟨(R Z2289 u107 107),Z7261,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3613⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5167 u84 84) u109 109),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6378,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2576,(R Z7689 u28 28),Z2576,Z2576⟩,Z3830⟩,⟨⟨Z531,(R (R (R Z5344 u26 26) u90 90) u109 109),Z531,Z531⟩,⟨Z1746,Z6793,Z1746,Z1746⟩,(R Z2849 u56 56),(R (R Z4288 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),Z5489,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6957 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 Z3204 126),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5066 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),(R Z5788 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2356 62),Z7494,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3668⟩,⟨⟨(R Z294 u72 72),(R (R Z5198 u26 26) u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1563,(R Z6555 u28 28),Z1563,Z1563⟩,⟨Z2632,(R Z7751 u28 28),Z2632,Z2632⟩,Z3874⟩,⟨⟨(R Z620 u29 29),(R (R (R (R Z5365 u26 26) u90 90) u102 102) u109 109),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1814,Z6822,Z1814,Z1814⟩,(R u57 Z2948 57),Z4352⟩,⟨⟨(R Z915 u90 90),Z5638,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2117 121),Z7042,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 Z1212 120),(R (R Z5849 u117 117) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2412 43),(R Z7562 u116 116),(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3735⟩,⟨⟨(R u71 Z332 71),(R (R Z5264 u102 102) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1634,Z6713,Z1634,Z1634⟩,⟨Z2668,(R Z7821 u116 116),Z2668,Z2668⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1846,Z6856,Z1846,Z1846⟩,(R u126 (R u121 Z2997 121) 126),(R Z4659 u117 117)⟩,⟨⟨Z974,Z5670,Z974,Z974⟩,⟨Z2186,(R Z7129 u28 28),Z2186,Z2186⟩,Z3428,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5136 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1375,(R Z6062 u28 28),Z1375,Z1375⟩,⟨(R u104 (R u80 Z2489 80) 104),Z7608,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,Z3783⟩,⟨⟨(R u65 Z431 65),(R Z5303 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1695 65),Z6748,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2744,(R Z4168 u84 84)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1930,Z6888,Z1930,Z1930⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4740 u76 76) u102 102)⟩,⟨⟨(R Z1072 u117 117),(R Z5712 u102 102),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u43 Z2249 43),Z7202,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3505,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5031 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1128,(R (R (R Z5749 u102 102) u117 117) u127 127),Z1128,Z1128⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7276 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3619⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5177 u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6434,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2586,Z7705,Z2586,Z2586⟩,Z3840⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5350 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1758,Z6802,Z1758,Z1758⟩,(R u120 Z2858 120),(R (R Z4296 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),Z5592,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),Z6988,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3209 126),(R (R (R (R Z4798 u26 26) u76 76) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5072 u84 84) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),(R Z5821 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2364 62),(R Z7512 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3677⟩,⟨⟨(R u7 Z304 7),(R (R Z5203 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1580 93),(R Z6594 u116 116),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2651,(R (R Z7757 u28 28) u116 116),Z2651,Z2651⟩,Z3878⟩,⟨⟨(R u93 Z628 93),(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1818,Z6832,Z1818,Z1818⟩,(R u121 Z2955 121),(R Z4528 u102 102)⟩,⟨⟨Z940,(R (R Z5649 u117 117) u127 127),Z940,Z940⟩,⟨Z2157,Z7084,Z2157,Z2157⟩,Z3357,(R (R Z4910 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5095 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R Z5858 u117 117),Z1235,Z1235⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z7584,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3756⟩,⟨⟨(R u7 Z340 7),(R Z5273 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u80 Z1640 80),Z6727,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2675,Z7831,Z2675,Z2675⟩,(R Z4030 u76 76)⟩,⟨⟨(R u80 Z693 80),(R (R Z5397 u26 26) u90 90),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1853,Z6865,Z1853,Z1853⟩,(R u57 Z3022 57),(R Z4671 u127 127)⟩,⟨⟨Z982,Z5687,Z982,Z982⟩,⟨(R u43 Z2196 43),(R (R Z7135 u28 28) u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3443,(R (R Z4940 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R Z5142 u84 84) u102 102),Z158,Z158⟩,⟨Z1384,Z6078,Z1384,Z1384⟩,⟨(R u104 (R u80 Z2498 80) 104),Z7627,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,Z3799⟩,⟨⟨Z462,(R (R Z5315 u26 26) u90 90),Z462,Z462⟩,⟨(R u65 Z1703 65),Z6753,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2780 62),(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R u71 Z751 71),Z5448,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1949,Z6892,Z1949,Z1949⟩,(R (R Z3118 u116 116) u128 128),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨Z1082,(R (R Z5725 u102 102) u109 109),Z1082,Z1082⟩,⟨Z2253,(R Z7217 u28 28),Z2253,Z2253⟩,Z3521,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5037,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2313,(R Z7290 u116 116),Z2313,Z2313⟩,Z3644⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5185 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6502,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2608 u116 116),Z7727,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3860⟩,⟨⟨Z555,(R (R (R Z5355 u26 26) u90 90) u109 109),Z555,Z555⟩,⟨Z1762,Z6807,Z1762,Z1762⟩,(R u120 (R u104 Z2920 104) 120),(R (R Z4306 u26 26) u90 90)⟩,⟨⟨Z864,(R Z5602 u102 102),Z864,Z864⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z6999 u28 28) u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R Z3233 u64 64),(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1174 71),(R (R Z5831 u109 109) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2386 126),(R Z7522 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3712⟩,⟨⟨(R u71 Z324 71),Z5212,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1585,Z6638,Z1585,Z1585⟩,⟨Z2657,(R (R Z7766 u28 28) u116 116),Z2657,Z2657⟩,Z3882⟩,⟨⟨Z652,(R (R Z5375 u26 26) u90 90),Z652,Z652⟩,⟨Z1826,(R Z6839 u28 28),Z1826,Z1826⟩,(R u121 Z2962 121),Z4584⟩,⟨⟨Z961,(R Z5657 u102 102),Z961,Z961⟩,⟨Z2166,Z7096,Z2166,Z2166⟩,Z3382,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5121 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5871 u117 117) u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2454,(R Z7589 u28 28),Z2454,Z2454⟩,Z3762⟩,⟨⟨(R u65 Z415 65),(R Z5287 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1649 80),Z6735,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2682,(R Z7851 u116 116),Z2682,Z2682⟩,(R (R (R Z4125 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5402 u26 26) u90 90) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1868 u116 116),Z6871,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u57 (R u43 Z3032 43) 57),(R Z4694 u117 117)⟩,⟨⟨(R Z994 u28 28),(R Z5694 u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u43 Z2212 43),Z7155,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3451,(R (R Z4945 u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,(R (R Z5149 u84 84) u109 109),Z163,Z163⟩,⟨Z1391,Z6098,Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z7639,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3805⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5320 u26 26) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1723,Z6757,Z1723,Z1723⟩,(R u62 Z2792 62),(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R u80 Z800 80),(R Z5454 u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u7 Z1992 7),Z6897,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3123 u116 116) u128 128),(R Z4782 u76 76)⟩,⟨⟨Z1108,(R (R Z5730 u102 102) u109 109),Z1108,Z1108⟩,⟨Z2257,Z7234,Z2257,Z2257⟩,Z3534,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5050 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),Z5772,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2320,(R (R Z7360 u28 28) u116 116),Z2320,Z2320⟩,Z3651⟩,⟨⟨Z267,(R (R Z5193 u26 26) u90 90),Z267,Z267⟩,⟨(R u126 Z1542 126),(R Z6538 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2613,(R Z7741 u28 28),Z2613,Z2613⟩,Z3864⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z5359 u26 26) u90 90) u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1788,Z6814,Z1788,Z1788⟩,(R u57 Z2940 57),(R (R (R Z4311 u26 26) u90 90) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5625 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2083,Z7031,Z2083,Z2083⟩,Z3322,(R (R Z4857 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1194,Z5838,Z1194,Z1194⟩,⟨(R u43 Z2402 43),(R Z7544 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3718⟩,⟨⟨(R u71 Z328 71),(R Z5258 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1606,Z6690,Z1606,Z1606⟩,⟨(R Z2661 u116 116),Z7812,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3886⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z5380 u26 26) u90 90),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1833,(R Z6845 u28 28),Z1833,Z1833⟩,(R u62 (R u57 Z2970 57) 62),(R Z4644 u109 109)⟩,⟨⟨(R Z968 u84 84),(R Z5664 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2177,(R Z7105 u116 116),Z2177,Z2177⟩,Z3390,(R Z4926 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5131 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1369,Z6014,Z1369,Z1369⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),(R Z7594 u28 28),(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,Z3776⟩,⟨⟨(R u65 Z424 65),(R Z5297 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),Z6741,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2691 u56 56),(R Z4130 u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6881 u116 116),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u121 Z3048 121),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z1046,(R Z5701 u127 127),Z1046,Z1046⟩,⟨(R u43 Z2245 43),(R Z7170 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3498,(R (R Z4950 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5153 u84 84) u117 117),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6190,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R Z7676 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3821⟩,⟨⟨Z493,(R (R (R Z5326 u26 26) u90 90) u127 127),Z493,Z493⟩,⟨Z1734,(R Z6762 u116 116),Z1734,Z1734⟩,Z2825,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),Z5467,(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R u7 Z1997 7),Z6913,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z3181 62),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102)⟩,⟨⟨Z1118,(R (R Z5734 u102 102) u117 117),Z1118,Z1118⟩,⟨Z2279,(R Z7251 u28 28),Z2279,Z2279⟩,Z3550,(R Z5005 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5011 u102 102) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1125,(R (R Z5743 u102 102) u117 117),Z1125,Z1125⟩,⟨(R (R Z2290 u76 76) u107 107),Z7262,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3615⟩,⟨⟨Z194,(R Z5172 u84 84),Z194,Z194⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6386,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2581,(R Z7693 u28 28),Z2581,Z2581⟩,Z3833⟩,⟨⟨(R Z540 u76 76),(R (R Z5346 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1752,Z6795,Z1752,Z1752⟩,(R Z2850 u56 56),(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5495 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),(R Z6961 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3206 126),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5067 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),(R Z5817 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2358 62),Z7497,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3670⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z5200 u26 26) u90 90) u109 109),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1574 u29 29),(R Z6558 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2634,(R (R Z7752 u28 28) u116 116),Z2634,Z2634⟩,Z3875⟩,⟨⟨Z621,(R (R (R Z5366 u26 26) u90 90) u102 102),Z621,Z621⟩,⟨(R Z1815 u107 107),Z6825,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z2949 121),Z4486⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5639 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R Z7043 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3352,(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5090 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 Z1217 120),(R Z5852 u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2413 43),(R Z7564 u116 116),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3737⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z5266 u102 102),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u80 Z1635 80),Z6714,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2669,Z7827,Z2669,Z2669⟩,(R Z3990 u76 76)⟩,⟨⟨(R u80 Z690 80),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1848,Z6860,Z1848,Z1848⟩,(R u57 Z3019 57),Z4667⟩,⟨⟨Z976,(R Z5671 u127 127),Z976,Z976⟩,⟨Z2187,(R Z7130 u28 28),Z2187,Z2187⟩,Z3434,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5137 u84 84) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1376,Z6066,Z1376,Z1376⟩,⟨(R u104 Z2491 104),Z7614,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3784⟩,⟨⟨Z436,(R Z5308 u117 117),Z436,Z436⟩,⟨(R u65 Z1698 65),Z6750,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2745,(R Z4170 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1931,Z6889,Z1931,Z1931⟩,(R (R Z3094 u28 28) u64 64),(R Z4741 u76 76)⟩,⟨⟨Z1076,(R (R Z5713 u102 102) u117 117),Z1076,Z1076⟩,⟨(R u43 Z2250 43),Z7204,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3506,(R Z4980 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5032 u109 109) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1129,(R (R Z5752 u102 102) u127 127),Z1129,Z1129⟩,⟨(R Z2294 u76 76),Z7279,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3620⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5178 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6437,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2596,Z7708,Z2596,Z2596⟩,Z3854⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5351 u26 26) u90 90) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1759 u102 102),Z6803,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R (R Z2877 u117 117) u127 127),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨(R u65 Z851 65),Z5596,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2022 71),(R Z6993 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z4805 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),(R Z5823 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2365 62),Z7515,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3707⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1581 93),Z6602,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2652,(R Z7763 u28 28),Z2652,Z2652⟩,Z3879⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5371 u26 26) u90 90) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1820,Z6835,Z1820,Z1820⟩,(R u121 Z2956 121),(R Z4531 u102 102)⟩,⟨⟨Z942,(R Z5652 u127 127),Z942,Z942⟩,⟨Z2159,Z7087,Z2159,Z2159⟩,Z3359,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5101 u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5859 u117 117) u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7585,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3758⟩,⟨⟨Z387,(R Z5276 u127 127),Z387,Z387⟩,⟨Z1643,Z6728,Z1643,Z1643⟩,⟨Z2676,(R Z7832 u116 116),Z2676,Z2676⟩,(R Z4032 u76 76)⟩,⟨⟨Z703,(R (R Z5398 u26 26) u90 90),Z703,Z703⟩,⟨(R u104 Z1855 104),Z6866,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u57 Z3029 57),(R Z4679 u117 117)⟩,⟨⟨Z983,Z5688,Z983,Z983⟩,⟨(R u43 Z2198 43),Z7145,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3445,(R (R (R Z4941 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨Z159,(R (R Z5143 u84 84) u102 102),Z159,Z159⟩,⟨Z1388,Z6089,Z1388,Z1388⟩,⟨Z2507,(R Z7628 u116 116),Z2507,Z2507⟩,Z3800⟩,⟨⟨Z473,(R (R (R Z5316 u26 26) u90 90) u102 102),Z473,Z473⟩,⟨(R u65 Z1704 65),(R Z6754 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2781 62),Z4232⟩,⟨⟨(R u80 Z787 80),(R Z5450 u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1950 u40 40),Z6893,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4756 u76 76) u84 84)⟩,⟨⟨Z1088,(R (R Z5726 u102 102) u109 109),Z1088,Z1088⟩,⟨Z2254,Z7223,Z2254,Z2254⟩,Z3524,(R Z4994 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5038 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1139 7),(R Z5766 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2316,(R Z7322 u28 28),Z2316,Z2316⟩,Z3645⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5186 u84 84) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6518,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2610 u116 116),(R Z7728 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3861⟩,⟨⟨Z561,(R (R Z5356 u26 26) u90 90),Z561,Z561⟩,⟨(R Z1763 u102 102),(R Z6808 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z877,(R (R Z5604 u102 102) u117 117),Z877,Z877⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z7020 u116 116),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,(R Z3234 u64 64),(R Z4847 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5078 u26 26) u84 84) u90 90),Z35,Z35⟩,⟨(R u71 Z1175 71),(R (R Z5833 u109 109) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2390 126),(R Z7523 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3713⟩,⟨⟨(R u71 Z325 71),(R Z5247 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1590 93),(R Z6646 u116 116),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2658,(R (R Z7768 u28 28) u116 116),Z2658,Z2658⟩,Z3883⟩,⟨⟨Z657,(R (R Z5376 u26 26) u90 90),Z657,Z657⟩,⟨Z1827,(R Z6840 u28 28),Z1827,Z1827⟩,(R u121 Z2963 121),(R Z4624 u109 109)⟩,⟨⟨(R Z964 u84 84),(R Z5658 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2171,(R Z7097 u28 28),Z2171,Z2171⟩,Z3385,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5127 u84 84) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5990 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7590 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3763⟩,⟨⟨(R u65 Z418 65),(R (R Z5288 u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1654 u128 128),Z6737,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2686,(R Z7852 u116 116),Z2686,Z2686⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5403 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1879,Z6878,Z1879,Z1879⟩,(R u57 Z3033 57),(R Z4696 u117 117)⟩,⟨⟨(R Z996 u28 28),Z5696,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2242,(R Z7156 u116 116),Z2242,Z2242⟩,Z3452,(R (R Z4946 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R Z5150 u84 84),Z164,Z164⟩,⟨Z1392,Z6102,Z1392,Z1392⟩,⟨(R u121 Z2535 121),(R Z7648 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3806⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5321 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1724,Z6758,Z1724,Z1724⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4264 u26 26) u90 90)⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R Z5457 u102 102),(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨(R u7 Z1993 7),Z6898,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨Z1112,(R (R (R Z5731 u102 102) u109 109) u127 127),Z1112,Z1112⟩,⟨Z2258,Z7244,Z2258,Z2258⟩,Z3545,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),Z5774,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2348,Z7367,Z2348,Z2348⟩,Z3661⟩,⟨⟨Z268,(R (R Z5195 u26 26) u90 90),Z268,Z268⟩,⟨(R u126 Z1546 126),(R Z6542 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2619,(R Z7742 u28 28),Z2619,Z2619⟩,Z3866⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5361 u26 26) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1794,Z6815,Z1794,Z1794⟩,(R u57 Z2942 57),Z4342⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5626 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7032 u116 116),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3326,(R (R (R Z4858 u76 76) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1203,(R Z5839 u117 117),Z1203,Z1203⟩,⟨Z2404,Z7554,Z2404,Z2404⟩,Z3719⟩,⟨⟨(R u71 Z329 71),(R (R Z5260 u102 102) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6694 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),(R Z7813 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5381 u26 26) u90 90) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1834,(R (R Z6846 u28 28) u116 116),Z1834,Z1834⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4646 u109 109) u127 127)⟩,⟨⟨Z969,Z5665,Z969,Z969⟩,⟨Z2180,Z7114,Z2180,Z2180⟩,Z3413,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5132 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1370,Z6030,Z1370,Z1370⟩,⟨(R u104 Z2482 104),(R (R Z7595 u28 28) u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3778⟩,⟨⟨(R u65 Z427 65),(R Z5299 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),Z6744,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2735,(R Z4132 u84 84)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6884,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,(R u121 Z3059 121),(R Z4732 u127 127)⟩,⟨⟨(R Z1049 u29 29),(R Z5707 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u43 Z2246 43),Z7179,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3500,(R (R (R Z4951 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5155 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6194 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2548 121),Z7682,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨Z499,(R (R Z5340 u26 26) u90 90),Z499,Z499⟩,⟨Z1736,Z6763,Z1736,Z1736⟩,Z2836,(R (R (R Z4282 u26 26) u90 90) u109 109)⟩,⟨⟨(R u1 Z814 1),Z5468,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6914,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u62 Z3182 62),(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨Z1119,(R Z5736 u102 102),Z1119,Z1119⟩,⟨Z2280,(R Z7253 u28 28),Z2280,Z2280⟩,Z3609,(R Z5006 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5013 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1126,(R (R Z5746 u102 102) u127 127),Z1126,Z1126⟩,⟨(R (R Z2291 u76 76) u107 107),Z7268,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3616⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5173 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1487 93),(R Z6410 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2582,(R (R Z7695 u28 28) u116 116),Z2582,Z2582⟩,Z3835⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5347 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1753,(R Z6796 u28 28),Z1753,Z1753⟩,Z2851,(R (R Z4292 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5499 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),(R Z6969 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3207 126),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5068 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),(R Z5818 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2360 62),(R Z7499 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3671⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5201 u26 26) u90 90),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1578,(R (R Z6562 u28 28) u116 116),Z1578,Z1578⟩,⟨Z2635,(R Z7753 u28 28),Z2635,Z2635⟩,Z3876⟩,⟨⟨(R Z623 u29 29),(R (R (R Z5367 u26 26) u90 90) u102 102),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R Z1816 u107 107),Z6826,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u121 Z2951 121),Z4508⟩,⟨⟨Z926,(R Z5642 u127 127),Z926,Z926⟩,⟨Z2136,Z7049,Z2136,Z2136⟩,Z3353,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5091 u84 84) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 Z1223 120),Z5855,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z7578 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3738⟩,⟨⟨(R u7 Z335 7),(R (R Z5267 u102 102) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1637,Z6717,Z1637,Z1637⟩,⟨Z2670,(R Z7828 u116 116),Z2670,Z2670⟩,(R Z4002 u76 76)⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u104 Z1849 104),(R Z6861 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u57 Z3020 57),Z4668⟩,⟨⟨Z977,(R Z5680 u109 109),Z977,Z977⟩,⟨Z2188,(R Z7133 u28 28),Z2188,Z2188⟩,Z3437,(R (R Z4937 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5138 u84 84) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1377,Z6073,Z1377,Z1377⟩,⟨(R u80 Z2493 80),Z7615,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3786⟩,⟨⟨Z440,(R (R Z5309 u117 117) u127 127),Z440,Z440⟩,⟨(R u65 Z1700 65),Z6751,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2772,(R Z4172 u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1933,Z6890,Z1933,Z1933⟩,(R (R Z3097 u28 28) u64 64),(R Z4749 u76 76)⟩,⟨⟨Z1077,(R Z5715 u102 102),Z1077,Z1077⟩,⟨(R u43 Z2251 43),Z7211,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3509,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5035 u109 109) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),(R Z5761 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2304,Z7287,Z2304,Z2304⟩,Z3633⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5181 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6446,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2605,Z7714,Z2605,Z2605⟩,Z3858⟩,⟨⟨Z548,(R (R (R Z5352 u26 26) u90 90) u102 102),Z548,Z548⟩,⟨(R Z1760 u102 102),(R Z6804 u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u120 (R u104 Z2907 104) 120),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R Z5600 u102 102) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2023 71),(R Z6994 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3231,(R (R Z4838 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),(R (R Z5824 u109 109) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2367 62),Z7518,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3708⟩,⟨⟨(R u7 Z315 7),(R (R Z5206 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1582 93),Z6614,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2655,(R (R Z7764 u28 28) u116 116),Z2655,Z2655⟩,Z3880⟩,⟨⟨(R u93 Z637 93),(R (R (R (R Z5372 u26 26) u90 90) u102 102) u127 127),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1821,Z6836,Z1821,Z1821⟩,(R u121 Z2957 121),(R Z4548 u102 102)⟩,⟨⟨Z943,(R (R Z5655 u102 102) u109 109),Z943,Z943⟩,⟨Z2162,Z7088,Z2162,Z2162⟩,Z3373,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5115 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1276 121),(R (R Z5865 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7586 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3759⟩,⟨⟨(R u1 Z392 1),(R Z5285 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u80 Z1644 80),Z6731,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2680,(R Z7838 u116 116),Z2680,Z2680⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨Z705,(R (R (R Z5399 u26 26) u90 90) u117 117),Z705,Z705⟩,⟨(R u104 Z1857 104),(R Z6867 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 (R u43 Z3030 43) 57),Z4688⟩,⟨⟨Z986,Z5691,Z986,Z986⟩,⟨(R u43 Z2207 43),Z7148,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3446,(R (R Z4942 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5144 u84 84) u102 102) u117 117),Z161,Z161⟩,⟨Z1389,Z6090,Z1389,Z1389⟩,⟨(R u57 Z2509 57),(R Z7630 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3801⟩,⟨⟨Z484,(R (R Z5317 u26 26) u90 90),Z484,Z484⟩,⟨Z1706,Z6755,Z1706,Z1706⟩,(R u62 Z2789 62),(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R u80 Z788 80),Z5452,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1977,Z6894,Z1977,Z1977⟩,(R Z3120 u128 128),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5727 u102 102) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2255,Z7224,Z2255,Z2255⟩,Z3525,Z4995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5040,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1141 7),Z5768,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2318,Z7349,Z2318,Z2318⟩,Z3647⟩,⟨⟨Z247,(R (R (R Z5189 u84 84) u117 117) u127 127),Z247,Z247⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6522,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2611,(R Z7733 u28 28),Z2611,Z2611⟩,Z3862⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5357 u26 26) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1764 u102 102),Z6811,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u57 Z2938 57),(R (R Z4308 u26 26) u90 90)⟩,⟨⟨Z897,(R (R Z5607 u102 102) u127 127),Z897,Z897⟩,⟨(R u120 (R u104 Z2073 104) 120),Z7023,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3318,(R (R Z4848 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1182,Z1182⟩,⟨(R u126 Z2393 126),(R Z7527 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3715⟩,⟨⟨(R u71 Z326 71),Z5253,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1591 93),Z6650,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2659,Z7799,Z2659,Z2659⟩,Z3884⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z5377 u26 26) u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1828,(R Z6841 u28 28),Z1828,Z1828⟩,(R (R u121 Z2964 121) u125 125),(R Z4627 u109 109)⟩,⟨⟨(R Z966 u84 84),(R (R Z5659 u102 102) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2173,Z7103,Z2173,Z2173⟩,Z3386,(R (R Z4920 u84 84) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5128 u84 84),Z88,Z88⟩,⟨Z1341,Z5998,Z1341,Z1341⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7591 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3764⟩,⟨⟨(R u65 Z421 65),(R (R Z5291 u109 109) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),(R Z6738 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2689 u56 56),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1893,(R Z6879 u116 116),Z1893,Z1893⟩,(R u57 (R u43 Z3034 43) 57),Z4704⟩,⟨⟨Z1023,(R Z5697 u127 127),Z1023,Z1023⟩,⟨(R u43 Z2243 43),Z7167,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3454,(R (R Z4947 u26 26) u90 90)⟩⟩,⟨⟨⟨Z165,(R Z5151 u84 84),Z165,Z165⟩,⟨Z1393,Z6114,Z1393,Z1393⟩,⟨(R u121 Z2541 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3808⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1726,Z6760,Z1726,Z1726⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4266 u26 26) u90 90)⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R (R Z5460 u102 102) u117 117),(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨(R u7 Z1995 7),(R Z6899 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨Z1113,(R Z5732 u102 102),Z1113,Z1113⟩,⟨Z2259,(R Z7249 u28 28),Z2259,Z2259⟩,Z3546,(R Z5002 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5061 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1148 7),(R Z5784 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2351 62),Z7490,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3665⟩,⟨⟨Z269,(R (R Z5196 u26 26) u90 90),Z269,Z269⟩,⟨Z1553,(R Z6546 u28 28),Z1553,Z1553⟩,⟨Z2620,(R Z7744 u28 28),Z2620,Z2620⟩,Z3868⟩,⟨⟨Z599,(R (R (R Z5362 u26 26) u90 90) u127 127),Z599,Z599⟩,⟨Z1797,(R Z6816 u116 116),Z1797,Z1797⟩,(R u57 Z2943 57),Z4347⟩,⟨⟨(R Z913 u84 84),(R (R Z5631 u109 109) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2089 57),Z7039,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3337,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1205 u56 56),(R Z5842 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u43 Z2406 43),(R Z7555 u116 116),(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3722⟩,⟨⟨(R u71 Z330 71),(R Z5262 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6701 u116 116),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),(R Z7815 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1838,Z6852,Z1838,Z1838⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4647 u109 109) u127 127)⟩,⟨⟨Z971,Z5666,Z971,Z971⟩,⟨Z2183,Z7124,Z2183,Z2183⟩,Z3422,Z4930⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5133 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1372,Z6038,Z1372,Z1372⟩,⟨(R u104 Z2485 104),(R Z7596 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3780⟩,⟨⟨(R u65 Z428 65),Z5301,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),Z6745,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2740,(R Z4144 u84 84)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5410 u26 26) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6885,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3071,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R u93 Z1051 93),(R (R Z5709 u102 102) u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u43 Z2247 43),Z7184,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3501,Z4954⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5156 u84 84) u127 127),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6226 u116 116),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2560,(R Z7683 u116 116),Z2560,Z2560⟩,Z3824⟩,⟨⟨(R u43 Z503 43),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1740,Z6772,Z1740,Z1740⟩,Z2839,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z5472 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6926,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u62 Z3191 62),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩,⟨⟨Z1121,(R (R Z5737 u102 102) u127 127),Z1121,Z1121⟩,⟨Z2282,(R Z7254 u28 28),Z2282,Z2282⟩,Z3610,(R Z5007 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5014,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1127,(R (R Z5748 u102 102) u117 117),Z1127,Z1127⟩,⟨(R (R Z2292 u76 76) u107 107),Z7274,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3618⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5176 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6422,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2585,Z7701,Z2585,Z2585⟩,Z3837⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z5348 u26 26) u90 90) u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1754,Z6799,Z1754,Z1754⟩,(R u120 Z2857 120),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5502 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2019 71),Z6978,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3208 126),(R (R (R Z4797 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5069 u84 84) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1165 71),(R (R Z5819 u109 109) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2362 62),Z7508,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3675⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z5202 u26 26) u90 90),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1579 u29 29),Z6586,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2637,(R Z7755 u28 28),Z2637,Z2637⟩,Z3877⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5368 u26 26) u90 90) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1817 u107 107),(R Z6829 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2953 121),(R (R Z4524 u102 102) u109 109)⟩,⟨⟨Z938,Z5645,Z938,Z938⟩,⟨Z2151,Z7082,Z2151,Z2151⟩,Z3355,(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5092 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5856 u127 127),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R Z2449 u107 107) u109 109),Z7581,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3739⟩,⟨⟨(R u7 Z337 7),(R Z5269 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u80 Z1638 80),Z6724,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2674,(R Z7830 u116 116),Z2674,Z2674⟩,(R Z4022 u76 76)⟩,⟨⟨(R u80 Z692 80),(R (R (R (R Z5396 u26 26) u90 90) u109 109) u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u104 Z1851 104),Z6863,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u57 (R u43 Z3021 43) 57),(R Z4670 u127 127)⟩,⟨⟨Z980,(R (R Z5686 u109 109) u127 127),Z980,Z980⟩,⟨(R u43 Z2194 43),(R Z7134 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3439,(R (R Z4939 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5141 u84 84) u102 102),Z141,Z141⟩,⟨Z1378,Z6074,Z1378,Z1378⟩,⟨(R u104 (R u80 Z2495 80) 104),(R Z7616 u116 116),(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,Z3789⟩,⟨⟨Z453,(R (R Z5314 u26 26) u90 90),Z453,Z453⟩,⟨(R u65 Z1701 65),Z6752,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2777 62),(R Z4184 u84 84)⟩,⟨⟨(R u71 Z748 71),Z5447,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1934,(R Z6891 u28 28),Z1934,Z1934⟩,Z3107,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z1079,(R (R Z5716 u102 102) u127 127),Z1079,Z1079⟩,⟨(R u43 Z2252 43),Z7216,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3519,(R Z4991 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5036,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),(R Z5762 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2310,(R Z7288 u116 116),Z2310,Z2310⟩,Z3642⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5182 u84 84) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6498,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2607 u116 116),(R Z7716 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3859⟩,⟨⟨Z550,(R (R Z5353 u26 26) u90 90),Z550,Z550⟩,⟨(R Z1761 u102 102),Z6806,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u120 (R u104 Z2914 104) 120),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5601 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z2061 104),(R Z6997 u28 28),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R Z3232 u64 64),(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),(R (R Z5827 u109 109) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2368 62),(R Z7520 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3710⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5207 u26 26) u90 90) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1584,(R Z6622 u116 116),Z1584,Z1584⟩,⟨Z2656,(R Z7765 u28 28),Z2656,Z2656⟩,Z3881⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5374 u26 26) u90 90) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1822,(R Z6837 u116 116),Z1822,Z1822⟩,(R u121 Z2961 121),(R (R Z4551 u102 102) u127 127)⟩,⟨⟨Z958,(R Z5656 u102 102),Z958,Z958⟩,⟨Z2164,Z7091,Z2164,Z2164⟩,Z3375,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5117 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1277 121),(R Z5868 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z7588 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3760⟩,⟨⟨(R u1 Z398 1),(R Z5286 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u80 Z1646 80),Z6734,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2681,(R Z7849 u116 116),Z2681,Z2681⟩,(R Z4124 u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5401 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1862 104),Z6868,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u57 Z3031 57),(R Z4691 u127 127)⟩,⟨⟨Z989,Z5693,Z989,Z989⟩,⟨(R u43 Z2210 43),Z7154,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3447,(R (R (R Z4944 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨Z162,(R (R Z5146 u84 84) u102 102),Z162,Z162⟩,⟨Z1390,(R Z6094 u116 116),Z1390,Z1390⟩,⟨(R u57 Z2512 57),Z7631,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3803⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5319 u26 26) u90 90) u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1712,Z6756,Z1712,Z1712⟩,(R u62 Z2790 62),(R (R Z4255 u26 26) u90 90)⟩,⟨⟨(R u80 Z794 80),(R Z5453 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u7 Z1990 7),Z6895,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3121 u116 116),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨Z1103,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1103,Z1103⟩,⟨Z2256,(R Z7225 u116 116),Z2256,Z2256⟩,Z3531,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5041 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),Z5769,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2319,(R Z7358 u28 28),Z2319,Z2319⟩,Z3649⟩,⟨⟨Z261,(R (R Z5192 u84 84) u127 127),Z261,Z261⟩,⟨(R u126 Z1541 126),(R Z6534 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2612 u116 116),(R Z7734 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3863⟩,⟨⟨(R Z570 u28 28),(R (R Z5358 u26 26) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u43 Z1773 43),Z6812,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u57 Z2939 57),(R (R (R Z4310 u26 26) u90 90) u127 127)⟩,⟨⟨Z909,Z5615,Z909,Z909⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z7025 u116 116),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,Z3319,(R (R Z4849 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,(R (R Z5837 u109 109) u127 127),Z1193,Z1193⟩,⟨(R (R Z2396 u102 102) u109 109),(R (R Z7529 u28 28) u116 116),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3716⟩,⟨⟨(R u71 Z327 71),(R Z5254 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1604 u127 127),Z6661,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2660 u116 116),(R Z7801 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3885⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1832,(R Z6844 u28 28),Z1832,Z1832⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R Z967 u84 84),(R (R Z5662 u102 102) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2175,Z7104,Z2175,Z2175⟩,Z3388,(R (R Z4921 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5130 u84 84) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1358,Z6002,Z1358,Z1358⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),(R Z7593 u28 28),(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,Z3775⟩,⟨⟨(R u65 Z422 65),Z5292,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),Z6740,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2690,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z723 7),(R (R Z5406 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1897,Z6880,Z1897,Z1897⟩,(R u121 Z3046 121),(R Z4716 u117 117)⟩,⟨⟨(R Z1044 u29 29),Z5700,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u43 Z2244 43),(R Z7168 u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3458,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨Z166,(R Z5152 u84 84),Z166,Z166⟩,⟨Z1427,(R Z6130 u28 28),Z1427,Z1427⟩,⟨(R u121 Z2542 121),(R Z7671 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3818⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5325 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1729,Z6761,Z1729,Z1729⟩,(R u126 Z2816 126),(R (R (R Z4271 u26 26) u90 90) u102 102)⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),Z5466,(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨(R u7 Z1996 7),Z6900,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4787 u26 26) u76 76) u90 90)⟩,⟨⟨Z1114,(R Z5733 u102 102),Z1114,Z1114⟩,⟨Z2262,(R Z7250 u28 28),Z2262,Z2262⟩,Z3547,(R (R Z5004 u102 102) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5065 u84 84) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1149 7),(R (R Z5785 u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2354 62),(R Z7491 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3666⟩,⟨⟨Z270,(R (R (R Z5197 u26 26) u90 90) u102 102),Z270,Z270⟩,⟨Z1560,(R Z6554 u28 28),Z1560,Z1560⟩,⟨Z2623,(R Z7750 u28 28),Z2623,Z2623⟩,Z3873⟩,⟨⟨Z603,(R (R (R Z5363 u26 26) u90 90) u102 102),Z603,Z603⟩,⟨(R Z1813 u107 107),Z6817,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z2945 57),Z4350⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5636,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7040,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3341,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1207 u56 56),(R Z5846 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u43 Z2407 43),Z7561,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3733⟩,⟨⟨(R u71 Z331 71),(R Z5263 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6702 u116 116),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),Z7819,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R u80 Z682 80),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u104 Z1845 104),Z6853,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u126 (R u121 Z2996 121) 126),Z4654⟩,⟨⟨Z973,Z5667,Z973,Z973⟩,⟨Z2185,(R Z7126 u116 116),Z2185,Z2185⟩,Z3427,Z4932⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5134 u84 84) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1373,Z6054,Z1373,Z1373⟩,⟨(R u80 Z2487 80),Z7601,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3782⟩,⟨⟨(R u65 Z430 65),(R Z5302 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1694 65),(R Z6746 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2741,(R Z4162 u84 84)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6887,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R Z3092 u64 64),(R Z4739 u76 76)⟩,⟨⟨(R u93 Z1054 93),(R Z5710 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u43 Z2248 43),Z7185,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3503,(R Z4955 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5166 u84 84) u109 109),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6362 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2572,(R Z7688 u28 28),Z2572,Z2572⟩,Z3825⟩,⟨⟨Z514,(R (R Z5342 u26 26) u90 90),Z514,Z514⟩,⟨Z1741,Z6776,Z1741,Z1741⟩,(R Z2848 u56 56),(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5482 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6955,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨Z1123,(R (R Z5739 u102 102) u117 117),Z1123,Z1123⟩,⟨Z2285,(R (R Z7255 u28 28) u116 116),Z2285,Z2285⟩,Z3611,(R (R Z5008 u102 102) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23212 ok23212)
