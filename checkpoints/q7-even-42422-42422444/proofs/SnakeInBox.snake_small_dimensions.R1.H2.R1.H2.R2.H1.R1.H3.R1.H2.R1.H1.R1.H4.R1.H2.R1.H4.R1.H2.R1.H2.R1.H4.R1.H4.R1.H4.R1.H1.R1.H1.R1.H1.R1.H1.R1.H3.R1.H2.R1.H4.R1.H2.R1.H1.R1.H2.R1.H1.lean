import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s33850 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 5771804724) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 1103512766159634536) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 7969786163542802956324) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 864785690750451723) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 119859250413626) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 882806691430170636) (lf 5839151171) (lf 5839151171)) (node (lf 17114800375) (lf 8781650069469870669862) (lf 17114800375) (lf 17114800375))) (node (node (lf 10537312403) (lf 1144016569262653498) (lf 10537312403) (lf 10537312403)) (node (lf 12550824083) (lf 1117015860944044118) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 6051225692985136201750) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 8560181070686570725444) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 15436177510) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 1103496268921569316) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212065) (lf 8781415875692177211418) (lf 123710025212065) (lf 123710025212065)) (lf 3309887))) (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 3557138469) (lf 15033172020) (lf 3557138469) (lf 3557138469)) (node (lf 981897982089117834) (lf 8559955859918876213260) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 8191246171619522560036) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695883) (lf 105557411659787) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 981890277923536960) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237829) (lf 8560226075896518934540) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040507) (lf 8191237171017337569328) (lf 1040507) (lf 1040507))) (node (node (lf 12416376981) (lf 119852807815179) (lf 12416376981) (lf 12416376981)) (node (lf 11585104751532957909034) (lf 134704670924888) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761941) (lf 7305658333195195957270) (lf 761941) (lf 761941)) (node (lf 3326231) (lf 8560289158177139441734) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 1144000075715231772) (lf 1302559) (lf 1302559)) (node (lf 869299194305118368) (lf 1103478677137915946) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892579) (lf 8191327230915257237530) (lf 1892579) (lf 1892579)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 85771235524636) (lf 4630683653) (lf 4630683653)) (node (lf 126455045701766) (lf 12885426230) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 7969687071156861091852) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 7674638259462424887334) (lf 1007667) (lf 1007667))) (node (node (lf 3288604689) (lf 102258474139659) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 1144030862041055304) (lf 4228243495) (lf 4228243495)) (node (lf 103367511405016791359471638) (lf 7674566191972782178324) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310388959) (lf 999906881764573252) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 50031738724379) (lf 14227767307) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 134702523645972) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909938767) (lf 7305793441184017317910) (lf 52232909938767) (lf 52232909938767)) (lf 3211559)) (node (node (lf 12819095707) (lf 116558702215196) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1103489673596534846) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 7305703374689027883040) (lf 128108608643271) (lf 128108608643271)) (lf 3539285))) (node (node (node (lf 1155211) (lf 981870486713761803) (lf 1155211) (lf 1155211)) (node (lf 32438613270563) (lf 17046683702) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040714443) (lf 828753600296828940) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 8560145025396877279270) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 136347495350283) (lf 10403094675) (lf 10403094675)) (node (lf 4362477613) (lf 1035944469373567060) (lf 4362477613) (lf 4362477613)) (node (lf 136904298930389) (lf 936849887495585812) (lf 136904298930389) (lf 136904298930389)) (node (lf 3285391) (lf 7969876249829001691198) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 1008926169741606923) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823216672799) (lf 1103473178908606496) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144037465621479582) (lf 7969714100451206758426) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3375413)) (node (node (lf 106113677910173) (lf 11543150636) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 1103500669249847366) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 6494001601647080685604) (lf 66527500755017) (lf 66527500755017)) (lf 3440993)))) (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 1035933474257109044) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 6051198665889813790732) (lf 7047028807) (lf 7047028807)) (node (lf 1648386740299874350) (lf 891813892295540772) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 253963) (lf 981879286095626284) (lf 253963) (lf 253963)) (node (lf 59926403915789) (lf 136351925076026) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569923) (lf 7453340366678639755276) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466164312) (lf 8560181056392919564330) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14295474325) (lf 105562176667712) (lf 14295474325) (lf 14295474325)) (node (lf 11363716796102272647188) (lf 1144040757645852758) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999920078253867162) (lf 6125039690877872898070) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 8781587035567761784900) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230797) (lf 1144040758250029158) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926222913568) (lf 1103512761596231716) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890961617) (lf 999900282681540634) (lf 123709890961617) (lf 123709890961617)) (lf 3440961))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 11544076450) (lf 1144040757645852724) (lf 11544076450) (lf 11544076450)) (node (lf 7315480645) (lf 7231799293808627335180) (lf 7315480645) (lf 7315480645)) (node (lf 16040927409) (lf 8560226089090658467876) (lf 16040927409) (lf 16040927409))) (node (node (lf 1433759) (lf 116553870114827) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 119859653066816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 8781695091172493295628) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007709) (lf 8560181059691454447664) (lf 1007709) (lf 1007709))) (node (node (lf 14564139159) (lf 1105992) (lf 14564139159) (lf 14564139159)) (node (lf 105016045559979) (lf 720652914447876108) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853205) (lf 8560036930209727168534) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 8560262142076933308496) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 9371783744745506291740) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1103490772168654896) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7305649331493499338784) (lf 1892455) (lf 1892455)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 837755296490422283) (lf 11074183301) (lf 11074183301)) (node (lf 319525) (lf 14227767350) (lf 319525) (lf 319525)) (node (lf 5302214727) (lf 6125039685380314759180) (lf 5302214727) (lf 5302214727)) (node (lf 111830139851395718072385586) (lf 882806693175001126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 116557292929078) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 139646433149000) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 6272640663966070390804) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204243271902) (lf 972886383511928902) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85232590831888008332066826) (lf 1144030862041055243) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 972858891627593748) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 8560181045397803286550) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3457321)) (node (node (lf 14966841503) (lf 1035913683047989276) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1103490773510832196) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 7969849211738563002400) (lf 131407277777063) (lf 131407277777063)) (lf 3178841))) (node (node (node (lf 1155085) (lf 10469212171) (lf 1155085) (lf 1155085)) (node (lf 10994520702000933650442) (lf 864793388808405050) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 8191102043237306908684) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 8191237165519779430438) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 102263641669690) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 119860995244116) (lf 12953460911) (lf 12953460911)) (node (lf 136354476007636) (lf 7674728321559367811092) (lf 136354476007636) (lf 136354476007636)) (node (lf 3449251) (lf 8560181067388035842110) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 1117012562409111563) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117051) (lf 1103490771094913056) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 7010501423015074758682) (lf 1843297) (lf 1843297)) (lf 3506485)) (node (node (lf 123708011454623) (lf 102266124582956) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687899719) (lf 1103512763877933126) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016103) (lf 7674593222366639472676) (lf 16712016103) (lf 16712016103)) (lf 3309923)))) (node (node (node (node (lf 9518817198302440800260) (lf 3506553) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11476983971) (lf 589876) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 828743704692031500) (lf 5973352521) (lf 5973352521)) (node (lf 2089199) (lf 1071957877390688292) (lf 2089199) (lf 2089199))) (node (node (lf 9961593105864873607178) (lf 11543085067) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11068532857727317475340) (lf 981890277923422272) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400632900) (lf 8560172032700990390284) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775456473) (lf 891813893100847152) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47830836371475) (lf 1008911876090232843) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 139652607492186) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 6125057705276382412822) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 8560289157077627813956) (lf 3178773) (lf 3178773))) (node (node (lf 103914386137229) (lf 954848888547082268) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 101166210834470) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764448) (lf 8191210137324945391642) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11544076420) (lf 1008908577555300406) (lf 11544076420) (lf 11544076420)) (node (lf 6241787917) (lf 6125012663782550487052) (lf 6241787917) (lf 6241787917)) (node (lf 15973810352) (lf 828755801064947750) (lf 15973810352) (lf 15973810352))) (node (node (lf 1187857) (lf 119852807651339) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 126456722931776) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 6272586620770541846548) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007229) (lf 882809992917844030) (lf 2007229) (lf 2007229))) (node (node (lf 14564139169) (lf 139647037456456) (lf 14564139169) (lf 14564139169)) (node (lf 105015911276715) (lf 101164466003980) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832803997) (lf 7969786155846221561878) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 4228112407) (lf 9371810766343270563868) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 1103512762401538096) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 828753601639006240) (lf 57731273252903) (lf 57731273252903)) (lf 3260753))) (node (node (node (lf 1368199) (lf 85770967253020) (lf 1368199) (lf 1368199)) (node (lf 860199) (lf 139646433148982) (lf 860199) (lf 860199)) (node (lf 7449731143) (lf 7674566187574735667212) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 972878685722574886) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 119852807667723) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 15033172040) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 7674593213570546450452) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148553160883421374) (lf 936859785516154954) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120407194837147) (lf 123151745466379) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 1103490770423824406) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 8560289131788860375062) (lf 140202833862875) (lf 140202833862875)) (lf 3260715)) (node (node (lf 53328528777233) (lf 119857237147676) (lf 53328528777233) (lf 53328528777233)) (node (lf 5704851525) (lf 1103496271069052996) (lf 5704851525) (lf 5704851525)) (node (lf 131407143297191) (lf 7674728328156437577760) (lf 131407143297191) (lf 131407143297191)) (lf 3440987))) (node (node (node (lf 80999653353768227677749252) (lf 1116978478555529244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 102260353335354) (lf 12550774955) (lf 12550774955)) (node (lf 12396644407632502259728) (lf 7305676342096147333132) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 8191246172719034187814) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 102260353220619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 9150593983432754987092) (lf 12953460881) (lf 12953460881)) (node (lf 104576584825608357357961242) (lf 7674737328758622568468) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 8560226103384309628990) (lf 3178761) (lf 3178761))) (node (node (lf 10477894764999764770828) (lf 15033524320) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200551866527) (lf 747687706351681572) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332555735073) (lf 7305658335394219212826) (lf 53332555735073) (lf 53332555735073)) (lf 3424567)) (node (node (lf 123705863938193) (lf 11543429164) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854511682) (lf 1103512764146368586) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040681643) (lf 8781397866791225835556) (lf 16040681643) (lf 16040681643)) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1144030862041055284) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 7453151215494289850380) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 7674728330355460833316) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433745) (lf 1144008871808172043) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 954868679890862144) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530437) (lf 8191246158425383026700) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521933528) (lf 1071957878195994672) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1252047977422446610) (lf 1116998269764829248) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 16711688377) (lf 9371981940512506298464) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 7674584207470803320854) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 8781587036667273412678) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939732) (lf 864776894657511452) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 972868787232243750) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859683) (lf 7969885237237047148570) (lf 1859683) (lf 1859683)) (lf 3260743))) (node (node (node (lf 565253) (lf 774704906874748956) (lf 565253) (lf 565253)) (node (lf 6912663591) (lf 105557948629046) (lf 6912663591) (lf 6912663591)) (node (lf 12249124504285802479628) (lf 7010456379322219577356) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 974947) (lf 8191120071929467584550) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 1138740) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 116554004594760) (lf 7449485359) (lf 7449485359)) (node (lf 47834326425623) (lf 6051252713483388846100) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826438225983) (lf 891820490707484740) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118759605059732) (lf 981901276059746388) (lf 118759605059732) (lf 118759605059732)) (node (lf 855787295844221098) (lf 1103496267310956556) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690034767) (lf 7305766419586253045782) (lf 53332690034767) (lf 53332690034767)) (lf 3211553)) (node (node (lf 10805829783) (lf 1035913683047874588) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 134704134553680) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 7674593220167616217120) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391829))) (node (node (node (lf 106507) (lf 954848888546885643) (lf 106507) (lf 106507)) (node (lf 860209) (lf 1035951066443415606) (lf 860209) (lf 860209)) (node (lf 14966989007) (lf 828752500785184780) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 7305766428382346068006) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 123154631229494) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 17046683720) (lf 16040583343) (lf 16040583343)) (node (lf 12691792317210438565960) (lf 7305703368091958116372) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3219847) (lf 1044953873154637912) (lf 3219847) (lf 3219847))) (node (node (lf 120409073901723) (lf 136348502523990) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356211759) (lf 1103496268250480666) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699612367) (lf 7010483408616565243930) (lf 140202699612367) (lf 140202699612367)) (lf 3391789)) (node (node (lf 10625756950164884652048) (lf 126454307012636) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13222035588) (lf 1103503967650562116) (lf 13222035588) (lf 13222035588)) (node (lf 9076843046387410583718) (lf 8560181050895361425440) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163))) (node (node (node (lf 702640716170477700) (lf 94561490010123) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1417261) (lf 116560715481146) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 828759097855049740) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 8560226090190170095654) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 12483387450) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 9371981933915436531796) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350219) (lf 7969930269934786052116) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 7453376426261984362564) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875768844) (lf 1144037459110920203) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9371810785588751483038) (lf 1103486373316771876) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 12986944728738600452128) (lf 7305676349792728727578) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440955)) (node (node (lf 15101075617) (lf 126455380754476) (lf 15101075617) (lf 15101075617)) (node (lf 126457663250566) (lf 999917872787210328) (lf 126457663250566) (lf 126457663250566)) (node (lf 15973564586) (lf 828759099465662500) (lf 15973564586) (lf 15973564586)) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 442420) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 5534689831825006821388) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291535) (lf 8560081973902582349860) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253969) (lf 954857684640038923) (lf 253969) (lf 253969)) (node (lf 59926403964965) (lf 123157785346106) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698586323) (lf 909828289194442764) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 828759099868315690) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 105562176553024) (lf 14295408787) (lf 14295408787)) (node (lf 102266595197074) (lf 15435874390) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610245001371) (lf 6125012669280108625942) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 8781541999571487998020) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186389) (lf 16643981323) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028272) (lf 1103500666968145956) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179345) (lf 882806692369694746) (lf 123710025179345) (lf 123710025179345)) (lf 3350935))) (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 3557072901) (lf 15435874356) (lf 3557072901) (lf 3557072901)) (node (lf 5436432453) (lf 8781316788803793485836) (lf 5436432453) (lf 5436432453)) (node (lf 17114718415) (lf 8560181053094384680996) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302663) (lf 9060286516) (lf 1302663) (lf 1302663)) (node (lf 103915728511117) (lf 1008911876090413120) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307415701) (lf 8191327223218675843084) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007707) (lf 7674737344151785357360) (lf 1007707) (lf 1007707))) (node (node (lf 14563860629) (lf 123154362794056) (lf 14563860629) (lf 14563860629)) (node (lf 11585104751532957909018) (lf 1103463281961631756) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820701) (lf 7674593214670058078230) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 8781650087062056714310) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 7084387479601361141788) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305052832) (lf 134702523826218) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15504007331) (lf 8560262112390119358490) (lf 15504007331) (lf 15504007331)) (lf 3195211))) (node (node (node (lf 10000375941) (lf 85770967105564) (lf 10000375941) (lf 10000375941)) (node (lf 126455515504774) (lf 1035933474257109046) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436465223) (lf 8191048000041778364428) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 7969786164642314584102) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 102263909990454) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 123151745466440) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 7969714097152671875092) (lf 1777753) (lf 1777753)) (node (lf 140204310388927) (lf 1044942878038360132) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738740763) (lf 14228217940) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 1103489670777962516) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451415) (lf 7674728322658879438870) (lf 69825364451415) (lf 69825364451415)) (lf 3227943)) (node (node (lf 14966579355) (lf 9150539909450900865052) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1103490773108179006) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 891813892027105312) (lf 128108608643239) (lf 128108608643239)) (lf 3359063))) (node (node (node (lf 1269899) (lf 1008892087498440732) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 1144040757645852726) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 7231871351402665394188) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 7305793449980110340134) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 139646432886795) (lf 12013707411) (lf 12013707411)) (node (lf 4362477585) (lf 1117009263874195540) (lf 4362477585) (lf 4362477585)) (node (lf 15101272277) (lf 999900282278887444) (lf 15101272277) (lf 15101272277)) (node (lf 3293443) (lf 7674737351848366751806) (lf 3293443) (lf 3293443))) (node (node (lf 8043618172539877081226) (lf 1008926172627337306) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96111964126363120197550110) (lf 1103478676466827296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9371954918371161129118) (lf 6125057707475405668378) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391797)) (node (node (lf 123705863954589) (lf 954857684640120876) (lf 123705863954589) (lf 123705863954589)) (node (lf 47833655337027) (lf 972886379418288198) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121032807) (lf 828753601907441700) (lf 8121032807) (lf 8121032807)) (lf 3490145)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 116553870278708) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 6124985642184786214924) (lf 5436416069) (lf 5436416069)) (node (lf 13503584176538181550126) (lf 936849888569327652) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647179) (lf 1008900883591462956) (lf 647179) (lf 647179)) (node (lf 11068262641749675245580) (lf 139650460008506) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569875) (lf 8560145011103226118156) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 8781541985277836836906) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14295408773) (lf 105558888153099) (lf 14295408773) (lf 14295408773)) (node (lf 1387172460461588500) (lf 123159932829786) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999920078253801626) (lf 6493974572352735019030) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 8191327254005001420868) (lf 3260687) (lf 3260687))) (node (node (lf 88521223348365) (lf 1144050653250650123) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421881) (lf 1103478676869480486) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709890896033) (lf 7305766421785276301338) (lf 123709890896033) (lf 123709890896033)) (lf 3473729))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 102259413696566) (lf 94569074278532) (lf 94569074278532)) (node (lf 5033730061) (lf 7305586270103599759372) (lf 5033730061) (lf 5033730061)) (node (lf 16040730801) (lf 8191327236412815376420) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695903) (lf 116557561364532) (lf 1695903) (lf 1695903)) (node (lf 846773498580123788) (lf 123158187999296) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9002984002601856041108) (lf 8191029990041315360788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 893021) (lf 7969930285327948841008) (lf 893021) (lf 893021))) (node (node (lf 12416458901) (lf 589835) (lf 12416458901) (lf 12416458901)) (node (lf 105016045559963) (lf 1103472078054785036) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853149) (lf 7305676347593705472022) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 8560289168072744091736) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 864776895194464284) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1103500667773452336) (lf 4765294659) (lf 4765294659)) (node (lf 57731273482279) (lf 7674584212968361459744) (lf 57731273482279) (lf 57731273482279)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 837755301926486044) (lf 13221666949) (lf 13221666949)) (node (lf 7046750245) (lf 1144030862041055286) (lf 7046750245) (lf 7046750245)) (node (lf 6375989323) (lf 6272613637970259607564) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 891813892429758502) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 116553870131211) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 1008926169741606984) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 828753600833699860) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204243271870) (lf 999907981276201030) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 85232590957989897477251082) (lf 119852807929867) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 1103509461987557396) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424395685918) (lf 7969930271034297679894) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162411)) (node (node (lf 1318945) (lf 1116978477548617756) (lf 1318945) (lf 1318945)) (node (lf 4899512387) (lf 891820486613844036) (lf 4899512387) (lf 4899512387)) (node (lf 135805324288199) (lf 8191210140623480274976) (lf 135805324288199) (lf 135805324288199)) (lf 3277145))) (node (node (node (lf 3020038157) (lf 10470121500) (lf 3020038157) (lf 3020038157)) (node (lf 11745468587) (lf 8265006138411358617658) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412361) (lf 8560036924712169029644) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 8560172046994641551398) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 102259413696523) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 9150566961834990714964) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 7969876226739257507860) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 7969903271426765963326) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 1144034160575987723) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117039) (lf 1103496268653133856) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018385) (lf 6272640667264605274138) (lf 53332690018385) (lf 53332690018385)) (lf 3522869)) (node (node (lf 12953329821) (lf 105564659515436) (lf 12953329821) (lf 12953329821)) (node (lf 12027664488512367419458) (lf 1103496271471706186) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16644907238) (lf 7969741127546529169444) (lf 16644907238) (lf 16644907238)) (lf 3359079)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 116554004594740) (lf 12013854883) (lf 12013854883)) (node (lf 7047094345) (lf 7010429357724455305228) (lf 7047094345) (lf 7047094345)) (node (lf 1958095) (lf 7305766427282834440228) (lf 1958095) (lf 1958095))) (node (node (lf 1187979) (lf 11543863340) (lf 1187979) (lf 1187979)) (node (lf 11068532859376786243596) (lf 1008911876090298432) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726248130400632852) (lf 7453376395475658784780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456441) (lf 936849889374634032) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47832446984211) (lf 12885426187) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512784544503578662) (lf 126458870415456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 6272631657866327261206) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 7969930297422576746566) (lf 3195157) (lf 3195157))) (node (node (lf 121506572181645) (lf 10469408796) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389089) (lf 1103490771497566246) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714698912) (lf 8560145018799807512602) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162439))) (node (node (node (lf 106501) (lf 85770966892555) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 12482723894) (lf 1368103) (lf 1368103)) (node (lf 7315529741) (lf 6272586616372495335436) (lf 7315529741) (lf 7315529741)) (node (lf 15973613744) (lf 7010528451209908797478) (lf 15973613744) (lf 15973613744))) (node (node (lf 139277) (lf 119856096297012) (lf 139277) (lf 139277)) (node (lf 3288719403) (lf 136352327729216) (lf 3288719403) (lf 3288719403)) (node (lf 65427317923927) (lf 7010456383720266088468) (lf 65427317923927) (lf 65427317923927)) (node (lf 1810621) (lf 891817192172601406) (lf 1810621) (lf 1810621))) (node (node (lf 101165808402580) (lf 139646433034251) (lf 101165808402580) (lf 101165808402580)) (node (lf 105015911276699) (lf 1103489670241091596) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008927827197329564) (lf 8191147084731138834454) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3490077)) (node (node (lf 6375596055) (lf 981870486714122268) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 134702926594110) (lf 6644359235) (lf 6644359235)) (node (lf 61029808365639) (lf 7010510433512864399392) (lf 61029808365639) (lf 61029808365639)) (lf 3293521))) (node (node (node (lf 1630343) (lf 85766739034123) (lf 1630343) (lf 1630343)) (node (lf 401445) (lf 1008926169741606966) (lf 401445) (lf 401445)) (node (lf 7449862223) (lf 7969714092754625363980) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 999900283486847014) (lf 2023651) (lf 2023651))) (node (node (lf 936845490254913676) (lf 119856096297014) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16040452267) (lf 1117015860944044104) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 7969741118750436147220) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 972891881070067792) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558611) (lf 704523) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 1103472078994309146) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 6051252716781923729434) (lf 123710025195679) (lf 123710025195679)) (lf 3309867)) (node (node (lf 53330676293661) (lf 123155772080156) (lf 53330676293661) (lf 53330676293661)) (node (lf 5704818693) (lf 936856482887630916) (lf 5704818693) (lf 5704818693)) (node (lf 9076870068535266394310) (lf 8560172043696106668064) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490139))) (node (node (node (lf 95118293082253) (lf 1116978477548142603) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550791339) (lf 1008908577555415098) (lf 12550791339) (lf 12550791339)) (node (lf 15101206735) (lf 7453250294686092181516) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 8560181054193896308774) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 981886979388424203) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 126458065109076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357895706) (lf 7969885233938512265236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 8191327250706466537534) (lf 3211529) (lf 3211529))) (node (node (lf 10478164982626875818004) (lf 1035951068658057312) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 864796144299262110) (lf 1103475378200330276) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332287299617) (lf 7453232287984164061210) (lf 53332287299617) (lf 53332287299617)) (lf 3522871)) (node (node (lf 123708011454621) (lf 1144008871808516140) (lf 123708011454621) (lf 123708011454621)) (node (lf 113263053914246) (lf 1103503968455868496) (lf 113263053914246) (lf 113263053914246)) (node (lf 15235375275) (lf 6494019616045590200356) (lf 15235375275) (lf 15235375275)) (lf 3260783)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 704564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256455500754599946) (lf 7674512144379207122956) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718383) (lf 7969876235535350530084) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695889) (lf 3624304651) (lf 1695889) (lf 1695889)) (node (lf 103915460059301) (lf 8043735284817523802176) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330785989) (lf 8560181039900245147660) (lf 121510330785989) (lf 121510330785989)) (node (lf 1121531563521933496) (lf 7305793455477668479024) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256777044239291965458) (lf 1144019866924613643) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16644571321) (lf 136354877866086) (lf 16644571321) (lf 16644571321)) (node (lf 6510321749) (lf 6494001593950499291158) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 8191327255104513048646) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615939724) (lf 954848888547098652) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557105825) (lf 1103503965637296166) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024067) (lf 8191246166121964421146) (lf 6913024067) (lf 6913024067)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 774704900767711243) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 954868679756480566) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12249124504285399777292) (lf 7305604284502109274124) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 974931) (lf 8560054953404329705510) (lf 974931) (lf 974931))) (node (node (lf 270353) (lf 126452897726516) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 1008922871206674504) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 6125039689778361270292) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529118) (lf 909834889216999492) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118759605141654) (lf 981901273039798283) (lf 118759605141654) (lf 118759605141654)) (node (lf 855787295844221082) (lf 1103503963892465676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701915) (lf 7969849206241004863510) (lf 69825498701915) (lf 69825498701915)) (lf 3244321)) (node (node (lf 12819112095) (lf 1144000075715379228) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 134704671424600) (lf 15235326147) (lf 15235326147)) (node (lf 108203214755541699262988326) (lf 8560036935707285307424) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424597))) (node (node (node (lf 221195) (lf 954848892238331932) (lf 221195) (lf 221195)) (node (lf 1333122667527847972) (lf 1144037459110920246) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 16040730831) (lf 7010501415318493364236) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 7453340380972290916390) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 442379) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1144040757645852744) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498068) (lf 7969786154746709934100) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3227907) (lf 1071978769453793374) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 136347495612427) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956087) (lf 972862190162477082) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612319) (lf 7305631313796454940698) (lf 140202699612319) (lf 140202699612319)) (lf 3440941)) (node (node (lf 87046201075363972919820304) (lf 136349911810076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 116561454579844) (lf 1103509465208782916) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266164902) (lf 8560226086891635212320) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342687))) (node (node (node (lf 774698310208405636) (lf 94567060127788) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131685) (lf 9371900854828492554298) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 7010555458514021908492) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 8191327237512327004198) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122309) (lf 1035930177937129530) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 1008926169741606998) (lf 3557187603) (lf 3557187603)) (node (lf 122610379350171) (lf 8560226080294565445652) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 7674737355146901635140) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 1144037459983581280) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287591070) (lf 1103489671851704356) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12986944728738332016672) (lf 7453250302382673575962) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3473723)) (node (node (lf 123708011454609) (lf 136350985551916) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 1103509466550960216) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15168258218) (lf 7010555471708161441828) (lf 15168258218) (lf 15168258218)) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 12482723892) (lf 2886000675) (lf 2886000675)) (node (lf 5436416071) (lf 5682263784414951669772) (lf 5436416071) (lf 5436416071)) (node (lf 69826438291503) (lf 855785095276511268) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 385041) (lf 94563771711499) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 9371954898024021098554) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 936849886958714892) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 7674728333653995716650) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670547) (lf 105557948629003) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460461703204) (lf 16643981398) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120410684874907) (lf 7010456384819777716246) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 7969930296323065118788) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230805) (lf 16644137080) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926223028256) (lf 1103503965503078436) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179297) (lf 891813891624452122) (lf 123710025179297) (lf 123710025179297)) (lf 3375425))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 29140078338053) (lf 16643981364) (lf 29140078338053) (lf 29140078338053)) (node (lf 7315529803) (lf 5682272791614206427148) (lf 7315529803) (lf 7315529803)) (node (lf 140203773452463) (lf 7969930278730879074340) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433735) (lf 4832264203) (lf 1433735) (lf 1433735)) (node (lf 103915460010125) (lf 12885606464) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 8560262104693537964044) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007675) (lf 7969885249331675054128) (lf 1007675) (lf 1007675))) (node (node (lf 12416458903) (lf 123151745351691) (lf 12416458903) (lf 12416458903)) (node (lf 11585104751532957843482) (lf 1103466580496564236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761885) (lf 7969741119849947774998) (lf 761885) (lf 761885)) (node (lf 3195163) (lf 8781695123058330501190) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 837755297430192156) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 1103512761998884906) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859779) (lf 8781650062872800903194) (lf 1859779) (lf 1859779)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 85765531074571) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 589878) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 8781343810401557757964) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 8560081975002093977638) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 105557411676171) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 704584) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 828752501322055700) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310257855) (lf 909835988728627270) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 50031738707987) (lf 1035944471588290644) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107373) (lf 1103490770289606676) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451359) (lf 7674737329858134196246) (lf 69825364451359) (lf 69825364451359)) (lf 3260711)) (node (node (lf 12819095703) (lf 1008892084881113116) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1103496270666399806) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 7305766425083811184672) (lf 135805726957799) (lf 135805726957799)) (lf 3424599))) (node (node (node (lf 1400971) (lf 1008892084880637963) (lf 1400971) (lf 1400971)) (node (lf 10994466657705893576714) (lf 864793387868880954) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714439) (lf 7305658327697637818380) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 7674728331454972461094) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 864793387331960843) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 1144030862041071700) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711885013) (lf 7305766418486741418004) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 7969885257028256448574) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 14630469643) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 134702523744288) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621381278) (lf 6272631660065350516762) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424565)) (node (node (lf 12953329823) (lf 94563771793452) (lf 12953329823) (lf 12953329823)) (node (lf 47834058006599) (lf 1103503967784779846) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274569) (lf 7010510435711887654948) (lf 7047274569) (lf 7047274569)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 5771952180) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 6272559594774731063308) (lf 5973286981) (lf 5973286981)) (node (lf 13503584176538181550126) (lf 972878685588357156) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647199) (lf 1008900880973791243) (lf 647199) (lf 647199)) (node (lf 11068532859376786292772) (lf 9371981919621785370682) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1744981) (lf 7305793435686459179020) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 855785096081817648) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108525670533) (lf 981890277923356683) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 126458467762266) (lf 30239992635415) (lf 30239992635415)) (node (lf 990912328639266970) (lf 7305631311597431685142) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 8560262135479863541828) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638221) (lf 94568469331996) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421873) (lf 101166210785318) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709622460577) (lf 7453340374375221149722) (lf 123709622460577) (lf 123709622460577)) (lf 3506497))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 11074289796) (lf 954865381221548086) (lf 11074289796) (lf 11074289796)) (node (lf 7315529797) (lf 5903651734897633214476) (lf 7315529797) (lf 7315529797)) (node (lf 15638077617) (lf 8560262117887677497380) (lf 15638077617) (lf 15638077617))) (node (node (lf 1695919) (lf 9060401204) (lf 1695919) (lf 1695919)) (node (lf 846771849111306380) (lf 8486511185782886891584) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002017000365523092) (lf 6051225691885624573972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711434936395595868) (lf 8191291214212866113584) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14563942549) (lf 1138760) (lf 14563942549) (lf 14563942549)) (node (lf 103916399648923) (lf 1103473177566429196) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305045) (lf 7231916392896497319958) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 8781695132953935151192) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 105563585773596) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1103503966308384816) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 8191093047033168429088) (lf 61029942616135) (lf 61029942616135)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 864776894657298443) (lf 13221798021) (lf 13221798021)) (node (lf 401447) (lf 123151745466422) (lf 401447) (lf 401447)) (node (lf 7449731147) (lf 7010483400919983849484) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 909828290939273254) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 9060401206) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 14630469704) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 7231871355800711905300) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243140798) (lf 1044943977549987910) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 85232590957989897410068490) (lf 119856096297046) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 1103472078725873686) (lf 12684992669) (lf 12684992669)) (node (lf 105785658223678075989245982) (lf 8560226081394077073430) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195179)) (node (node (lf 53330676293663) (lf 1144000075715493916) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734143692867) (lf 1103492972534120516) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805324288167) (lf 8560145022098342395936) (lf 135805324288167) (lf 135805324288167)) (lf 3359067))) (node (node (node (lf 3020005381) (lf 1035913685262712860) (lf 3020005381) (lf 3020005381)) (node (lf 102815948431523) (lf 105565599039546) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223433) (lf 828755799320117260) (lf 6510223433) (lf 6510223433)) (node (lf 8523817079) (lf 7674737338654227218470) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 954865381221548043) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 9371927890719907987540) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 8191237155624174780436) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 7969930293024530235454) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 1144034161448697946) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117023) (lf 1103509462792863776) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018337) (lf 828753601236353050) (lf 53332690018337) (lf 53332690018337)) (lf 3359031)) (node (node (lf 15100813469) (lf 11543314476) (lf 15100813469) (lf 15100813469)) (node (lf 12027736546106405347394) (lf 972888578441543754) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16040878283) (lf 8191102056431446442020) (lf 16040878283) (lf 16040878283)) (lf 3424615)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 14227767348) (lf 15235080355) (lf 15235080355)) (node (lf 7047159881) (lf 7231790286609372577804) (lf 7047159881) (lf 7047159881)) (node (lf 1958063) (lf 8560145024297365651492) (lf 1958063) (lf 1958063))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 12885491776) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726246480931749908) (lf 7674737324360576057356) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775325369) (lf 972878686393663536) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47832447049751) (lf 12886040640) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578646) (lf 136354475212896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869909) (lf 6493992586751244533782) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 8191291226307494019142) (lf 3227925) (lf 3227925))) (node (node (lf 6936696433977169445004) (lf 1035913683047710748) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691323553) (lf 1103496269055787046) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976446263456) (lf 7674728324857902694426) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211591))) (node (node (node (lf 172037) (lf 9060401163) (lf 172037) (lf 172037)) (node (lf 3691307043) (lf 1035930175722176566) (lf 3691307043) (lf 3691307043)) (node (lf 12249124504285802479684) (lf 6493947545257412608012) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15570960560) (lf 7453250308979743342630) (lf 15570960560) (lf 15570960560))) (node (node (lf 2214731789) (lf 123154631229492) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 139650862661696) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 7674539170375017906196) (lf 52232775720983) (lf 52232775720983)) (node (lf 16376365244) (lf 972881985465417790) (lf 16376365244) (lf 16376365244))) (node (node (lf 118757994446996) (lf 116557292945492) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015911211163) (lf 1103490769752735756) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 891813891356016662) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 6375858207) (lf 1008892084880998428) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 134703329247300) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365607) (lf 7231871362397781671968) (lf 61029808365607) (lf 61029808365607)) (lf 3342673))) (node (node (node (lf 145140366835716) (lf 85771235688476) (lf 145140366835716) (lf 145140366835716)) (node (lf 7046832165) (lf 14630469686) (lf 7046832165) (lf 7046832165)) (node (lf 14027448523) (lf 6125057699778824273932) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 1044936279760633894) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 123154362794038) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 15435874376) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 8560036929110215540756) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 999913478834339920) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 1138774) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244527) (lf 134702523695130) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202833862863) (lf 6125039693076896153626) (lf 140202833862863) (lf 140202833862863)) (lf 3326251)) (node (node (lf 53330676293649) (lf 8486511165991677591580) (lf 53330676293649) (lf 53330676293649)) (node (lf 14228693186) (lf 1103500669115629636) (lf 14228693186) (lf 14228693186)) (node (lf 9076870068535266394278) (lf 7674737335355692335136) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539291))) (node (node (node (lf 95118293049477) (lf 1144000075715018763) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550758563) (lf 12482838586) (lf 12550758563) (lf 12550758563)) (node (lf 15101206673) (lf 8191120057635816423436) (lf 15101206673) (lf 15101206673)) (node (lf 8523800679) (lf 7969930279830390702118) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004465171) (lf 981886982677020730) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 8191246162823429537812) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 8560262132181328658494) (lf 3227913) (lf 3227913))) (node (node (lf 10478164982626875817996) (lf 1117015861950873696) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1144019871287689390) (lf 1103478676735262756) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 12986944728738600517712) (lf 8191102050933888303130) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 12953329809) (lf 119858310889516) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 1103509466014089296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973761226) (lf 828755800930730020) (lf 15973761226) (lf 15973761226)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 126450683002932) (lf 1351717) (lf 1351717)) (node (lf 14698537163) (lf 7969660049559096819724) (lf 14698537163) (lf 14698537163)) (node (lf 17114718439) (lf 7674737337554715590692) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302667) (lf 102258474123275) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 116561118134336) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330785941) (lf 8781541968785162420236) (lf 121510330785941) (lf 121510330785941)) (node (lf 1121531563521802424) (lf 7674728336952530599984) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 86871553228934) (lf 116557292929096) (lf 86871553228934) (lf 86871553228934)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (node (lf 794717) (lf 828753600967917590) (lf 794717) (lf 794717)) (node (lf 3277079) (lf 8560262136579375169606) (lf 3277079) (lf 3277079))) (node (node (lf 8117414155484147122316) (lf 1008892084880850972) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288670369) (lf 1103509463195516966) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024035) (lf 8560181047596826542106) (lf 6913024035) (lf 6913024035)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 774704907143184412) (lf 4630618117) (lf 4630618117)) (node (lf 95668720124038) (lf 105558888153142) (lf 95668720124038) (lf 95668720124038)) (node (lf 12249124504285802430476) (lf 7453178237092054122508) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 974899) (lf 828759099599880230) (lf 974899) (lf 974899))) (node (node (lf 401425) (lf 136347495333899) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 14227767368) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151174) (lf 6272613642368306118676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529086) (lf 936856486981271620) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118759605141652) (lf 981901276328181844) (lf 118759605141652) (lf 118759605141652)) (node (lf 855787295844155546) (lf 1103509461450686476) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701911) (lf 8191210135125922136086) (lf 69825498701911) (lf 69825498701911)) (lf 3277089)) (node (node (lf 14966595743) (lf 954848888681562140) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 134705745166440) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118569510) (lf 7305676353091263610912) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3473749))) (node (node (node (lf 352267) (lf 85770967367708) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 15435874358) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 7305649320498383061004) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 7969849215037097885734) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 1138742) (lf 5570224147) (lf 5570224147)) (node (lf 3288719405) (lf 1008922871206690900) (lf 3288719405) (lf 3288719405)) (node (lf 12691900403601495457864) (lf 882806691967041556) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3252619) (lf 7305793463174249873470) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 139647037456470) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576148527) (lf 1103509462390210586) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144037465621479630) (lf 7453205266386399789082) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3457325)) (node (node (lf 10625756967207516225552) (lf 139648446742556) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 116561454579844) (lf 1103512763743715396) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870067985174806694) (lf 8560262115688654241824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375457))) (node (node (node (lf 774704907479523466) (lf 94561624227851) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055131661) (lf 12482953274) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 7231916387398939181068) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 8560262118987189125158) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836931262867980292) (lf 1116994970222805003) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 14630469718) (lf 3959873587) (lf 3959873587)) (node (lf 121510733373595) (lf 8191327227616722354196) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 7969885260326791331908) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 15436144742) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019321196232862) (lf 1103490771363348516) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12986944727638820388896) (lf 7674611231267590848538) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3506491)) (node (node (lf 8265006124671624773776) (lf 139649520484396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 1071975466825269336) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857051963562) (lf 7305703376888051138596) (lf 130857051963562) (lf 130857051963562)) (lf 3359091))))) (node (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 12885426228) (lf 3422871587) (lf 3422871587)) (node (lf 5973286983) (lf 5903624713299868942348) (lf 5973286983) (lf 5973286983)) (node (lf 1648378493358686254) (lf 882806693040783396) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 647185) (lf 981879282806915083) (lf 647185) (lf 647185)) (node (lf 59926672416805) (lf 126456320278586) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 7305766414088694906892) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 7674737340853250474026) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 954868679756480523) (lf 10537312389) (lf 10537312389)) (node (lf 1387172460461703188) (lf 17046683734) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999920078253867210) (lf 8191048005539336503318) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 8560226106682844512324) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186381) (lf 17046683659) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187619047604256) (lf 1103509463061299236) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025113761) (lf 936849887898239002) (lf 123710025113761) (lf 123710025113761)) (lf 3408193))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 17046683700) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436432397) (lf 6272568601973985820684) (lf 5436432397) (lf 5436432397)) (node (lf 16040927441) (lf 8191291207615796346916) (lf 16040927441) (lf 16040927441))) (node (node (lf 1695879) (lf 9328721972) (lf 1695879) (lf 1695879)) (node (lf 846773498580123812) (lf 1144019866924793920) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9003002018649834406084) (lf 8781650055176219508748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007725) (lf 8191246178216592326704) (lf 1007725) (lf 1007725))) (node (node (lf 14563942551) (lf 123154631229512) (lf 14563942551) (lf 14563942551)) (node (lf 11585104749883086422042) (lf 1103469879031496716) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305051) (lf 8191102048734865047574) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 8191327260602071187536) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 102265050841116) (lf 4228128799) (lf 4228128799)) (node (lf 869298094524989600) (lf 1103489672657010736) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1859747) (lf 6272631663363885400096) (lf 1859747) (lf 1859747)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 85771235541020) (lf 13221601413) (lf 13221601413)) (node (lf 3288653861) (lf 139646433034294) (lf 3288653861) (lf 3288653861)) (node (lf 7449747535) (lf 6051252709085342334988) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 855785095410728998) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 9060286518) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 136347495612488) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 7674584206371291693076) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203773386943) (lf 936857586492899398) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85231410240267290920763402) (lf 1117009263874179083) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 1103496267847827476) (lf 12685107357) (lf 12685107357)) (node (lf 105784551419033653416149022) (lf 8191246163922941165590) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309863)) (node (node (lf 14966579351) (lf 10469687324) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 1103509464806129726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 7674701306558673305632) (lf 131407277777095) (lf 131407277777095)) (lf 3490135))) (node (node (node (lf 1663115) (lf 1008892087766876188) (lf 1663115) (lf 1663115)) (node (lf 10994520702001000833034) (lf 7822284280641524072506) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16040845519) (lf 7453232280287582666764) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 7969876236634862157862) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 864793392365174842) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 8265123246295321624660) (lf 11879702701) (lf 11879702701)) (node (lf 16711950553) (lf 7305793440084505690132) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 8191246185913173721150) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 14630871130) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 1103489671583268896) (lf 106115691405471) (lf 106115691405471)) (node (lf 1144036915530023070) (lf 6493992588950267789338) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3473717)) (node (node (lf 15100813471) (lf 11543167020) (lf 15100813471) (lf 15100813471)) (node (lf 56630151028807) (lf 1103509465343000646) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121032777) (lf 7305658340891777351716) (lf 8121032777) (lf 8121032777)) (lf 3539297)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 123151745351732) (lf 15235063971) (lf 15235063971)) (node (lf 7047028805) (lf 6493920523659648335884) (lf 7047028805) (lf 7047028805)) (node (lf 1958119) (lf 1044936279626416164) (lf 1958119) (lf 1958119))) (node (node (lf 647215) (lf 1008900883859898412) (lf 647215) (lf 647215)) (node (lf 11068532859376786292748) (lf 105558888218688) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48933972254741) (lf 7674728317161321299980) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988130267224) (lf 882806693846089776) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 954848892909928580) (lf 981890281211904064) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 136354072559706) (lf 34638307581975) (lf 34638307581975)) (node (lf 999919527894007962) (lf 8560009908611962896406) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 8781623064364780814404) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682637) (lf 85765531271196) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421857) (lf 134702523793446) (lf 106115691421857) (lf 106115691421857)) (node (lf 1013431976714764496) (lf 7969849208440028119066) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522881))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 102260353220662) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436383245) (lf 6051225687487578062860) (lf 5436383245) (lf 5436383245)) (node (lf 15973810384) (lf 6494019617145101828134) (lf 15973810384) (lf 15973810384))) (node (node (lf 7600842271574581133446) (lf 5771788299) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846773498580074636) (lf 9371954901322555981888) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9003002018649834291348) (lf 6125012668180596998164) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007261) (lf 8191327243009885143088) (lf 2007261) (lf 2007261))) (node (node (lf 14564139157) (lf 126452897726536) (lf 14564139157) (lf 14564139157)) (node (lf 103916399583387) (lf 134702523580428) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 7305703369191469744150) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 8781695136252470034526) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 8486367050803601473564) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 1103509463866605616) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 6272640670563140157472) (lf 61029942616103) (lf 61029942616103)) (lf 3244369))) (node (node (node (lf 1237127) (lf 864776899690758172) (lf 1237127) (lf 1237127)) (node (lf 7046832167) (lf 704566) (lf 7046832167) (lf 7046832167)) (node (lf 6375989319) (lf 7305631306099873546252) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 936849888703545382) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 5771804683) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 1144034160575987784) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 7305658332095684329492) (lf 66526426882121) (lf 66526426882121)) (node (lf 140203706269886) (lf 1071965575314260038) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 102815008792731) (lf 123154362794070) (lf 102815008792731) (lf 102815008792731)) (node (lf 864795044787617948) (lf 1103489670912180246) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025195727) (lf 8560262110191096102934) (lf 123710025195727) (lf 123710025195727)) (lf 3244331)) (node (node (lf 35736342732817) (lf 8265123215508996046876) (lf 35736342732817) (lf 35736342732817)) (node (lf 5704818755) (lf 936856482484977732) (lf 5704818755) (lf 5704818755)) (node (lf 128108608413863) (lf 7305793446681575456800) (lf 128108608413863) (lf 128108608413863)) (lf 3391835))) (node (node (node (lf 3020136461) (lf 1035913685531148316) (lf 3020136461) (lf 3020136461)) (node (lf 11611234467) (lf 8486367067296275890234) (lf 11611234467) (lf 11611234467)) (node (lf 6510223377) (lf 7010528436916257636364) (lf 6510223377) (lf 6510223377)) (node (lf 8121147495) (lf 7969885243834116915238) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 954865384912748602) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 123159530176596) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357961290) (lf 8560172037099036901396) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 8191291221909447508030) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521685) (lf 15033171979) (lf 51129505521685) (lf 51129505521685)) (node (lf 140200551866543) (lf 1103473179177041956) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689952801) (lf 7010510430214329516058) (lf 53332689952801) (lf 53332689952801)) (lf 3408183)) (node (node (lf 106113677893777) (lf 116559775957036) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736550504854519879) (lf 1103509465611436106) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16040878251) (lf 8560036937906308562980) (lf 16040878251) (lf 16040878251)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1117009263874179124) (lf 12013887651) (lf 12013887651)) (node (lf 99135754527527676485877828) (lf 7305577262904345001996) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114718439) (lf 7305793448880598712356) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302673) (lf 1116987273641295883) (lf 1302673) (lf 1302673)) (node (lf 103915728511147) (lf 1144019866924679232) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726248130400518164) (lf 7969885229540465754124) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136904835801273) (lf 1044936280431722544) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1252030385236402194) (lf 1035933476472012864) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11437512780695877238806) (lf 139653010145376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761947) (lf 7010501420816051503126) (lf 761947) (lf 761947)) (node (lf 3162391) (lf 8560226107782356140102) (lf 3162391) (lf 3162391))) (node (node (lf 8117288054694580748428) (lf 837755296490635292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171377) (lf 1103500667102363686) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013430876934635680) (lf 7674737332057157451802) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227975))) (node (node (node (lf 303109) (lf 123154362793995) (lf 303109) (lf 303109)) (node (lf 3691372583) (lf 1116994970222805046) (lf 3691372583) (lf 3691372583)) (node (lf 12249052440094292082700) (lf 828747003226963980) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1007735) (lf 7674611237864660615206) (lf 1007735) (lf 1007735))) (node (node (lf 3288473613) (lf 425995) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 9371981922920320254016) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 7969687075554907602964) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 999903583229689918) (lf 2089087) (lf 2089087))) (node (node (lf 972878685320429716) (lf 116554004594699) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 102816351084699) (lf 1103492968776024076) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 999900282413105174) (lf 53332690034775) (lf 53332690034775)) (lf 3178785)) (node (node (lf 10805829787) (lf 10469572636) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 134703463465030) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 7305658338692754096160) (lf 61029808136231) (lf 61029808136231)) (lf 3375445))) (node (node (node (lf 1138699) (lf 954848891969896476) (lf 1138699) (lf 1138699)) (node (lf 860197) (lf 15033172022) (lf 860197) (lf 860197)) (node (lf 14027448519) (lf 6272631652368769122316) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 1071957877524906022) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 123151745204235) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 16643981384) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 7231916391796985692180) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 999917876880851032) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 126452897726550) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 1103489671180615706) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862815) (lf 6272613645666841002010) (lf 140202833862815) (lf 140202833862815)) (lf 3375405)) (node (node (lf 10625612834976808796176) (lf 9150593952646429409308) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 116561454579844) (lf 972885279906660420) (lf 116561454579844) (lf 116561454579844)) (node (lf 8781695141208057757862) (lf 7969885240535582031904) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277151))) (node (node (node (lf 6346382602072256233604) (lf 1144000076588236828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 1144016568389795898) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159329751184) (lf 8560054939110678544396) (lf 123159329751184) (lf 123159329751184)) (node (lf 8523800663) (lf 8191291208715307974694) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801122323) (lf 12482723851) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825607806998102042) (lf 8560181044298291658772) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260681) (lf 8560289153779092930622) (lf 3260681) (lf 3260681))) (node (node (lf 10478164980977407000588) (lf 1117015860944044043) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019871287689374) (lf 134702523777060) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 12986944728738600517664) (lf 6494019610548032061466) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391803)) (node (node (lf 15100813457) (lf 123156845821996) (lf 15100813457) (lf 15100813457)) (node (lf 126457193447558) (lf 1103512764549021776) (lf 126457193447558) (lf 126457193447558)) (node (lf 15973761194) (lf 7010528450110397169700) (lf 15973761194) (lf 15973761194)) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 3557072931) (lf 14630469684) (lf 3557072931) (lf 3557072931)) (node (lf 14698504387) (lf 8191020978444014092300) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 7969885242734605287460) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433739) (lf 102263909990452) (lf 1433739) (lf 1433739)) (node (lf 103915728511141) (lf 9371900858127027437632) (lf 103915728511141) (lf 103915728511141)) (node (lf 117112149942421) (lf 8560199054298754662412) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121530463204868280) (lf 7969876242132420296752) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805764245) (lf 9060401224) (lf 10805764245) (lf 10805764245)) (node (lf 34638576050203) (lf 139654620758136) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 7010510428015306260502) (lf 6510321693) (lf 6510321693)) (node (lf 3293463) (lf 8781623065464292442182) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615890572) (lf 10469425180) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118384) (lf 1103512761730449446) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1594330349826490402) (lf 8560226083593100328986) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3457353))) (node (node (node (lf 2483200005) (lf 85765396856843) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1008911876090232886) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 7674539165976971395084) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 7305703377987562766374) (lf 1007699) (lf 1007699))) (node (node (lf 663569) (lf 139646432870411) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 1117009263874179144) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 7010483405318030360596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902398014) (lf 972885284000301124) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 1008922874092453972) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 1103472078591655956) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701855) (lf 8560145016600784257046) (lf 69825498701855) (lf 69825498701855)) (lf 3326241)) (node (node (lf 10671579287) (lf 8265096193911231774748) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 134706147819630) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 7231916398394055458848) (lf 131407277777123) (lf 131407277777123)) (lf 3490133))) (node (node (node (lf 614411) (lf 85767678558219) (lf 614411) (lf 614411)) (node (lf 32438747504683) (lf 16643981366) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972619) (lf 6272640659568023879692) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 8191210143922015158310) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10134659219) (lf 126452897726518) (lf 10134659219) (lf 10134659219)) (node (lf 4362477615) (lf 14227783764) (lf 4362477615) (lf 4362477615)) (node (lf 12691900407449987498056) (lf 891813891221798932) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260675) (lf 7674728344649111994430) (lf 3260675) (lf 3260675))) (node (node (lf 8043618172539944263818) (lf 139646433148939) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823216705591) (lf 1103472079396962336) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708908190) (lf 7674566195271317061658) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506477)) (node (node (lf 10805829789) (lf 9371981903129110954012) (lf 10805829789) (lf 10805829789)) (node (lf 14228693124) (lf 1103496271203270726) (lf 14228693124) (lf 14228693124)) (node (lf 1908841) (lf 6272640672762163413028) (lf 1908841) (lf 1908841)) (lf 3408225))) (node (node (node (lf 774704907278172292) (lf 837764092583575563) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926672416811) (lf 1144016568389910586) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107619411) (lf 7305703363693911605260) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 8560289140584953397286) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 1144016568389681163) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 15033172054) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 8560262109091584475156) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 8191246189211708604484) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682651) (lf 15435874315) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581121) (lf 1103492970386636836) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 8191120065332397817882) (lf 123710025212113) (lf 123710025212113)) (lf 3522875)) (node (node (lf 1335331) (lf 105557411676212) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 1103509466953613406) (lf 48933166964805) (lf 48933166964805)) (node (lf 892973) (lf 7674638258362913259556) (lf 892973) (lf 892973)) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p33850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42e622c86328e171c2c04850b781a2115c05750b581a2268e22c80ae932f265c1ad89a2a1670e040eb50b180ba409a857c7930de142b602f86e7212542ae3928794a15301442e783f8a14f0ebc20d50a58f5a11c2851c7950f47205c3d150a180ca0b1c057509f85de02ba84ec04d07b1153635c854ca02702448098118a137015400283ea9eb73d6c238509980a20b240575097835a016c06d830f204d1c36048870d212b1f643fb860aa12711041d79091880a0fb2847c0cb055d423600280548e1f1c3c048508b86fe0bca844c35303ad3d662b78f588e0b1c1404847ff903a1ffc32450878ad211c2842c3b52107128c1eb508185da0e8a83fc56908ed41f601c840f00a941ee2b784708dbb024436e81dca0f309e4179507781b606ac02e831f061e051c8319075a02a1c9a803c0110122401c36b479d8f061e72839c04520e30a74837c20b044d41b63838090a0130c7c0489009028d3d6604884711eb21c12835c2cd0c5d41a601a80bb02ce015438980fca0cf03241795065816601c402a86f50dfd418e06d811684c70c7c13150618a2611fc29b84f0a0bf14dc58b4ff980a23fe282ec05d04c5410e3309042a0b70b841c4505986ae0e0a82bc82b0eef20743bb5055817606940eb811720a7405439d50518fea1d423a9c1c105aa0de21f9c05308ae0ed41f947038ea61f64381504f81920a84179501f80c20324150901ea09b202c3c4423d859208f2825c68b20931ab4404881d1035411e3b387498ff61d227fcc2c91ff141167c88576a08719b4345504190561f3e40e87ce849f19cc3458313049e0e0a7e9c6010c611dd67e9877490172034405503f8e1a02423dcc81d0f7140f633282f9060d3f5e1c18fd70ee91afe33b853d0d7d40ee17c8304a07307041be503785fa0d7c19148279052209c7f247138e26205c37950358cc20be419187751052201c345503388b602ba818c4670ac540be132902d8122401c3a6474b902a1d2a815c2050b6e08ea3a1c8050e8540a639d86f5900a1bd2813c0912026046a812c8290ee9408e055837ca04319941828fe30d1501ee030807a8dfb205c37e4f498c921ab47a487fc8ddf1bbc35f501f808a01da80ec8170e99406e0f983a68dcf1e7404886e70e1d1c2638480908f2f20143cb5019875e12ec1f8501780ce115405746e18dc2024280ac8050e35404e38d88050e111b86370870a8e2f205438b4fff81223ffc378501185aa403e028823c8e3b1fd439446e18dc21c7408b500d80c201e2805c1ab022d1c9640b87248f2720543c950098e4a401e40b8706a00b0e541bc50038e6e076236ecfff0e6d057e031815e8db3025c17946d581b6024438287070e121b5436c86dd0e6e1c9438d81d9029214dc08c47458e3a1fd43a250018e2e205437847478e721b9640b871284631b943a3422984520064118416380c6039c0b14fff902a1c127fec09701320df27fdc05105aa3fe6104823c9fef014c1da83f69feb006c01782269fe71af4377c8270dde206640c86ac9fe3018c0b14f418cda3d021bbc4630b1d0dd61bb80a906e91dce30b86ca8ddb1bb43b94fef8426085432f4fed8d023fae2728fe98cce0c6434e4fbf8a3a3efa7f3c6690d6905ce0a081729fcb19b47e24faf9f5e1dd27f1c8090ec720743b146e990161ba43c483829fc30b6c1c14fdf819e07f27eec67b07d212f27edc0ad0ac91bae3f186eb0f1a0e127d6c6671f593f667b780309faf1bbc3c24fd58cf21afa7e9c6ef0f0a0e127e8c385062a3f3e3c2876d90521db27e6c5751f971ee440e87de9f93074c1c24fc7821206627e2c6a10d7d1d963b283850dd21e227e1c82710521d827e0c3071ee31ab47b887648d1b19843464fbf88da15d27dec2f704720c4a400c8010c913eee39887bb901a1eea3e6c7cd10521cb27dcc6810d953ede3e987e50ef93ed63db8fb390521f327d8c7cd1f5f20a44034fad8bd21a627d5c0cd05e53ea6374877106293e9e2788fa58c921f4440688009f4712f43db87c390521f0a7d0c7311f3f20343b24f9d87463e6e17882e9015d3e661a586b49f2f0b4413b4f958d123e4e2ba8f91901620343f04f8f8cf20d6c1894f8d8cc6131c23d84909f17005c01683d69f130834105833e9f0f082c14d82769f0b0da419d4f57877a3d5a7c1c345067d3e0604b809b0abd3dfe23181c70abd3df61a486b49ef7014c1f94f798f323dde3fa871c87eb0fd47bac5c10b96197a7b9c0a1014e00c27b8c80d103d3dbe106820f0cbd3db6029845d07e53dae340855c9ed318bc31a82cd1ecf119c0574f6588b23d8a655ccfd195612dc67a4f63837a157a7b0c53b0af11a7e333869e9ebf199c340869c9ebb02a40fe4f5b8f263d6640a87ac9eaf019c22e84208b17162c35a4f558afe1ad27a9c067076e3d4a2b0c053076a0fd22aec561015615727a9c45508413d4622b83f29e9f1ab41c1881b103a1e1a7a6c34d0d693d2e35687cd1e9320a440c4f47842209da146c6a30a2e17fc1468f458d5a1d743fd88209e87144c2784f418d161af479fc8071e7b20a44134f3b81de057279cc6610bce135c3474f378cc219cc3464f35890a121c0184f338d4a0bf41a98320848b084416782449e63144c351853708fe13ba551c4cb08da3cc2549caa3099a133c5494aa3951e135c55146898cc21a22798c3e9082d) (ReplayFast.packedGroup 6 0x464e271858ea3230424254518f81f205da8c6c4c922d9462e1a88384a313409439651878c9a17da8c2c2710bed460e0978198a3031cc439a880b22ff1ab431b868ca2fb206417c9025064d45ee8248688a2f309c419c517786d245c28bac2ed0c6545ce1a891718c221b2a8b7c2f9064d45b6824868ca2d71b1419d516980b601648b3c1d302e945960e583a0a2c7202c346516188b211d4057515f88fa13d281cc2d1066a40e28aec061018e02ba8adc0472019341e024822c9a0b34140d5915a9a0b341c68281b31b21341e0d881ad036a341a891c0cf2245456e0d781ad1a79268e0de80cf13453de625d881f1ef2046a8acc16d00e1455e2d085f4a2ab14bc0cf5153807210041f69151a15e015274fce9f1d4a103474d4e9f8802101c74f514f802e403279dc5011e754436038910d03b145360d8830f022d452e023807aa0a7169c829514989d6157a8a3c4590ac9451629886b4a2870f041df865ea013017415e9008a05b017415e831f205945061cd86b4a27f1fbc3e884eea27b11f4277513b9f1208b289cc4450e0944de02781c5015d44d61cb86b4a267104402a91318df21ed4238512f9f9e0e0a896c04300f544ae31186c8a0071c5c80151298c2217e2860c04f2181449e15f8708a24b02b423b51238b0e07f2890c0132019447e0e48372a23b0c7c15e87230e9644640068268a237010c80651158192011488a5119863e06b40a3436786ce02ba88bc2cb039242d288ac2a100f53d9e0e48f66a2270eac1f551118c2602ba887c0df023940ce0e2804f2065443637e8738a2171484356510988c60fea7b3c2d91ecd441e23183f8a20b1b9407f5103876a44062318f7aa1ff1c8c0a450918dea1c5480a909100a9327e17c83209927324c2d88c9ea10b012c84250fd8e221cdc07e81d721f70c143b18787070543e62b981d8a1ef171c1fd50f582321b7e7bb86dea1e7115c23b42a5854a1ad2878c3b51ef543be01783d8a1db199c35a50eb8976046a874c7052005439e24780fea1cb059408750e3823241d40a450d7a1ae0dca870c021044d437e18e8372a1bb011480650db9ede08ba86cc6e30ec1435e16c86c8a1ab115c1fd50d38d8e0b641bd50d1818e01ea867c45908ed431e0658476a16f032c80650ad81b6068c37d87010e461cf40a381d7063a0dfc1b950a7819601ea84bc3b507b5424607f84c7023141ee356878f070941a61dd83b90cbd06360c6818f0d6941960b2900ca06f0c4c81ac76d0ec1406640d8fd58fc615d27a1c0cf08ed1eae3d5881a80f3010c0c58078812306cc04846d5835e1b52377c6a10ddd3d06339903487eb014c1fa4829889242b2131c05d04c52096222907a9047017c853454d88a61532410c2c1212d207e2259018903b0364834481780b2419240ac6a11e8120360d290c6900b014c85b4803834a0462400c44321211fee35290368ff3012411347f78d423f5227bc6a309ed13ce35184f289df1a8c277414780b6051a132c05d04c9052602d8148829b016c0a6407180b201c20a5c05b02950c263328308860f1994183430b8cca0c2a24bc663092d125633184948927198c24943058cca0c12134c05d04d1106e02f841a8d17198434546bb8d421aea190c6a5064113d635184f489e31a8c27847f18d463d0a193c6a5064d0c96352832486471a94191468f8cc21a3a248c66309211af635086bc84cf017413347ef901a20023f6c80d0fd91f1640687c48ee320343b847e5903a200a3d3c81d0f4d1d6640e87588e5f207439746db900a1b6a38ac8050e291c1640a87048da7205436947a1902a1fc23c8c8150f411e3e3c8878e8eff1e443bf476b8f221daa39ac7910e691f8e3f287e28fa71f943e947c78fca1f1a3dfc7e50f7d1eae3f287aa8e671f9439947eb8ff61fba3d4c7fb0f511e7e3fd879e8dc720a437147db90521faa3c1c7830ff11f663c187da8f6b1e0c3da459f8fb2167a3fac7d90fed1f5e3fa87d68f971fd43e5473d8fea1cf236bc8170dad1ab641286ac9037208c356480390361ab23fec8210d591fa640f86ac8c93200c32446e38ffa19222cfc7e90b3d004637180108dbf1b7c00846db8db6004236bc6d700211b4e3698010a017036c80550638346418a854c457215108f6028823ca077199481d50618d46418235fc6a10d7d3e5e0328f969f0f01947c34f5180a63d42210c067084101fe030807e84830144120423f80a208fa121c051048509de03282769e8f01947a346998cce1a62254c66909510476027811c80ef018403b407d80c201f2257c669095d12ae33484aa894f19a425344ad8cd212b234dc6670d351a76333869c9e77018c79d415d80c605720adc06302b50586031816087ef014c1fb43f980a60fe27d6c6831f593db61de8f6c848b0144122503385b240ca831c05b01b2059c0a350538b4a00c27b2c7670ebb1fec3ae419786920a9a0cac1970d6606523a6c1ad0e36414c0eb471b835a0c3c83147078b0e3d9203cc061018e01e22a0c3b507b102463a7874d100a205c38d8707012204621fdc05307f502462a08090a19b1614865c1bd0ac943261a2833ca0a318443674729a0a21ca23c0c7d90f011e963c187a48e47205439150c781ae045a862c063038642d2861c0e1006143060dc80aea17f00bc1ee50bd841208b285dc0970136159a816d02d04d1)) (q (ReplayFast.packedGroup 6 0x2152453c3d1114d21ae03380650ca617ea141c4e70d3908ae4498283115621ac1c98061002a009c115806f197a3162455cc3911b232c445546498c921efc2484d658a4245b2658c34b051319a48a24283912601840318cb105060a241a58d64851332c4435428391ba15a4455839311ba19cc33086a500c2019442d851b09a6210434688090ec61f9481d8289050631b2455c2fd0cc21a940308063069607ac0cd81950a2214ac07988ab060e1dac9384d658a62498a658c8dd1962224a680c55f0d9d32c6339851f0cc21a942ff87e510121a3426689549917180435e4c578a4e32c21c9c39318ad31ee1838c5b8ed6204c3464c57a4ba224a625c2f7060d0e4e1c988f898730d2c03080631bed30d629386b4984b113438648b58fea40fa459ccb902d230221c9c319130a498445a8393004e09e400a82271166027c013900f04f201946ef8c25049a37ca612c06300ca359404f8027201e0e449158c569167027c013900f00ce018403282491c6a317c12b82531c7638bc31684271c6d0e4e9308319130a009c13c806700c200540328393072217e411586290c1e22cc18f8c25184f178c4c04c2599160a0470a48b384f2009c00a822b013e403c030806311ba22cc1408d011ad122ce6128c31061e30e21c9c8b30d66027c04e8393074632cc1be439384f2018400a80270726309c18f8c7b044e316a613c279002a009c62548b3a4c20c644c28015004e22cc1ce8c271aee30d41168d669aef027c013900f00ca018c6b5824d1aed309e45a8c2698f70a0413d8c7a984f0e4c1ce809f004e403c13c8061002a089c6d388dd184e0c7c65e8c5a9a273dc481d4c2780c201940378c5f184e0c3c63748b3a4c20c644c288b51165315e6898c57108d37964048763207522ce45991a4989730d41138d66916701840328063072e37ec4599267186b0184031828104f630d2459c38b072e369c0a088b31bca312a6fdc38b072e369c13c8015004e089c6b3814118ae22cc6f2c31f1899369e13c8015004e089c04f900f00c2019442388410442359c689831f18b7316c13e8dfa916709e400a8027044e0e5c1c5809f201e493493288d31bca22ca65ec221117132c603380630aa2142a625c0651962312c0b4816b1979312e658806100ca30340b38c4a98af01840328c5702d2369a8d2c06700ca1ad432685fa9bef14bc0f9819a916b0d2c030806303d649140ca819b01e60424288852b115640f43b586a50cc249c2455c6a50cc222d445588b30bfe46926f2c0650442359c689831f1bca09346fd4d139bee344c1878ddea4e317fc356526f88fa124a932c06700c614a4932526d892649ae18392698ed61f02933cc33050a35da6b3c06100ca018c6178d6504fa359a932c4830a19498e0f5819a9ac7018403282ac9a03358c1878d00a4c30274012811c8b7f16fc32f525f80c2018c6aa8caf02da30c292ec34900c20054032802724b708b41564cb180c201940318c331aae05b4658525992da0d7c4695257802a009c1165251862a493c34552398d4a1f92659c06700ca44a2626c06100c631346594cbf8ce64942626d239197e05ac62652558eee1dba6accfa9105932ce6598d58a4a7493c18a523b8ed648ea928c3150d1a493e3768812a49b009400a810ea4970be47e052498a7613c2923c1eb0741491603080630a5e07b40cd489f81f2227a921c16d02ce30fa8d2c4d308fa46943f45241a3a2124291fc6b3074d48f63088632a477204c3454cb3996605b461c523982ce05a46094c5382d6314a91bc2c9245d48d610b82190cbd48ce79884cd0a6e1f3c3ef8576a4630174159903ea45f082411f522da14e0d34806522b819a0e741795229889a0ebc2db83f0a44f16dc1f7522581b6404a911c05f08961c12910c2591ca9487e064829900f548760e0833502b5486e0669219837602ba90bc0cd242b06f4057521388ca0fe2105c2c7052a082c13b521183760b2c1ca8372904f209c403520f9cfa16dc78e520da3fe02bc031833ea417109c2118c14a413412479b5151a2a20faa903d04109e1481621085fc8e070814038870320b9480e0d580db028d48061658372a1cf010487351ff80ca0b440574713881a123c3898054a3fb035c06d8c048e271c4c07f51fb8b02063c0fe50758356051c83a8118a3f3013411651f78566080c13d8264a3eb06fc073811ca3ab11748ea51f383820cd41688372a3e33e7c3c451ef86be3cdc79f8fc4a3db0b2c1be51e9a3d20e9a8f5c4230ae945961a89164a3d3445c2cb51e788f6131424951e58a7a1afc2bb91e38fc620ba8f0c4e70a5e16428efc52d0d69477629684a6a3b703840ad51d98906129a8ebc4e1239147561de83fa87bf199c7a643d587aa006c1ef51d3809a0f7a8e8c7bf1035473e0e58590a39b14ec8e5c5130aed472629484830951471e2a184f6a38b120c25651c386ae0c928e0c7791f3e40f28dfc2711f0546f626491a9092546ee1a386b4a373194435a51b783e60e828dac351067546ce29591aca3631ee429e91af8fbe15d28d6c1570a1146ae29d84f2a3531efc8d3c8110d1946963dd8492a34719b434651a190121a328b4c51f22d1467e2418506a13f0b9c84f519d868a1ad28afc51522bd465630d8619015e465423a8592a337186c05751998c221b228cbd04d070946560f881e3015d) (ReplayFast.packedGroup 6 0x21b617b90fa86b321b4036841106b121b646a886c920712dc68848fb8756454a45dc05300a2228e6f382531c7d21b60368411014e028c0298051124624742b988a31c9639c44368db69147029c0518051009e247c25b8d1d1a4e3424436c55f02564722036c06d10da228c053809508ee014c028804f1a4622ec73648e980a237a41298e4091ab235449184c7129d235626284d1123d228e1ac8fad1192132c451486d90da01b4428869900a2004c010822d11aa39d46f5862d04a6390a46ac0130042214434c822d0492389412688d491bf029c051856491ab004c010862d045a3802428c0a701462142436c06d10da014473d8f2704a20934463cf2b0c5a3aba436c06d00a60144027886d1a4e351c2038359918e3eb41ac48c991aa08e44b9486d80a621b425b8f1500a2014c7388251049a3c843168ea690db01b443688c911be233411c8fad12ad22b646688ad049a0924187830d21f5237e4ae80a50146014418c890906f623341ad8e5e919301b402886810d921a6446486271ced232603686810d321b2412686290d0201b434c86c90c4e3ab2436c06d10da013c0298ed71d9634dc45dc407096e247a451c95704722332436c0a701461a74428c6810ac9075611d8745023507360e68e7f1ce216b474041cd839a3c842d78f22839b16c42db8f2e80db01b434b81d5014e028c02885651ca601b40ea81cd0146029c2b2869700a63b543138ecb0b6e3b6a0e6c06d0bd225f2036c4c309ca01b418c8695025e04c4428886d24ee0732436c05300a216842ec48518b52498c0e6406d89ca130c03688511192237a428c1d500da028c053856509ca130c05291ad10a20dec75b886d114619f41f48934914724c41ad890290db245c1ad898890a3028c0ea80a70aca46b427284c30d3619ac34189391d6e24d442883e9131225cc4a2835f0a3623ec2ba83430fbe0e843dc81eb23ce21b407c88ba90a3028c0ea80a70aca3adc27284c312622474491835f0a3623a42ba83430fbe0e843dc81eb23ce214407c88a2926b028c053856500a225744a78957126a146c2ba87dd1e7a1aec2db85ad1cfd24e605180a70aca02941a8837d250e4a241f4895d1272253a944c989127225ca943c9311272248a8d6c0531d9524e633586551f8a20bc3f185750a22146c289851f127246b442b528586b61fdc940c38324ff1e3c418527b8a56055c0cc52718a620f5a936c05300a210246ddc2511cd934a614a82f299ab0da4497c343074520d629586b48fc301449368e3c87cf09341248df886b308e449741d5a4e2139434084c300a6014434b8319025e04c493f927b039b07344978973128a255c46f851b08f619fc2ba87df0fc21ee43e28491080212f20e6c05300a2013c940891f129e20d449a88cd121222b42f2851b0cfa0bdc6dd8d291ce633542ba81d5039a035c1f387e120261dc41ac8312a5034a0c491891d0a364a042ba528380a601442f283e91ce54a0623d87e10f8a3f74494527fa4fa49dc931c2391193231c46a88cd24c6232293ec05300a249ee30b85daa4ef25cc4a288df122e22ec28d82f70aea1f7c3f087e70ec61f143c78305048e0e0c4ab847b0cfe0c3c25f5271a4e21a0434d85e924ce49e44be823924ee24a293cc0530492382293bc3e9119949d60299273849a3a42938c6810d360144727862d1c7a499c936c2531bc5499e00980210459498e28d847b1fba15d43e187dca4b7029c92cc09508ed493627e8420a34b1ac492d509b8dee1e64202909a9fa306ac0d68fd0a25b3f3c1c2500787560ffc1f54fa7938e13344e94f738a62129a742cf7307f538ee23283fa9c6f16842fe4e2f8b42174a70ac3b7084102de15c80b70e1137ee2808ff09bef3fbc8074df389da05326efc1ab01b6046a6d3c1b3207d36562818f569b130aec11d4d7781d604726b3c1ab01b6059c871475584ca1d543c18606916b22d43034d438306476a689c5a10c7a18ec8ab85f7083209742778fb7064132f602781f9026925ee028823f004e02ba4b8c5190d460bf40a08fa692db13c44b1c7cd02e9229e03788a692ab0d0c35a493f8c2e1a14364493d8cde1a22493c63b0c7a49b247cc52f0b2523760dd91fe91b319b434448aba25a0662453c1791f761252447c35b0709222627191c880ff011c03f48778cca344a433ce490802392a42dc2391ca91dce92e806a87270f24255406b80d623e2115c4231c9101ae1c9806b045621ac141422b845626121f1c35104c31a143b9425f850a31b2035c22b130a2554035834b0726028404e825f0d021a6c130855f0d9207ac31483a684c30d2c03080630a56498a12fc34b0726027c04e837d248d01b6341869a80d723741c980a1013e0274031825f0abe01ac340837d00da362475b835f24b2050443b406d80da258c29e896c80db14dc2a1897a80d70e4c34e84e50726028404e825f0abe018c035885b127e098449e406ba4c20e4c12f83e30d3a130c23d806b00da219a41ec027201d0f8e050809d0abe018c447883d111209860a085371b11097e9328893128617fc35289710a36229a036c9270a46198c35285ff07a24902035c0a10126018402b8029002a01940318f7b08ee0f5c49683d108da36546a18e851df6323c0d580db04be09841f183e500da01ac80348a78cc6474423d84c523ce124445380f907a2))) (q (q (ReplayFast.packedGroup 6 0x7c009810f00a6101c2068ce68ff3496c3fc492380a633cc2008cea8ff3014c01089230ff23c8467e47f9880e014401084051cea341c1248e24825b1fe4096805319b633f475b84111dff09347514eb780a63c8c67e4cdb80a2101c2028cd99cea334e1268eaa825b04b466c87f924ea496c2038cd31dfe093466d4cd38a6a014475b8cd299b304b493a925b0a6a014c0288cd91d6e333a66cc12d0ff249d492d853500a6093475b8cd8a52f1a2c7f18306a4eb1fe40289275251f39441268e94a4eb014c028840724ea392a77fc5351d6d1fe63fc89231dfe1024203862d19fd3bfe491805319e610543168cf69247014c4918cf3082233c2491c407080a33e23fcc12d00423bfc94787f900a2248c1f88407080a3caa491c053124633f2947c053251e14d405380950256164423b5295a52a101c2028ed2a52b3b242088ec6a50f4a1c77e84151e014a1e206840f1e393bfe02986b522a63bfc316908317c210345e45083880210242038f0c9dff37ac738c4050802101c7824deb97be102c5e443f1880e0fc2421c4bb129d0fc620284091e5104b61f8812d1ce2210c2028401080e420c6f58eff080a1004203908310a2102494386b4a51f18b476c528780a200843fc862d250738b41248e7ca107420c785857f1e093bfe9418ed29bd70fc47388843080e01440108deb1c86341c1248e009bd70fc47388843080e0144010824d1a0e21ee1298dea90a3454c5ea484387e204b473880531086214420684111df64a1c763485180a63b24789840b250e3bf23fcc29f0ff1210e738805310860fc40288e6f0042341c1248e1e908704b41f88e711dfe161c027813b082a103409683f11ce23bfc2bf809500a6008c009928f1e022f9c35a83d7245a042464d884310a23ba2421c04f00a635240288e73061e093442182491d5201bc711829f10f521461c5885124ee0c6a949c2491c454a3e1f88021251e341c9455291849a398a947c62d00a601440108e3f1a0e4a361248dfca5170b6c12688baa24309747994eff80a63c6c765840d22423bfa463c8c71e4d4a264139042a50f420c941c12b0b2d49f61a2815aa4f7008c00983d899db02540098ceca4ef1a0434c5273a476312a8a9c023002619a41ed51219d6e420e0118013094a0f5a75bc12b0b213ab628a926e9ce304b41f88e710802102c1e480531d5a160c75b4ead80a604bc7564e71825a0fc40298e710b0604bc2718945123a3af262dcc5b20793cbe0288e199cca092470c4dd19b9e10146e84eb7825e3b2a738c4e31ce13a863168ea09ce325140978ec0825b0fc4797812d00da014c75b812f1ce23b0a75bc0230026420c75b50fb8492382a75bc401080a014c028812f1d033ab44b9ce490c5a3a02096cf2f025a0fc42028409080e44844b990fb1d6d44861f4894e9e5f0fc4797912100a60144097891d1d5a3b0c725862d24e53cbe89080a7012a014c8a98efd08163cba890d12107e1498e31e8306a2a704b4036915312e948964048763189546b61878ee2a2a7133c4a75121814e025423b802300260f5c2518cfd00a60084790cd07124709244914cfd80a601447378cf5882239b2491ce1f082238722edc5db0822104c78e45db9e26105478b43f180a6008c00983f10bb633c41ec892299db48b435a45db825a0fc42ed805300a2333c668c62d049a33622edc05319ea029c0518cf7082a33cc2c1806d12ea17842ed8972998f160c23b43f187e2496c2028cc687e31004203840507e2334467483b319f1334602785830b0e04d21f8ccfd19da0ece01180130763138c1eb43118a063852186c5b705861c243cb83f1001e0ecc1d8902706220c3434486e3100d04b62b4812c92fb1e643cb8f770e12001c08c412d99a225f4097812c8f471e8c3a0497d92fa101c7908cd108da43ee02880211a0e3cae795824904a639d43168e429e5737ac712824d0c5a38024bec06d12fa3c84236805300a23c4c737862d1e4709347524eb7880e3adc7954f2199a204b423680a7012a014c7908f23082a04bc797c4771e253c8e036897d00a604bc78e4f21880e1024668812d08da029c04a812f08ee3ca276dc76306153ade05380a30bb725742b245d78bb6194c2eb4cd188da496c663ccd124ce331a668c05104923342096c46d014e0254096847719c104b675b812d08da029c04a8edb00da25f276cced9082a101c7664ed99d92102476c4eb7809e3adc09d4edb88ee3b4a75bc06d09d2128c75b4ec39d86103c2008ecc9d873ae42048ec29d6f014c236925b1d5b3b1c747c4011d793a061268e8e8fc30f9c3f04e7f80a60144725825124ea18b47664e71894613a2720c0952241356e7208d5b02d6313a720c16d02ce30ea69bc66d0d75262615182f292fb135c265895892bb1a1493e493186ae3f9246ac1ab2449214605280a307160dea1acc8090ec60c12036c06d06b2214434b88d51251237e34b88d580a6008c00984e5126123263dc87df0a3615da428c06d1252235446f885108da253c93e897311924a0a46fc06d1252237c46a49578d021a6a4a2c02300260f6a49cc34724f524d61a482ed074d24c6202840b07b63ae2491c053080a102c673491f8a261bba48ec40508163ae246ac053080a104c790435986b22354036491788f6124246ac05300a2004c0108929080a39bc124822d1c3d) (ReplayFast.packedGroup 6 0x14c627804f1a1a035c0288db7006a02940518095003e05946ad815b063a0cac6e281b105820c3c8a6871f04921e046d4836306fe0bcc13c8295054a36f2195c01f0146056c18e80a5012a014c1c8921d1b7a41e4152c05100a636dc10282bb00b2008c009905d0e9e1b6c1e583d91b9d08de07e805300a209346db40fd80a60144027832b185603f411b81a51a420934697423780a60144632812d017600d40298051009e102c23681d90e761c54152824d1a4208dc73142a580a6013c74d8d2f046f251406b848d01fd03f664380fd08da104c208840b046e30ac152812d017600d4029802300261c0c06b81a5082e0e440ec873b0e2a03fc24683d706363bf446f8f00882f0a9411b80fd08161304096870301ae30ac01a80f3014a014c20b837f0e9a123429880ff033e1c448278717229a0924709474d81fa102c20980530046004c3a683d71e011d3609680fd08160cac152823709821c0c06b81a50176014c01180130c520f5c6f58edd1e061ad4160830f088e14bc370846d106d130602980510046004c5c984c11cc51c0e029804f0046004c5a88d41098349c435a4417817600d402981a520aa075c187873b1dba1c5407f848d128903f611b82db18560a94195812d00a601440278ec71cda351406b80fd082e0dfc1c891ad20a9105e02984171b2e014c260926d1e2d130602880531cda2f7c051801f0c521ad478c852b05863fc418e8702882f013c0298d4524060c7420b423785b630ac152832b025a02ec079805300a2013c0998135131208dc7368d451b2e03f4901831d082e0dfc1c8874d1dc5105e01a804f00a635140288e6d0176029405180950492387417982a1041609e464a8e8700e241dc8568ee281fb069406b80bb006a1c9c3918715202a092407e914d101a0bdc87e4237898620cc09680bb0816104c20b856909c6139c445885710ba21c40d4844508f619c40ec86890e761cdc40390150e0a1f0c260880d046e22ea4c4c833025a02ec62e840b082622ec4c484170ad2222c0d4844521d122ee0298051172622ec7314989803e014c16082bb178648744c486291d112f0e0298bc311763b7262ec01f0146056c18e805300a239b438182c105763b8c90e8e868e07014c0288e6d017600d4009802104923874113827905420a5464a87031d0d30ae195812d00a601440b2816d185639b464a8c7f203e317263fc05300a2319677f8e6c985704b40b2840b082205b415280531c82323459a8c971177248c35a42a5865604b4029809500261acc1528597117630ac0b2816718fe102c632900d1ab531fe0298c9519ce365a615c2a506561acc2cb85930a6a222c1a5834d014a02546154c6580a6008c0098ce70762323245dc32b0d660a942c985350b2e04b407980a30046007c009806902da222c1a381951fe2140c677840b0762014c2138ef89117130c27184e710ae2174438847b107319c425e87c7234d0a96195812d006a0a94034816d111633b4236805100a639b4632824d1d6e0a7c75142a58656321c41c812d01e6014c15281951ab6325420bc46d10c50a9635986b1054a105c89a88ba98cb014c0288e6d18bb092470e483980a60144673883918ca31741268c7e98bb01440298c650d661ac40528095226a0bcc124829f18b9321e09680f3009e04ca41cc12d02da339c44580350146014c00f8ced08da33bc0ad8345065e20e46438e8699df01440298e6d014a02541a6834b049a0bcc7514ced834a02ec0528095221a218c13c834b18570bcc75b8416911704b4029804f1a6a3514615846d1115339e0518095003e004c0c3927d00ed222e0528053009e00840b68863068e0d3413b888b1a56321e13e8281190d0cae19581a5009e014c0d48d47025a03cc92d858302690cae0538095065611da643c6b30d62014c75b8e811bf9262616182bb1d1522ee05280951311105e945805311750cae096832b0e76105c67380bb006a014c028804f190e34845c980d7212233b47374c8781e6013c1248c87026a33b62c48cec990f014c0098021045a2df220bc12d08d203cc0278c8722aa33bc09a84c309c6139c42b885d10e219c42f38689101e1e7c1e88416990f04b405d80350e721bf402986b10d66321c8ac82791cfe3a0475b928b11774a3445d4eb780264382740c0a5012a44d41794c8780a60144632824d04a231fc3168c9a865715a409680bb014a028c04a8053003e07640ee816502da0dfc6738d5b02b633bc1a2832b190e0e041798c7e99df028c0b2801f00a604b46738d5b02ba149c0b68053166a1ad2673c1651c81335e02e82050dad334635b837a999f1c543934ccd8046004c29683d6854b004c01082a5044d04b6096805300a233346688e4b025e333a668ccd7081e3334096805319ce33bc2c48cd119be2edc35a8e81003e004c271810e9d03004c010834d044e49e2668c05319a204bc67b4cd180a604bc6684cef814e4964673ccd70816333409680531d8e04bc6784cd7999a49ec09680531d7204bc6734ccd825a49ec200840519de33340978cef080a100493d805300a23a02666c05119d23334316824d19ad33be204840124f604b40298ec3025e33ba67ec17d201933ce1d9925a99b71dac18549238046004c3fcc4a107ad04b60968023003e004c3fc852f0a5a0f5c66d810f124533ae338868c99b7)) (q (ReplayFast.packedGroup 6 0x34660d690089a2306b48164d0f8d4a3d02451c0bf1145343605f909a816f016405b485b8bc6216a685c0bb03b134260d98f78905302fc41448bb88d222ea679d083250d33be0d78df299db07b48f04ce788a2489a669c1bd23f53346165921a999b036c83a4cbd80764562648c47f238d323e28991aa84c70af4131482581862092646c449104515360da854c990f0afc81548178066205a40ac661102931fe2898f60912b013444a45638386158a63ec1c30e9931961ad87f698c707248694c5d8a36479a629c0cb2459313e0de912298570d0c7c248ad838622b207ec5c301f91b9616886e4912717fc4494c2983863cea5e9c2cf1e8d2f3e02d805d22dd2f0e2338b9385a602ba5a8c1090959262632b833892eb07cc47c49738412403a4acc6770d75253e1648242928b00ac00b822c9247082412045d98cb6176248cd00100a92426887813c91d3032c03e48df840a3622466c049021d152e2a58c531ac1231e29684a8917710141e545db94222af407c89b687e30fc42ed48ad81de37ea451c4110ae611c244ac29520dd222e241850890e3070c8ed41738a3205ca431c37d06f60d0c19f485d8b8e38ea42bc0ef0a0a3fc2381c8a3049a4a322b1c45f0a06158a21bc98d0442264a1d9c52f1e990ec60e2837a873309c4153412d83d60d2c1d040fd8ca6193432c8fef059208fa03bc04700ed028e28e8436812b0bdc7a4404f812a028c07e804f00a2101c69284091a9e10146a5862d049a34c204ac095014603f40278051080a496c69192670492346204ac0a3076203f4096839908020254381804f22a62d3a04ac4090b061634028804f012a0ecc0d48d511a4e18b41268d328767013c02883b2812b10242c6804f00a202541d9cd091a1e18b41268d0a812b100442b8095009e004c91683b31851215e05d86b1006a16242b4804f00a205b488682791d023adc42b824d04a6344242bc401009e0ecc6964399873203f2428c51508fa1242421c7b90fbe15f241bc6bb1e7e1a32419c35b25111fe6374868e8fc3160c8a44781852e0bca3a6c50302b91c0e2c486b48dcb0ca47c3430d834a030480940a78cd2199c27440a58c160e4466840a3814e029407e840101460ec40988051061a33cc6da430d814e029407e84090802028c1d88131061a33cc3168dd28af7162489a430d814a028c67980a701fa100405183b1026209346df40a7814a03f42048401025a028c0538095061a093423b80bb01ae008c00985690b06138c2bd83d7034a035c38190150e7607640b68c910c5a31f22bdc569034a02ec04a80130dca15ec381c4c11d423c42372d1530e050c360d280bb014a03f4200812d0146035c028925b0b06138c18686e509822e6c3818e688dcb15a405d8095002615ee80a873b20ca0762186c0a30b0615a40d2812d01ae03f4028894518c639a40b690030981029607e80a307620c349338409080a01440528e79049238a2052c6970802101405286e50af623a2372c697080210140528249049a37fc2bdc6b5072e0c6a186c0fd0762028c1cc84010262014c0118013061a1fe46e8430d8146248c05183b101fa100420284091e0e1a5c288830d0a6213a2186c0a3076203f4200840508123c1c34b8bcf17a6014473281a50176130c096809500264034647805902da218c438868f10221f8c2ba844f097609341868e9d0c523c221ccc4e3080210144a292671e5d02968a98bd0814704b41d880fd01e60144027840708021014428839901460fc473a8f05199a04d466980a500a21ad4915829f1e55028e09680f3009e028c09a454b82da059c62040a3825a03cc1cc8cbd0b0e15a407e840701ae028c07e8409080a101c0288e7b049a231a051c0a5014601440d9844f0976130448487210fb223342a586b706b60dec4568e5c873304b407e8401006a101c06b83b101e6028c04a8051009e008c009874d073212ec260871912b204d4372831903fa24240b280ff115a12341ed8e66873303f43a68781080e1004428812d080a0ec4079804f00da04d40e5857b0fce1e3c1cc925b1e0a20cc3f086b49067014473a839d19a51f8605180950046004c93881fc8733072c0518095073224640fe834d20b622523c0c975108601b23a6c0a7012a11dc07e8405080e1004782812d01e6029c051874d09763c9c2af91c912891d3609680fd0812101401a840701ae03cc027894f0d1e04d440881cb0fc615ec2be84c10a36147c88287188e07029c04a801308ee48b466686b4876303f420280510762393c12492671c150ec607e840100a601441d889731d850ec61d8862d24ce1f821d8c0a7012a014c01180131db20ec423b44c1836612ec08c40fd80a603f40288e4b00260084124822d1c1103f693d80fc882f093473943639ea617d207ec0fd06c6014c02881311d3e105c1268e6e882f014c028840d25210f2e1e5840b081e3c5a1e5cefb08263c021b1c0530046004c1b1813107b24a1a1b1c62d0262014c011801307b20cae1958411081a3bea195cefd08163c4a152c6590bed08de2078bc881fb04b4029805101fa370c6db82371b820a9419582a106c50cae04a801300f50a9602980511b6e00d462780b3054a0cac37f807104f23adc1b1c2491b510cae1528053009e343406b80511b6e00d438a80ff04a212346ec89450c5a373c2058dd4854b) (q (ReplayFast.packedGroup 6 0x12fe23f84bf09e14ca61a893278cee11fc2a192071f894c966a892c90abd4c8e09f8198a48f0c64923532198ca4c7e7e191e6a63b042427284a8a63719d4377531985a63ee298bd1f1060d4c5611c85b8a5933ee42338d50897f4b2425f531388be157a988c53523163542987c46d15294c363468f3f0d794c2e0558476a6131a143654d2d8cc234b2983cfb309e13e3626891b11f194c1632b925aa6070f4423684d11f9b3f3442853019d120676023819ca5df4bbc28651838262460a97fc2e125094bf604d8564a5f71f9441586baa5f30f447c652f785ee3f028c6c67123194bd629a86cc95cf1484573524989a20f442368491086a1ef63d487bca35304fc0ca516d89aa0f448d48850a1a30f4442850bf9f261a32744c19921a206726ffc019217d2c0630c855e95cf147428b8ae69577147455d463da2fe1dac18286410c7a45b2578c47d24912b0e17b867306252afe170838295732b0c5638ab9157d2b8e28d8dfe95bb14547444ad3a5d20ce2561cadd15862b4a56ecadd15e2133c55d4ad395a6131c5804abf95c6132c55f52b38cda4aca979c45f08c247ea978c6730ce2280273fc5130aea39fc27952ef88be1592695c6611a554bb619d833d00ca4ba2975c06300ca0cf26e3cdc71dde15cc6e54dc78ada15ac6e34dc99b923bb42b78ef2a5d30bfc1808030a5cf1a34339867114793f063328fc0a5cb0da41d0517f902645fa971c0ad0abd4b8607f874703b14b7e1b486cca00314dc8008f30a5bb07bc1d14fa188f2191c7d052db8ce2133c88252d985ea0c12940d2810d794b5e110830492b3150c4ac52d588ca3dea969cf8506b64a027d0cfa10959408610e9020a5a308848f352cf8ce6441293ac6a324e94b363f2878707114b2e96181789193131446452c98f8a1f426decdbd0c6e190463d52c781e64b1627291c8a587199439887351f3e1ab43208306a58311fc27750758a7641d295fc35b0d7d4af62d1865ea5772c3c2898b14a57303243194b518a622d428dac657236936f63308dbca41319849048a60a56f19848b652b5849a393a959c66f0ce22c228bdc66122f54ac632d8338a55f411434652ad8a52120c25391c925570edc954c04b07b14a9e0798c4aa54b01bc8b34dbda20a1fa431e8dbca5473db42eb52a1899e2bfa94fc5250a3a275a94ec4c3253a312a94dc51d25354a7607991c8a53714944e952998a3a2c5a948c52513254a3629484832517013402484aca36b14ec3e8882d191e3f9409f91b48dd31ba4345528786b621b23cdc7f50f3549f680785dc9e97198c7a5527b809a0f6a93cc1ed11f149d623e9224a3430bdc3ff91a0a4e3150c57f526d8a6e2c1a935c1d31df9499e2698a56a4c749ac24b525b86321a6a92cc53d0d753c46263847b1e211b8e17b867d0dc5492e1a88fe0a0d72ae45774e9ba0d618d23e3c7e30f8e1efc33b847b0a7a3a6a920cdc518b948b623d92279e22312a561c4c909aa2b0a912c66324810d661ac8f369e273e7c3dd8f130611486e26a8f36a3f71a0436451ef88d2180431951e785ee0c128f0c47b0925336e66d86aca3a30d0c87651c78992134c57f51bd80de10ea8d7c0d105e546b61a381570a12193c35a51ab83f216428d3c4d3230303e478c517d8a42149428e89be937b13344de512385ee448a8b1c1d320f545661ad907aa2a7134c78cc9271e31452600d900c9dfb0d6c77e43878e6a1e3c0e983451f060ce409f835122ce0e1c03482db05553f8e7f186889d3b03e44938e9ca24708741824e1388aa384a886c7690ed61efc356863f0929370607c8dc0a20b19948b648c98a7a232462e498993121b3287ec47d08f62bf2870c4c913894366336867516350d6617b8358a1a73eec62e50c3a07a0c1c17b8a32a15b05044db509b852e18ca74ece9d0d194246055837aa10715dc7c88688a0ef019c25384a9076e430a83ac53d15f941963bc905d8cda458a824c661144940b61a98dbea057074c804c35b1b7d349e3388d26a00707041bc50018f9e46ba7d8c02b1fe13e8607983069f0f0bdc1844f858cf20d6c35e4f79819e066a7b0d09f0c653d1e352866524953d067a5915e9e771a142ee4f2f85ee43646254f2b9f861af2791c16707093c860df80e702b93c663468d4190121d8c3dc8d409e27191c2494f11a4d2124a784cf311f6a317277fc3590d1d3bf63b28c4a9b6b1a846da4ef98fca1fa44048f9f24c61a2a76dc1d302f13b6607c830a9d87474424a4ea183ca0c641d04ab9899a135c55c4e9d9db6202274dc491097a0ff42ba4e8b8d0244aa744c47d22be3ed42484e819f621a226e9c47b1ba539fe7d987dc9cd3006c1164e418c961ad2709c4610c65374623d8dd09bff134c24b4dfd921204ea6fdc2eb055d209e413868c9be70d5c5444843898a03e40e9884318b9374e07c8dd18ce246f26e7d2251e6d37163e08dc18ed6312a6dfd1971e6d36f67cf8306942f19843318a169b6f3e7c6254db58fca202482148d98d421f9440488d89b533e841854d8981f2125c934830a9ac32b7c2658abc9ab713442628a0c9aa31a043664d4f81c2043a563c4d109a613145634d4b836e07f26a3d0570d7935062498647060d34d6352917c9a5b1a84336916c9a5741243474d27899a45b2453c523114d25b628c896c9a4b19e48f74d238cc24602690c0b52219) (ReplayFast.packedGroup 6 0x36c08c546f9ede341aa36c3b707b151ae06d8148a8d30d2c0cd5467a46a09da188c45f0621519622f8e14a8c713ac0ae546187760f62a2fd2351f2d3f9e2968fe6a8bb0e3435a4d699ade09246b446dd856e1b72a2dc5c30cbd5166956850ca8af12dc26c545580660152a29c52d09c6164409a84a928a3071c6bb53758a5a4dd2a26c0172899513e17e83229867017402d8c32a89b00b41ec4a67805e00b45334d179a3e34fc1258d16a1f30d349b149b3937626d429d89b29b93030c87c4dc79b8e3722a25c211059e403aa24cb1315e6134c58d479b8f36181aa1ec4530c191b7e36f943c8903405436d84812709511e29385510a11511657b84e3162d510e16b8242a88303e42918f18a39714dc8e551a18cca468282ec4cd20b950fe29a9284a87b0c4c18b81b1023150ee22f84209c27384c30985f4a87314643f254378cc214946da5081869242028b3c2fd0a3e459c1a9872d204a0c8aa1acfb709e14fc626493f1234550ce2768d6c9ab319e46ac87f6a86306dc0ad500583764012a17cfef048150b601a80d902ce02ec9dfc149277e0152a15c1b3096a4e12803c44f200d50a622184b7200d509e22483af07d5509606c81a30291086613b82190be9342e2b681a91a15508e0738c7c8e2700d43895421871e1ad2875c1b321d5507e2c190cea83b032c22a900d00361082a0dc6110c61506630885f6911714a444554178a5643b2a0ad03d24d2317297ac35125e9504e2d09184a2a7146c8a951b38cd225527e1cfc3207945ae32b865502ae46cc1a3916aa82314ac0ab83472305503e0ab940d868e0cea8c8c5312321502e2ba846922e941860a09060a81303e4625540785f20c8aa02c2fd0625500e1a58834a80302ec0eb902900a94ffe2008f06a7fb1ddc19052af8a36134c95753fb9f0a4d947c753f99c9612ec72953f785fa0d4c18953f58c224fce1768630a7e320249f7c7b9122d45e61a29178a7db13e42fa53eba30a09c495853e98392318c4aa837ca7cf17449b752338a2648ca9a9c52b26a54c76298931c87330d141cc4cd3818e334a65ec0b51979476629491d8a093199482440958cca0252127c661049d309602f8c249fa3068c7e846d580b61b528a8c1a527093436205803900a9200e68684051eee200c007800322a14f962ba91e31f890b9617582e5015d4f8e28b87e8a797149c9e553e18d021b2416c8d508c4b1a1431286caa7bf11d49e653dda65e09829edc0f920794be629092f8a7b3012c1eb53d78aae164a9eac4e3118d465e8cb868aa33718648cd53d38aaa44aa9e8c39f279f0b3490b53cd86da0dac05751ab89c646aa9e5c5510b254b961a192e4a793074c28f8576a78f14ec3fb4dfb80e637ea9e2c5f717a617729e1c06300ce14327c6c51b1f194f0632a865701e149d628a9274a77f1c9437953bd88fa12529ddc5350b210de60e483789577148455d53b988aa11da9dbc51d1a4d4ed624184871fe14ece0db8ff0a763092472352ed8062054c97653af8a7a40629d6c10903da138c2c88195115a12a2795c3571e5640ea9d5c615271e18ca9d4c6150bed4e9e29a91cf07094e9629a84e30b214e8e3a380fea7430be49c9539f868e0d9a9cec1091111088e111903aa6fb08849be539b84f60e0a8d4c1cb235140062899000a733183c2fb539784f6327a924c5ff0fd13a0e0318065067d37d69c586328f5711b428d9249086a18fc3d5425f9d06097c6fa4fb19f6209da9c3c067270d4e560e4833aa7270d5c19153918aca142a9c5c0ad27154e3e16382cd0bed082e10585f6a71b0b1c13b530b812e4c2a36cc0a90db14e2e04d82f2a6d70264056936aa71307047f85387876e00c246cc66111b14e1606b8118a7070bb415743c3878610823b2c765060906260c486b4942f199450b538185aa08fa0c0c17d030204f246ac4bb11a94dfe1ab8384a6fb2afc8f8903aa6f7054428452538cda494c8d1537986ae28aa9b3c03500a93a5674a82531c190f9e9b383e71bc5096e110825aa6ef17ec30a8276a6eb138c2cb5373808e429a9b8c1c702754d9e1299366a6df0b5c11f530d8cda4c3241bc66d106d4db628e846d0af90c961ab8fc520ae0c929b5c4770c65356e6ad8a130996282a74bce97049a39526a3c3571a8e0c9269ac6651a6928be1ab835b145d4da61ab8320a6cf0f9c71e4a67860641a251dca6706be28ea9b2c77110594d8e29790eca6c309641288e3ca6bf0be417b8a30a63f4c7c7c2535da1da14ac210535b84723e3a9acc6971d7934461028d10a6af01cc0cd486d86a621b26b2c66109923592578c35b15e10d9e29786b486cb0d941b353558a5e3df29a9c1570a194d4604c809706f54d3e0f68596a69b0b2c1bd534b86b60e0a550c47d08f62a829a4c4e70d314d1e2738faca68b04bc2cb534388e6165a903c6770a8611fc90386ba9fd3139c7f44aeb8a2e1484575461b86de186c36553418aaa1b3a8cac5350a5e4654364533b8a422bba967c2f726764b3a693c6611a4d4cfe7cd83a6a677130c99d84a8a67b0d4465f533b81e63f0299cc64709e14cde3da873e904f19b4413505d8d7e41744165335883213ba999c6bf16094cc617b86790fdd2bc628d853b15e241043fb532f8c2e24fc31891170c5d468633991a0a5cf2024973532d8d0617a434d532ba4d21252983d3070ec1))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac4a6883088d728ac9428a648797139c04f862f0c1e184c300853500da15940e484e5098601b455d8ad915aa2b4433a86bb10561ee41e58a951d420d2c55e8ac50bb631721e5c6750d7620ac33a86bb105e3f543dc8675157a2b145228663122e0d6c21686ee813f18bc307910707961024317860f220e0f2c202804f0c5e184c74d86350c1e441c1f8846b013e485c6ed871b1ed23d9c0d081c703863bc46a68d9f0dfe1bec65080470942413c7148249048639e237dc0db017600cc0b486fb00e209e484590548dff0c3ca558e788df7036c37f86fb0e024054391873d201642240a3471b8c5e183c88383f10c2611ac03680970e3511ae317860f220e0f2c204840527fd0f2e317861307e20f2c036846b0e370f5424cc4e10ac9027e00a8029013e0f6a235c4991e2e0f2c317860f1d3618d40e381c9037a070c6a48d9d048639cc2358249009a388a235c0bf03423ba46ec80db00b60b0418789290e361b8464d901508d605a4a484929812e128482792928943420403d449987e218bc74d860f0cce0f2c20984990d6a12844948dba988f13e4a324499809e18bc3098e9b0c6a007490b84131baa0f2c03686b309ce0f5424684a3093215942ae8cf1038e07240e180351a8a3b8c2868d9701ae17c40b38e8701fe447438849299bfe08fa027c04f125101b693b8cb30c2252548fd862f0a6a160c0364c27a3c631fa4a6c78f20b1243e3388d6491eb11ec264849291a7019c0328063067a0d04359865d0a19230e07c8fc0803b01949cc801c91673cdc7d78f328a97152c65b489f8cc24b3200ecc27003921b66618c6490ab028404e806700c64e42427c3431d05007603293990039212e7db84f4803b0074050802907f5211e03380651c6d210632b865b0ba510f6037843c907b147c8b146e79b1616c46b745d98bbe10241e5401d803a2612287c8b31959089e6238d5302d632e200ed4d7260a177c128825904ae143c93b82270039027e050809d24ca13842af401d813e02741b9801d0142024c41e806100c613940978131032a1764427884b108e21b442045d980c2018c6648c4d24be23bc18f889e844f143c2ef927704a2535c00e809d0142024c04f883d260a01840328063025e04c40ca82271f0617646248854844f027c0498015004e089a287c01d013a0284049809f107a4c1400a802706f6143c864822785e6089c6f0450f8a1e536404e80a100ce018c46188e68a1f019c03186e70a1e230e32c94e08dcf4c1400e809d0142024c04f883d04a238e41bd806700ca018c3738d6b1c6a38cc27688f5121e0d4c46946e7a60a007404e80a10126027c41e82511c724984031837b1a0a019c0308057118635cc6b88c311a0635bc2258409016612ec15e86e7284d230e9309305013e02741bd8251003a0284049883d00ce230c72d8d1f1cb213b425d894c9c73027c04e837b00ca018c71c8e5f118635d2982c773013a027c2ef806500c653741b4930510c53786128825904ae37826d7c47f09e13326030806500c635ac62f816902d636bc0958cc8a9c7109c7274c49a4be23bc0b3886f82d6312242ac86f0bca2152480c09f013a01ac1b945d98cae1762473c5650a4e1432461c31f11ce230c1ad8900a9c3019c03285faa9bf05a40ec54dd80ca018ca6d50c980ca018c86454db86860cf240fc81f215633ba717c6850c2e38baa6cc0a1013a159aa6bc5df10d61a6a84dc61121365062a6ac02f005a0c0a95ec6852579534e1a2829905960cfc0e080aea9a309c41a28399299f0ab417dc0c9201903d617d80f5060d53365fa840517cd532e10493e6a9931944358802700ca00540308e83234a01aaa63c5031ec5081e116826f05550806100820706092dd65c0862d16e95316339923b23cd2d861268b60a98708844fb54c182da10daa5fc7930f9142be8579426a97b07cc2c854bb85860ad45d854b9817e34329d4c64d275152de35781e703921642a5ac673232d52be23a94aea9672b445638abca96319a484b54af83ee165aa56c5a10bed4c5633e9314a92b184431794950c6152aea2193d1929e18c2823d04704b54b961b492c91aa23ee41a192e48fb70bdc33e823925ae16e43ed8760a5cb4f4497254a98b4218742fb54a781c231f27e0c5231f8152961a994a38d4a3d3a8a2c669069a45129acd3591e0952862ee8fef202109b61368f82a93f101c70e50ef803243ba9e7c467279d493e1af86730bc639149279042a93b119c22f9156a72b070c9ca54058d0a18742ea4e4584725012701ce45049a09247014e459bde094c72241db8ade076aa4dc0bd05661c2aa4cc02f004e008400c834715a5525e33485290d6952568fd91171f7134de29d8d369f2b19c429b8f94a927138c25752e181ae069497054918e760762a47c5270a5e0572a46c6b30555522e02584a69f47245c23d8fa2a9130d7c17e8320a90f09c419e83390cb603b463e85faa73316849cc54858086429aa41c531095952063079156956f1ac4357819894df05b40b38c3094872adc537835f148551fe33e823927ed51f622b83f89faf3ccc1a98fd6a8f74f343664cc3a4fe223a65dc6630a461f92657c4e10d3123be6578c0a913f227c4774cb7983a32dc0b48cc2995f32bc0b48cbaa8f308845125477940608844f3483d907a02baa3ac03700a951ce0198070a8e3) (ReplayFast.packedGroup 6 0xbb453d43dd965e205c0b283dc94f7199c18d41478046199c3348a7b0c5a17ac0a38249172a173c567cbdf1497100462641478cce29ec2f58023080a051c202840b0cd2109c1ea8bcd1eda2f220a3cb350b9e09245964023828e2c940118147052a292c8c38629167a4e6491b82511659292e5258023028e0a545678b770cd209e4682842f102e059446683dd16852cce5f58bd0964b0a543338a7b273217aa525c147052a19349cc85f7246e18a43158b9504a22fd20a3c023164a1ac417782e705da09e41568b2b00ca01640598033028e015440b86f102ca2ccc5c0862b1496313c5c48b7b170a10ac2298b7f08aa43045a681b30e0a0b141618b7916de06ec02891fe9667008c595842f166d2c9e22282a18ad632820a3c66905b629ec5ba840b1985008e1508b270046051c2058a8f16f5051e0118b2716660a8414c8b7300ba2c9417782e716be05940be818b16a62cfc0a38629230d051e01a80d900a611a4030862f08ca4f3c02a915d218233445c286f103422d345bc84450e2e1c8c382814706ba045a5afc02300a62c9c59982a105322dcc02e8061164a2ddc33482e716762cfc01a8b5f0032461c23293cf27ce45745c28b6f00aa068422282bb1ffd2d7e177900c80472c9c1508b770cd22df4202802307ba2cfc59dc043021d0f7633485da80470a845be82e705de2c945998b2718fe008c5bd83ab00721014221829916e60184328816502fa062c5a98f83167e036402a8d190de62de466b81bb200a2dbc30c90988047101415080610cd2011c59d8b7f07ba456c011816502fa062c9e78b53167e2e1406c803509da06bc9df4b3b808e19a45c14b2785420a643268b2696670a8414c864d017e2c9e5c0862b0bed2c9617382ed164a02ec0598b5f209e2c9a592cb25166629ec31486691676330e1ea8b7a967719346614b33964a2ddc33482791676340c68b8b671666205c0b2816d119a2d0a68bc295159e3416334927a9a0719a45af8b7b1656205c0b2816d167e32e6025810e97070edc1ee4b3b964a0a8459bca4b16f52c9665c82e705da00e46818b2505422e0420580550df22cdc2118b7e966f0a845c0829916ee0b9c3ce87b5104a2e1422f8b370c9a2cec2fb8629170d2cde2758503166e2d4a59dc4211eae00bc1d48b7d273208fc22183ed0b622dba59bc1a30cd20154a1686f10dee2cfc391873d0086043c0b28dc902922e0c06d812316992c9617682e71972340c01c8b770d5e1ac43348d0516722cac2058295159e015437c87b5104a2cec8c3846708462cdc21084eb0a062c940cd81a3285a23345914d0596ee199c13c8d0514f6102c2f58b81052a4e625f5c42b17d53416682842f17013416334881702ca05b4466842f168d340e5af8b6b209e10bc5934cb9949618b4315864d0c9632e42e984571ef63db4017801b045a2dec5bf9187053210ac5954cb98c56193465c8cc9848a17da65cc62b0c9a18b465c8cc3852a17da65ccb8704a22dba5bbc66705da0c6c1738b76996f403c6244cad84ae2db2650c0bf22652dde4a2802b201e2ddc624c249171d2a9e2648ac494f7312453d8a4b17b610245e44a7b954e312453d8669189b0f545e84aa78c9a18ac62684571ef62b3c14a8ca1189219a41ea8aa69943312433483d517b53126176840f189131fe3268c4d853217da624c66706362ef2567c02f00364692553c25716f52a7e1ea8b3294f7102c53d4a8f808e52c253dc66907aa104c5ed4a4b8cd20f52518d01312fa003e00783ea945728ac70782491ca928ae12882571bc526ee7c181c106711e060f38590845f4d8474b409f80da199c04f822f1eaa12820afc1c309f6057a24cc65b0bde218a235c35706b628c2117c09f045e1a64036858309410f2e076815a845f0f2c04f84590a6a013c03686570ca619ac341886b09421b9c88385690b0e160c8b0869f0342071c0e481c30aa612642fb85fb06821804a328421005e00b400d823f026a0c64087816521f208bc6798a95148a2b644a6846b1f0a345c05e882d10621dc43c7838503b21ce43928d69240609349fb4499813e01b425085830d3e194c373847509320e5c3c0494d86b64de2494ca4b14f60d4c54f46fb94fe29441a98aa689331a0c12289290d0608a4122871a8797027c03684990df60f2a24cc4590d3232bc98584988df7027c03684a109c201b404f84a110d6013c32986e722c2154c34186550d6614d433384a71ea617d42fd86010c561bec4aa8f7d21de4dda37dc2450df624a614d871b9bc2380a37dc6b3094e12a402580f30df51bfe2ff82908df7091483786fb0e3624a437f8ab1144627e4110932092531bfc52e471b963a1bfe2f28e028df72a545228ad91f0a20ac3b18c4b14211b9e9c786150c61128622c930b0ac90f2e33386b5292e14b47b5409f87961a7c18c86670df61ad428886351d3618bc30783cb0d32090c3358657013e441c309860105b614d40368c630942149c9b1856703864e5437f846b15b6291c53b89bb159e0d4c0a086e71b251bfe54b8a8f14ca26ac5488141240d128637d83cb0d3219ac32b809f0c5e184c300863505b614d40368565272a128237dc04f0c5e184c74d863507961a6443592170d3e19ac32b8655013e180416d853500da199c35983970b2e4fa47b58565038614342f8834109432a5456c846b8d76)) (q (ReplayFast.packedGroup 6 0x301418e808f01aa00b42768cef0e561e9420d83af25aa305a661cc0b056a303c0888025056232b41608c13003e02bc15d8c0d00563e5c1758372995b302c1608c1305620444656837d0586308c2308c1908ca305c1d78467183e0aec60682c11826023c06a831d066a30142768cef0e5632de3d2841a995b0b0c3118c2298ff1b2432985f4989f06a45ba4c4d86f6182e35b860a970b0b0c25d85b71709312660782d704b230842e4922f10c5300605f8b231a1a30548348055080a104c60b8c210b9e0fda5e3cc130362300c0d38b65824a301a4bec5b707d925ce05d805492330f84300862d0bad0fbe2028451123206cc0d48c03180e25cc2d483ee92e71014228897d07df02fc0938c1d096215ac1f7491988a20afc02e8973123225f62db894f1815246602e82bf08a202fc387879d0e0a1bc4202891892e702fc387879d0e0a1bc420285a9123342344004821857e0992118c97d07d5068611888de822304444b98c1b1042305c055840b178d04464b98c1b022220845b2411192e6306c05f81111816068402d8001000e30140df81c11806304c48c914c8343044460581a117ef094461041a18342308c0888c0b174709345d141a192e6306c05f8821182e044460581a101560b0c38486f51a1a2f1a5f9cc0f16ae30825f7c3fb23aa0ed49058c18904325cc60d8111181606844108c03038a06fc0e381b91826301460f8c070582016c061840516e92fae02a800507d92dfe1fe9112904325cc60d84430222302c0d08821180e030c5f584bb183e07240e18c13180a47f4160830f16fd0fbe7ad83ee97d725cc60d8821180e110c0618802904325cc60d84430222302c0db81bd0376301460f8c13017e12ec4104bcd9ea2305a4b9c11118162f34610824d12e52f36088825118152f1e8788c14978b17c460c49738c5a303a088c0a90486044461080a9201e08246048c1112e617a418d49739822094c607839d072225cc6034bbf8fae1e625a9c451089a2d4a4b9c111184202ec60981a1015225cca258243181230342e785c904a6305c6118c0f08a20af437a9475080a2e0e3168c1a96ff016c3704b6b84b2303a431c2531811168e4b98c08842318ac6074111822208245df41ff81563dea088c0a9201d00861088c0d00ba08246048c03178a0b5425d8c1f039207fc2d48b2316d600842d18c1902221b5e60d80d104a6303a2d1c09b0422084c16a81c90b4600bc36b92bd2176140c43146d789fe4812010cc09180612ec60f81ff004e0084057845908be306c60c8111875e00dc84988290f2a044436b4b6b841230245c18211181a0824604802f004e008471d8c17097612dc60f8c1d08ce3d9c36381c916fe43345b580d2978b08446068209181200bc0138021057e308c5e28f67183e12ec60b85d11c752f1615f8c230566303c5c18b7e9783071408e4bbf84ae30225d9c4b7022e30740d28131180d2e8e3148c0e83ab16a40ea8c1b059e303402e82c9181e0b5c61182b124621c143fa87370c1602b405486b70d72307c2b285690b0e301c1c081dc83ab0b3c606805d0592303c16b8c230562031422388b4801306c418780090e12409c3a1800d04750026003800903a92e2615882c90596302c6098205061e2e1611d87451bbd2e0e2e4825718412dfe0688c1b16fe09246058099170a305c5c1823e970b033460381a500ba034460d80b10136025c2028803097651d460f86f10df21bd438287b5057a0afc6098c230d8e421c2b24b83805e026c1fd4b7f8882110c5bccc1923aa305a5bbc39118c52dd62228f5891cf072436385f111ce159a5b9c62d18412dbe0d382b70e090af602e82bd0e112dae22d86c70b0615925b2c44116a72d4c60b4b5f849a302a5aed1431ea12d661268c0e96af18a46114755857e1d525aacc0d23e630125a9cf6d18312d366018b47966e30425a0c7f50c0d2cfe094840718392cde0928c07034647d460245c5a382501a2dfc5c50b7d2cce55f91f125ad2cbe254919123b52cb6057919b217244aa595c5730ad636b2546cdf31565290e5218a8d06a6298a592ca61156a0d4c5454a7b94d629041af8a6c94d70d6c1ab8a32946b290c1ad8357146926ee79b8a6087bb28fc1af8a6a84c72e045bd842f1655077e1a289ba831714ac9bd41478c1e18ba011c4430ae6100c23840138cce0bb418d866916ee004c0a3818b0532008c32882e705da09e45d1820316820f740b2817d03be3e0c5aa80d906e62ecc131872922310f76009802305de0b9c65b80192019062e0c58b3a828f2d9405d802300260a645d1820304ae2ef4316862917722efc1ee86f128ea3434202814717690f7615f82790e9609920a3ca8f176d004e176801314f62cba009c013085e2c9433483d51769004e0a386b1004608741568b770cd20bbc173827907ba2cb459f810f0026012c59b80b3102e51543788b33243a2d1c3168b4d02d232b25a6c25716b92d1e5b5816916b12cce0598059168e2f145b58b33034e05a45ac85f118fa2fdc5f982c508a61c125a3c0b300b218b43158b470856095c5f78b6d18022f1c22a8169058a069c8508b5d0e0a070c2298bfe968f01645e08bdd16ce069c16281690e0a2d5c22990c517b12cfe0b28817166f2ce4316825716792cb6095944b18910f7601183dd168e18b412b8b4a87bb051c13c83dd164b) (ReplayFast.packedGroup 6 0x21c60182d5182606c40ea4745814a30140738c1709d6140c6468c188ba7119c36390cc8b7f117ca63454988be0fd6281842084d3007c0128111016202fc0578459183503ae01580eb1816404460980eb181609a460780bd010e300c0d9802b0482075480740eb849a303c0738c170a92308c2db83f5010e300c25d80a5180a0b0408880eb00ba02046068009182630441c8833506e50fd60738c17010e300c06a82c705963034609830f07ea43aa075c24d181e03ac05f85bf183515261268c0f010e300c0d980e7182e12ec16080d5059a1524809854d80ba017c5e28c0c81d7021c60182c10366039c60b84bb01aa404a052c54d014a308c0758c0b010e300c0d5805b01ce305c16080d5003e009408882cd0a92174c05780d11836110c60888d50dc2307c1878b771825174e0528c23010e300c0d5805b01ce305c160843f08c2119c22d870f1832307c60d879d075e12ec20283ea8a9b303c0758b5e814b03ac6058087180602942e98c0f017a153418787418fae304a2e9c0a5015a039c60b80eb181616dc0438c030356035408882c705963034609820517120c7c1878b85096e321c2a68c1f183a1d0405f872518361f840a640a581ce305c0758c0b0b6e021c60180d5003e009408880a5016202fc05e85d3015e306c607830f08b211546098c11183e30641c890df103d02960758c0b16b2021c60180eb18161534608830f1826039c60b845103560b0402d903f0fea16dc08880a48a9b039c2a68c168ba7039c60b80871806035400f8025022202c405f80af1836116422a8c1f1a123062075c0eb0b8300ac12040eb8056404407540ef8d8e42ea075cc1301d630842e185c901dd153622880871806016c0d580f181aa0b0437040ef81ce305c6118451010e300c0d5805b05820354016802b04d2303c05e900f289641b40568c0d0e4a0c7c0a684eb240903ae04380e7027e177c07582d70e5503ae9e088410ba6196407840e7810e300c01680e70366440460f40e7810e300c0738745181630441878c1301d615342d482c1005a005c00f802502222c8c3eb824d181e20141c88c1b06f60dcc05f86b70d0a4ba41288c210b82171c32f8c2301de301402d870c8faf0b2c5ac47458a9a00ac2e7823d16d63082305c0871806007c0128111222e03446099099061e302a2a6c02d07ed039e0738463183e021c601843f0366115c60d80bf01aa0b0422e8c1900be1b821fac74511bd09a6164872a81d710fc073c02d1ef5021e04380e718460b3460782d716bd039e1fa808701ce301402d80eb01d20b04591854d181e0b2460582690c16094461087d71eea305a3ebc45120da02fc48c8c1a8c1709a40738c0507ea016c16088e720da304405d8b6484d3039c60280870a9a303c1658c13058e303418f82c91816081416082688a9b0934605802b01d203ac5918259184209042e6945a87eb021c05680e7180a007c01281a3035a301c6098cd105aa2d7c60740878a9a1cac60580eb01d200b459182511842021c1fa8c16810f009400f81110a9a02bc058808718261cac60580e7180a016c16087d7184616dc1268451181e334460381a3182240fc1c887f50c164d423ebc72b181609445d18c208f4b32dc387454d8a9a1cac60580bf0c1b306c1268c0f0b7f09445b9454d968e10fc3958c0b01ce301402d82c1207e1c3c3fa87a50a9a308c2df845d0c1916fe0738c0500b60b0421f872b18161c3c3d2854d1832308c21f805b05821c3c3d2903f0fea16fc2768c1f08c6183660b85b70c0d16fe21f802d002e106c1d683d91829153621f846508ce118460b8c1f0b7e3062043c0e7180a016c16081ad010e15242a6843f08ca119c230870f182e307c60c87a50b7f13b4411454d810e1cac60580eb01d22c8c2a685bf17ed09a680e82688a9b009400f8111015e021c2a480e7180a1cac605802d0a9a18343f98c188c1b00b4043860d1c76305c2a480e7180a016c16081ad0e56302c07480eb004a007c08880af0a9a1c3c3d283af02222c8c20d84eb167e197c2f787d6967f1b042b3460d810e15240738c0500b60b040d6872b181600b4012801f022202bc2a6870f0f4a307c59f8c1909da106c1d7860c967f30143f9c5f10faf3444606454d8a9a307c227860d9c76305a2a6c1111c76305c2218c1b08ea18442b24549803e009408880b1017e02bc22d8c1a810f039c60281ad0e56302c16080d5003e00940888c230c1a02c405f80af1836115c22c8455182e307c60c85b70d7213b42a684b1183a021c3f9943c810f02fc60d8459183e115460c84ed010e1c743eb81490a9207440938c068a9b48a45df854c8c1b308c30680e7180a016c16081ad0e56302c473903f0fea00b459f8c1f16f216dc1fb8c1696f31ae4160943c967f239c0169109182e30443958c0b0b6e039c602805b058206b438486f50f2e2cfc5f548e788a211345bc460d9846039c01688e70d0a18342238451179a306a306c5a9184630140d6805b058240fc38587f50e3a1cf430686b9183e52740d680d5003e009408880af0ace1594275856903ee0534603835703b9239e07580e91646168432f42c1856200ac80782c08e5700ac80742c198160aec60682c11826330c19a8cad0586308c088872b183e1b1c473848b0acd1cae60582bb181a0b0c61185f118320b046098cc3066a))) (q (q (ReplayFast.packedGroup 6 0x438a06ac1eb2101023e1ad8abe810f07242b2405384e217ea01bc3470511008616c9218803f0304078400986960e8a003c0c32271001618d86970269000e001800518160ad4161825117e50016001808f000a304c15b8037181d0016001808f0009000e0018007182e014c04d8009181618342238441184630641de825121ee3082004c0530012302436b8007182e11142238c1f1846174406a400980a602640038c17041208fc2e88b531845001e2218451089e306c611801f183d000e0038003181600160048c0300a602c404c900f04863fec604825304ae303c61080d1019a173c60d8c07182e00844014003800e002460180530162026c1268c0f1822034406683911836301c0d280fd0e0a1c2437887971a1a039c60a800500061b8411c8801010d03f602e805b16a9039e02980b10136343402a8c15080a021e8788c16800f002460180530162026c60981b1010e303c0688c1b01ce302c1878249000e3022073c087181e304c01bcff9181200dc029894f0012300c0688c1b036202c412b823d289630841098c0d0b9a0af437a8c00810f094c126808718120824605408780a60264126900f181500362c285be800f001c38287090dc21bc43a18003001a343402a823b182a10142d48561182d001e02980d11836002460180b100ba001c6068117112a3ddc60a86f71a19002600481110239014e0298b5f010e014c4918862810f021c1679398810f014c12985a280a7303c08a8c21010e014c60585cf129d014e07e8c1b181e021c029811103aa039c2238441184630641668067015d039e607811518422d5c60780e70236303415d80fd183602fc0d0811b181a08146088c0f01ce0454610808d178e0b2c1c8862905e6308c13c875483ab046c60682bb182203f460d80bf181e021c073843f08c6119460f8c2303422cdc0d98c028343017445a411b9822092460480fd183602fc607808700a6044485081d5112a118c22e8465073a0e4460a8c1f1832308c6038c130816017c16181a716e903f608d8c0e810f0454610862d0342044460d82111832021c60680652132302c905889504923022043cc1701ce306c1088c1901fa021c60582bb04622d34414408784ba08440d081151842044404340fd84ba084460c8c171836068408a8c21022209a4605808781fa021c2fe426981ce424c3ca901d022a308410282bb105218a46088c23178e208416590788463110c05f8c110722304c5e3830f057a1d0c46f42118342044403390991816305c1248c0904220bb475b8f9a8423045461086291846306c1248c091646084435a829f045108461248c0903aa30341f78c1f088602fc0738c4711f630520eac2c71a51068660b80e7022a30840d086b303aa18a461182310422302a118c279087e09246048295181a08143aa4211a8963fe415641d5822a039c6108629184618b460d8405017e4e2c21f81d5181608a46048c11073a0e446038c13034e512c60694750dea0af20eac405087e0b0c608839d0722301c60981a71052306422f8c1f104a1ae484a87b283432c8c0ea81a12715075613c811501ce10fc6108b230c52308c35a8297053e303460482030ea9068689a8c10823704545b940e7822a30845c18115184218a4611811b181616dc60b85a923aa039a08dc5a9129d0456128825718163fe460440f185721c22075c443034a100c25b80eb001628c2075c403034a12dc11840e79832108c7fb8c1481ab118c5f740a5a3aa43541e085f4810f0b5c2e4897a80a30ed442e40258352488a00fc01f004a084200fc0510222007c16690b480a3002401380150052019c00e8c191842112460b85c71d0900960288b5e803f303c1268c491815002601680e7182e02946028009087e113c2248c1f07ea3062004c1151846075460580eb183e007c0128009180e4f3c5ac400980120454611854d01d6307c13480f1010e300c16080d5034a404a08ac00901d6307c00f80a5180a045460790c5183603c40ea8c0b0582039c60b85b7080a1e6c673411583aa2d7a004c0f103aa302c0738c17010e300c160811b022a308c2db80090e81046e05680f103aa302c0758c1f01ce305c0438c0301aa020c05f80bd1836303c30582cd058e046c6118c0d0e3e16dc0d0411581e20754605808718060b0406a82d905a6304c60681b1061e42c2078c1d5181603ac60f80e7182e021c6018111096e307407880bf017a09a460d8c0f015a160c30582cd058e157c6118c0d0b6e237c3d1874481e3039c60b8087180612dc60e81d5181603ac60f80a5180a035400f802501e206940d88115180e304c2c285d30b7e308c60c85b7075e17044d18c1b10021e647bb8bb3182117062c28099015a43347b1836b02aa352a078c1d518161cac60987d701e215342e08c2281e3075460580f118221cac60980eb183e0b04088870f0f0608e41268c0f16ee0e446268c2281e3021c60182c101aa03c2395c0871806075460582c101aa0c3c078c0f11846153437040f181e2021c60182c101aa1b842e0c0e7182e075460585b70c0203ac60f80a5180a007c012811100ba017c4bf8c0d1832117c28180af217617cc79d40f183aa302c0758c1f014a30140738c17022202b4078805d00be303460c82d30a06308c2b385f30b6e3cec4bf40f1810e03c460141d58e5617041648c0f017a) (ReplayFast.packedGroup 6 0x3cc2761d1f50265303e60783070c82191c7614faf8c024c7a7cbc531095d3dc681a831699833db4a40450fa9862882113c2270a1d3146628816b02d23302628c00302ce3142617ca1107a22852113c22702da059c6174f69961e14ec58a4c5984f631624d5c9ab02822a4261ec05900be30f27b2c4ff08be0f0a7adc141264d3a9e25b84b51d4d3d667ac84bb096a3b927accee7096e3bca54dc47f15353d3e0f6852f04d13d1636585669e7f111c2384ef98d9a1644010858e9de3014c23091849d6f01141164ead83ee034a750c4750c653a7610282bb04c909be2d3826f0bed3a5e1a28cdb84e20aaa5e1c6650a4603e466d49a980ca2f0a4ccc4b5178d0f2e0e083330795265e4cb899913513a1e9388b169d0b16942d38cee9bcb37943444e8386d20d0c19c4e799e6e3cfc7c24e718a4a26da72fc1010329396e32e93c29c8b433c3194e398d964f3c3664c7180ba0acc384487180ba0164638415f915a21c40af84a89c6f12c425a8d389c6b17fc4fd4e338e521772701c34d13b537ee33a853b1f89200640083849be749a47564de186a644bca3f4ddfa25a51fa6edc61123f537666a6925528fd37563bb87cf0646191c3f8477586a61dd46a64dbb8ce64a5a6dbc6611df129de4a68a769b6b19bc2f1868a9acf14ec3a045398c220d8c84d424f86a60bf43b787871012093a186c35305fa3cdc6df8cbf1012204c0d480d722a21ddc3c790151e66513c1c1873b00ba0acc0b38d6701820c3429c81d892631acc3c3882b070a35bc4984dad86a60bf418387610ed61d8c3b688130f0e093a1bbc6b308ae0dda6cfc385209a410a6a9c25d1aa53676016801b021d364e12e93989b1704942c84d8982824c1c81e49a193421cea6b9d435289d1d060a085190e8126c60269096932f26644cb49a1a02a2f1a4ccc9a1133226c26b8cf8b197126661af89989adf072c9dd4d698d4a0d4c83d4d659262415c9d04d5385b60aa26a6c353289d26861ab8353134135260e9937e9a8b41949d04d299442264c0e98a0691cf239c8d147b386a60bf43d98c649a2f36dc3984d1181f249aa686cfc312612c960b3937e861349a41844a7b94f62c92684c9b714222b5c6018ad082f305e4219857881d303a45e04d0582c2143225ec47f0a8612f2681c35f0d7d33f61af87f699df040c0858030979b068c5e64021819e00823e3c4c70f8d339e0d1942c8baf00e42eb40eb818603aa011c0c30045335e33b925899870d14a434cb786964b72656c05d293532360fc9452990f0d2c6fd4c098d4230224aec95d04c13136291918e989309349104b558a5a2d525c4c64d17112dfe2218b7e98671684a024c23816651520cbc2ed032d30862589006983f059ca124c1d8a52467a60dc0591865058e0df81629833032c8ad4c178d4245623d5c6630f553056331918c8c93198c3244c13868e4bb231ec6650c793046330917e981f198c8864c0d8a463a72421c5231085302e29793ac98131994998495d92ba4cba603c51b260530161a493829807148c8d34c018a5646b25fbc3b5077e12b25c9c5f50bf611945c94bf3818e456a5f7c0c719f908c6281823097d701247ec4bcd816a537a5e3c1ab28e107960f283a4978b09f4a394bbf808e51b25d9c1c123fd1c360da86b90e190cae738832a974724747634b898ca6196c2d14b8585aa090a38fc93f0e3e09822fec81b24ea1f4c2fe84ee840f081c1574b838a7a4f925bcc77106252dde29e8b5e8a03197432a92df0a0230aa5bac67d1c892dce8228cea96d70c6449a4b658a764f923e3c51b0f8d2d7e0e9886c96b319141894b578cee0d5c82c927f1f892d5627084a896a714b42708b4d9aee443c2544b478a5e0d2c8f48212967f138c8c84b3788fa49bc2788b2381e64c8a54bc6611b6928f629794bc94631354868497b86a6513c0b38dbe8043116c01049198a5a46aa473d04d26fd237e94690da91ab15448fd421186920842311c0af0ab2188c63f48b58ab244aa44ac06f0a4a3d1414948638c3a455a420c347282d20a63318abc9047017481748218b1a3d0a10dc2750435207e718831f1c8d2016270869e900711fc212842d09de3ed448b47438e861b32400cfcf06251fd633987f38cc2412a3f0c3690e864b7a3ebc7ed262918e62cc8639191617da3d9cd59105620c43b187770f1e40f49bf8d6727251e8e6f291a28f37133467547959f360022103c20704511d1e82985fa8e8b06940ec45c98b92510a3a1c3a1073e4f3c36547419fca20ac3bb87cf26720c8a0b0c15b02c2070c283472b80d209f412f4729a2863dea38fc2d5223d1c4e063807c8dc3148c6c446d7889e15b425883eb297e136230ad0d70d9918361a9835f152d182e22a84208bfb108c21490188baf1034685902912e5174e6e4874721cd174606c87128b9b066c02181988b830d24a4b45bf808642da2d1d14307ed15365178a3c87eb17fc4fa43ef8bf6118470a43c18d0a1a042f543bd8bd24f721cec4d322f50c3e138834505590b5e3328f4e859f183ca0942c185da18d2144c615222109a61a6819884af173c8ea423b80ce117c90a423183864c4a109c34b236d0846176839e83ab51842fa41b1a7a652bc05741a185163d94182411b8986464208acf7125a10446a258f570bad03f618a84b50fed03c6a4487fb04ca1ca40a440e781b6)) (q (ReplayFast.packedGroup 6 0x19fc11c87610eda45cc1894dd18cce4e7a59bcb990d910e761ce804f15ae24b409683470a5e14840f68ac50992284478c8ceb01e6202449c819906ce1ee43e78acd029e192c8ca8b3691ab414c8c246238a6e2dca1cec9b70a463742096cabd158a188c0968a75073a184446a8ad11422176ca0a412d8c460e7429583df0d0222d47ea806b009e0d2c18c81eb025a0db499f4fd5873a29d4311852b152a1a0433386b522e228441a6835105f22ccc4f64e8381f25052717c7bf11e9342616891708c47188c55e4b499c5e11cc6844623969229d41ce8cb30c46342455c8e829f9723a495c807c9f3b3db42ee4e839966188c0a68ad715a22b14522867105fa3a0c4f685ff276d3a0e659861106920bb48ba93f3261611dc06585df211a0aac344835104ba4ff44044d09809e32cc2a8905127be38ba55bc04f069614ac3088cb30d6a192c32688b522e21b242fa93cd0a060bc40f78ab71fca51a4a42863296932d247418d088c47013c056809b0156188a7cac61120a21b2432a86530a1247cca0c4f61a0a20d446df8a449d0739f41ce4dd195ae2b142ed8dd09d03349c5624b49873a14ac1ea8a75105239f455d8ab909d2184456b8a9515a22b143388b490bfe27b41a686b519d6192c5ea88110d9210b47ea4e7d8c22154484b863d20a21954a0c91f3288d38be0fc93ca9a27489431d92b698ff139c9a74ac7958e2b4263dd4810bd52ff61a9937c97f33db49e24bed8ce22b125f1c04f27a645847b047ef85a208641e1945e873b2af41ce88290fdd2f5e064819a8fdf2d6c2908ad5159a18448fd8b9904ba1fbc33d8ac48fdf18448fd85350d0245c41a88a7508fa05345eb87ef064216643be85f50fa64cd25ebc2f914212e668948f9d28312d6e027893f04c2072430b86850b4252049cc949d1eae0f0c21091ff1e764f14a50801b05de42f4358908f0c651fbe3f7913f0ef21064190893d84ba44a21cec39d127915ee2d09481293a3d5c2bd842090b717aca0d439d959a18441ce86850b4224fca40826128763d5c1b5857b805e49f21cecad715aa178c3088ad7148a19cc55e8b5b0a2e05342bd8ad1073a17fc4f6917508d23e54562457b95aa291455e861116b62b5c2f594ab283618bc11c885b173a15ec73e493d927a2b3221ac46908692b2602786110c5e506c6598c7f0bea445c3299170927b29d44148abd152a2b5c23e85170c222d6c49e8ad5127e52041308ac90a6a10641a885df09de344c740493d8a2e19bc5a485e312792d6e5538ad6927b184423e8517127a20243bb87b90f9e214421484ef0a6a1b243299419224229125a4c14d0fca20245a485df28360b6ca528a4496932a9c3444b218bbe2572564ce2f1eae218a1e1c65507863d94895497d86920e9a354c3451fb105360a686a115b112b613892b100a50eb62648ac8865f1aa43538fc90f1e30420a6c14d0d020cbc84583ad0c22425c5688abd098a2b121d6d087029a1a04197908b1d061844420909723f614d45088ad1157a26dc54a86a90c7e03e47e5414d865e12b455c814d01e62b5c320863718f628420a6c4ad065e422c3518b2107aa053427c84e915722fb45eb83ad0c2252048948bfd220e09142268be31732106c851897c829b12b41978ab9164224fc197908b07aa12b435286a30c221b2463f84e90ca6475427e8b4917ae2fe45fe941917c62d6c2298245075603640d78b9912fa42ac0a64b21895a0cbc55c84ad065e13a45a48b210d6a0cbc84383470bb512b684584ad0c7b149c2a886590ca6141c2f69096895b422c84383298a4e154430886cf2832425c1948e40865f422c2418529065e12b431e83d92116120c294832f095a18f41db861103a918f6845832f2392139456b908b090614a419784ad008e421c946830f2392130c35486a713da2844110863ca0ef3f249e4900586a24012199c04f0d021394294848324ca19a474292ad0cbe0ccc2865053809e414a62bc04f0a52120c2a884e3288e315c60e90770ca6426a197d0b5009e422c9328e850a52120c84390b10a1a0cbc2fd50b1809e421c84592651d0a42c2199c33322e142d6a4b908aa163107c677909b84ea506262bc04f0aa2315c77c9096a1331874a0950978aa21b227e5c4931f964f22849c1fd1bf9188e20e8622a1171a8c5664f9d8b4a50ea741d08706d245c4027908b212615542ab908706d253741a186571d0609cc05781fb1f39424e84590872126195c32986c11856425611885f4a12745dc843508d809e3e6c30883a31e8618ca845d08706d24142844c4cd14e1421e3528a74a0f31544a238781165d1bae375857c9cbf054c72f506fa766067a832c21d0f45406e1a5901a9fab14d47ea50558a6a28f2826ce2b049239ea1c5c38b0d69412e07c9240a08b0ecc03d503f8a52471268dc2491a3532be65784e10caa231a81ac4eb084140be2758148a0530d4c9cd8f32a04f06646298194a03b0d34153501984ba50627acc6a327c534f67ac8d3ca01f13345b94dbb85ee36ea698c4bb1a61401e0d481d8a00b14d48284e119c2238227fdc6830d3938462db8e109ff314b42c74d3b9eb234ea7f2c1ef26ad0cfe13a833e833b012c0ce4fd9a37246fa7e7c65f066e519a3f0c34306d24bac3f04fc3a79a1d0a7e0cb1b0bca2b5a45dc8bb27fe3c5a7dbc5f50bf60b4ca334fb58832) (q (ReplayFast.packedGroup 6 0xf4c1e7859f0021093e09683c115b2093c568905d1589093e1ce824e850f29cc82e8a70849f291409683c102ca2b6453a824f157a2a545638286849f29d4522824f15b10a1e17e8f371a4a39e44738cbf1012204c22987770f1e52249c9905905661b52127c52f157a2a5450881ed049e1ecc26185910a6a34346b29321250a03cc09f82871e9e27b23d9c6731e6e35141ac8c5b1012204c09f80f30eee1e3c7a7902913d9093e0a6824f1a4e130c26485910a6a1eca127c6610a2a1f941274d278ce6053429092b695b304b456c4a4786be3cf481287f70a6a291ca27491f8a76247a5a3c86d0eea29de29a8a47827e222a51ec53b10d9246629484831232138c0af94588dab030436a4a39a8964a8a4d4c1f3001125362908a968c4307cc61c8b471479187e82a92888c2b42b4566460d8c3e188405743c1878228e41e0860d14c90f0653b8353129a291a199cf9d22ad04b609683c11fda0cca29cc2ab1ede3ada199c3c1025a185429c84e50666472230ac3c10a7226a41e0812d09ca14e4340852d1966315a29cc539025a0f043408e451a4e1852722c3c10a723a0230ac6150c2245c41b9809905963912740c6810c2245c485e91fa8fdf18443f791708a7304b429685390cd20e741a786b49a4f156c6a881c1111525c6340861122e247ec0e48611196645c45cc82d117c514e60969145078224b454a8a75136e0ef456a853915a2074c5088ac5148a19ec17c83530472200229cc12d228a26dc1e084e11a4d0cee308917120a2195c329909506750f0656b8539025a0f044b88bf9006e41bc1a18e810cc205344f687e91f3e28447b0d2d114892fe61a18fe692e314e409685c1159a14e41e083692102072c096866912aa14441a18fe715a2188c56249018c221a142d08bf92901216e2f58f8328350f061e08b73025a14e42e082ed16b6216a1e0ca750cc214e4096814d14220f045688901136e147c40c8fb312e22b342418529259e29124b8d06115892406658812c878329d449686610a7204b4334852d158a19c47b089b71efa07e448c84e30a6a155c2aa85510b2e2b3423a8fd9148a11fc855890112e21b2c2cc83c10dcd3d861ce812c8a7314e456b4f498a5a138c9ea865518af1e047a445398a72315c740834516e5098613085ea9d0304b47f385ff1e3227b262bcc570a7204b40a68ad1006e3a044db4c57825a19a429c852d233a24b462b84e3159a34d44db851917da1e042f18ad50d0a3d2630d81b08f03155c3c04d35868e409a29cc5391529188e26686228a73284469a853916e717fc4f645398d5604b48a28539136e2b440e98ac5099a2dcc29a8f608a7304b48a289b70d5629d429684e3158a41e4566814108fe14e4079903d0ec21da47d9873309e235bc0b94539825a138c334852d0d6a4f5425786590a7134d60a68d351e9227b453a82f9025a0e745688ac50f3620243b192d69e9304b40a691451a6b26dc69a8ad11d03147c7404d3594ea0be4330812d029a138c56290790ce22b3428c814108fe34d47a4825d0b325062862c5e315a92dce5688b7315894306308862e92c7258c27a47ef8fde2e6262bc8890216315a5f6c14d17da1fca6b9d1c91599349e09690790a5a29d44968ac5148a2b34693847f06a614640a085351ae53be677c86c8a0f314b42419078a0df149483750bd83924b8c1b9506f8a3a26d27aec0991eb91b46342861d0da138e60a782e4990b08845084c83872a38e2640cc851906109c2118c8099073aec2178c82990b3214768842b1d79240648090b0833b14c48e484a9095e121c24283d9033a011c83750bba7120022813c1090a6207b4271819f0b2e4dcc7cb4e3394ce0f62693c6811df247ea0cec19d07b1302ea6a8728967f196432e8e32873b14c46058b3f0212138c0f68f970b2e164402388ad204d04b61ce812d06d2537469383192171349e6938abc9a030bc485d4cb78c561b3a580c36929ba002465b8b0103c245ac85586ca96030da4a6e8009196e07848558b011a02194c70950bb9f0642ac9a04b0186d22c0496f439d873a2af255dc0c900f90e761ce8a9493531a0430d861119663c648b891fb06e226a21cec39d1a4e1a0455d812d1422053478c917113da0d442ff82e105ad26a62af809b27162cb2027c04f13513f0e0278fc28fc3013c3f04ef9809e3be2742c04f1d092fae0278bea9c73013c71c4cef809e33ba5c9c04f172542e602792e48043013c0104bb3809e2eca5a3c04f168d1d0e02787428e8f013c3a3423b809e08ea1dec04f07791e5602787948363013c0d84289809e0a2280bc04f202d2cb60278b2ca16f013ca6950b5809e51ea569c04f15a50b9602782e4a163013c9e650ab809e466a609c04f1825428e027938686cb013c1b250a1809e4cfa84fc04f25d1237602788dca137013c8505097809e485a847c04f23fd4236027920c99a3013c668508b809e427a843c04f22b93f6602791609347013c4d14f67809e3d9a7eac04f222d3e6e02790c49f07013c7cd40af809e02ba018c04f00613cd60278f34966f18441388b369e3318448c282710cb6194c8948f8304621b22580cb010d95349e1ce8abb157204b40a68ad715a22b1423d8a111a4e17fc4f68271283229142cc91a09ba3108c85f439d825a0e746e88681136e28442738fad148a2b1456a82f72812) (ReplayFast.packedGroup 6 0x1a8497d4ff38bc22bca576c6a10d462bb27e9cfd31fe544be71a84d51459424e04d80ab212544b6a6782a694770f4457a4a2d8bfe27ba494c92914760d5c1ad8a2ca2570fec71d91d5015a0862890d3770be9447635186a51501417e82f8b10a2334bbc28451178d4a2a2a888c3d115dd390e1ea8e42a21b025c1be5109805e4e326fbc2c91bed3ca61248e749c033ca420a8e009e53380420684111e0d3806700840b081e3ca251cc53107a921be307948114724e62113c227049221ba87bc60f066500860108934a1d714b47be4ecfa1d616bc2d88ecea1d7392c2d68e569e1b392c2028e4e9d3f17dc2fc806720a5390e2ec82869c033c342098f04874708f480883a290f721ec124824d1c0121ee43d8e429ccf38942028e1e83f707ec8554021a4ba008267ac40719e91ca673784051ce90e866aa83a08b97172c39448bb9cce10047374003806a00cc00141dd817607722ecc5d911753a3e261840d080e3a7c1298e1697472c145878543163d24765d1891d1d1d438e883921323f5408e0569022a1c32a742648aa4a1bf14944d34b25a7422c9481e4f9189ae4db47c88f38a1b71354a2050d78a422922868d2671491432635287f49c8b08e45864a0d8a3a1fca505ca0b09aa133c5094a0b941a132450542bb9c8a0aea862c3531a9a059ca5a4aa18d0a31fc32f4a9995422a6285fc347073942f600b811ca16f253ca218632a15b253c121944326d53a361268e8c9a2717fc29083d11a253f969db8a209f830fdc1df84a680231a1c00843298c7a0ca27cbc3491fc93cfe5498fc0818b031479f44bd8cee12f25e2c0b31789076e06181da98ff195c7cb4c3d8a5e31fa256c3450959120602d8c3c81fb19dc07e40dd81ba12021f7c3ef0bed0e1e28f83869007145c401449985b21262853c061216d1eae1e887aa8e570b6c3954b6f81822dba003c1a9000d2cbe9da8b2e8dc7199437141db8352076a43bc6a510ed2b4e28f92a4937f4bac56949bd937e134c4de508d87a24be44288afc967f195459f4f978cba3e5ca23427f84fe133c26a8ae495370dc41b7908c95332a6c54c5095821214c4134508b8a4a27720f0c09703c1355609d8d5517813a062928e80a11307e409e50798ce219cc5274d55827a037c09d4ac1a0ea2b02537ca2109a62852337c6730cde2972521d03b23ce28ca51ad08b052a077a477ca35148521be4778a6f10de3552835c5210a2e2ba282ad1c720d5316e3438c5aa05734b4904499d8a4a2672813c5210a4a2702386c4530e19267628e899ca04314944d64fdf8a4a267a580c2ed1601349669282a69fb3148c07c92629f3b0d941d142ab818e0aaa539ca7323913e6640c8f3d18ca0d6c2b6907a9f2f15441e586cc9d870d2c08481eb1d860662740c51713a1344e7408d129e9f1d843b68f8e9d0318fc2484e7986fa0e8a717d3db01f238bc3b44e45899e135456f4dd59a0a279a6e9c1f52141362605492e2907311fc41c4d6f8a5e3e626b3c52d08ce464a6a4c47508e644da4dfd0e1137d35160e9936c9a4f4c2c7ef4d25a1ba0aaa1c8c35107223f4c9864d0d8a6e2c62010d3f30582008410841fd813602ac0fe4d05a346204c3c788090eee0d5c3d1939720b1067e2968669021207b4271839d1f2e165c1a3919d26e6067a65dc5e31619316e2f19448968f178c5584ac796062c4c62e8af295833a1c5854aa78a3a4cea455c5e3163907860f0834b0a5605444554a938bce431210cc2190bf12a4623b8f4301a20e92455c8ab28d129ce24185291a0a03842864a718cb2141a532c09725f926ce33484830cbd26ae9f7882a934b3f5431749758aca070c286492b854e3adc15549198b1218ba473d48b0951237e33685130a7642fa3a0c4830e81188e2898622912b17fc44a48378a3236223d9c5231ba51d0633488de861311ec07c830909251bbe29e84cd106d1b561a293ea8c2b0bdc810459f81e6520a1e9d2d113d90f3e16d934a850f004456b424f86be4f1c29d81411baa20aa0e7d07b1ade1bba008c011148a2b641278287079e073c1e9835f09862b446b38acd1422291c8e48761254d0f4e8448a72839f0f3c00881cf148a2b641278a7506be246456685190c2a2b349938ac4879f00444db4287a3462024403877714ea0d7ca278a470c29093e15d8ad9148a00444db91a310121d8c55e94091421073e008812d0782073c5228ad9079e093c1438a93136e2b440e983d2849f468c413824f1012201c4098777148e1e3ca2789b302822a446a48aca879f291409683c1079e29d454a84c30a5a26dc1e981cb0b2214d40af8741159a120ca2c43d38eea2d1c30a43cfa346209c40488070a6a1ddc1e98a47289e26ac41385350a5a0f3a1e9c52d14ca0f3e80484e3239d0eb6271852d0b21073e0e782bb954e2af213fc3ad1581093e53289a5205629ca0e7c011148a19cc09683c115b2468c40488070eee1db453a82fd0ff6522492983130356081415d91a310261e3c413930d08a620240a68abd136e2a5465d9009070609fc0e7882284270d2c29781f32036084c49a91ed039207044ba94690b9a429a008c24f19620044a598011148a2b6453a91a3100e3cf4089cad11a062b12008c39d148a2b6453a8abd154e493c495835f05fa19cc330814d2346494c40488070eda0c4c5628521046a11ec9f881130ffe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c4f84199833207865138a61238e27f20ccc1e103310a462008e0883a31ad44aa834b0ea906660e881988513364c14841d1a08620243b185ff152e148486b92d1142906660cc89e713de148454b866d0d0e08d48db900316e60a241e8920c8333410c404876301ea409c6a040f593de27844c6940913cd01ae3438f3f256601ac5138a611a0227f2035c19900d618fc95980f523663b0c3aa419983a201ac3348755069614c408481eb033247d409a84c3226a0e420e8c06b0c7e46cc95980f58a2214c42948a9707ea17fc54b904310221f8c403876d1e7a20243e78763131a27dc4f389f913c222446fd853b1a6e08e493982f701ea0b141b08603062e2154266901303a211bc2bc485591be47342128167191d1e5626b8fbe8c7f01ac5fc806b0f2a18fc86f484fa186289a3cac109191918fe03581e18a5a19a44aa839d0ea901ae03581e11156316c8d188090ec6178c4fc8a2325a229720f0c06b256640ac0f04613a2ca4732285c1eb00110a260ab8c01280614d4328928906a250320f0c06b0a161a1c14486130f2a078431f4795954e4484695463f83d600245c285eb0e35184e0358aa705122a5a2ecd33710490786295885503c10a26035850b22720a240f5839085134acc44991390a16078431f868910121d8c1fa82890b27143c5738a56851310b446f41e185e20784a018f8305121934902439186961a1c00483a70bd60e42285d17d0a1622ac62d920b1a59142e959902b22fa482c46c8af7093327744938a2680d71a1c03585eb1e7e52ac6b78b8704922e72035d02700d61a1c79f900323f901ae343850b204e07e41ea8f3f0bd61e5486894ab00d602ac1fc84990bb216245a544998d0e3cfc5b98bec80d717aca5581f9093211d423985890e36164c0358f828b270d0c67f94c90d6912660fc84990b26159c233862e8933246430986351f06018c03594dd093253823cacf3f0bd64344652450b8a160aec34385eb1e7e07841a5924503f2213c3ca854f220e160c85094111c851e561a5852703f249140f086870bd6164c23a8473015e1e547c182d90c61213e1a5852717f61ad2285c6870bd6434415d86870bd63cfc0fc8ca50a16441c2a785530b06390c2938d4f1cb6213a6a7c1f919fe3e0c756450b83f2149c2c984730a1602a41218b4b8e3628ac0979135170e2cf45b694c11695142e2858f8329561c6a285c06300ce142a67fc3431f063e72652cddd1c5a329421b816d02d233fc6d18d4f2506006412050d1957623a431a502ba1a21a2c404876314de4b448a189f695cf479c510463f95ce4acc34488090f72483431f902aa41b1a2440487b9145a21441fa520b945a17fc4fb89e118062632904c0af03ee04d269acd3507390f0e1e185f4965f120c2948b2f2231481620e85f4a3ff147454b4d418bfe2a5a493c0f9124e35043444e7986920bb48f18c05032e09ac8ad8c1917e6025c91e8e78a3fb2a5c13f51ed81f24caca0451bd847208840378c549fc719cc7f192d0933b1a2c404876325a24b5c4ce86410fe5340691d92d0996f0da41a1833a83f734049eb8557196d07a60f481fa95db1ef48de463f8c7e124457643ef84e20fba1e0c54d07820fa447751e98d660aba8f1d4d1008e0c3a837c14d20de34aa8edc1c3015d473e0f381f70511471e11094c4827304f409c81b90239471629291bc8eab410c403866d0d421d543f991b7046a46e62ff89e6846b0d7c11a50dfa272422c54590c914c11d5674090df204e291c7ef4235a086201c3b688090eee205494484530cda493c17e9489062608d42ff8754a36f17fc4f451ad8bbe21ba7e9c2db1fa538169d88e048223183c9cc8111290146ae31886e7235e051a7bcc0731ef1469e6798627065546961e88fa2a287134c4f751298c22450c89451618bd618c25f1c6110d0a168419946c58d8a1b1c5f14b3784e2458459b51a183be0572401c8030ae918961b58624a33f19cc17e92509543026417382d11a49218e342861d233e218a31ec4830c7a2a828cfd1431ef9466e308917120a2194c9f64fc384ba22ca6e9c1d30ee932fe4cf8cbf14651d0e3a1836d116a374c7e15195962a276c0e98ab2842b0904a2582152831464e30891290bea194c684519181a211da4ebc11d0269272e4eb89c3098a272a79acf3527a9463e0a08dd8a2b31874a56893f261209ac8ac471f8e3e30ca684cd09223d0de616c8378a31b19dc33a8b02a30f28ec56b517f951a2c7a88fc611223e45c28bdca6d1506074c4d35163960a2bd462e8b1494d32b243f78a6922c3194ca0c515d80f216fc2cb51598aae0dca8abd3891fe2070c36751518bee17e42d28420a29b5344021830ea23f447c364512f8d8250ec2fa5003a25e2dca1bcd00306f2142220fc031083e1d1a8a1c4f90d9144fe4fa898d20c227c265fca5520c2293a534c611283618bc9c6802f0c151fbe30887ef0d9111ae17e8353197d0f76534846b07b929ce9568a72a27317fc4fe5137815a08fa895d2b71a5a44863518b10a123484ca3e862e8df74754895802f0df53fce51d83d11fe539660dc8b4c86ef0ddc1fc4b79a6e237f2557c1570a56122420f850c950b02b484845ad8b5e16b472c43c78caa194c1e34a69950a2abc1a98a5a8df71694890454d8a9a1bea517c6790d7a2de4416454d8a9a0d7c5178a68a267) (ReplayFast.packedGroup 6 0x41dc57b40f5a0aa41e4353866113a6267c4e389c1257e0bdc23d89dd0ffe184478c8599134e3f0c2fb40538d5617fc00884f11232014c4a685df20f21a1c0f080f5046a098413f42358d0e1a3440487630eee09840e2ca8b12f6213a07ac1e120f229ac15d868d261a204c30086310f1e0f3a029c4f100d61aac11a84990eaa07140298c7f01e9071683c868b10261e3c403876d10121ddc0f081c506a635349fb838502ce36ec4b1c2391445126657b827f093108d62788235129b0d142a742358d56078411a81c5838a28120f0ca0303c228ca48cd079138e27043e3868b10121ee497c89b689e3187c51689e10f6627c2008c06b20f217fc4d68aa5148227ac48c833314da13c4555879b1012201c40887cf1e7a1f8c8308d0315522ad42948f950a6a1e5400844f189e224c62f3801089e3281c53686ab0d1636ec40480f30f9e4f544448479155205042788d0f0a6a0d448288a7a923301ac4d68a9d21c21aac8c08a0691eb1a8488b45e38fea178c35180f323922c422e1c66113a6267c4ee85c31a5923664fb913913ce074c9358b5f201203cc29d84c323920fd242dcdbb1fbe178a30bca9715ee185c513424b83a60bdc33983531002092c3b248559492300c52b47f1944228545018d2914de19cc9578dbf201214d41a89051144d1f1e2f389b68a9f0e6402980131869014e07a94d10cb6006c029430f866629b207ac30f29a246fc8bc839901ea005c0e0815d291e3bc42a7841d14e11e068bc924b07311d5684c91588e1b4e64a258be28da319cc33087e50f0e0d6c7e9934a8c7f03cc9ea463d8a6a0d4436844358c222b243178419086918ee06092e08a13196428446378bfe27da30fc5ff1319185e07c85e39b6e18dc32092968437169c10d41cf8d42073a2e1c6a11f3115ee307857a8b271994797455186ae24c20d8c7810361046e08d8ab8833b0d340ce450b8a32258a1cdc5270b2d0b16162870c872f030c627436d8a4638ba184c5230611074633b8b8281eb0324853407988022f52035c06b071a03d4343807905da4974643850b06da0dac8558b2d27e61a142f5407980d6184403c41999fca286a03cc07900d60e3407a868705e22adc0cc836916b617aa0cccab70696142c36590510676194c8979109173101e6035838d01ea30e4297834b0d0e074403c86b503322404325836d27a6216a1c6c5df05e32b24a0d861105da0ba4178862f202e0db436590510cae192c7cd855b185629a2130c01d0bbe257479f41e984e2330c4c440f580d603d40cb8c050c221a1c0e8944b22ea4fcc06590f303d217aa0fdc6870bd507a62d08f3a83a349740e886190c2e07a484090b108ea17ac16041d1a4ba0bb48ba93f31d4211cc8588260833324048b890510c9615442f58a6881eb06640358cb7253607ec07a867313ce51dc51985ff10ed03d694d81fb01ea4a6c3f9899d03a103d694d81fb236e03d434582f91012203c94b87630f9e1e7c079890125ae27e44fb89f1227e40fc1e48aa3025907ee4f08a03140a17fc86441d18d4a27a20ccc06b0d0e32cc3088fcb00f2066448081d10a5a3f9c8b0839b071a07ea0e8c901204e071481381e1042a07420f0c99f149238bc52741d1a04e07444c689c1138e13247f141d183a238bc4f791bd15e507464f891bd160507164d38a7914fa132449340f5a36e1a2c17c88090ec64b5c07a41998d0e01ac03c86111f9627844c9806f033219a47f381c50c7a2d6a0e2ca030c220854511916104720e5c6304199a5e2286c9488a1509921a2440487b911ea4be42ed40798c2232cc1b49051261215542ab885a80d701e403586870bbe4fcc3078f3e80f307440cc806b00f22c5c94c82ed032e30141cc825d00d22a2c0e289dd19622bdc269868f0a1620241a88777193d07166018af70b822c440a0916f0ef21df440587330fa61a3c34581750c7615b43f8407983a201ac1a482ed032e30147f3839904d62bdc29081f90b26420424c807906fa130c0e2813483a3170c035819703c2074417681eb21020d44168837d102a18049858632866709c4a6891e3229a005c00d903f00a6196c8d091be80a7014c778842083c3170c199904310221f8c40487cf0eee1d8c94d8a97033201ac602819704ba09ac03c81e1218639e42f1903f197e52244d38a8114fa133442a45e383c2178c60189a72912267a2f1ca7929122922199c06b180a49740cb82ed06921a1c0fc908128960d4416888150c0218cc31885bf1a9217ac09a85a10b121ad4325833280f301e488d910d210106660cc8a268b8701ac1768398895b09c425694db0daa118471c4593a6aa14bc1a4901b13520e6415382d120720df48c194b688df34dc8f788de8723180436a43618cd243aa0ccc06b0332177c2f193f30c1e288a18bcc05032e0bb4108893500420f9c06388dd048a170c70941e194ae5224541419983c228840358a03033247fa0f0c06b140606640f086690a5a2554a1b839d132507860358a030332253450a41d18a5e07cc1a48197210224d41a890392306187a0ccc23505da0e64502406b80d646b40358199062e078482188090ec619b435081d10bfe28342c941d186c219a43aa853103a10d864fb904310160d0c33486b50b42520430793990a5210647ab944b13ea46d42ee431783c206645538d41208620444fb89ef13da)) (q (ReplayFast.packedGroup 6 0xd4441886be887b0d34a0b43c3898e0f0a21ac6a1275d0f3e4d58cd6878711ec33d8648872711b47c6436d88e6359c319432f9656389a0aad36f246e18ca080c01702aa040474443298bbe0c564378f3e8497195432c824a820f041c018430f895a3a5a03cc07917c109fe0178e6884c340f4591940681eb03d46094255845201aa125cd09283108d663585b71935066677485b71cc1042ea54944b186503d613a89be80ff19cc30a801181ea4a6c125807f033208d400886a10d462c2c4e88b1103a613341979005201d004683c929b002219843f487fd182a1fcc9db92b71f3e1ea42ef8aef14ae130c62582f701e6042c58b8611086a07841c94235833201fc125907901ea4a6c00882350d4209543d9826104fe0c3c18a84cf02990c562ef8dbd19d603cc404903f0f4e0f2421a430f8d424a6c00888f5162e0ccc0e984cd13fa403c6918a7715a509fe00880f52536092c0cc907900fe08d435082550f66098432086a50d16216c404881101e61d8c3f191c9060a130c56c8d4515060ccc2874261a0aa215457b8aef18223cdc3c788110fc641da12ac01101ea4a6c83c824b00fe066411a8fa7133e170c1ac86a5134e3c6421b42358cc21fa460a93b7256e3e7c577929d14ad066603f806b049603d494d801103321fc45108d290d421a8c8078a27046a287a03fc24b01ea4a6c008866115fe271c5278a1b1806074c56f8c17160e09542ef807f15fa1a8c44f82db283501fe4e3929b002214a424192cf0d4a29f419989f100de4b2c07991c9207e01fc5948131166109564e3907915fe293c6018adf03a64a6c00887f50d16216c351881101e62bf43f191c909864db4837424b80d603d494d8011135a2a945038aab276e13343cd8c030d461a946de8809153a2aa453680f30f4e0ccc81f89eb07924c3c21e421b85fe086a07ac24b04aa01ac07a827f0f66149483c801104c20c3c2ef801d062a39f44ae8ad90bc24b6c3518b0c862b15a4a228af715b222ac2679481255a44aa187c06b0ad21fd442d86a301e60c3c6598e7d15d23d2488e430f8c2e51142f14261a0f21a1c5308e7d14aa1a8c13087f284ff149483c806b00222c1c52782f71cfa184457e81e10d46441497b88c3098603cc4638ade84ab03d4125852500d641e40088a1b144e39f450f86a3256e133c50840f58496149407a80110d42095413f92db05af2a5c2ef86a10da2291213fc6a1152e177c3688a4e84ab1a8454b85df0da2280a125c06b01ea264c4cf89c704963a0412a8e7d21150956740902705ee0d6c44480f31b9e312c41987608497267c17b89c720f215a4008810b13ba092c4d3827f04aa277213fc7f50d460ca44e8424b85ee1984352887706a60b5c48787e525ee00fc83d80c10ede4b8418a410b8cc21a84696835b1066206207ac06b135a281c8108011148203d455a810b13d6095412590c9061d0956343826083c319641e1410b80d6004481080f5156a2a94343827903c209542ef8a41140e26b481089151cfa042c4ae8a9d15322a547f991ec84ab01ac0089021154a26b45038a4105ee19c412587f3252e1a8c07988891551042e29689150c22138c7a48c570216040c74286551d3e17d48ee82752145092e54e90e1124d07864d68a0714da0d3c1b68fe7153903d65528d2d099e2a52029c4cd20590046008806b0bfe1aac02980f503c20ccc30f89e113ee27c446c81d30c46403c1fa82358a6a14a47ca41e180d641e411a85df003a09540f0827f0d1a1f1c1e7849904961e6c58b895d1b6a2c4a24cca4f0f36295a1e7ca1b0f36288213fc8091022204c3b187770fc61e3c24c827f0c76312c1e783531e46353213fc8130f1e20443f184f083c341e435b8a6b03c21a34261827f0eaa0bdc3e3824b10661d843c28c4b111e03cc0b391c915823592419cf3d0eda03f2125c24b15fd1f1e54184cd14f91d5650d905d144109fe527905d14ad078653586b7100e204c0f08f3d0f1e3f144478ac1148e45ea12ac99313a63e9c4cf89c7134e1e6c1ac835310261e3c12a8382846b01ac83c868b100e2044409876d0fc61e3c11a827f093241e434588130f1e20443f188090eee13c46dd863b218a0f3e54183cf14f918ee53d8fc9162d13c650d8a27079e288224cca4f14ae29841e7c4cd20ed09fe5358d9f1a5207148bd4235a0f2264c4cf89a7298a0d4c9fb82470dd103d602980110bfe14b407a833313c2279c4f884e3046a177c5b985e1099e27e46e79481028e03cc9568f53095d08d64498dbb01e622247a483f52272150c41940f5926203d20e2c80910261d8c3bb878f164903d6035907901ea1aac34588090eee1f3c11a827f00d641e434588090eee1d8c29681c509860f3c1a98f331a9a52d412e81cb02ce16444278a7317310f3e53e84cf15b1071683c868b10121ddc3b181c51cfa18441e78d4d12f605046dd8a1e879f1d8c83c86a70cc228145408a7d21860bdc23f80f30ffe4f542cc83c284ff280c5278a61146639f417c8a5508fe050427a8327083224f211ac52d14d6367c94481cb27490786409878f10121ddc3b18a03164a28ca07ac569091a264c4cf861f0f8e0ccc34594c51b76269c409803f06a6467c3c794b50c760e0a029c06b002241e42ff84f100a641543f8868d1012201c40888131e7a1f8c3c780f52882215456f8aef257e) (ReplayFast.packedGroup 6 0x2f8c05b8e4f01622e342138431086610bc7268e49076e15246b682671cae111c15c8c230de21e8438286090c0e06b498d42678f5a02dc72784271c9a10bc72483b70a9235b4a328f65188e024c04d8099062236c484b8e3d17c62e3c2f885ed1c62197c159827d0d820c7c61c8266863f2e3c18e831f1c8e50841bc431180662d9472887ad17c602dc727857312e61bdc39e8bcd1ada316c724842706211d363a68cca98ff316c6304c17885e39225b2c7ad16ca02dc049809b0132172c725814b1b62425c91e90cc8297318405b8e4f17c6072c62780d30e4e1cec16d8c230de210bc724814b06ab2f342138d6d06230c44726414b80b202dc727844301622e342b485711f0213ac21384331c9a140c6b681690346075c0a5870506aa528a5b2c5cb0f5a2f8c0588c0f1c92305c02a803516c9305e05b8e4f0f5a172c7258c0f1c92110c5f180b10de21be43da84710ad2011c0638db1019238f405b8e4f08862f8c4828e47182e31fc5df8e4c98ff10640ea4c178d8e2992482c35107022dbc1d28904981f392c5f180b10072015437c86f50f6a02dc72780c71b62032471e844317c602c421184711c9a15a41188d6d00b6068c00f8c71182d172e3d6809b171e172c6078c6b98c203241174c5b816e10bc72745cb8b96441a3d6c7ad012e026404d80b71c9e394c2b78db1210e31840668c5b1c9a10bc72483b7213a0f9a62dc0b71c9e15bc6d880970132026c8438c33884e31823d6c0b71c9e394c61987ad18c1312662480cd1c7a02dc7278be3085e17c47248e3118b630e661c874e98b70edc8fb909d1bc5314608f8d1c989f2f8c61c4c499cae313c71e80cd1b622f8c05b8e4f18922092627c0b71c9e2f8c0628c498f5e30e637a8c229867394c6198e4d016e393c72984231c92393402f80c71b62032471e80b71c9e2f8c61c83971c6130e602380c920e20f9a619c0b71c9e11145f180b108e2031c6d880b71c9e2f8c0588007019238f415c82b3182f2cc472b47ad888a2f8c058913117c6308a003c7af0f5a1bd4003800100a9305605b94e29823109c7264c0f816e393c605c427180b3db47264be397c6026c60290f11c91301605b840b1c9d2fe62178c6097db108c7264be3816e3c323a6c16502d235b4070874c972731f46b64b318be238c205bc0b71cae034471e862718910cd600781231a3902de0658c61006602c45988b9310ce01545c98e4b08a202dc72980d11c7a0ae40658c6100b2033c6d880b10de20cd438281a31ad92e4e5988e4901962e0c63040b7819e36c40d480cb18c2114c0688e3d1662392405b86f51846219c5c1cf6d089b10ac72643358de61bf43788b311c92034471e82b90196318402c80cf1b6202c42268b6f0e0a391c0d28d1d08563934281942302c605945e283351c611136228844d1c9636547264b3181a238f415c80cb18c200cc02c80cf1b6202c41f98e4b08a22cc4728840712e61bc438281a51a3a033c04b890896630fcc725845101a238f415c80cb18c201640678db101622cc483686fd07ce01341ec8ff504f232f45b2cccb1697128c1ea4b31819e36c40d181a5165b35b4595d1f51a392ca63d688a2964b055c354404fa11e013c7a2459388fa03e42c94b238a5a524a576c65b06760cc4a0c4ae78cc6303a1b2c2ed06920b049f9845b06ca032c66d4ad38a262d92560c5eb05e1247e33c835f123d0e5e1598396914f17fc33287e88f8f199491c458f817643a20b9c58f0a5e05cc00887c70b2905ce2ca81730f8f495c8e741738b1e149c29785110d663fe42ca81cb0f8e461c4ed8a25161e2bd423e80f9092a229c3e089fb0e6a05cc2a78a888f8f163c35985950f8e3a6c31a869f158248aa3e3cad3158a18a42ca88951f5a1f1c57387f38fe621ea573c12507cd1fc63f88d3a95a722547fc83d506552b066b191ce953312c41ff8c210f321f2c26f4a9780ba449a394ccf50e5129de275855c94e351e44fd4a6fa3123132534c53d15891fde33c831326ca1fda506c2e104424a1a4e5c2f704723dc496849bf847226f696882e1208d26ae3088fb8935308e482392d08e8f0d7c5ba420f868609c417681971d2e24ac4a2827f008a083c7c487471de249324cec405000526363328a109313399c208949e92f713947d6495d8f1e1dac3bf8b24882f138c7fc40038006015212cc9bd139509461288259082d094675482511c7d24f64278ea49263017c2248708924f281c11089ea923317a4437490f93de088450a485b90b62b04583430f9c02435467941e9868a0da418781e892074e542b348f58c5228aa46ccc0b1ef5230e87791f8913f026404b8372912b171c909400f8e2e1e4c25d844f001e1302449c03900aa52e405d8db890b72b0482f48559d5e213e7538d33096234ba3f9c7f30e06094c12689028ffb06ec0de8d508fe71c0c25b8d1b1a291fc671b8d3c8f8f253c2e486328f673e0486746d1a896253c154467181324492320cb8528863ee231dd10724261b22148c2911c0d188e29591188c3f392c2278e528c2f51f41fc92131be9185617088948bc72c7c8bf8f5b1511170e29e89c68abf31446af8c51248632d227fd087055d0aae1558d2489e317fc29192f907a22bb2266c4ff0abd10d626585ff08da10d2256c45d172512664ee8a2701f22bda0aac20902a90e1e1389179070e))) (q (q (ReplayFast.packedGroup 6 0x395431680c51c79039e15e808d811a3474073827d9ada03b42b4840d18461bdc39e8bcd023e36c2073c08d1a3a06fc887408d811a12dc5c18e4a811b03b40b2827d0f320234725842b1c9a3d5c27583551ada06ac07343559eae03b45c78183186909f60b280ed0ad23ddc39e8bc70e8a35b40bd8db0811b0eac1ff803d0ad250a461083eb284e393c729808d08a239342c38e571b6234843158e3d04fa2cc218fcb8f0d690c4631683e6857b048c728428598461bdc39e8354800f20940d480c30f5e1ec400386f50e7a308ca3a81dd18c20b7c6f1901f1c79085e000801f056e395c7b38e46829700040a54191a23631820b8d115145503b60c88001042e05c40768d9d024634741428f511c96219c56284bb219e394a142c191000205c488d8e4917f2393a0c8c28502e2392415e8e4f03222fe215ec285057a06460c8819321d90af60b882bd1c910b768798866857b3184000842b261619c480b8e4c850b085c07684e884cf0bdc7a78c4a842f39440768ab902e239247af821703b6393c2118e4d08be432c9b88564842f394c3438e5102e2392410b8db10ada2a647d68e4b07f202ac6fe4217823e347420684b51589076e7af8459228e432c9b8417187aa03b6079848d01da393c10b8e5104ce392c1428d1d082202fc0ed83b505ba042409d8a0f136a072c15e84d90f921f2c38b86f7178e308ca3a8da902e10af625a82bc85bb099c72581db076a03b472782171ca215ac15ed1011ca50a1610b8e5101da393c20882171ca203b472782671c960af4729856b02123db414242bda20647647bf42859c9a394c60e8acb1e4250ca133c2171ca203b47278403158a12c425b8e531a3a071c88740e398461bdc39e80e3096212dc7298d1d023e36c42b98bcd1ada109c2a48e4c81c7308c37b87cb0de21c5c07584d91c9a15cc2b58db11ca6047c2a480e31a39085e25181db9c9203b472780010212052e88d8bf881db03b4724814b1c9a0004084911b036b10ac630414b80024ee2077d4bf09b903b6000804b261619c423b901708b60752075c407018d038e5e38d6c819b101c25b80c7a15e308a062c279050a08a46f140b787e6392a058c0bf171e50848a08e471a3238c483983e6810f049c68e4001810e31840648e3d01de394c0638db1016e393c5f180b11c62000414e83e6816301741cb4001810e31840648e3d01de394c0638db1035202dc727856f088a000432d86570cba02c404c8b8f042e09dc7e783311ada391c02d83810db9021e05b8e4f085e392404380b71c9e026c21380c4818f025c04c809b210e318404380b71c9e10bc2138e49018b38547264087816e393c2758087018a35b40638c6102d6332c066804b182d033600084eb010e03146b680c718c205ac66580e301de222c87240c781de000427580c5111635b40438165018e36c40b38ccb01c62cea062c08702ca02dc72780ef1ca61114000809701da0f2c0ad8e47066e06d471880c518c203240638e3d1b6232b42b783810e7a0772062c001010e05941e58e4701da025c0ad83371c6203bc72981b5016e393c22280b1189e0af2043c0b71c9e03bc72984450162021c63080c51b62033471e814b0ad639440ed81271a3a099ca3580eb1ad9099e01980590e3a1c0438582dd00e103ae0668e3d17c603ac40b41db81de394c0d781b31659052e0628db1010e31840778e53182a312472640c581de394c0d480b71c9e15bc05881d901de394c05b8e4f17c61762043c0b71c9e03bc729844500022f8c06480c71c7a36c404380e91c8e0e040ed89050e6d021e05b8e4f01de394c0638db10ade032471e8be30162026c68e87450e761cdc39f86f5001e1ed444980871c96031472485610b8e395a077c00117c602dc72780b101de36c41bc814b1c92224c01c86f10dee1c8c39e84311ada099c217940103b231842b480c91f0238f427583810292391c06d831e84cf099c630814b1c92303c05b83111c9d10c60a58e49016e10c40008e4f01da31f45f642678296392405b80ef1b62393c04b826717d910c62188d6d02ca052c724800101de36c41bc8be3016e393c0588893007210bc37886f728023184391873d0192076471e856907023e0472384eb01d2052406d8d1c8863052c724800101de36c41bc865b0cae19745f180b71c9e02c404c8b8f112610bc37a8c610192303c0398e3d1f9e36547188e4d088231c21cdc427076e39321bcc1a7034a391c18fc0e91a39099e0b6874c841b339c6b6414b81de36c48818e4b02960324023800107ce083411640ef81de3924049809b0132425c71e8097210e318400086570cba2f8c05b8e4f171e308c378874b084e39341db85491ada099c40b816b1996038c025803117d6085c6f191f71c61099e0008099012609e4142827d1bc638c4106804d213e09da077c09b0132025c8438c7e81d7000432d86570cba02645c7827904fa3f3c718408797c6308c635400196ca39441338c61018e36c405b8e4f019238f404b85cb1c96000472b82b901d6242468e4001816e393c2e58e4b0886099c6308b651ca2031c6d880c91c7a1eb45f1809b063e25cc00083791c8e1b1c077839b010d0de65b78b28863f02dc72785cb1c96110c1338c6116ca39440638db10df21ed4451431188463012133c09301361eb404c83111b62425c71e80590a6a) (ReplayFast.packedGroup 6 0x6440c581b7183236c42eb8e488323043c27e80332392000401d8c611ca2332c0c8900d11d2306486e80171c9200440ad848f138609ce1a290ec83232e3c000803b18c202d4729841902fa36c405d82cc821f2e3c000803b18c202d472984551ca200cc665941d1c2a3d5c210817d1c92392c1d48db1091e0ffc36b40b580ce140c0e18549283a00b400d85a5030e3fc403d91851eaa42ac818403b9ca200cc665800100d200ec0c88db1016a05b418880231ca6043c6b6850303863d4c80b8e49091e09cc68e92e10ad208c2139c5032846058c1a3827322aa2e642b1410f832236c41888e530066332c0b680231ca203640d180e7038e038c38a90e7021e392439c8f530e4a40ba071c73b01c5064672880670066332c0598f6d1c96101c61182d91ada05ac2e88191004603b472442d988320b6472985030e0e106416c8e530a0639447b68e4b080e117c0598e4f00460594a118f631a3a15a419a8e530a0631f4016943a866b110c00790a48623106416cc0b3059b39447268033199600d41668b271c9d08360198ccb037206fc1068db0859b00cc1668f5323920f52166ce510066332c01a8e49081a015437887931842078a142d0af00a909f623b81f38a5a0f520f1cf6d1c95008e7278c171c9e30447b681e31ca2393c05c8033199600ec0348e4b084e393403383b7004636c40f9854928ca35b42758191133907ce7278e4b088639441508e528047109c72680b90ae6008c3d8873d03b22f340d48d6d0a92394a0f1ce4f017200cc665842f1c92078c61186f10df2109c39187b51c9a019c7b68e4b088611c42b481f31ca608c4a328d6d09d6307c0c88db083e7209400780871b61078e7278c0b1e1906b608f88211b6106460198ccb02d6036437886f30e461bf40c88148834f115441041918066332c0b58001035e06b47298e4708be237466881f282f7000487990cf27f1047e08f8e4b0066332c05d817b0de21bdc39e819102ca05b4630941d1832140c4338e53001e2caa0c8c455000211dc2b4858303b206a4729417b817600cc66580351c9601544338409076e395484e8310823f00cc6658d6d01b2059c0d180350176047c39d87390dea1c9402a814901da219a08fc0bb0066332c6b681a302ce1154000907f03b1043e0198ccb02ce043c72840e38002405c22a803319961c9c83180e31c7a426c165881e81c700cc66580d903461c9c0a484eb0002405c0718e57023e052e7ab8e4a823f068c02d8451003d038e16682d91c7a038c723410f8066332c0d18dc91c9e02ec68585d11ca639248818f531c9613ac2038ce681db13ac7a940e7839600cc261813681c7030485940df8066332c0e381bd038634746d88d6d02ce1d1201ecbed1c9d00ce01e80331c92038c06f8e4b08ae3dec06f8e4b006605ec01e80ed077e03968ee8d9c81c7052c72740e18846393a01cc03912e5037e0198e4902f6394401e80ed0ad20ffc06f848d0a5a129c07280e11a3a12dca2b87c90f261c5c0079427178e394c5c98e4c81c303b406f803302f647647248e5107fe00f42b48001023e3c846d88d6d007202ec02a86f70e7a2f340c840df8066392401e8001223631842268001007a446c63080df1c9e0f840bd8e5101da15a40718d1d096e038430f85871b62039ca538d6c81cf26845e640e382f639440198e4907fe00f461186f10f263084729942304f9038601e817b1ca200cc72483ff01da15a425b91130f323ddc3e58bc709be35b400880e11199037e01980e71c9100ce0bd8e51007a03b40198e4b01c6393c60c8c6101be393407584b11ca6161c5bc40df8066392c0bd8e51080e05ec0718e4f007a306463080331c96012c7288c230de21bdc38b873d0f96069c246810f01be038468e8d6d096e2f1a0d3c17b1ca200f4076856928ae136468e84b101be047c7298c7d03c5038e01980e3034d078e6b68bcd1b61038e01e800101c60edc726915b1865038e2468e4b02f6394420181e301c63182019c03307e6393a019c1e318c200cc1da817b1ca203b42b484271c9a019c22e8f571942000422284471ca6395c2a9860d07f505ee0bd8285210a3922142c1e318c20a1422642bd8c5a38f2142cf6d02f5078e000803d223505ee0bd8e4f01ce392425180e71c92069e01e800122b64f641cd8c6082f700f40bd8e49094635c20bdc0ed0b1a36c42c18e530176392c200803900aa0cd437840e7829600f65c780ed007a31840008043208900f607681650ad200f472480e71b62069c727817b0166308c14286f71ca61cf480341a783c635b40738db1007a392407681a7169639420d3c063016605942b4800107e6392c2038c230de61bdc37e873d03b2342c0d38e531c8e11645d98fd503e738c45e28e3c83c7039c6d8803d1c92012c0768569179a1cec37a9015184605ec0f18e51080e150472541e381da128c2c193d91ca6048c1da8d1d1c96036c260417b91f2440c78640e7807a39240b280ed02f6078c0f98d6d18a206ac07385870b1a394c72889990e321c94a3584eb09da3d4c72640e78166016472780e7018a110c2208c051c95039e72786f1084e308c7268f6d1e1903160d587170e461c14805920305620d7418e83731c8d023672b82b91c7900f605980ed011a39440738d1d007a05942b4842f1c9e16346d881a50e8a348439d86f520fa)) (q (ReplayFast.packedGroup 6 0x1c480940259a3a003c72780071b622e3c0c68c18801f000c72680071b620004213842318c239240238bf322962fbc0b2818f1ada02fc0d580331996035c72580071b62000c726800f0e324054392893102920ac42768e53037a421c2338e5705720afc71e82991c61003e23480331996035c0018e4d1c9611240038db100be130472981bd1e1a00d402a80b1018a1bc2003c001000e06a40078e4f008a030c2b78c61004a39248ad816503b21cec01e800f008a31840128e49008e150201ec00f1e1a1bd40078e4f018600cc9b38cca804b000c72680e1001f009400780031c9a00f472480331996010400381a9085631840418e4b017624c437a83d100a9020e0008b8f1ea2006c032d0f3201a314c1b340258066332c01e8e490082001c0018e4d004a35b406c816709da00e603280fe804b02ec01280831a3a00e42c48569001e00cc665803d1c9201040018e4d000e112c0d4853500be163c38481650dea3c8402a850710ce12247a84083804a15a40078033199600f4724804100063934003844b0352017c00080d725c210ac809816518c212ec72591491ea100969858039001e00cc665803d1c9201040018e4d000e112c0d4805f004a020c05d87090dea015483e88671caa115c1fc85e909d1020e72480031c9a00cc000903f02ba005c80681b4804b018c0b2803d00020b7401240399ca2000c726805f007a3924003844b0352003c01c4065999e307a007c03d1c92003c2078070801f00f415880331c92001c0e58001001e392c22b8f51005202bc0418132801f00cc6658041010a015437880031c9a112c1f088fb001e34740328e3d0c563b3c0384083800639340df94330419019600082b705660ae47238e311cae019481940719caa18b4313808c807b072c0198133171e00f46b6807109d63c840b1834714721ad2038c3f31c96020c0388e55007a35b404380031c9a0ebc05d8007089606a402f87a4810f06fc0318001056202bc22d8e5705720af2038c409016d00f605d8033199600d401e80031c9a001c22581a900be13b460f871d0e461c0438587370562075c1bf82df1c7a18b48d7817104f201c46304083807a020c6b68063010e06fc012c0031c9a001c22581a90066332c00080350176015437886f70f261e44012873d0562076405784571c960ebca1385370835021e00380331996347401a80bb00aa1bc400780b68107001c0018e4d0066332c2768ce6807b00cc665816502da30646304039881a02ec7ff8038800f001c0e580330279001e7298007007a3c347298001283d00f67298001283e00cc6658e53006a02ec02a86f10e461c5c37a803d000639340038e4b0892017c0228c61008e021c68e80d7034a045c3828083038607246b68e4706ba418a043ce53007a01146308047000e392c0198ccb006a02ec02a86f10dea071c04181a323ea35b2041c06100063934224805f00021c141588217015e38f42338e57152e487c71840458066332c0b68022807b000401e845908ee39240018e4d0b06038201ece49000600f2003c0031c9a00048818e49000e038201dc9750ab9001e2318cc680073db40018c61008a36c40198ccb02da008c08f803a800701146d880031c92020c72780c3010e117422f8e4b1ca602d41fe81a90ade07640b28006810f078c0418e4f0886000c72483ab010e02e429a80451b62030c0198ccb008210645c68b91297223ec37887930e462dfc33d80bd0ad215c41188d6d00b603640d18167103a052483186d3258211fc17c859d1f4902f60418e4f00063924a5c86f70e7a110c05c80451b62030c03380331996000406f80af056202f46b685030a92159c016801b078a42ac8ab918500f502f602d81a302ce163a05cc0451b62020c72780c30006392472981a90ade02d40ec81650816001a05ac0031c921cec37a94b8810f000c72483fd03c5011601d81a71c9e078c01d8087088600ec02280031c9252e437887170dea02fc00084c11ca61614118823b1ada0ac402d81ab0e1101160198ccb01ae021a006c4c109761c843ce9112800700ec0198ccb008a31847b68e4b0106393c01180b902da05ac6d88d6d1e1a000c37881271a3a003c0068e52810700ec7b68455035901160238001201a452c1db914507ad00ee0228e53007631847288419171e0b3408780bd0176393c71e8db11eda44547258407031a12c40198ccb18320044724848f01de3082022c45f0066332c05a8d6d01b200ec6308e510002052c724804500fa01ec0b2801b21ce17442108711010613ac87f40458066332c0a58e490082117c05a8d6d01b2016c01d8c611ca2000413c80e3003601142108de309d610346738db104760ac41358e31040609943a786db0756078a071c14b1c9200ec6308001201a05940718db1031e0602071c0331996394405a8d6d01b2439c38a81a30ba6393c07181c701cd06061a6831e829700ec6308001171e452c6238f4d22b502d601d8c610002062c72980b502ca453c63e40b5816a393c728818b1ca6117c2818e151c9200cc66581811a3a035c87387110f2650a40a541818316394c01d8c610302508a0c5c419016a393c087c0bf059902d601d8c61083200045c780b51ca6043c27e818b02ca23a416680bd017638f46d891410546162c6a5418b821e14145c780010076318405a8e531ca2) (q (ReplayFast.packedGroup 6 0x8a47fd81f9162608840898e0d09962c0a16bc3d5069243b4160d44d094a04e2151cb0914c62be44ef8adb08f6148c263922685333fec51141f983f22de40fc869f0b221654316923e850f0a1c7fd8a2305820a1c7fd8f5f05320a84166429985820a647fd828715e50a6615182c105320a1c7fd80f9054226e40dc8116859b277c07c8af8822f045c4ea4299850e03cc7fd82cd05322b82166cffb050e287407c82a113910b060798298850f3fec34f82870b920af61228241003200ac74f4287807a0a1a15bcb85129e0e7a158cffb04720004491894f1d290a8e079908885430d2c0f583a0850f280c079828705331a7432a84ab289a04e2143ca49149e0a1c08980f9133e18840dc8a56850f3d7c5304285940603e44cf426b960a178c5874259844227c211ac11309ae08d211dc4cf160d08d69508112846740f4541422b8b8e085e88091fa8427438c48e420d85ee4c841ad9285048e1fda101d03b1505078e17b9037189505e628f87c10f7e1ee439a881b0fbe05e20edc3470a62055c3549300838f071c09a41d98d46164a0e1cdf3189506fe3278b3e837b248c36841b987a20e4a0dac5ff238906b607189708083033c02041a78a2a44f20d1c5152779065e0d5946a83231354689418f8aae1b120c0c52323d905f607c847d028220dc97a85c482f7139c5bc8590829b189c3d986c8822705f40bd8113105205340c0876b16e61ab20c0ca11148a05f41e9417b8226148455e411395b2060454a8a4506b619e40be8113136e39c40c78ad7032205ec568419196e614b4270898d039d063e0898e7102fa2dcc56c818105ae2a52089c113006e29d20c0c11314ea0d0c7f3817d13da28445b9898d029a2b4428e86ad0ed63d820bec11314ea24b40be8a9503022b5c0c5c20f23a106060be8a95022629d449682ed068a09c40c082ff12550606167868722f217ac1b2417d9422044c53a8a4515b20d6c17b82cf15aa4d6c3b8817d0f123f820bec271068a0e64495821d1f5e09ba089ca11148a2b641af8113152a05f43b0903b043a06043b78777193e09740cb818e830305f43b0903b043a044c54a8ad906be19e40c082f9062608cc110874713da2b5417685e90e3505f60898a9515b205f40c0831d025a3cf45628d0315a20c64109411382fa06040898ad902fa0c7441588310ec61ddc3c78a431e66416410e90290315044e56c8c650a6a33b4089417d948a2b640c88a95136e2574418818118ca14d40d187751dfa0504079817d0bb5068e0e581d315a2139c2c88fad0a4e2b548c78acc832306040c8903b0ec21db40c08ad9148a1d1c48c8ad48323063c10e82ed032e512c18c83e6831f32144f6418b84ba0b6c80e89ec83030c74143417d89ca35ca0bdca6916bd05c61238f8e82c7296458c835b155905769f982c108b64974338930b1e864204308836506f9052e6f28a828293050442591c2827b183c2d085e92355047e18d803c82370d7c993411781f22bba08ac21d0021043e670869719f103be4d9944d21de0c0a075c2351951039e5f3840117b5038e5a48e7c81c342ac46a40df9f6a17d2066ca672551031e30c90ab0ab642d2062c0f915cd030e1e88ac4817f1b34074865e817b0bdc1e140b987a21b8205bc3e9098e469205ad1af0c5d02ce7b68c80816319d4940408d8a4a4922043d38b1c2502161248e10810727f41108a2680e3194419686b480cb10dc28781d3124d01560ab852b233a45ac3288013116a3004a078a9b18c63de43194045a2a22a1436a403d8472000201ad38b0db2426a019c0f913a500961268e98804752ac6f7400f8cca0452006c52b1649001e1de8640800714bc00840018046393c006800f1ef6006c0038e49000639340008b8f08560194630402380063934003822a801f001c724800d0006393422b80e0800f00cc6658035001a0ed41f98f7b1c9e10fc2318e53000e0a847284007801a0ed47bd92d51fee001c6d88127001a118c72983f31c9e02fc72b843f0b52000c726805f1a3a06cc011800f1c7a0ae41628c251c8e1adc1f3902320720134372913a804702fc72b80031c9a017c71882bf1682369a007ce57001a118c72980bf0b52001c6d880031c9a017c00782c51c8d003e1ca893f150900360038db1001a392c20380231ca10036006800f0006393472580071b622e3c063818d18c100360078e4b000639340198ccb001a393c7868035017e0a12006c00f000e36c400680031c9a392c0198ccb0002049c72880eb080e3184a138c190f3239243e5848f09ba4374008400f800e36c400681b91c9600cc00780251ca212c47298045007a393c383914723923d7c12c80071b6206e40198ccb000204748fa80171ada05ac8068c60807b001c6d8800f0079011672580251ca212c4729800f000e36c42c38e4f000e36c401ec0031c9a108c724842717e63182012c0071b62008e093800c801f001c6d8800d024e392c72884b11ca6001c6d881ed000e36c400681b91aee39440b280071b62046c7af81db0aba008c311817d18c100360198ccb1a3a035c0018e4d1c9611240038db10002003c72780251c92219c00680411ca5009668e800f1c9e392c012803d18c101062c390ce807b000c726803d019a394201ec0b30066332c06b80031c9a11240038db100be00042c690cf02f6394c06381b30812) (ReplayFast.packedGroup 6 0x1746398481055635447dc88ad0bde3eda155c05900be0174639848105a207060e08372836b056c45f4055887a015402d805f11ee259445b8bcf0efa45143e9915f1281015602a81b4853b46fc1388301067a0dc40704055869a015459b41b5869a4514a0b898712de06d448941d7979e22fa0dcc8e5179e22820dac05b11b62504578896481ab43e406a415d98d2329c2db8c9881ab002c45b9363068e0e74676853501aa0e3c47b40d580b6017c02e88811106221443f887d179e19fc3be83250fa622648af80e3110d030e43e86790649022e47288c125fe23fa005c00b13060226273818a81033d2c8af407da2be1f34626400b80b6017c02c807d12de030c4b4815d128e457c3e887d51f3e1cd40da88fd00160da445e88e1189a21cc96880d5112d002e03e896f0186262c4ad896f00fa030c0dc805f00b625a40ae894722be1f3c3ef87d50e6a1f443e287bb08fa144c1bf80810016022c0448059098a481c33b8f09122e39fc8e584bd097e0ff445e8c4d03ae1cec3cb901507da20342d98c08836b017c02d807d12de030c4b4815d128e457c3ea877f036906e603e896f018625a429b895a836b2f3c45e415d80fa25bc061896900b6017c02c8cb110e60574285847f12b505764b7807d018625a402f81cb02ba3cc44ad415d80fa25bc061815d131622f43e887d51f3e1dfc5e788fd06d223849689081112d057603e896f018622f44b4805b00be323c29d87d10faa1f4c7cf877f105e2f3c47e88e10cf24f1c35d83510c021b54968889681471ef4051415ba3822f3a061c18b00ae0c6427280c31162252c490893b02b642e44798bcf0ef21eec97c415b8316139449d8921129606e44b540c383161394261805b00be22dc0ad893701862b720adc0570632062c27280eb0faa1dfc5e788f721720d0c3e787df154e130c02d815b1292184c993415b8a6e11fc02b83190316139407587d50efe2f3c47b90b906861cd43e887c5154e130c02d8059189a4cb44bf8fdd10a624cc994924681d7016c02f915f1e6224da03ec05b00b206d44c18667031601f451084e512a22494577940310ca31347dd92f880fb01f433380eb23a2500c0ad887510be06e4429415b8a5614a442c40eb8686525c07589410a3e062c261805b00b203e462687310f76125c62e80c281d722fc45488af0372229203ec6672806056c0ae829d265a1a6c03e897f0df6194c3738243055610744bf805b00b2017407582b11862317c81c85f1152218ba14ec6672806062c02d805900ba1a5443794ab12fe1bec86882ab01d60ac46188c5f0a0a0a72075c97f0556016402e8c770be203aa158c0590b5e16c464e85f110e10aae02f80591926319a0aec15b0cce062c34b86912806016c02c807d02ba0a7461b848b0cb240e428294310bea18a41d2429da8ce0ba433882b082bb016402e8c6c80fb1c4c55d835d00f9056e333940303160d24176815d0d2e17a449a8211055606ec12283e700b601644a2829d02b630da0dac05b00b20df416f88bd064e23f45e7877b0efa1ea43998ab710e6147c6268177128e03cc81f81b50cd214a47be8896836b0f2402f81b4864f0d0c1b4850112b60c9c439815726a645ac19e85f10d950c9e45e805b00b2525c4a380f921a6313216fc6670d020b7ca01883f06f221e444d832707262272193c51f00b6016402e82fd064e1df4399817503962daa1bcc667280620fc340805f1fd622bc45484f111490b7e1c08379072a147c1ca8397071e1a047f5805b00b223b407c8c4d1f760b7a1cbc68107250e56340838f10920e4e18c87e0871f2f3c17c87791f3e4b5a1c0c6810cce015ca018381071e20ea1c0cfed0a3e016c02c839302ee0e0439843938d02015c07c8883071f0c641a4874287031eec7cf818b0986312c18386470926232a16fc68106321f8447588ed05be23c21bec05b00b225dc510837910ca0df444683490a4a525c57780f9189a254449287310f760b7a1beca2106f221940c584c304423fb402d8059154e2bbc07c8c4d1e261cc21bcc66728050d96486891b01c624421b1c53d0f29076e0ed903e86bb3ff41d24233846628821aac3b525510cd629292f6863714c433485c105da255418d432f8a720a9a18fc98904921ca2155c2ed055624d218dd3b321750c4e1ad8dc68623297c58a8b0f163e247c544426d8062427c13642d3a51608b2158c2d30c6508261048eb6854315b4197428784b2286a0fcc3f11fee38020c5c3190315079642e90d522e9062e0c58a1b05421a7c0c582870d3a194c7fd81f9144214f40f28a03022608e41f484cb1cde441c73d42a183163d7c51341e58b9233220c5c69d05423d7c435818b0452044c0fc828703ca143ca3b82210562132c4f841e5822607e40f282871ff63d7c18882b1081a381a188c113149e298452b83e90a7a132c70f91071c55062e1a48211126a062c0dd8aa106f9079634e8f5f0d3e513409c82a1197212940fc81131ff63fdc329866712aa43b418892950c5a189c0f28b2f06c50c461c78d5486070d2c92342df898e478216ec8bb081a101c73142d785ae3c7c2008f0e85af10342038f0285330fdc1fc802f226d0a1e7fd8a5d05320b5c0fc82870d3a3fec7af8b1316062c7429e82dd1dae3dac8ec8dc5158d0b765818b1305b3132c08942d79ff60b5c4fc829905ae))))) (q (q (q (ReplayFast.packedGroup 6 0x21344508c4d120d035602a886900b6017c06a8137a2be13d423f893681ab25043ea877f008a028c02d805900ba313444d8f33166e2272022c0a300aa016c02f8059008a25ac43a80d51292457c3ea87350555035606a804512f2015443a80a312d6146402d805f00b2257c23f84f50a161f540e5873502ee030e079808a808b028c4b2804512a6002c489805b00be32443e9882f0a8611fc28c805d02923194993920706a2180436a88c0808b030c3e980448187028c02a813710c1011602a884500162134051877d105e030c7c282710c02011209bc05b00be324442f40d58146015400580d5109a21d443081371089035600580a300b6017c02c80d512d6246c0e9850b08fe257a06ac05b00be06248b4872d1f66323c4b280a381aa028c45f80a3036a260c02a800b01c620fc44e88a114420d148b481d3292e1ccc454878d231609da051c1b50016016c02c80a3038205444728345292e241c62680f91a2d05460518183130605440e081b50cce002c02d805f22d2074c39887350e663e7c3f3878d1896479ca048389070a03cc10e82db06a2354429a93c9098647244768345233a0abc27d84f919a635720c1c98302a2038c0e080a300b601640eb87690e66313457792c70305075e0718c4b28124b1c57741518382028c06a89830016246c0eb815112f1075e8b487311f3e312ca0480f3258a25220e0c0d5038206d447f83450016246c051815112f245a4a4b873112921eec07c8c5d12bd05460da80d511fe0d140a889828383038c46b8983036a199c0e08529233a23020e0c0a300162314465916901f21cc43dd8c5d119d028e0da805510920d14a4b805501aa21d4071886500be016442c885f10a64be41e8846d014506d60c380d5130608640e081d712f2475c07981b483af038c51092c702b5070610c805b00b2075c0718a2103822bba0ebc0d500b601644a481d70efa1ccc155cc4d117d075e06a81d68433035410c805b00b245a48b3872d204a2f3c44d4277a2d21cd43f38d510a6a22bc26293c8843313ac4c180550016016c02c8365109a147c4508bcf0efa1ccc6268177258e241a0e0ca6f179d035606a81898016244a06ac0d51306016c02e818722d21cb479e9025238623dc333919d059e25fc33a81890cb646143008f8511b5062613891bf22f213f41a88c8b0bf1061e02a886881ab260c33380550016016c02c80d5109a2444293919d11ca22845e7877d0e66313448391d701e6060e292817681ab260c06a834512de054629390ec81ab23dc02d805d23861df439988b700aa21a402d8059189a260c02a896f1282139c53940c380aa002c02d805d1092470c426408b8a5a4dd42718b2327aa30647a9859118521202043ce031fcd020628b84f480ab260c005805f01aa015404380c30102258444385ff006e24ec3d589208103021c02a805b00be1a8c0458513006e0204332818310fa054446540818d46016c02f8879115217fc0404183810e01540458513006e1a8c0c188830bfe003a0c1c6650116144c351805b00be457c3e9881b0bfe2242045c05b00be223446b8a21006e022c57741518bfe3d0209ec2f7166504de1ad805b00be323c82093c681872104043408ba2be1f447cf92d0810f021c0e0805b00be01641ba808b026e23fc460835b018504de0e0808701160dd4333805b00be016409b88e306a636340c38c88826f0704043808b06ea016c02f805906ae030e6c681891911022e02d88e51236244446287fb0efe20c4681890a810f016c0438535026e022c47288c50ff6415c67e408b80aa021c29a813701860704045805b00ba0c9433c88da8187016c02e80c310fd04de02a81c111fe226448d805b11c60d4ca2787770f0e2afa043c05d010e04dc09e8059031231d209bc087026e4e644bf41378b52021c09e81c100aa475409b821902a2257c0c4887107d224ca0a8c05b00ba14f433a88f11a8e242a09bc087027a07042d491d50312016402e88710b6e317c09b875318dd04de35c891b11fe0d4c4714087827a021c22a85f300aa17c433381370c624c2c42b86711e8609dc7d88fcf0056505c348818313ad04de22a938d01a200bc84d81510c15021e2f9813d00aa17c433393ab0c5e18cc13b802b005e021c36c8fab26ba215c0c192350d221a4c08e8136827b0aac2f8813c856336946ba85b71b3504f6155805500b601642f9813d1886063416f413d855601545e982b1027a0b1c8d7413d8c62016c02c813d031a30b41748c410ada25ba174c05b00b21a5c61b418d88aa431a09ec0550cce016c02c813d031a25fc8ea8c31188a16dc61d42b1855617cc02a805b00b20ac461f82df8c664eac83342b1855617cc02a896f00b601642b786332756419c7d58c2c8557016c02e8d7f05560b7c6be8667056225ba16fc45522a217dc29585088563306c02d805d0ade06346ab42ab80b601746bf84610c02306c0e080550cce016c02e818d1aae08642b790c71af9086602d805d122225e45418d470cea04f44bf41c19bb61a048b8821900aa070415586c700ba016c6c085f700b601742d085a712fe47546bc85b7270235aa155d2f30d02199c2f88fb903921334a2f41c1843208c46a893e10381086602a86670556061c4d5805500b6017c02e8d7b05a2184410c41898cce061e0c3818885571a04333805f00b2) (ReplayFast.packedGroup 6 0x184406f42df88fa03e416f42e5954a14dc6e88f3085bf194c30885f5083213d42778f310a6a293c1868ccd20a20bdc99e425f89d6002452b8aab1eb2506431b825d166e22cc54141fb8ca6195c0fd408b811608c63408a2483f745e4361918481171a0450b8aa703ea2bd40458f190d02297c17b8b0514e227ec71a830925a2276c7cf916b1eb22c3a045c681160a2c540458a8903f629c471a887683f71a044ed8b05162a192c7018835161e14dc5878c07025907d63408ab883df07d4342861d108e320c49f862503dd035612f80d518b231e20fac2f10bd61a048bb86111f7247ec3b9836b242207be4d1923c818f1a8ca1c40819f261a3a03ec94500d5017e2878202801309549fa81fb127e1894342857b018e00240f785c100be1b043a0801080bf038c11a80c703de4994040823120f2170403e80e303ea143c02f42318bbe18c20fac00901c64a6c06390790d1220443f181ef24ca020429a857508d248f20f7c009018e14d403e80e3154e00441c6821d04aa41e482a805f21061a240e5881121021f8c363940a801314ac1a580c70ab61564004825524ba390485590b10d95002606381ef03ea0024363852b01c6500c32685f504623e5c12a41f585d60952063c687127e2b0203ec25506860da4469807d25be156c2ac86cb05ca24bc0fa80c6859b309c6fd42a3854628a2162c6310d96269436442ab912a18ca101c203144105c61ad82f70f1e1dac376838302e2479a02ac5ff00a90aa696891f120b50a8e16682a2833316b40cc40f5868e03d2147cef70ada373205ac0b50c610a2e27286988507135c577428184520042005c00b21e909de005858e849f002c874421980160b1200fc00b003d075e00586de81bb002c06e4091801602420e0c00b0e1d06e6005870a836b002c36d41a18b4243da0c4c5b71d21061e58f89db162a093c544418389ca062a0bbc53b0a8629320bac6810ffa155c2ca86972691024e049930b09ce155c0add27702a3189c8fd409387aa199c0a886710296024c06880cf01960ef4a3e93250f6647ec31391a712ae04bc18c8373233a14cca4691f303290546340866727a6139c1418fe9076611d493b862d0c4e3ee48fd908f008215fc0a882a922ba403485e800482a325144668bc10269052e23b90cf1d150526a0480f91e2104de00086971ce504362f289be820b04b4588403d94aa00f458640d584be1cac1408df881870ffc089408b81f2505462e8a371b821f02040c5590ab63e0a03ed19b1c81017e0a58a2080bb156484b405b962608e452b405988b2476a02bcb1f01c62c5202ac6632215011635086148017002c022880900a90116022800b00ab044c4a984cf19d5011645b877700aa01743e787630eb2011402c8057043a0c2c18280f30c8e40fc03e805b00be0204443405780b2002c02e87cf0ec600442988fa101160d1c02b903f02ae2abc0868105213e0cfc0184059808a002c02e86690792030c00887a700be016444885ff08764e7c28e896e81871d6410e807d1121011602e8345292e0114005805d10261e3c3b180c3043a1e04008865d05ea196c18383ef0b3d030e3b187cf060a191c045c05b00be02044b2405d8f4e1d64005866100be016402e89410a42022c44885ff051e10e43f282db08d21a8491e8986811722dc4a0805f00b61f3c8af87770e5e0164626896500aa0034434407d80b2017437f40458016011433988da808b0114005868b1b6a177c437897e808b244c4048045043a1d8c46d91e7116d015645b8bcf11ed0116035800b8016244c02a80451121015606a82e1030e015402d805900ba0a2c3ad875f1f3e1ccc8b480eb0396030c626807d0616235c46580f31112022a075c75d0f16416a061c18705c2016402e828b0ebe1ccc8b4875d0f161d5c7d9805500b6017c0e58a211136023c45f80e3116205248af8177018622a206ac221116d028e148811280fb0bdc02c805d05c208840d0404580aa017c05180d500fa01144308865107e217c79887d10faa3e7c3bf8bcf109221148f3821d06650116022898300fa0354051800b01d604dc4b0890d22d2074c39887331f3e1e344688c4b070a03cc1a884e51aa24b249928f63038d04de0058913008a03544c1896f0a32016c02f916903a61cb43998fb30f1a4c4427940eb80b6017c02c88b11142288445781d308fe142a03ec0d501460154005805b00be016403e88b1114220fc51088a908fa074c285407d830e0354051800b00fa24ec577890701d61f348b4407d80b60164626807d0e6223447cf940880fb016c02f805900f90356051805501aa052409b815110c2145442c41518a32148c49d41499162146441f413780ae260c022868101aa14442708ef90a6a028c3338055026e4674424851911e504de4c180550016016c02f8bcf02b61df407987d316aa11e427b8861121a05bc3ba88d081ab260c02286810146199c02a805700b6017c02c80d50a5a13848ce8ef90a6a04dc3ea84f310c222c44798bcf02b61df4079873302ea072c045413781aa260c333852d233a028c02a800b00b61cd43bf81b9026e2f3c6a6889a826f016c02c884902ea05dc0e580c281ab016c02f80d50e621cb47cf8fb3026e028c02a8861116224ec07c8c4b11a10356051805500b601640a480d510c222c4626893a82930154005805b00b2)) (q (ReplayFast.packedGroup 6 0x3db42c1803a80f3044c00f85350cce19a41ea80c900f204a4205840114762f7c2c18aa701024442094c1130cd20f5403c801f0cce077403dc58309d1007e3348113003e01ec1ea807980f210342038bc880f7007c089819b0c9619a41ea807b21520684a3e40e78cd20f54089807b215209345cb407b828e04b200fc66907aa066c0f8813103ea007c053807b0226103c5b6801316c610045b486670bd6173c5b0407b8cd2199c0898a3b081e1004009812900f618c45f3824d04a62e74a658b8680f7189c0898401081e199c3348a3b025206a423984750ad201ec5f482b908a604bc1298277168a2df40b2816d21ba2cd203dc667022619a451d807b08a6112c5f88257049a2e7a03dc24d00f60ae41598b9f01ce2e9203dc1a90ad209dc0b2807b002104a60d480bb0ad2130c0098667175e2ea43138bb108a604a40dc873d02a617ac3fc85a9043104a60098bb129760afc5c58ba101cf173c122401f8cce19a4274801f08e6004c5d3825300f62dea00fc13116ce06a40098ba70226039c5e48627089e2f7400f901502522d3c25d812f270a2d0a0fac1f517fe004c5d68667049a17ac5cd85cf03f62f920fac1130cd2103c0fa41fb8cd2044c20081f587aa2f620f8c19b0cce19a40f88ab9033607c4333866909d22eea0f8c66907aa044c2398bb508022edc66083f883bb2f242028bd083931014089419b802618cc30780130c6a199c2f54153835207720a7c411022504de1428a4880f709fc7bd4013829e193432580130c5a3d44a3e802f0c5608f42ea4013802619a4333811303360f5470084e9045201ec034826314e200440a981368337053c7b6866718f5054e35786b103da4d148aa414f822619a40a7815307aa37aa0a9c14f022619a42028a4a829f18b4089866907aa039e06480e6828f10542068bda825b2f542078bfa8193102411b407b825a044c334807b1672102c54f407b8cce18a42f5807b170203242e78249172903260898669159d01ee06481130c9a192c35886670cd21014205841100f637ac2ee8be100ee011c16484e903da0f6c833802f074501ee06486670cd22a3c5ea807b1f9613a400d910124f104b6089814717ea2cf4a668a8f0259051e33385df028e3cfa09bcbbd08262ee2096c40b17b504566768535041903861ab82608197083c4aa40bd817a022c0278af501963fa454e40cb817a013c57a84e7017a013c57a812d1f5a2bcc0d68a1513de043452440bd95de04b46b08adf1492013c57a89430116001c1de8af30c7608e42f283e900eb04dc737404f8d0e013c0458611196617ac162404f80ba013c03a80bd1492295c1429152817b01d402e804f025a063c08a835880eb002402e804f025a063c5108d291406285450386731b7e18f49574073822a290a030c2ff067d017e1a3806100e601d414e8153029e038202ec009011618448b886c900ba447c1688b990012013c659808b0c220b142ef917100ba447c16893990cde1a2c40887e310121d8c36481c9240248f423493a90a6a2a9c29590551e9a15d402f405d811618443649171039232cc30d8347017a14ac0ab88b5015e017491e89a30196066a02ec52b00ba2f5a05ec1f10116186c004804f01161844364853519660b142ef917106a22a9c330857b0cde02f4345881110161f8c0fa84d30aea11a491e82db0ff227ac55486a3249107d633086371eb22c2a0f8c00d166d063e26a8282817b1984345818f1011013e05e808b27a614bc07180090c2245c436491510aae47cc02781f1113e3a841a38bd6831f28b483587e50d462ba205ec011017a08a206fc5df159102f6071808b22e24f4c65986110d92155c0c78b990132423a045c65301be02f40fa808b03f600245038a031436281426490191165022e32986110bea1064a0c825d011602f40fa800901be192c0968a0b04624e7c5038a0311662812118c993143613c44f041f5846202f605e80df0116038c3408a170d0a19ac35b81f509aa13240828b030d46145423e82df099227c452785ff012a0bdc3fa92f71032166c2ce85ab01f603dc3b681d685bf02f406f81f509920024045864b03f60ecc4e390e1149e29f407c8dac83eb02f406f808b0cd6038c34688090f720b9205ec6810116038c57586850ca618442fa91d5283209140fa8b1b01be04b48c383d507d2398c5e58f030b6a02f215dccf7025e3b3212fd0631b5d07d63408b04817b297c05e8b0481bf1a0457a808b01c61a0450b866b0c960aec346880910161d8c5248a1515d2479c7ac821d145a000c7a68010811707d4045800901be19ac34688090ec62a7412f8a4923ce087456f87cf15de194c0088611283217d412e841911663cc453c916b15d1097e50a80df811607d45538681142e037c174825f001211ec87e8a4f15fe2a946018359138e45ac16f42e9801219ac3298a212832097450f8a03140e1a344598811102628143f1878f22d641dc4c9425f8d02285c55381f50116037c335825f28821a3440487630f720b94174916b05be290a174c0112246267a172d08d02590b7e10e80110ca6506412e866b0d1a20243258835069a0b7c11089e885bf22cc8dc87c684bf002497380090c961d8c3dc849301f22aa44d6852b22d63d344938a4281bf11f4004866b0ca61a34404880b0f721f3c248849304be0b9432982df1436) (q (ReplayFast.packedGroup 6 0x6cc005400d89aa004440487b9001a06444f5400b80d621442a183cd001501ae0c880f08073059402780391406289c50a835b09aa486c6df8827261a201c40981a908a63cf43c7934b01820ae412792bf143500e6027803900d60d1c03d80111012204c3dc807d149206444f3407d8f72013c0b88af7032227f203dc01306ce063a035c0130072013c03584c309aa063c5248af713de29e429781ed00f6154435a407b8a5e1d8c3bb8a431e6609eca1f859080d7013c53d80111012201c40987630eda1e3c521806b14c23754519406b8706091c561403d88a6093a01cc04f069a00e453d803d0022202440987630eee1e3c5218383043a0b6c153825d193e28cc0b88a8a807b004c01e4039802600e401ec3b3031d00e602780111012204c0068a4902e22bda006c7b9001a00e2008d1a3137500262678a4e8007095401e8113000601ac008821d0012135c52b807b29890026008821d001201f41ac8a6080fb004410e91a310121d8c03e8c0d23ce295c524846d0b82237c003407d802208741ac899e80d7000c01e800900fe29840898009162e3ce440887e310121ee43b185e709ae19cc03e806b043a4db46f28f8703962a2c07980b9127200e457b407f8226000c03e80b9031e01fa05cc1eb0636425203fc0130226000c8d188071e7a20243dc807f280600e4577400380264d540098349007a002408983610d6a30d40018007043a035c33680b922da270205cc01306921ad4001821d06c200f434381130172292419494c481af277457b80b989aa02e201ec113140600f42f382550012289c82188090f72004c1a48c35000e0d845188a14807b004c0048a270bce410c4038f3d10121ee43bb88b91442135c01e899304aa0d24176846f000e170435a8a151f220f4457181670ff6083c502407f80260d2c176846f106a001a01ec013069632c441a8a15007328c4003c007007201fc1a58319265a0adc01e40b7923a044a003caa9143e2954003807f006e01fc0038109007213940ce8a8117fa27d2040d31d0cba139429890bf03da0e7467693431205001e0408b0b000e41d452a820d000d020652a80070072045403f400794aa00e403f810515d2001c58584e719da3eb457e8535161a41ac33f80b6800f2c440828a5505ee001c4fa810d16660f8c586400780722ba44b3809307aa001c1de83d108da3914732405d85ee0d6c3b2403994aa02045888cb300ba00e45908b0c80bb020458781050bc200e6009807f01022c44587805d0a62039c35a83470ce645142468165143e2aa44fa8a8105f253141a9919f252e0894687919701ae00e2040cb0f14aa04445408081249e2c32040cb0f01ce044452a8a8105fa2aa41ad939904ba020419041118026039c03f8b0f155229541ad939f1616417457e40e7802601fc073935504aa2c3a073cb0f04aa039c54089670197004c06540e7943e2c3c12a8b0b161e0024588807f228a2ba403584d320c9037e009939e81930d6c3b087631e7a1e1c9d38c6480ff037c07380c9161e287c2738a551f5a2c3403f8b11020a04340d689f480ff037c0648b0f14aa139c7d68b0d0cfa08e450f82f70cca2744073807f02520d6c133852d100205bc0e7407f87ea0324587801301be01fc073919d0a5a139c0888fad0253287c4e88a5515d22c3407c810b8472099a03fc07f155203245878a1f01be139c0858fad1619042e06f81111502042c4e84111835a2c42085ca550cea0d5c17c8dd90472099c0b3880081fb004c8ce40df943e039c06f89d11616074c52a80fd1622216c5af40fd85ee259c34083bd161a19f411c91731001039e03f8aa881bf2c3c064c07f003a295203fca1f0192295403f85df022232ea064cb0f0316139c50f80c901be2bf452a904b13a1037e0c18ae88193060c55381131442273c5298aef02922bea053c0130d6902061af82fd0ef21dfc40587711062468c07e8afc80f316f42dd86b916b1014e03c8010803b0044029801d00f3013c11480791e3100760088053043a007450391e71f3e26b43308ab5298a1a8404689eb059e2d1a029c011043a007450391e70ed6204c3b08a6d0452014c55a804f00f22a943cd8aaa80a70bf41af87a310662a9200ec01d009e00441408611196601e478c80530bbe0b14a0d86530415014e00e804f0502004403c8f19043a53145108a1b1a52014c50240798c22038c7f3829f05360db48a8401d803a01e4008821d0b52289c45594c4803b01e4040801d0bbe004405393990c1e0a5431840a78022087403c80a713ba020400e89fd227203243ad8f9f23ce289a064c06f0511029e04085df00f2042c00ec01d0bbe276458e80df0c220b14a0d90c10832194c16d80d108aa5064581909b04ba3f5c54383710d9e156c2ab8b0d1626074c919408180fe01e4513870d144501e603c807b8bbe1a1c18a407980f20d6c339868b102a4a24409878f07060ae4229888f035203043038783038101e61ad86870b5201ec16d8079102a18048b0407b86b619cc37480798b522a4a01dc26b13b5007e20181128027007c0098cc1220d004e0098113081a04a2009c01f00f200ec009910317a9004e00f8013014e160c040403b80f2007c00986670cd2032401d807b175500ee03c803b0193004c040c2ab0c6900ee3348667022628ec027801f00f2039c23186af0c9e) (ReplayFast.packedGroup 6 0x15e0b280d900c2015c0d0805f163d0186030803101fe2aca030cb0500622acc5128b1502b61afc29e8a5f10560bdc43687630eee072c62580f312722a2404a83228063066c034834b0a56261458a81971512055c557806103d604042e680308343065c544406982ca036201dc37f13b61aac4c280f301f22bd40348b1527aa138c444852d160a195400380fd151200ec0a08ef90a6a36bc3ea877f1a9a297a034c9db01f22bd407986ab03a601a43b087691f661f8c0d08007160a14dc79884250af1068635591c9098615f40cfc46d022501a64ed80f915ea03cc4c28069207e067c199944d21de09c4946841e833f03e457a80f32392130c0e986ab1512067c3f385770a6a222c09f8dd314bd067e544878f02ea0e12034c9db03a6001c0cf8a89028240ec10e8b0520c214dc23f87d512da1e3c3bf80690712354c8b7419f93b603e457a8333166e2c1410e8b1f25b20e1a0cec52701fa38d2065c9850195066e1bf809181222aca082cb1f0ad2015c045808d063a04120cbce350a3a28945388876832324e4003418fa5762c1423f8b150d7e20ac3e7853d264e4b0409f818f0a623f1a0c7cb15160a1afc41787e310561ee429e8af5157247ac248417586a6297a0b8c7e90f76458a0b7cf47151105b623e851b0bf9056e1ad8a5e82a70d140b287630a9e3f9c10e8ed915e9037e82489fb14e2037c02289da81ff289429380ff01fa27ec53882e1250e297a07fca2506fe2a2454682f926fa27ec07f87870ec60234183815193b603cc07c888915e903fe5128a8906fe2a349be89fb05f2149c9bf81cb011a276c07f8831160a19dc7e285350b220eb42618af5230e3f6208fc0f90b8903fe4ae8a2481b3380c06d409589d62a243b1903d183e1c9c06c903b007e14ac079813f04d21c5433286a502ca03fc2908e350fc9017e1a3805f01b6001a02fc05f012a27ea02fc9852132017c0f48b1b037a047c52f40958a2e1a8c2758347144a17fc582847f14be19fc30880df006e0784576808b0012166404a4149868e037c19d4147893e4f62072c3d1022502fe7608ebb09da360a028c4e70d02062c7af927701ca014401683b90776051c0a481510a5e14b42bf8cb9017e00120a8c0e500a200a43408c5700f505260a8814781ca014401481470d0201ec0a4858118ad051e0a380e480a3054c0ad811324ee1724028816f063d056e0b6815381ca0f540728fad0c82044c95491fb0aae2d4c028816f026a161c18f405181ca49dc02883b5042d039693b80e502a6189c7dc415382a61a047d6863a82a7054c0ad80e482a7044c07292770c5a05bc0b886810afe06c408980e524ee18b40b782d502a505ce70b84071c3505c6013901102a5054693b858702a1039693b8f5f0d0205d40a48c3d02ce15548808115112a00a40168fb901ca04741b7920882df06b4114416d8c4e49da0b3c32b022502be057908f2631054e747887a829305cc8fd414783e6165a072d1fb0aaa438c11585cf21e206fc0724013802638ca096c013065d033600980cc8253004c7a640bf802602fa08cc01316b9045600988d88223004c431410580261fba078c0130b4503be0098f7481cf004c61a40db802620d206bc0131bed02e6009838a8123004c6b7408d80260eca03fc01328b901f6009946e80f7004c53340738026517a035c01328cd014e009942e809f004c1b340398026255200ec0131fdd00460099068801b004c7be400b80263dba004c0130cbd000e0018009154a000c0048a410ce6044c0068aab09ae1a3440387c3101e1e7c40487cf003a002c0848039000e076c81f8a6d0792291c55a804f00222ac2027c5a10d0a03ba01cc4d70a6e11fc7988fdd08325204558400d8006002401c8a408013004c005811300120034501804f0a5a293c2678ceb10121d8c02983b3233a01ca029c013149e133c675880b00a64e7c50184cf19d620243b194771485014e4f380e3000e1a8c330806a809f0034004800b009e28cc01b8052809f044c0018009001a0c7402785df0bc21c7c52e404f8016044c004800d1406013c52b82f909ae51dc77f404f94ae135c83c868d228a204c3c788110fc6295c26b9077133d00360018113003a19cc0b2804f001a01ec1a982350d1a22cc235902d1012201c40981a50eee1db43c7944f27ee0e0c06d82b5040a3a74060874f0ea2208c80a871d032e046404883e5107101ee0068003001600748a2803713d10036027867300060074004800b022609e408482350d1a202440787770f3e00dc480919304962d441e48bbf001a29f45418a8700231784551400d86a640b48d4944e8013044c00680090022289c4fe823b04420d62008c00900f601f411a801102e2204a03ec35b0ea901ee004804f800600e600e819f00150026006800b0cc2044c53089e70d42002452784cf19d6202c01c852d009e01ae046899e809f004c8dd4039899e33ac40887e306c6295a004ca0314660024682400d8006002c089800d003a267c5018a61007228cc0e28009234500e600e8a4f00260d1400e8a61099e33ac4038f3d0072477c52b40398d7e1bbc1a8839114f500368a2800b8006044c005801d133e280c86d8a488017013c0b28039153a29045038ab509aa0bdc0088dcf1012201c07b80fb0ec61ddc3dc876d001a29ec5368ac3104e4c3492982c30402)))) (q (q (ReplayFast.packedGroup 6 0x2c4c29e818315622ddc97f89d9228a27e20a4c075017a12a208fc5df1e7e2014657812b023e0eb20a3c0eb14b9047e2ef809e8237115481a41178e06043443d41138a7a0b649e441118802044a086c4070225041e2058112820b104c08941018812044a07fc40d022503ae2f2811281cf103c08940e3882a044a06fc4d10225036e2758566800f143400340d9883a001a065c159000d031e0ab8006818b14ac00340bd8a52001a05cc527000d02be0e582a081034e7404040958cfa3ef203fc4c500fd024e1dc8146812302f457b407f8a360f3a039c0f9119101be1f48112806b3bd425b8d3e8063045c510400d80e60254340800d0c3600c41a3870d0c8201bc1bf805104521844659814923322bb410d884103c200245cc85a523e600d491e90671f56397c0838194806b0254340803500a20532037c00300620144037807f1602003203fc03100de451454e834d01b600d41ef8a390226014455584d107a211b4049935880df00d4114811300621c34028800d00d232dc01b89270c220f548718091156100c6386805100e601fc08980950c8200c41148ab1124e2aac4d68a4113d611b403782391bd223a462a4095806a1c342f54031822601cc01a85df0e1a01443208095015e00c44fc8b1313b2074c15440afa8ee267c52b89e703a601bc2ff82e101d60a4a018c5df047204344fb803113e102563208a211406288c11c803114350246148869705ae05cc16e85b7081a387a03fc00d00a232da039c0511e320032036c99f04722762035cdc30d2e375a01ac035001901660fc8112806b43040288f1900d60dc404b80a9013a506c31582c50d9e195c02c8341185600d2035c06b0c36194c373406ba8362b240689016801b01ac00680030d02014404a406b8006062c272800307aa044c386868103160034028925b0d2e0534109400b80160b4a006c0030d0222d43088cb3233245c42ad806d283217d405782d109f23d9444f800d00d501b600186812332156c8b8806d196622d432c807f015e01cc44f82ef03de062c34b897c80ff000c34091990ab645c4028912900fe48f4048814b001a227a03fc07f2401024600182290d0244a48b8809100a248f40a5889f01720f9a04ad11f1b124662048c70d0429022e51085c5150501460288002801f18cc23281668007000c00740878006136a03ac483000d00f606082b9007901a6a258241170a5262030c9c701f22b7a02fc90f01f210da02bc30f0225013e28380068077222c00340398376334427f40318d020fa4265863b00e9003e018800f009e0242007c9db144a00ec57a80f90a4600e4007816e8077276c018804f1566003c5448a2505f200ec58f8a5f191a0d7c07985c5060e05043b08a47000d00e60278ab3006200e41b08e34807328944ed800f151200ec57a80f90072001c23e8ba3106d00e6018804f1566039c1a48e3480632c54018800f034100c601892bb000e2c5401d8b1f160a14f40078a89144a19940278ab314be0c4408d8d03030e04fc41781eb212a1f8c57a8ab9100500c65828b15144a003c544804f1566015c4ed80310b823a0c57a403180ae4a7c582803b162a28943328b1f13f610d4089400f801e017c71a400f8076003c01c8006801f00c44ed851900762c7c02f89fb14be1a840078a248063013c5598a5f00be27ec0188a251c6a066c01d8b1f0d424aec007405f809e032c559404f944a01844fd803b00d2001c02789db0cca0dfc02f91951c6a031c04a405f80c200ec02f80df163d018602f808701fa01842968af4810f013c4ed803b00d22c7c58a8f6916be297a030c05f00762c7c0ad8271009e276c034800702a60b3c41590d90c72076452f404f80be0d1c01d8069000e2c7c5828ba30cee01847e288310f1e0e140e5804f031d018601d815b163d017e01d806906fe2c7c544917f05f22c145d1867716ae3f1416d882b10621d8c3bb895d20764da44ed821d04ba09ec80e89fa8077018458a80870076017c5449145032d00ee03080d9156628940458a890d4a0be4062817501b246544ed8b15144a2acc824883d070a00ec98b40c580c22c54824808b151203648ca851d156638d46b48a5e811703640309195144a2acc52f8f19055227ea043c08713b6015c003808b15ea018458a91990a6a301c089408781162bd406c8061162a2894559904903a603e404386a7233214d40bc9162810f2bd451280f901b22acc0308b150a3a03149618edb085e210c5824061810e276c0308a2501c6001c07f8a8915ea1a8c59b8e3514e22f0a030c0611c6a038c003852d010e145c3518a2501b226140538a5f069e4bdc0798f4880c3021c4ed852d01c6001c07e8a89028203645598a250c22297c0f0835300c1021e0b28101010e34d2080c05f0d6e041454440ff944a2bd4045817c81b3297c06c89fb144a29c41148b0505ee4b5c3b0876d0c2219fc3868b1b042a08e47de89cb16e237c41a891710ca617d48ea8de7097216cc37140d985da03640f78cd481b30bb4a0d85eb02222d6a01cc05713b6289482480d9253e2c7c350803915ea03e40b880691566032c71a40398a5201a401c8ab281b32c7c350805713b6067451280d9066a297a034cb1f01fe01a206cc05702a101a60ad8068812b1e1c82d406980ae0dfc8ca8b15070a1e1479e933280c3047c2e2863f15e9) (ReplayFast.packedGroup 6 0x15b40ce416b80be266a0aac021140e05541ad8a0282ab05542b48aa71ab6074450d416180422a920aaca2100064d1c5118003187a05545018239216e0f540728e6482ab017c4c84153802601d40cb81488277000c01081550276054c2728161015a05ac7638f6d256a3a4c82789b1190105ae001813b02a613941f091d302e10586001813b02a613948e9827f1ef602da0aac00302764cb40aa413b80060084705816102a6139c28790fb050e094c0008e9305920bcc0068a650276020a0b0ce0b02c2094c749416180064cb4173800302a6139487d8001047e00bc6ff80c682a7000c7d68ed302a63b4c0868ec682a703fc7fb8ebc827714f476a410394ee001e00180bd000e09cc05e807502a605740a484a702064aac0b040cb8392387a064d1030389001e00182290106054c0ae80bd00ea129ca268149255243bc1aa92ab0776013c0b0800701962d347d6811f0482058c064813b0b2e04ac0cd8e0a827700840dc8a6505e61fcc58340c9817a01d400380cb169a013c02080c90275058e716810d1c450576272800282a7000c03a931c8227139c001410580263fdc7e040f19e4a0434796409f813e000a064c00300ea1a4c03880088167189c2fa408992f6000a02fcadf00be02440108aef0d6e2a740e98aa716ee0b6408991e50fba1f9c1a889291e7a1e3c66b860100422a740e9905b0daa278a02fc05f012101869a3800280bf285456f8a490042000c54e820d0a8602e429a82f706b619dc27380c90b22479c0e582491001007e00f870280670034572402180060c640018089029602cc0b181050066008402f80f101d6051c58189d915e6412c58940338006052c05981630316130c0828033062e017c0a983c91fee3e2c7048cb9198a018403789d90dc22bca0a9c0330296028a02fc00302c6022408282210a1e0964487805f2482279a051c0a31c0d017e0b1810500bd00ce001814b020a0224553800d016608a44a291d304fe23340f2815700c200cc0ae849881470f24051810728fa382a078c0210452383a019c15302c604140198aee80c3058c082806081d30fec05b40b3800605ac1a581eb074e18b4181818b0d2204141ea932d21da02dc07880e9026602dc0c980b282d7000c1818021265a2e141148a2a82c7000c0b5810507aa02245108319001a058c5098a19033e14f475e84a11d81058e0018319265a00340b5810501122884553818b0986058a0b5c105185d058e50d8a23144e463429e816e82bb000c0c584c3126a08440e5835123c905362a1853b1389052e9968002820b060c00140bf820a02fa09cc1111e2d03be001814b028d02fe08381c91e01005600a80be818f0fdc05b40a9818e5032033c243048202a4015811c80b708e40d240438086044407f8ee480873b840868edc802f3ad408680ff1d663fdc7584015822206b2009c00300261a6432a8043000a005434f85310a5a062c877822d03b2349c00b40138006010c009869d0caa0b0400a40138006010c298869300b6001400a801311860cca02dc0031f5a14c4296818b0cba126c24e80f102ce019c6938d770269011e001818b001a2aac52b8e87041a2c5a021c003008602f4296800d14ee14c40c58fad0c2e08a40238065009b38840868e2a808f14ec9364043800602f4296800d14ee3eb4856805b0452143c7438dec80733eb4001401780060054002801718320bec31a91e30d26004a00bc003000a00547d686b3225a091405e852d001a29dc252818b055e005c349862d07b2004c0088331066e089c0c34017802a1294296944d026a0764985811c802b129c8ee84ab1ee6001400a80030b7e1acc7d6820701a218b434c805728fa4ee41e340158006073c0018f7323ba005434186930006062c0b3909307f100560b3801501de03c200ac167112a3db432d85f4800b000c473801b000a12ac0218fad07ed001600188e70a6214b400b84a5000a053498589d6800b000c7d68003009a239c02391e903b2005400b852d0a6202f425281390d3a1acc15682c703163fdc4a7800d0c5229dc0b9800503fa00e40c781db03d2057429d81e1154a2d7c527415d94ee2bfc001818b0fe2150c0b182b102ba05ac65541e9962e29dc9368b0703c30b646558da102d6328a0eecf15021a3c9a0edc003031629dc4d689dd138e1fc41ad899e82e7000c0068a77031604941d891f502e6061a09cc0030d2604e20ecc003039f1a6434180588087000c00d804b0092010c0b391e90c5a3eb402b406789364c2c0b3406380c6019a0e2cf6d009d06fe33b8fc50a6a150c01d41bb9d7e04447644161817a05820c4c24d0311013e03a804e837302a47ed41b3847228ba0d8c0c5025105860b0800682a305440e481ad9d9636142768ec4834b2c0c2a18d0c82af055c66e41a1817203f20cec2f70cf220020cdc14f1c19065e95484a6831f06dca3140e399f2038c67d4187801a27744cf89d3062626b2032c9270a1e020ca3b8065147905f60e48c9682f304340a78c9482eb04340a78d9682e7152c0a7855e82e33af40888ec682df01bc7d1406780ce001a0adc5912686036a0a8c1511da10566055809b014212b20abc11119bd054e044800282a33b542768d86829b060c693411f8bbe000c08f8683051501c605e8071000d013e05e804e823f3cfc0a3811f029700340758b03163a)) (q (ReplayFast.packedGroup 6 0x1960fe800080bb07ec000405b833a0002025c12b0001012649e8855109e34c2020c001026200e201ec3d5002100c608a8056804b1314012402d83de10dc13c821d043e267c33c82f706b60834016806d13b220045178f8f0c0618140d4876f0ee21ddc3c4838305b603041cc882326d2269a016c1ef133e083403085c313a5006602e9321263e4a1c0d4803c802f057400984a9090e05248fa818f026900460008167033a02fc0084015829a2732000c14b0032005c03381270246044c0ae802d000200540188191018a04a4114808507cd00561ea81568003052c00c801700ce00048fa81270246044c0ae802d001a29dc00a81950062338c02d806a802b005402080b6802b06341ea801480832efc0a8402d87ee0fe401680ab023900968d889168033052c032804b0132028c114827f025242740568019016e38ec3194019845e031484e9257001a0194338930b21aa046c31381e1004a00646098049026601040bf8014815b031484e82ef018e43549dc90cf002a05fc0c281328147005c0b980650132000412480a28133090c12080ad0ce200bc87780e8810b003447a80848097005c0ae804a810b07ac042404b80ca2a9c0a5804b00d600340b880170986033c06992410131034e583816102162c0a067ca21144e264c0e88b77143501ae5538017098605ac0358a211402263c0e281d3001a2324530406b80d60034530406b80d6026452781ad00e7074c039404b8296019407980cf00630004006813704722c0c01882a30a7a012c0ed8b771329012e106804a819f019412182310265026652b922d15fd01ae4e3899f2482274a032c113002f019400b80ce80cb02643168204802f034c0328099040a18b401c947d002e11cc23a822900d609f41ea90ef0b2201c412087f2802f019404c82050c5a00e4a3e822900d64dcc00b40d38132161c2bf817a813300e40694085800238140428216804b00047468025042d019601c8065013204eca3e806b040a18b4313819b019e3a8432a847304fa0f5487782d307cd019606a8065289600e41048299216e407460c806a81ab03540de406b80d606ea06ac1f90335009600081890049033e06780390336026432a813b28fa01ac85683d521de004c473822d07cd005e0b0821107ce09145c281bd01aa005c4f2835b13e5033e01c80cf040a18b4069c0990275033e94789231d29026e29a85430172164204cc09903923fdc0a78ec88133053c0838ebe80e3004c72c406b821a03fc75c4057804e01c40198234804f015c0a7802680af3b8c0868eec804f07247724019805e009c00c80f4809707cc07c81f48057026413a8019004e00ac829804b00ae026c017803907f601ac2fd80af0c4e059c5df80d2815f00ac013801920a609d42fb404b813600bc01c83fb01a2012a02bc039005e43bc02b4099812e003401c809903ca026c01783fb21de028610c80428007053c0e480028127024c0be816903923662049c17902d205d2035c02f01363dec035407183ba053c0e48f1a80d7033c025d0ef02cd00ce29b8543162d007e019801f10f5011e712810d1c3900ce66c810d0e05004600880e70271004678381011df5003e09d80e3025604bc007822b0b2a4dd46ce8d712202059a007c0e3001e012c019813b025e07640fd809307aa0f64510807b076e00440238070801f04ec071812f001d00ce050806b02aa084c16c803280d7084c09d80e3025e0764035813b03f6038c095849f00fa08dc6d580af021a440c70e423781c604ec095824d021a094c11b8ea30b9e0a62126c0e3093e04ec0fd812b01ae08de08682491b7239b42b691031ced084e09d80e3025e07640fd82131e0a0f5424f807d1c4a094c1248eab01ae39d2109c0e3027604bc1e4800e814304ec071812f091a0f54007c00d001e01ae0b380390209003e071816700720fe401c90b7042607642ef80a1001e082c126806b1c31084e0f582591e0a3b7c10980df046d09660f5821901fe3bb2035c0ff1e5201aa12bc0e503e5095600983fb0ac21214253424d868a012413f8945119a09b40c280a680d704ec714819d1c49019601c894e80430084032400380d6000a040c0810005092e01083c0816b008405a417b82f6000a11fc919000508f6010934c84770084542423780420f7211ac0210a9908c60108f5c845730f40014225995e000a10dc021132d08660108a7a842f008447742158042249a109c021125108467af8002841f00847d5420b80424e2a103cced0005081634f800284031a6400141fd8d2a000a0fdc693000507e6341800283eb00844d741f380422a720f8c021122907be01089ac83d700841ba41e980422aaa0f2c02106e50786010837a83b7008450441d18042281a0e7c0211561071601089fe835b008452041a580420bca0cec6970005066e34e8002832f00844f54193804228fa0c5c0211569061e270800283070084536416f92c6280a087cb070a762bfa071c00301c633ec087816f021a33c20b7c16f1fee000c07185e919f505be0018ce901c633ec07f810e81c705bc2ef80e302e705741ea416f81ce33a20aac1710006055461e8aee82ab00840aa816f0ad22a9c54e8a4905ee19e41ad8ad30dd6074c5998003138227bc06283de82df05bc0aa417180be27020b7ca490042000c54e835b09863eb4579820d0472) (q (ReplayFast.packedGroup 6 0x3bc010822902c5004e0ae80128013005c027803b017a007400d8009002a4aac0ae84a6801300540038003095201948c880a70c620cb42f680088037001c00d401d802e0364027401b82ba016200bc007013d000600a80170002012c25440178002004a00ac0070caa003e0ae8200800f016c009805d0006003401c80fd020a08a40038037001e005403a84a7002e128453281b9034a014c00f4017a556013a00ac22900b6003453b8021009a00cc087400f8006001c01b805b002603f41148039020a00340a484af002e29dc010804d0066003c09a8b4d00ce025c03b82270029003e02d80390462090c1078116800f0034040805b0006004c07e8007009607dc0f3814927aa005c32c865d090a003c1b680db206a02cc20b400f847a082c84d8340800f000c02d8013001a4dd41d68627000e054c0ad809d038e02bc6774007a6ea189c02d802f0052006c2428f3523ba4aac0ea4003801a086400180410396008c2b481eb02ba012c0a48a77020a015c023846902c22c0c1668a511bbe29fa001c15d000608040fc8059000608040fc8105004615a40f584a1023e001c11a824b05b23c72003c28f1de9000e00980230ad207ac01a8003000e29dc6e3800f026a4c2c5a6400f80de00d2003c013004615a40f581490192009c25080a700764c2c6a14003806a017400980230ad208d416c803100ea018c0a480c900f603cc03e810919de086c015801d2236001c250815f001e024c00140078046413429e80068063008c11a85370ad229dc01a803d00ba004c0f58135169a025c0558477006100f6011823505b20174042849f00fa4134715805301ae094c2e78048806b017400980230ad207ac253865d00ea29dc01a823505b214dc785810702223c9c08c8f1a806b01a46e34023843207ac011803515fe0104246852d030e01c4082803d0b0e00fa01ec041030e00f201fc04b029212bc46380ed008600fc7758ef309da363a021c1b7276900fe04387c90e2e04347738d392856339201ac089006a008c0f5947d15fe061ca298043023e01bc77a810d1dd100d6011937515fd008e01181eb007e057400982010caa07e42548105023e00d201fc1eb00b60174009803f094e1974034c119008500fe01f83f300b6004c02e81eb00f6011c03a8063029243bc677404794ee00cc779810d1dcd00fe0f5852d030e00fc2c8804700d2047c035806f118e514409a406f80ba0332035c187044a00d67748085006901a60c3852d03d600fc2c88043008f061c1f99101090a477201fc1870082161c03887f108ae0952011c02303d60574020803d820a009a011d37514424dd454181eb091a4d7c01e815d008e008c03481410286051458b8543037e3bcc6e58eef10561d8c1018233007e4e8c6e440699b1e3644a038543096612d43bc8fa914b5008e0099375027e47d401187f101e62fdc25481ff2769011e9ba803b029204fc0798022807b29dc29a81030cee3f144158763046603cc03540239b8e022a008c23f0022001435b86011446073c4c0802306b6083405181eb007a14d40538b030a7a2c4c089809906ee1fc201ec1cf041a00f406280b9017a27645898d1115e500f62a18b028047288c0e78a0d13f10046002800b847e2972002c0690b52008c037805d00b6180415e803d0026029c002822900160a6c152400580b6004c05381170c5a0044023944d28ee0a5c2fb8e9f0cb2001201ec06900de016c35b8601007a474c03c403d8c0216a4034806f057a016c08b862d007901e61149257014601e2023c047029e032a037c5a900dd01e60f580a080df0fe45c4815880d3008c2d4814700d21adc0f585a9212201bca558a6b033101a62d49091004601a40ae801301fa08a4a3b816280d318042d493d1004601a40b583d50b52424403c811101fe0a1415d920e80d318042d49091004601a41a383d500f20444008825101fe029c068920f0b1203148678177039901e678085b71cd501be2d4909100f207cc075816100de0f540728f0080f316a4848816100de03ac0ae8f1d05b2004c01182010caa12a40c9804b013e0eb2011c0790046074203cc023012a09e41ad809b0bbe19d497f808f04721e2450d87710fda01bc03c409b8b521804a5580b50c620b1c16585f923aa066204ac0230c0202544f0863105b61adc45c80a31bc2281204ac0230c06181430086750472016c1ad85a90d6e22e44f0826f014609040f58a051cba37646f082fd16ea3f4417187f710021bb40e0856d039620c43ec824f0282151c63292bf01362882035c15d0291008e35b860100d609e405680950b5208a410a823901d6008a04ac27905ee16a42ef805b0452085418282390ece1d843a4876d04b6025416d82190c6602bc0528241022d02b61ad813d00d70bdc30186050c0201ac1ad935b0ede1dc43b1878923ce094c1c1406b84720bdc33286750b521adc35081f1032e09bc12080a3030608645ba81e30ede1d8c3bb91e7044601aca449407043e097413281ab0bee1d3c2cc80dd0ffd028e36a9185068a09c4056823b0cb2196c3298a35025901ae0cb82f70d6e479c10e821f015a07ac0c194890432065c6ac80a31a3e01ac41180bb1b6502b61cc86d5230a09c411e865b03bd028e2a2853f035e07a43fd81a10305000609880008133362c000408582420002035c1250001) (ReplayFast.packedGroup 5 0x8fc0068003163a004c0008011000a0bdc969931f048e4fea002c00300150006000800d0315000600181cf000207cc008806104ae001c0f4400380060014007800103e600340d8818b0a2a02340f4825701be067c00440058002005c009800f03e607bc29180f928121d9c3b487eb0f7e00040f9800d0316001411c867d01d6005200bc1ad001f003c0018013002e15a400d801d133e00b400c401d800a19d41a6820703da14bc29a86bb041a20ac3b1877701c203f4519401b802e01440078003011a277200bc00f002616a400b806d133e0bdc00d800d13b9006e00293fa802f004c0018665003619d40028017000206c45538a4914ae14ec35d913310561f3c0d3842508520094527401b8036003458b401b8002024400d84c5001a2c1a00dc00101222a9c00980030cca00340d88a610d46070c17b80fb01ee007400d926d02d9007611c867d08fa1a8c24886490f6e1ee42cd859d1f661db43ef81b503ae51fc39391cb0a6e097a00dc00d085a10a48008b06802b16e42de86430926030c24a400f8002017c00980f9000600340078a610cfa08e4a0481e30ed208643df8015162e068407281a2802b000402f800d01f24904583400f8002017c00980f90006003c3b19409061640f410e800102ca017c5198a4f00e6253452b400f800a19d4009800310563e1435e8a6b149e00047c2805f00e625640d08a568007003400189fd032e03ac00789e6800700040018171002603ac00a8675000a006c17081ad03de08e496887db0a4603e43b387690c861fac3df81810926030c2de401b81d6004c00d89a90359006e009800301d6005400282210cca4c7c022899e802b00340c589bf14c1000e0018013001a27f40c58a61047203ac4de40038036004c00a80050cea1994a3b89e71e560b8451980b1068e0d44001830505ea0ce4054825d0519000e00282e10cea1a843b087631f3e3cf43c386bb071214d40e58003114d006e0d68015802a0014350801305ee08e49fd819725a21dac02a40158002001400981f3002a005e17b835b036500560008a488027004c11f8a22801f001411c800e802703ac0e885a9001a289c0028a0302de003e1ad8f85145e20b432287d6801314ec7e6400780fe0582001c0010a222a9c08985908003001c00081f9001d00060048007044a061c00a91dd000243bc68340018012005c003800126ea061c00a91dd023e0fcc0b1800301e2510c38d4003801214b4001805101fa004a00bc52d000e00049ba8187002a477408f83f300a2000c07e82290c56058c07880138022020a004c009000e000c00680370036004c07e801680370574082401782ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33850 : (runProg 6 (evenMask 217) (s33850,get4 s33850 0) p33850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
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
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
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
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h38 h50 h64 h68 h76 h84 h90 h91 h100 h102 h107 h114 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33850 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z6710,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2825,Z7518,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),Z4203,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,(R (R Z5560 u50 50) u114 114),Z1082,Z1082⟩,⟨(R u57 Z2097 57),(R Z6993 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3045 121),Z7631,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4420,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1280 121),(R Z5800 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z7174,Z2334,Z2334⟩,⟨Z3376,Z7801,Z3376,Z3376⟩⟩,⟨⟨Z683,(R (R Z4676 u50 50) u114 114),Z683,Z683⟩,⟨Z1614,Z6382,Z1614,Z1614⟩,⟨Z2484,Z7342,Z2484,Z2484⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z875 20),(R (R (R Z5397 u50 50) u90 90) u114 114),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1919 u102 102),Z6899,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2864 117),Z7549,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4263 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R Z5617 u107 107),Z1114,Z1114⟩,⟨Z2173,Z7029,Z2173,Z2173⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7709,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4483 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1469 u30 30),Z5939,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7220,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3430,Z7830,Z3430,Z3430⟩⟩,⟨⟨Z705,(R Z4965 u91 91),Z705,Z705⟩,⟨(R Z1655 u128 128),Z6450,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7392,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4060 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5437 u50 50) u91 91) u114 114),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1981 7),Z6928,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),Z7583,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4315 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5671 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2213,Z7077,Z2213,Z2213⟩,⟨Z3254,(R Z7745 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z609,(R (R Z4567 u50 50) u114 114),Z609,Z609⟩,⟨(R Z1499 u125 125),(R Z6130 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2412,Z7265,Z2412,Z2412⟩,Z3500⟩,⟨⟨(R u71 Z745 71),(R (R Z5015 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z6570,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z7437,Z2642,Z2642⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4091,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,(R (R (R Z5498 u50 50) u91 91) u114 114),Z1028,Z1028⟩,⟨(R u71 Z2019 71),(R Z6961 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7603,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4363 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1193 20),(R Z5756 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2280,(R Z7132 u28 28),Z2280,Z2280⟩,⟨Z3324,Z7772,Z3324,Z3324⟩⟩,⟨⟨Z650,Z4623,Z650,Z650⟩,⟨Z1572,Z6298,Z1572,Z1572⟩,⟨(R Z2450 u107 107),Z7303,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3563⟩,⟨⟨Z787,(R (R (R Z5202 u50 50) u90 90) u114 114),Z787,Z787⟩,⟨Z1765,Z6638,Z1765,Z1765⟩,⟨Z2674,Z7490,Z2674,Z2674⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5347 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),Z6887,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7524 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4224,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1095,(R (R Z5575 u50 50) u114 114),Z1095,Z1095⟩,⟨(R u121 Z2126 121),Z7003,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3092 u64 64),Z7671,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4434 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1312 u28 28),(R Z5810 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2344 u125 125),Z7189,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,Z7811,Z3385,Z3385⟩⟩,⟨⟨Z687,Z4706,Z687,Z687⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6398,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2491,(R Z7359 u28 28),Z2491,Z2491⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5411 u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1930 38),Z6909,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 Z2911 120),Z7559,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4275 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1125 u118 118),(R (R Z5626 u50 50) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2185,Z7036,Z2185,Z2185⟩,⟨(R u62 Z3182 62),Z7716,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4490 u50 50) u100 100) u114 114),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1475,Z6043,Z1475,Z1475⟩,⟨(R u126 Z2380 126),Z7225,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,Z7844,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),Z4978,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z6506,Z1659,Z1659⟩,⟨Z2613,Z7404,Z2613,Z2613⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R (R (R Z5467 u50 50) u91 91) u114 114),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u7 Z1990 7),Z6933,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2948 57),(R Z7589 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4330 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R (R Z5679 u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,Z7095,Z2245,Z2245⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7750 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z621,Z4587,Z621,Z621⟩,⟨(R u126 Z1541 126),Z6155,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,Z7276,Z2425,Z2425⟩,Z3512⟩,⟨⟨(R u71 Z751 71),(R Z5024 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z6602,Z1712,Z1712⟩,⟨Z2646,Z7457,Z2646,Z2646⟩,Z3725⟩⟩,⟨⟨⟨Z247,(R (R Z4099 u50 50) u114 114),Z247,Z247⟩,⟨(R Z1049 u53 53),(R Z5512 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2030,Z6968,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7609,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4374 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1217 120),(R (R Z5762 u50 50) u114 114),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7147,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3333,Z7780,Z3333,Z3333⟩⟩,⟨⟨Z654,Z4643,Z654,Z654⟩,⟨Z1583,Z6322,Z1583,Z1583⟩,⟨Z2454,Z7311,Z2454,Z2454⟩,Z3569⟩,⟨⟨Z794,(R (R Z5229 u50 50) u114 114),Z794,Z794⟩,⟨Z1773,Z6650,Z1773,Z1773⟩,⟨(R u120 Z2697 120),Z7496,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3863,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z849 65),(R (R (R (R Z5357 u50 50) u90 90) u100 100) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1836 4),(R Z6891 u28 28),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7530 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4231 u50 50) u114 114),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1101 u30 30),(R Z5590 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2157,Z7014,Z2157,Z2157⟩,⟨Z3105,(R Z7690 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z506,Z4443,Z506,Z506⟩,⟨Z1361,(R (R Z5827 u50 50) u114 114),Z1361,Z1361⟩,⟨Z2348,Z7202,Z2348,Z2348⟩,⟨Z3412,Z7815,Z3412,Z3412⟩⟩,⟨⟨Z695,(R Z4942 u90 90),Z695,Z695⟩,⟨Z1637,(R Z6411 u28 28),Z1637,Z1637⟩,⟨(R Z2503 u128 128),Z7367,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5424 u91 91),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1939 38),Z6919,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7568 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨Z334,(R Z4283 u90 90),Z334,Z334⟩,⟨Z1129,(R (R Z5638 u50 50) u114 114),Z1129,Z1129⟩,⟨Z2194,Z7056,Z2194,Z2194⟩,⟨(R u126 Z3206 126),(R Z7733 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4510 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1484,(R Z6063 u28 28),Z1484,Z1484⟩,⟨(R u126 Z2393 126),Z7244,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3454⟩,⟨⟨(R u7 Z722 7),Z4990,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),Z6530,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,(R Z7413 u28 28),Z2623,Z2623⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4074 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 (R u4 Z980 4) 20),(R (R Z5480 u91 91) u107 107),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R u7 Z1996 7),Z6941,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),(R Z7593 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4339 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5687 u50 50) u100 100) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,Z7102,Z2253,Z2253⟩,⟨(R Z3263 u125 125),(R Z7754 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z629,(R Z4595 u107 107),Z629,Z629⟩,⟨Z1553,Z6206,Z1553,Z1553⟩,⟨Z2430,Z7290,Z2430,Z2430⟩,Z3522⟩,⟨⟨Z773,(R (R Z5030 u50 50) u114 114),Z773,Z773⟩,⟨(R u38 Z1723 38),Z6610,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2658,Z7463,Z2658,Z2658⟩,Z3737⟩⟩,⟨⟨⟨Z268,Z4114,Z268,Z268⟩,⟨(R u117 Z1058 117),(R (R Z5523 u100 100) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2055 u56 56),Z6975,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3021 57),Z7615,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,(R Z4387 u107 107),Z436,Z436⟩,⟨(R u120 Z1228 120),Z5772,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2318,Z7153,Z2318,Z2318⟩,⟨Z3351,Z7789,Z3351,Z3351⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4652 u50 50) u114 114),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1595,Z6351,Z1595,Z1595⟩,⟨Z2469,Z7325,Z2469,Z2469⟩,Z3575⟩,⟨⟨Z799,(R (R (R Z5279 u50 50) u107 107) u114 114),Z799,Z799⟩,⟨(R Z1791 u3 3),Z6670,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u117 Z2761 117),Z7500,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5381 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6895,Z1871,Z1871⟩,⟨(R u120 Z2859 120),Z7541,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4251,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R Z5608 u107 107),Z1105,Z1105⟩,⟨Z2164,Z7019,Z2164,Z2164⟩,⟨(R Z3118 u128 128),(R Z7696 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4462,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u76 Z1439 76),Z5846,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2358 62),Z7210,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3424,Z7826,Z3424,Z3424⟩⟩,⟨⟨Z701,(R Z4953 u91 91),Z701,Z701⟩,⟨Z1644,Z6435,Z1644,Z1644⟩,⟨Z2507,Z7379,Z2507,Z2507⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4054,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u20 Z926 20),(R (R Z5431 u91 91) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u38 Z1948 38),Z6923,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z2939 57),Z7575,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4292 u50 50) u90 90) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R (R Z5663 u100 100) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2204,Z7068,Z2204,Z2204⟩,⟨Z3231,(R Z7741 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4558,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1495 u125 125),Z6082,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2403,Z7258,Z2403,Z2403⟩,Z3470⟩,⟨⟨(R u71 Z736 71),(R Z4997 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R Z6550 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z7418,Z2635,Z2635⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4083,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 (R u4 Z989 4) 20),(R Z5489 u91 91),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R u71 Z2012 71),(R Z6949 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),Z7598,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4344 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R (R Z5697 u50 50) u100 100) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2264 u12 12),Z7121,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3320,(R Z7764 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z641,(R Z4614 u107 107),Z641,Z641⟩,⟨Z1558,Z6274,Z1558,Z1558⟩,⟨Z2441,Z7298,Z2441,Z2441⟩,Z3528⟩,⟨⟨(R Z780 u12 12),(R (R Z5042 u50 50) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6618,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2663,Z7472,Z2663,Z2663⟩,Z3756⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4191 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1076,(R (R Z5545 u50 50) u114 114),Z1076,Z1076⟩,⟨Z2083,(R Z6982 u28 28),Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z7625,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,(R (R Z4400 u50 50) u114 114),Z459,Z459⟩,⟨(R u57 Z1242 57),Z5782,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2323,Z7163,Z2323,Z2323⟩,⟨Z3359,Z7797,Z3359,Z3359⟩⟩,⟨⟨(R Z678 u30 30),Z4671,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1603,Z6366,Z1603,Z1603⟩,⟨(R Z2478 u64 64),Z7336,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3593⟩,⟨⟨(R u76 Z803 76),(R (R Z5298 u50 50) u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6691,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7512 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R (R (R Z5321 u50 50) u90 90) u91 91) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z6884,Z1823,Z1823⟩,⟨Z2842,Z7520,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z304 7),Z4215,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1083,(R (R Z5566 u50 50) u114 114),Z1083,Z1083⟩,⟨(R u121 Z2115 121),(R Z6995 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R Z7633 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4422 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5802 u50 50) u107 107) u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2336,Z7175,Z2336,Z2336⟩,⟨Z3378,Z7802,Z3378,Z3378⟩⟩,⟨⟨Z684,(R (R Z4687 u50 50) u114 114),Z684,Z684⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6386,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R Z7354 u28 28),Z2485,Z2485⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z878 20),(R (R (R Z5403 u50 50) u90 90) u114 114),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u38 Z1925 38),Z6900,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u117 Z2865 117),Z7550,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4266 u90 90) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1116,(R Z5618 u107 107),Z1116,Z1116⟩,⟨Z2177,Z7031,Z2177,Z2177⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7713,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4486 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1470 u30 30),Z6030,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2367 62),Z7222,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,Z7831,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),Z4966,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u128 128),(R Z6454 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2548 121),Z7393,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4062 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5438 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),Z6929,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z7584,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4316 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R (R Z5673 u100 100) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z7078,Z2242,Z2242⟩,⟨Z3255,(R Z7746 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z615,(R (R Z4568 u50 50) u114 114),Z615,Z615⟩,⟨(R u126 Z1530 126),Z6138,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2413,Z7267,Z2413,Z2413⟩,Z3501⟩,⟨⟨(R u71 Z746 71),Z5019,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z6574,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,(R Z7446 u28 28),Z2643,Z2643⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4094,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5502 u91 91),Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z6963,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7605,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4367 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1199 20),(R Z5759 u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u76 Z2281 76),(R Z7134 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3325,Z7777,Z3325,Z3325⟩⟩,⟨⟨Z651,Z4624,Z651,Z651⟩,⟨Z1574,Z6306,Z1574,Z1574⟩,⟨Z2451,Z7307,Z2451,Z2451⟩,Z3564⟩,⟨⟨Z788,(R Z5212 u91 91),Z788,Z788⟩,⟨Z1767,Z6639,Z1767,Z1767⟩,⟨(R u20 Z2675 20),(R Z7491 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5353 u90 90) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),Z6888,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2850 u56 56),(R Z7526 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z310 7),Z4226,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1097 u30 30),(R (R Z5576 u50 50) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2128 121),Z7007,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7672,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4435 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5817 u50 50) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),Z7191,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,Z7812,Z3386,Z3386⟩⟩,⟨⟨Z689,Z4731,Z689,Z689⟩,⟨Z1633,Z6406,Z1633,Z1633⟩,⟨Z2495,Z7363,Z2495,Z2495⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5419 u91 91) u100 100),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u38 Z1931 38),Z6910,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 Z2914 120),Z7561,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4276 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1126 u118 118),(R (R Z5632 u50 50) u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2186,Z7050,Z2186,Z2186⟩,⟨(R u62 Z3191 62),Z7723,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z4491 u50 50) u100 100) u114 114),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1476,Z6046,Z1476,Z1476⟩,⟨(R u126 Z2384 126),Z7231,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3449,Z7849,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),(R Z4979 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z6518,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2617,Z7406,Z2617,Z2617⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z974 20),(R Z5472 u91 91),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1992 7),Z6934,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),(R Z7590 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4331 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R Z5680 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,(R Z7097 u28 28),Z2247,Z2247⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7751 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z623,(R Z4591 u107 107),Z623,Z623⟩,⟨(R u126 Z1542 126),Z6162,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2426,Z7283,Z2426,Z2426⟩,Z3517⟩,⟨⟨Z758,(R Z5027 u107 107),Z758,Z758⟩,⟨(R u38 Z1713 38),Z6603,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2647,Z7458,Z2647,Z2647⟩,Z3729⟩⟩,⟨⟨⟨(R u38 Z263 38),(R (R Z4100 u50 50) u114 114),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u117 Z1053 117),Z5514,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2035,Z6969,Z2035,Z2035⟩,⟨Z3018,Z7610,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4375 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5766,Z1222,Z1222⟩,⟨Z2295,Z7148,Z2295,Z2295⟩,⟨Z3337,Z7783,Z3337,Z3337⟩⟩,⟨⟨Z657,Z4647,Z657,Z657⟩,⟨Z1588,Z6330,Z1588,Z1588⟩,⟨Z2459,Z7320,Z2459,Z2459⟩,Z3570⟩,⟨⟨(R u76 Z796 76),(R (R Z5241 u50 50) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1787 u3 3),Z6654,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7497,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R Z5373 u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1837 4),Z6892,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7532,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4232 u50 50) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1102 u30 30),(R Z5591 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2159,Z7016,Z2159,Z2159⟩,⟨Z3106,(R Z7692 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z509,(R (R Z4447 u50 50) u114 114),Z509,Z509⟩,⟨(R Z1363 u28 28),(R (R Z5838 u50 50) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2351 62),Z7203,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,Z7823,Z3413,Z3413⟩⟩,⟨⟨Z696,(R (R (R Z4946 u50 50) u90 90) u114 114),Z696,Z696⟩,⟨Z1638,Z6422,Z1638,Z1638⟩,⟨(R Z2504 u128 128),Z7368,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3899,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R (R (R Z5425 u50 50) u91 91) u114 114),Z917,Z917⟩,⟨(R u38 Z1940 38),Z6920,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7569,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4284 u90 90),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5641 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2195,Z7059,Z2195,Z2195⟩,⟨(R u126 Z3209 126),(R Z7734 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4511 u100 100),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1485,Z6070,Z1485,Z1485⟩,⟨(R Z2396 u102 102),Z7245,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3456⟩,⟨⟨(R u7 Z723 7),(R Z4994 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),(R Z6534 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2625,Z7414,Z2625,Z2625⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4075 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z5481 u91 91),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R u7 Z1997 7),Z6942,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z7594 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4340 u91 91),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1171 71),(R Z5691 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z7103,Z2254,Z2254⟩,⟨Z3317,(R Z7759 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z631,(R (R (R Z4599 u50 50) u107 107) u114 114),Z631,Z631⟩,⟨Z1554,Z6238,Z1554,Z1554⟩,⟨Z2431,Z7293,Z2431,Z2431⟩,Z3524⟩,⟨⟨Z774,(R (R Z5036 u50 50) u114 114),Z774,Z774⟩,⟨(R u38 Z1730 38),Z6611,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2660,Z7466,Z2660,Z2660⟩,Z3739⟩⟩,⟨⟨⟨Z287,Z4115,Z287,Z287⟩,⟨(R u117 Z1064 117),(R Z5525 u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u120 Z2064 120),Z6976,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3022 57),Z7616,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,Z4391,Z440,Z440⟩,⟨(R Z1229 u84 84),(R (R Z5774 u50 50) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2319,Z7154,Z2319,Z2319⟩,⟨Z3352,Z7791,Z3352,Z3352⟩⟩,⟨⟨(R Z675 u30 30),Z4654,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1600 u91 91),Z6354,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2472,Z7326,Z2472,Z2472⟩,Z3579⟩,⟨⟨Z800,(R Z5284 u107 107),Z800,Z800⟩,⟨(R (R Z1813 u100 100) u107 107),Z6678,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2764 117),Z7501,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),Z859,Z859⟩,⟨(R Z1897 u53 53),Z6896,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2860 120),Z7542,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4255 u90 90) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1107,Z5609,Z1107,Z1107⟩,⟨Z2167,Z7020,Z2167,Z2167⟩,⟨(R Z3119 u128 128),Z7705,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z519 u3 3),Z4467,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5855 u50 50) u114 114),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2360 62),Z7216,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,Z7827,Z3425,Z3425⟩⟩,⟨⟨Z702,(R Z4956 u91 91),Z702,Z702⟩,⟨Z1646,Z6438,Z1646,Z1646⟩,⟨(R u57 Z2521 57),Z7380,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4055,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z943 u3 3),(R Z5433 u91 91),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u38 Z1949 38),Z6925,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z2940 57),Z7576,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4294 u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u7 Z1141 7),(R Z5665 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z7069,Z2207,Z2207⟩,⟨(R Z3232 u64 64),(R Z7742 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4559,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1496 u125 125),Z6090,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2404,Z7261,Z2404,Z2404⟩,Z3471⟩,⟨⟨(R u71 Z739 71),(R Z5001 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z6554 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2637,Z7421,Z2637,Z2637⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4084,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5493 u91 91),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2013 71),Z6950,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z7599,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4347 u50 50) u91 91) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5701 u100 100),Z1182,Z1182⟩,⟨(R Z2265 u12 12),Z7124,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3321,(R Z7767 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z646,(R Z4615 u107 107),Z646,Z646⟩,⟨Z1560,Z6279,Z1560,Z1560⟩,⟨Z2443,Z7300,Z2443,Z2443⟩,Z3530⟩,⟨⟨Z782,(R (R Z5045 u50 50) u114 114),Z782,Z782⟩,⟨(R (R Z1762 u100 100) u114 114),Z6622,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2664,Z7481,Z2664,Z2664⟩,Z3757⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z4194 u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1077,Z5550,Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z6983,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z7627,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z460,Z4402,Z460,Z460⟩,⟨(R u57 Z1245 57),(R Z5789 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2325,Z7165,Z2325,Z2325⟩,⟨Z3372,Z7798,Z3372,Z3372⟩⟩,⟨⟨Z679,Z4672,Z679,Z679⟩,⟨(R Z1604 u91 91),Z6370,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2479 u64 64),Z7337,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3594⟩,⟨⟨Z804,(R (R Z5301 u50 50) u114 114),Z804,Z804⟩,⟨(R Z1817 u107 107),Z6694,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7513,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5334 u50 50) u90 90) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1825 4),Z6885,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2843,(R Z7522 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z305 7),(R Z4219 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,Z5571,Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R Z6996 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),Z7662,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z473,(R Z4423 u100 100),Z473,Z473⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5805 u50 50) u107 107) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2339,Z7179,Z2339,Z2339⟩,⟨Z3382,Z7808,Z3382,Z3382⟩⟩,⟨⟨Z685,(R (R Z4688 u50 50) u114 114),Z685,Z685⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6390,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2487,(R Z7355 u28 28),Z2487,Z2487⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z881,(R (R (R Z5406 u50 50) u90 90) u114 114),Z881,Z881⟩,⟨(R u38 Z1927 38),Z6901,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2869,Z7557,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4267 u90 90) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1119,(R (R (R Z5619 u50 50) u107 107) u114 114),Z1119,Z1119⟩,⟨Z2180,Z7032,Z2180,Z2180⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7714,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4487 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1471 u30 30),Z6038,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7223,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3443,Z7832,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R Z4967 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u128 128),Z6490,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7396,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4063 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z969 u91 91),(R (R (R (R Z5448 u50 50) u91 91) u100 100) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1986 7),Z6931,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z7586,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4319 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5674 u50 50) u100 100) u107 107) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,(R Z7085 u28 28),Z2243,Z2243⟩,⟨Z3256,(R Z7748 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z618,Z4570,Z618,Z618⟩,⟨(R u126 Z1535 126),Z6142,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2417,Z7273,Z2417,Z2417⟩,Z3503⟩,⟨⟨(R u71 Z748 71),(R Z5022 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z6582,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,Z7454,Z2644,Z2644⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4095,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5509 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2022 71),Z6964,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7607,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4371,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,(R Z5760 u107 107),Z1210,Z1210⟩,⟨(R u76 Z2284 76),Z7138,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3326,Z7778,Z3326,Z3326⟩⟩,⟨⟨Z652,(R (R Z4627 u50 50) u114 114),Z652,Z652⟩,⟨Z1581,(R Z6310 u28 28),Z1581,Z1581⟩,⟨(R Z2452 u107 107),Z7308,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3566⟩,⟨⟨(R u76 Z790 76),(R (R Z5213 u91 91) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1770,Z6642,Z1770,Z1770⟩,⟨(R u20 Z2676 20),Z7492,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),Z6889,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2851 u53 53),(R Z7527 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1098 u30 30),Z5580,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2136,Z7009,Z2136,Z2136⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7688 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z484,Z4439,Z484,Z484⟩,⟨Z1355,(R (R Z5823 u50 50) u114 114),Z1355,Z1355⟩,⟨(R Z2346 u125 125),Z7195,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,Z7813,Z3388,Z3388⟩⟩,⟨⟨Z692,(R (R Z4931 u50 50) u114 114),Z692,Z692⟩,⟨Z1634,(R Z6409 u28 28),Z1634,Z1634⟩,⟨Z2498,Z7364,Z2498,Z2498⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5421 u91 91),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1936 38),Z6917,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2923 120),Z7562,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4278 u90 90) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1127 u118 118),Z5633,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2187,Z7054,Z2187,Z2187⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7724,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z4492 u50 50) u100 100) u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1479,Z6050,Z1479,Z1479⟩,⟨(R u126 Z2386 126),Z7240,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,Z7851,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4985 u50 50) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z6522,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z7408,Z2619,Z2619⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 (R u4 Z976 4) 20),(R (R Z5474 u91 91) u107 107),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u7 Z1993 7),Z6937,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),(R Z7591 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4334 u91 91) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5681 u50 50) u100 100) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z7099,Z2248,Z2248⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7752 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z625,(R Z4592 u107 107),Z625,Z625⟩,⟨(R u126 Z1546 126),Z6178,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2427,Z7285,Z2427,Z2427⟩,Z3519⟩,⟨⟨Z768,(R Z5028 u107 107),Z768,Z768⟩,⟨Z1714,Z6606,Z1714,Z1714⟩,⟨Z2648,Z7459,Z2648,Z2648⟩,Z3733⟩⟩,⟨⟨⟨(R u38 Z266 38),Z4102,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1054,(R (R Z5515 u50 50) u114 114),Z1054,Z1054⟩,⟨(R u38 Z2041 38),(R Z6972 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z3019 57),Z7613,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4383,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1223 120),Z5767,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2310,Z7149,Z2310,Z2310⟩,⟨Z3339,Z7787,Z3339,Z3339⟩⟩,⟨⟨Z663,Z4648,Z663,Z663⟩,⟨Z1589,Z6342,Z1589,Z1589⟩,⟨Z2461,(R Z7322 u28 28),Z2461,Z2461⟩,Z3572⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5252 u50 50) u100 100) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1788 u3 3),Z6659,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u117 Z2757 117),Z7498,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5376 u50 50) u90 90) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1838 4),Z6893,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7537,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R (R (R Z5592 u50 50) u100 100) u114 114),Z1103,Z1103⟩,⟨Z2161,Z7017,Z2161,Z2161⟩,⟨Z3107,(R Z7693 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z512,(R (R Z4448 u50 50) u114 114),Z512,Z512⟩,⟨(R Z1364 u28 28),(R (R Z5841 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2354 62),Z7204,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,Z7824,Z3415,Z3415⟩⟩,⟨⟨Z699,(R Z4947 u90 90),Z699,Z699⟩,⟨Z1640,Z6430,Z1640,Z1640⟩,⟨(R Z2505 u128 128),Z7372,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3939 u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 Z919 20),(R Z5426 u91 91),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u38 Z1945 38),Z6921,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7572,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4288 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R (R Z5642 u50 50) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z7063,Z2196,Z2196⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7737 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4554 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1487,Z6074,Z1487,Z1487⟩,⟨Z2401,(R Z7250 u28 28),Z2401,Z2401⟩,Z3458⟩,⟨⟨(R u7 Z725 7),(R Z4995 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z6538 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2626,Z7415,Z2626,Z2626⟩,Z3696⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R Z4076 u100 100),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u20 Z983 20),(R (R (R Z5482 u50 50) u91 91) u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2007 71),Z6946,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),(R Z7595 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4342 u91 91),Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R (R Z5693 u50 50) u100 100) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z7105,Z2256,Z2256⟩,⟨Z3318,(R Z7760 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z632,(R (R (R Z4600 u50 50) u107 107) u114 114),Z632,Z632⟩,⟨Z1555,(R Z6254 u28 28),Z1555,Z1555⟩,⟨Z2435,Z7294,Z2435,Z2435⟩,Z3525⟩,⟨⟨Z778,Z5037,Z778,Z778⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z6614,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2661,Z7469,Z2661,Z2661⟩,Z3741⟩⟩,⟨⟨⟨Z290,Z4119,Z290,Z290⟩,⟨(R u117 Z1067 117),(R (R (R Z5526 u50 50) u100 100) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 Z2076 120),Z6979,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3029 57),Z7623,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z446,Z4392,Z446,Z446⟩,⟨Z1235,(R (R Z5777 u50 50) u114 114),Z1235,Z1235⟩,⟨Z2320,Z7155,Z2320,Z2320⟩,⟨Z3353,Z7792,Z3353,Z3353⟩⟩,⟨⟨(R Z676 u30 30),Z4666,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1601 u91 91),Z6358,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2475 u64 64),Z7329,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3589⟩,⟨⟨(R u76 Z801 76),(R (R Z5286 u50 50) u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1814 u100 100),Z6682,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7502 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,(R (R Z5385 u90 90) u107 107),Z864,Z864⟩,⟨(R u117 Z1911 117),Z6897,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2862 117),Z7547,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4259 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R (R Z5611 u50 50) u114 114),Z1108,Z1108⟩,⟨Z2169,Z7021,Z2169,Z2169⟩,⟨(R Z3120 u128 128),Z7707,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4474 u100 100),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1447,(R (R Z5856 u50 50) u114 114),Z1447,Z1447⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z7217 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3427,Z7828,Z3427,Z3427⟩⟩,⟨⟨Z703,(R Z4959 u91 91),Z703,Z703⟩,⟨Z1649,Z6442,Z1649,Z1649⟩,⟨(R u57 Z2522 57),Z7381,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4056,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5434 u91 91) u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u38 Z1950 38),Z6926,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z2941 57),(R Z7578 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4307 u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5666 u50 50) u100 100) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2210,Z7070,Z2210,Z2210⟩,⟨(R Z3233 u64 64),(R Z7743 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4560,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1497 u125 125),Z6094,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2407,Z7262,Z2407,Z2407⟩,Z3472⟩,⟨⟨(R u71 Z740 71),(R Z5012 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z6562 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2638,Z7427,Z2638,Z2638⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R (R Z5494 u50 50) u91 91) u114 114),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z6952,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z7601,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4348 u50 50) u91 91) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u20 Z1183 20),(R Z5754 u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2266 u12 12),(R Z7129 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3322,Z7769,Z3322,Z3322⟩⟩,⟨⟨Z647,(R Z4618 u107 107),Z647,Z647⟩,⟨Z1564,Z6286,Z1564,Z1564⟩,⟨(R Z2448 u107 107),Z7301,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3531⟩,⟨⟨(R Z783 u12 12),(R (R Z5046 u50 50) u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6626,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2665,Z7484,Z2665,Z2665⟩,Z3758⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z4195 u91 91),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1079,(R (R (R Z5553 u50 50) u107 107) u114 114),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6984,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7628,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4415,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1248 57),(R (R (R Z5790 u50 50) u107 107) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2330,Z7167,Z2330,Z2330⟩,⟨Z3373,Z7799,Z3373,Z3373⟩⟩,⟨⟨Z680,(R (R Z4674 u50 50) u114 114),Z680,Z680⟩,⟨(R Z1605 u91 91),Z6374,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2480 u64 64),Z7338,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3595⟩,⟨⟨Z808,(R (R Z5302 u50 50) u114 114),Z808,Z808⟩,⟨Z1819,Z6699,Z1819,Z1819⟩,⟨(R (R u117 Z2771 117) u125 125),Z7515,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5346 u50 50) u90 90) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1827 4),Z6886,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7523 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4223,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1089,(R (R Z5572 u50 50) u114 114),Z1089,Z1089⟩,⟨(R u121 Z2119 121),Z7002,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z7668,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),Z4431,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5806 u50 50) u107 107) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2342 u125 125),Z7185,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,Z7810,Z3384,Z3384⟩⟩,⟨⟨Z686,(R (R Z4691 u50 50) u114 114),Z686,Z686⟩,⟨(R (R Z1630 u30 30) u64 64),Z6394,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2489,(R Z7357 u28 28),Z2489,Z2489⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5407 u50 50) u90 90) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1928 38),Z6905,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2910 120),Z7558,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4268 u90 90) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u118 118),(R Z5624 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2183,Z7035,Z2183,Z2183⟩,⟨(R u62 Z3181 62),Z7715,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4488 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1472 u30 30),Z6042,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2377 126),Z7224,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,Z7843,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4973 u50 50) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u128 128),Z6502,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7399,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4064 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z971 20),(R (R Z5453 u91 91) u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1987 7),Z6932,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z7588 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4322 u91 91) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R (R Z5678 u100 100) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,Z7090,Z2244,Z2244⟩,⟨Z3257,(R Z7749 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z620,Z4583,Z620,Z620⟩,⟨(R u126 Z1536 126),Z6150,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2423,Z7275,Z2423,Z2423⟩,Z3505⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z6594,Z1706,Z1706⟩,⟨Z2645,Z7456,Z2645,Z2645⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4096,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1047 u53 53),Z5511,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2023 71),Z6965,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7608,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4372,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1212 120),Z5761,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u76 Z2287 76),Z7145,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3328,Z7779,Z3328,Z3328⟩⟩,⟨⟨Z653,(R (R Z4628 u50 50) u114 114),Z653,Z653⟩,⟨Z1582,Z6318,Z1582,Z1582⟩,⟨(R Z2453 u107 107),Z7309,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3568⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5216 u50 50) u91 91) u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1771,Z6646,Z1771,Z1771⟩,⟨(R u20 Z2686 20),Z7494,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z5356 u90 90) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u4 Z1834 4),Z6890,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7529 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4228,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1100 u30 30),(R (R Z5589 u100 100) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2151,Z7011,Z2151,Z2151⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7689 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4440,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1358,(R (R Z5826 u50 50) u114 114),Z1358,Z1358⟩,⟨(R Z2347 u125 125),Z7200,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,Z7814,Z3390,Z3390⟩⟩,⟨⟨Z693,(R (R Z4937 u90 90) u91 91),Z693,Z693⟩,⟨Z1635,(R Z6410 u28 28),Z1635,Z1635⟩,⟨(R Z2501 u128 128),Z7366,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5422 u91 91) u107 107),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u38 Z1937 38),Z6918,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z7567,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4279 u90 90) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1128 u118 118),Z5637,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2188,Z7055,Z2188,Z2188⟩,⟨(R u126 Z3205 126),Z7727,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4494 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1481,(R Z6062 u28 28),Z1481,Z1481⟩,⟨(R u126 Z2390 126),Z7241,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,Z7852,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),Z4986,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z6526,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z7411,Z2620,Z2620⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4072,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z977 20),(R (R (R (R Z5475 u50 50) u91 91) u107 107) u114 114),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1995 7),Z6939,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),(R Z7592 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4335 u91 91) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R Z5686 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,Z7100,Z2250,Z2250⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7753 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z628,(R Z4594 u107 107),Z628,Z628⟩,⟨(R Z1547 u90 90),Z6202,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2429,Z7288,Z2429,Z2429⟩,Z3521⟩,⟨⟨Z772,Z5029,Z772,Z772⟩,⟨(R u38 Z1717 38),Z6609,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2649,Z7461,Z2649,Z2649⟩,Z3735⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4104,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u117 Z1056 117),Z5516,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z2045 38),Z6973,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u57 Z3020 57),Z7614,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4384,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),(R (R Z5768 u50 50) u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2316,Z7150,Z2316,Z2316⟩,⟨Z3341,Z7788,Z3341,Z3341⟩⟩,⟨⟨Z665,(R (R Z4651 u50 50) u114 114),Z665,Z665⟩,⟨Z1594,Z6350,Z1594,Z1594⟩,⟨Z2463,Z7323,Z2463,Z2463⟩,Z3574⟩,⟨⟨Z798,(R (R Z5271 u50 50) u114 114),Z798,Z798⟩,⟨(R Z1790 u3 3),Z6666,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u117 Z2758 117),Z7499,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5380 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1839,Z6894,Z1839,Z1839⟩,⟨(R u120 Z2856 120),Z7539,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4247,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1104,(R Z5597 u100 100),Z1104,Z1104⟩,⟨Z2162,Z7018,Z2162,Z2162⟩,⟨Z3117,(R Z7695 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4450,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1365 u28 28),(R (R Z5842 u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z7206,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3422,Z7825,Z3422,Z3422⟩⟩,⟨⟨Z700,(R Z4952 u91 91),Z700,Z700⟩,⟨Z1643,Z6434,Z1643,Z1643⟩,⟨(R Z2506 u128 128),Z7378,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3947,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 Z922 20),(R Z5429 u91 91),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 Z1946 38),(R Z6922 u28 28),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u57 Z2938 57),Z7573,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4291 u50 50) u90 90) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5646,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z7064,Z2198,Z2198⟩,⟨Z3211,(R Z7738 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z595 76),(R Z4555 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1490,Z6078,Z1490,Z1490⟩,⟨Z2402,(R Z7254 u28 28),Z2402,Z2402⟩,Z3469⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4996 u50 50) u100 100) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R Z6542 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z7416,Z2632,Z2632⟩,Z3707⟩⟩,⟨⟨⟨Z194,Z4082,Z194,Z194⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R (R Z5488 u50 50) u91 91) u114 114),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R u71 Z2010 71),Z6947,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),(R Z7596 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4343 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R (R Z5696 u50 50) u100 100) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,Z7120,Z2259,Z2259⟩,⟨Z3319,(R Z7763 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z635,(R Z4602 u107 107),Z635,Z635⟩,⟨Z1557,Z6262,Z1557,Z1557⟩,⟨Z2437,Z7295,Z2437,Z2437⟩,Z3527⟩,⟨⟨(R Z779 u12 12),Z5040,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6615,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2662,Z7470,Z2662,Z2662⟩,Z3754⟩⟩,⟨⟨⟨Z294,Z4120,Z294,Z294⟩,⟨Z1070,(R Z5531 u100 100),Z1070,Z1070⟩,⟨(R (R Z2078 u100 100) u102 102),Z6980,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z3030 57),Z7624,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z450,(R (R Z4399 u50 50) u114 114),Z450,Z450⟩,⟨(R u57 Z1239 57),(R (R Z5778 u50 50) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2321,Z7156,Z2321,Z2321⟩,⟨Z3355,Z7794,Z3355,Z3355⟩⟩,⟨⟨(R Z677 u30 30),Z4667,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1602 u91 91),(R Z6362 u28 28),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2477 u64 64),Z7332,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3591⟩,⟨⟨(R u76 Z802 76),(R (R Z5292 u50 50) u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6686,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7503,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z866 20),(R (R (R Z5391 u50 50) u90 90) u114 114),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u117 Z1914 117),Z6898,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2863 117),Z7548,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4260 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1113,Z5616,Z1113,Z1113⟩,⟨Z2171,Z7025,Z2171,Z2171⟩,⟨(R Z3123 u128 128),Z7708,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4478 u100 100) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1461,(R (R Z5862 u50 50) u114 114),Z1461,Z1461⟩,⟨(R u62 Z2364 62),Z7218,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3428,Z7829,Z3428,Z3428⟩⟩,⟨⟨Z704,(R (R (R Z4960 u50 50) u91 91) u114 114),Z704,Z704⟩,⟨(R Z1654 u128 128),Z6446,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2530 u50 50) u53 53),Z7390,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4059 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R Z5436 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z6927,Z1977,Z1977⟩,⟨(R u57 Z2943 57),Z7581,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4311 u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u7 Z1145 7),(R Z5670 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,Z7073,Z2212,Z2212⟩,⟨(R Z3234 u64 64),(R Z7744 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,Z4564,Z599,Z599⟩,⟨(R Z1498 u125 125),Z6114,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2411,Z7263,Z2411,Z2411⟩,Z3475⟩,⟨⟨(R u71 Z742 71),Z5014,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z6566 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,Z7436,Z2640,Z2640⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4087 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,(R (R (R Z5497 u50 50) u91 91) u114 114),Z1025,Z1025⟩,⟨(R u71 Z2018 71),Z6959,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7602,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4350 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1187 20),(R (R (R Z5755 u50 50) u107 107) u114 114),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2267 u12 12),(R Z7130 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3323,Z7771,Z3323,Z3323⟩⟩,⟨⟨Z649,(R Z4619 u107 107),Z649,Z649⟩,⟨Z1566,Z6294,Z1566,Z1566⟩,⟨(R Z2449 u107 107),Z7302,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3533⟩,⟨⟨(R u76 Z785 76),Z5050,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z6634,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2666,Z7489,Z2666,Z2666⟩,Z3759⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4199,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1080,(R Z5558 u107 107),Z1080,Z1080⟩,⟨(R u57 Z2095 57),Z6985,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z7630,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4419,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),(R (R (R Z5796 u50 50) u107 107) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,Z7168,Z2332,Z2332⟩,⟨Z3375,Z7800,Z3375,Z3375⟩⟩,⟨⟨Z682,(R (R Z4675 u50 50) u114 114),Z682,Z682⟩,⟨Z1606,Z6378,Z1606,Z1606⟩,⟨Z2482,Z7340,Z2482,Z2482⟩,Z3596⟩,⟨⟨Z811,(R (R Z5314 u90 90) u91 91),Z811,Z811⟩,⟨Z1820,Z6702,Z1820,Z1820⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7517,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33850 ok33850)
