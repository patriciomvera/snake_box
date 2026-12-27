import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37853 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 7453340366678639755276) (lf 90117)) (node (lf 22542605918217) (lf 8634031075386093895708) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478226456770) (lf 8633977048683239768122) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 131407411994831) (lf 1103500666968145956) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 221195) (lf 136348770959400) (lf 972881979022753812) (lf 221195)) (node (lf 4362477609) (lf 1035933474257109032) (lf 4362477609) (lf 4362477609)) (node (lf 12544308434414017740820) (lf 8265096220299510841420) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693419988130267224) (lf 12349038672) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1812127763) (lf 1053944576715079738) (lf 828753601907441700) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 102266124582956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853149) (lf 74775045242888) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 747672307484491784) (lf 3260687) (lf 3260687))) (node (node (lf 253975) (lf 15436177510) (lf 101166881488944) (lf 253975)) (node (lf 46734412161093) (lf 13690830900) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071984270166999206) (lf 16845832212) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3178821) (lf 882780298453483528) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597573) (lf 100064886702087) (lf 882787994900283412) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 9150638988642703196188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 12483067962) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657384043480219696) (lf 137999849930790) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 112711552868493) (lf 1008900883859898412) (lf 1044953867785797652) (lf 112711552868493)) (node (lf 12550856883) (lf 13690830888) (lf 12550856883) (lf 12550856883)) (node (lf 122060287918230) (lf 9150639015030982262860) (lf 122060287918230) (lf 122060287918230)) (node (lf 1007725) (lf 134702925742142) (lf 1007725) (lf 1007725))) (node (node (lf 12282224791) (lf 981896878281670732) (lf 7969786163542802956324) (lf 12282224791)) (node (lf 35738356244535) (lf 9150503889449974857772) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 1103486371437723656) (lf 15101321423) (lf 15101321423)) (node (lf 3309861) (lf 6493929528659879837704) (lf 3309861) (lf 3309861))) (node (node (lf 794655) (lf 85768618180636) (lf 1044942878038360132) (lf 794655)) (node (lf 954873085387358340) (lf 1053968763756265524) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500738633) (lf 1130493676490096662) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490125) (lf 8560262102494514708488) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 954848891969896476) (lf 90162772344852) (lf 4630585349)) (node (lf 103915460010125) (lf 100059182432296) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 1008911876358930496) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 111058929401898) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 116553870114827) (lf 7453277321781414592534) (lf 1187979)) (node (lf 11437512784544503578662) (lf 126450683117608) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272277) (lf 123159932829786) (lf 15101272277) (lf 15101272277)) (node (lf 9445858999802391134396) (lf 138003608223814) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 85231410240267290920763402) (lf 14227767307) (lf 882806693175001126) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 126455380754476) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181475939) (lf 1103512759717183496) (lf 7181475939) (lf 7181475939)) (node (lf 3440941) (lf 7010501413119470108680) (lf 3440941) (lf 3440941))) (node (node (lf 1017911383462019235) (lf 85768618278940) (lf 909831583702794302) (lf 1017911383462019235)) (node (lf 48933166964745) (lf 7822338321638029361206) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076801067) (lf 1130534358420930582) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490139) (lf 1071933684510261260) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 94560953106443) (lf 909818389160312852) (lf 319495)) (node (lf 4228243495) (lf 1035927976698888232) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 112163608428616) (lf 6107586579) (lf 6107586579)) (node (lf 2040053) (lf 138000521101360) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 981884783653765174) (lf 7453223280784909303834) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 94564711301164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844703002650) (lf 1117019159478976612) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3514795) (lf 138004279394384) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 1117015861950873696) (lf 1044926379995037734) (lf 8043618172539877081226)) (node (lf 1153027620231119024) (lf 918839882200645684) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 1130514566540247052) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 828759097586614280) (lf 3473719) (lf 3473719))) (node (node (lf 56628540153895) (lf 7822284264148849655836) (lf 1071984262045827152) (lf 56628540153895)) (node (lf 1044953874296242312) (lf 123157516910646) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315742765) (lf 1130531060154433562) (lf 7315742765) (lf 7315742765)) (node (lf 3424615) (lf 7969732107153134878732) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548871) (lf 3506553) (lf 909804095912099852) (lf 548871)) (node (lf 57727112241161) (lf 8634058096983858167836) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058123378647646346) (lf 112162668904506) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 1103512761596231716) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1269899) (lf 94567060111404) (lf 972885277557686292) (lf 1269899)) (node (lf 864788446912544912) (lf 918844280247222312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269854716114) (lf 116561923440716) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445854497302812360920) (lf 138003206307928) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013756563) (lf 12483387450) (lf 8560036937906308562980) (lf 12013756563)) (node (lf 1126004373065261234) (lf 8265006130714777223212) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832804045) (lf 1130488177992351752) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 855758700151996424) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 16644104312) (lf 1044936280431722544) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 1053958868151468084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 16442245140) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 909801896486158344) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 774704900767711243) (lf 972859988789870612) (lf 1597575)) (node (lf 24741897609229) (lf 819749693805658152) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 128655343566906) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 137999850012710) (lf 974899) (lf 974899))) (node (node (lf 112711552966797) (lf 1053936880133685292) (lf 7453178242589612261398) (lf 112711552966797)) (node (lf 12550824083) (lf 1035944469373550632) (lf 12550824083) (lf 12550824083)) (node (lf 135254830104726) (lf 1008922871475208276) (lf 135254830104726) (lf 135254830104726)) (node (lf 2056413) (lf 1130534361105285182) (lf 2056413) (lf 2056413))) (node (node (lf 5972877333) (lf 1053954472319729740) (lf 972878685588357156) (lf 5972877333)) (node (lf 11732412989545260630046) (lf 9150539918246993887276) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843297) (lf 134699301781512) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 7453160220494521352200) (lf 3260711) (lf 3260711))) (node (node (lf 794641) (lf 10469310492) (lf 127555697705030) (lf 794641)) (node (lf 98531217785703672605851654) (lf 16643981364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032745) (lf 1130500273559961622) (lf 8121032745) (lf 8121032745)) (node (lf 3244369) (lf 747674506507747340) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 981870490002604060) (lf 882795691481792532) (lf 2483200005)) (node (lf 1062946280693858444) (lf 119852807651368) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 1053947873035321408) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 134705744511018) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 123154631229492) (lf 101165136740374) (lf 1695889)) (node (lf 101717107957911) (lf 1117019159478976552) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 126458467762266) (lf 16711950553) (lf 16711950553)) (node (lf 141303889002688) (lf 138004682096710) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 87421711769747) (lf 119853479051275) (lf 972878685722574886) (lf 87421711769747)) (node (lf 175926223028272) (lf 837769590141796404) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1130485979237498892) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 7969732104954111623176) (lf 3178801) (lf 3178801))) (node (node (lf 55528894308389) (lf 10469408796) (lf 107757508804676) (lf 55528894308389)) (node (lf 44535120437257) (lf 112162400469046) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288167125515646877738) (lf 84670650073114) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3318163) (lf 6051225687487578062860) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 109960223064104) (lf 111055640805396) (lf 1368199)) (node (lf 12819243183) (lf 918836583665713192) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 9150566955237920948296) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 1130534360165761072) (lf 8121147447) (lf 8121147447))) (node (node (lf 139273) (lf 1035927979182309430) (lf 909811792090578970) (lf 139273)) (node (lf 9076653868811560468630) (lf 11543150636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 16643981412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 1103512766159634536) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 15033171979) (lf 909823886718533674) (lf 15944730714125)) (node (lf 5033730115) (lf 1035933474257109044) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 1130534357749841932) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473723) (lf 7969786148149640167432) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120682653817520134) (lf 9150449837458353291292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979639883) (lf 126456051843126) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693645) (lf 1103478676735262756) (lf 7315693645) (lf 7315693645)) (node (lf 3441003) (lf 7969741114352389636108) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3375485) (lf 1044912086343876620) (lf 286739)) (node (lf 57727649128457) (lf 9150593952646429409308) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921869) (lf 116560715481146) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976913) (lf 1103478676869480486) (lf 7449976913) (lf 7449976913))) (node (node (lf 24740957888517) (lf 900814492802809900) (lf 972888576092618772) (lf 24740957888517)) (node (lf 105564995944592) (lf 1117002666804314152) (lf 105564995944592) (lf 105564995944592)) (node (lf 14967054547) (lf 123158993305676) (lf 14967054547) (lf 14967054547)) (node (lf 9445854496202495295672) (lf 134705745166440) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3557007381) (lf 109960223293512) (lf 972867685371428900) (lf 3557007381)) (node (lf 1126004372998078618) (lf 105564659515436) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034767) (lf 1130494775062216712) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 74772159561736) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 85765396955164) (lf 909823886718713904) (lf 6375858207)) (node (lf 117111747289283) (lf 14630469684) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498665) (lf 134704670638100) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342663) (lf 1044909887320539144) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 85771235524636) (lf 84665214124052) (lf 1335443)) (node (lf 59926403915789) (lf 954857684640038952) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 8265060184905422045248) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1130534359494672422) (lf 811091) (lf 811091))) (node (node (lf 7527046286980976582794) (lf 11543085067) (lf 6494001593950499291158) (lf 7527046286980976582794)) (node (lf 11363716796102272647188) (lf 1008926169741606952) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510288981) (lf 1053958868151599188) (lf 6510288981) (lf 6510288981)) (node (lf 2105565) (lf 138001863278660) (lf 2105565) (lf 2105565))) (node (node (lf 172041) (lf 981901276328181844) (lf 1044925280483409956) (lf 172041)) (node (lf 106115691372719) (lf 119858310889516) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315920) (lf 134699301863432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457321) (lf 8559964864919107715080) (lf 3457321) (lf 3457321))) (node (node (lf 2617548835) (lf 774704904525938716) (lf 122058139484240) (lf 2617548835)) (node (lf 1646665) (lf 8486340043499488362550) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 1130507970141470742) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424597) (lf 855760899175251980) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 85771235917852) (lf 972867685371379732) (lf 11074084997)) (node (lf 1433647) (lf 426024) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 126456722931776) (lf 5436448841) (lf 5436448841)) (node (lf 1859795) (lf 138001058758704) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 136348502523956) (lf 882787995034877974) (lf 1302663)) (node (lf 101717107859607) (lf 16643981352) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762026697) (lf 1035951066443448416) (lf 136903762026697) (lf 136903762026697)) (node (lf 3219847) (lf 1103509465611436106) (lf 3219847) (lf 3219847))) (node (node (lf 120407060603027) (lf 1117012563684425818) (lf 7453340380972290916390) (lf 120407060603027)) (node (lf 141300197744825) (lf 100062269456436) (lf 141300197744825) (lf 141300197744825)) (node (lf 1053968771877191842) (lf 1130494775330652172) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3375413) (lf 747672309632122888) (lf 3375413) (lf 3375413))) (node (node (lf 88255274378863047984037892) (lf 100066027552796) (lf 972885277557784644) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 8634031089679745056822) (lf 57729796874249) (lf 57729796874249)) (node (lf 1126030764565946594) (lf 138001058578458) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3514795) (lf 7231817308207136849932) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 116553870016523) (lf 96762392346644) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 1053944574500093992) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 123158724870216) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 107764488560708) (lf 16712130743) (lf 16712130743))) (node (node (lf 663569) (lf 900822189384204346) (lf 101165405175834) (lf 663569)) (node (lf 136352328261814) (lf 8264961094718503436332) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675210) (lf 137999045009434) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 5682227753418909384712) (lf 3195149) (lf 3195149))) (node (node (lf 103364630364300) (lf 128649974808587) (lf 127555697705002) (lf 103364630364300)) (node (lf 6644359235) (lf 918844280247222324) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777123) (lf 134701180551188) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244351) (lf 909828288926007304) (lf 3244351) (lf 3244351))) (node (node (lf 127005875298467) (lf 8265060165114212745244) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385855918090) (lf 7822284280641524072506) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726061) (lf 138001058660388) (lf 15906726061) (lf 15906726061)) (node (lf 3408241) (lf 1044912086343565324) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 82466190835732) (lf 1106053)) (node (lf 58827831877675) (lf 1116978477548732444) (lf 58827831877675) (lf 58827831877675)) (node (lf 12248998395249496195084) (lf 119859250413626) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315529777) (lf 1130507971215212582) (lf 7315529777) (lf 7315529777))) (node (node (lf 81000834017446539126980612) (lf 981879282806915079) (lf 118753162035220) (lf 81000834017446539126980612)) (node (lf 3557187603) (lf 1008918473160097832) (lf 3557187603) (lf 3557187603)) (node (lf 16577667223) (lf 13691027532) (lf 16577667223) (lf 16577667223)) (node (lf 1007675) (lf 1130511271360757822) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 13422878792) (lf 7231916400593078714404) (lf 1237015)) (node (lf 12953559213) (lf 8265060173910305767468) (lf 12953559213) (lf 12953559213)) (node (lf 1576312102422429726) (lf 1130500272620437512) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3522845) (lf 1071931485487005704) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 918820090991149084) (lf 8560262124484747264048) (lf 12819095703)) (node (lf 117111747289221) (lf 126450683117620) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500754985) (lf 138004279394324) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260747) (lf 8191264170624869285896) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 900805692213133323) (lf 909811792090447892) (lf 1089541)) (node (lf 11068532859376786243596) (lf 1035922479140667432) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449747535) (lf 9150539929242110165056) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 16845832234) (lf 2023669) (lf 2023669))) (node (node (lf 385055) (lf 109960223064116) (lf 909809593067323414) (lf 385055)) (node (lf 30239992635415) (lf 14630469672) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 128657088397396) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007229) (lf 138002265882694) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 1117009264881107028) (lf 7453277330577507614758) (lf 1269787)) (node (lf 7084410014100092207262) (lf 123156845821996) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140752589668568) (lf 1103503963624030216) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244331) (lf 6125057697579801018376) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 864776894657495068) (lf 1044957171689521246) (lf 12013838499)) (node (lf 40136939708425) (lf 7527136373262611120182) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 134700241387542) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359067) (lf 76971182817292) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 1116978478555529244) (lf 101166210138132) (lf 13221798021)) (node (lf 7449485359) (lf 954863182198259752) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 7822338331533634011208) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 134701986136112) (lf 991349) (lf 991349))) (node (node (lf 1695903) (lf 837769595577647158) (lf 1044917583901933590) (lf 1695903)) (node (lf 100617327796375) (lf 918828887084269612) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905947) (lf 126458870415456) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 138003205521488) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 123154631262304) (lf 909818389563260966) (lf 6862900449933387776138)) (node (lf 869299194305118384) (lf 981886979388424244) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076773038304280612) (lf 134702523580428) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506485) (lf 8560036922513145774088) (lf 3506485) (lf 3506485))) (node (node (lf 11074289796) (lf 8264979100320919928860) (lf 118753162035270) (lf 11074289796)) (node (lf 128106595131529) (lf 119858981978166) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1130514567479771162) (lf 1941613) (lf 1941613)) (node (lf 3457381) (lf 7969687071156861091852) (lf 3457381) (lf 3457381)))) (node (node (node (lf 109960357789828) (lf 126452897726504) (lf 111063023042580) (lf 109960357789828)) (node (lf 4362477615) (lf 954868679756480552) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 126457259802696) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 134703731900490) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 1008908577555300359) (lf 8191210137324945391642) (lf 11879456905)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 134705744666728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 7969624018563054534664) (lf 3326221) (lf 3326221))) (node (node (lf 990895282651873420) (lf 1138788) (lf 111056043720746) (lf 990895282651873420)) (node (lf 14161633475) (lf 954875276826345524) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 16844668948) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440961) (lf 1044936277747367944) (lf 3440961) (lf 3440961))) (node (node (lf 1035927981061849222) (lf 9150503880653881835548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206375243971) (lf 8633941019886220738618) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 1130511269615927332) (lf 7449960551) (lf 7449960551)) (node (lf 3359091) (lf 882806691430170636) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 7453367388276404027404) (lf 155653)) (node (lf 57727112241189) (lf 9150539909450900865052) (lf 57727112241189) (lf 57727112241189)) (node (lf 8043708269824413548682) (lf 109963645616186) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994799) (lf 1103503965503078436) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 352267) (lf 1105960) (lf 107756837699604) (lf 352267)) (node (lf 91880723694654925561987088) (lf 1053947873035026472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308436063486509076) (lf 954875277900152908) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905775456441) (lf 16845832272) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403111059) (lf 1116994971229945914) (lf 7453232293481722200100) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 7527136367765052981292) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305045) (lf 137997836255240) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 74769609424904) (lf 3293455) (lf 3293455))) (node (node (lf 516127) (lf 1117021359777448042) (lf 909828291610361904) (lf 516127)) (node (lf 55530505183301) (lf 1008922871206674484) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108013067185963174) (lf 138001460477972) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3195205) (lf 882780299124572168) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138823) (lf 123154362793995) (lf 82468069883924) (lf 1138823)) (node (lf 1417261) (lf 128653330300956) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 8634112156672061128762) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007735) (lf 1103492970520854566) (lf 1007735) (lf 1007735))) (node (node (lf 95118293049477) (lf 94567060504620) (lf 6051225692985136201750) (lf 95118293049477)) (node (lf 12282388643) (lf 981901273039798312) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568621060246) (lf 128656551526476) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 208915397509228) (lf 138001460625470) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 819742003734659206) (lf 1008918476045942860) (lf 8560081973902582349860) (lf 819742003734659206)) (node (lf 96111964126363120197550110) (lf 8265096202707324796972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070927) (lf 1130507969201946632) (lf 14967070927) (lf 14967070927)) (node (lf 3162407) (lf 828744803935240200) (lf 3162407) (lf 3162407))) (node (node (lf 532509) (lf 1035913683047612444) (lf 111063023042630) (lf 532509)) (node (lf 954875284410613892) (lf 15435874356) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500738601) (lf 1103473178237517846) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539277) (lf 675616911396077580) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1409392645) (lf 954848888546885643) (lf 792723697592205332) (lf 1409392645)) (node (lf 130303739076749) (lf 105557411659816) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 8634085138372831739968) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 138002265882666) (lf 2056439) (lf 2056439))) (node (node (lf 1187975) (lf 116557561364532) (lf 792716003158392854) (lf 1187975)) (node (lf 11437512784544503578646) (lf 128649974808616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564368585) (lf 1117012562409193562) (lf 14564368585) (lf 14564368585)) (node (lf 17249018081) (lf 134705744511046) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590831888008332066826) (lf 14228217940) (lf 101166210400294) (lf 85232590831888008332066826)) (node (lf 860289795624386718) (lf 9150638997438796218412) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778806339) (lf 1130534357481406472) (lf 6778806339) (lf 6778806339)) (node (lf 3457325) (lf 738665110377365512) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 1035913683047710748) (lf 7969903271426765963326) (lf 1351717)) (node (lf 57729259986953) (lf 918834386253217846) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 1130493676758532122) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539291) (lf 5682272791614206427148) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 94567328481320) (lf 91264834125844) (lf 581639)) (node (lf 7449468967) (lf 1053942375476805672) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 954873078876897352) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 1103500667773452336) (lf 2007253) (lf 2007253))) (node (node (lf 139277) (lf 1008906378532012043) (lf 828753601236353050) (lf 139277)) (node (lf 9076653869361651925142) (lf 1035922479140732972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388194831515674) (lf 15435874404) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 134706147213392) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 1117015860944044043) (lf 8560262118987189125158) (lf 1286173)) (node (lf 1153027620096901296) (lf 954868679756480564) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029942616135) (lf 134699570298892) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359035) (lf 7010555456314998652936) (lf 3359035) (lf 3359035))) (node (node (lf 56628540137507) (lf 8043645193033766928412) (lf 56628540137507) (lf 56628540137507)) (node (lf 127557845983368) (lf 1035927976699265078) (lf 127557845983368) (lf 127557845983368)) (node (lf 893029) (lf 1130534358689366042) (lf 893029) (lf 893029)) (node (lf 3457383) (lf 8560027917512914272268) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3539321) (lf 7969903243938975268876) (lf 155659)) (node (lf 26940786647049) (lf 9150566931048665137180) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058124478159274122) (lf 8265096210403906191418) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407344681134) (lf 1130534359360454692) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1663115) (lf 94567328546860) (lf 111055641034772) (lf 1663115)) (node (lf 105564995961004) (lf 954873077803057192) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098997070630109380) (lf 1008918473428697164) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812360888) (lf 134705074077790) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161240211) (lf 12885426187) (lf 792723697592254500) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 864785693166534700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832803997) (lf 1103472077786349576) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 882780298318872584) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 16643981323) (lf 1071957878195994672) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 1117009263874179124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274597) (lf 138002265882644) (lf 7047274597) (lf 7047274597)) (node (lf 3227975) (lf 74772159971336) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 774704907143184412) (lf 1044917583901540372) (lf 1204363)) (node (lf 59926403964965) (lf 837764092583575592) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097464460) (lf 136351925076026) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007715) (lf 1103500667102363686) (lf 1007715) (lf 1007715))) (node (node (lf 6346382602072256233604) (lf 1116987273641295879) (lf 6493992586751244533782) (lf 6346382602072256233604)) (node (lf 837769598262853778) (lf 1053958868151468072) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777753) (lf 9150593983432754987092) (lf 1777753) (lf 1777753)) (node (lf 2056381) (lf 138001863196740) (lf 2056381) (lf 2056381))) (node (node (lf 188425) (lf 1117004867103031372) (lf 1044936279626416164) (lf 188425)) (node (lf 106115691405495) (lf 116559775957036) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510338137) (lf 137997836664840) (lf 6510338137) (lf 6510338137)) (node (lf 3309863) (lf 675614716265152520) (lf 3309863) (lf 3309863))) (node (node (lf 794689) (lf 774704901304713244) (lf 111063023091786) (lf 794689)) (node (lf 12027736542807803314182) (lf 7527109351664846848054) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047028777) (lf 134702523662358) (lf 7047028777) (lf 7047028777)) (node (lf 3342673) (lf 76968632680460) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630683653) (lf 1008892084880637963) (lf 90164651393044) (lf 4630683653)) (node (lf 1062952877965025420) (lf 123151745187880) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040845519) (lf 1116998268758032448) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 138004682096682) (lf 2056419) (lf 2056419))) (node (node (lf 1302667) (lf 9060515892) (lf 972878684648833046) (lf 1302667)) (node (lf 105015777091751) (lf 15435874344) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 9150639022727563657306) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 134703731048522) (lf 3162371) (lf 3162371))) (node (node (lf 102815008792731) (lf 119856096378970) (lf 999900283486847014) (lf 102815008792731)) (node (lf 106115691421881) (lf 918834384642424884) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 1130488178260787212) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 8560027915313891016712) (lf 3211569) (lf 3211569))) (node (node (lf 55528894341157) (lf 7527091322972686172188) (lf 972885277557702724) (lf 55528894341157)) (node (lf 48933166948361) (lf 8265096208204882935862) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407546245347) (lf 137999044395034) (lf 131407546245347) (lf 131407546245347)) (node (lf 3408225) (lf 6125012663782550487052) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 112155286634507) (lf 101166881308692) (lf 1122313)) (node (lf 16040468655) (lf 954865381221548072) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 119860189937736) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 134702926594110) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 1053942377691824182) (lf 84667764391962) (lf 3288473609)) (node (lf 136902151184567) (lf 6863008545114027376684) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 128658296356966) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 1130534363923857512) (lf 3293449) (lf 3293449))) (node (node (lf 1946329101) (lf 15033524320) (lf 972874282441244714) (lf 1946329101)) (node (lf 5570601027) (lf 1053947873035026484) (lf 5570601027) (lf 5570601027)) (node (lf 65428391780423) (lf 134700240912404) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506491) (lf 8560081958509419560968) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120685952419553286) (lf 105563585773596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979607107) (lf 128655075131446) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693613) (lf 792723702625468452) (lf 7315693613) (lf 7315693613)) (node (lf 3457387) (lf 101164465340428) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3391869) (lf 693636807732150292) (lf 548883)) (node (lf 10920940892388331929636) (lf 123155772080156) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 42336231399437) (lf 8265123232001670463546) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944145) (lf 1130500274633703462) (lf 7449944145) (lf 7449944145))) (node (node (lf 42334217805837) (lf 918828887084204043) (lf 999910174259494932) (lf 42334217805837)) (node (lf 1466419) (lf 13422362664) (lf 1466419) (lf 1466419)) (node (lf 14564352151) (lf 1035940071327170636) (lf 14564352151) (lf 14564352151)) (node (lf 2056315) (lf 127555697860712) (lf 2056315) (lf 2056315))) (node (node (lf 5704491029) (lf 109957874253835) (lf 1044925280483098660) (lf 5704491029)) (node (lf 12953559227) (lf 7822320301741961707564) (lf 12953559227) (lf 12953559227)) (node (lf 12913153249393756454942) (lf 134699301552136) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 972852292208459784) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 819740897712603164) (lf 909823887121399856) (lf 10671579287)) (node (lf 117111747322053) (lf 123152013983796) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121032807) (lf 118755510910996) (lf 8121032807) (lf 8121032807)) (node (lf 3408201) (lf 1071931485487415304) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597587) (lf 819740903416971292) (lf 101165404733460) (lf 1597587)) (node (lf 11068532859376786292772) (lf 981879282806915112) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465227) (lf 918839883811356736) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 134701985955882) (lf 811059) (lf 811059))) (node (node (lf 7527046286980775231620) (lf 100064886702132) (lf 828753600967917590) (lf 7527046286980775231620)) (node (lf 1387172460461588500) (lf 119853479051304) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426865737) (lf 1117009263874310228) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105533) (lf 1130525565414785092) (lf 2105533) (lf 2105533))) (node (node (lf 729109) (lf 1008922871206674443) (lf 101166210170918) (lf 729109)) (node (lf 106115691372703) (lf 1008900881242652716) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958095064) (lf 137997836746760) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522857) (lf 6051225685288554807304) (lf 3522857) (lf 3522857))) (node (node (lf 2885984291) (lf 9150359765465805717532) (lf 127555697705040) (lf 2885984291)) (node (lf 44535120453701) (lf 8633913996089433210934) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644907238) (lf 1130511268676403222) (lf 16644907238) (lf 16644907238)) (node (lf 3473749) (lf 882782497342128140) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 1053928081825431559) (lf 1044925280483049492) (lf 13221568645)) (node (lf 3288719403) (lf 837769590141796392) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 9150639008433912496192) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 1130507971886301232) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 1105972) (lf 882787995705966614) (lf 1433735)) (node (lf 135802102669463) (lf 819749693805723692) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930377) (lf 1053965465221365856) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 1103512764146368586) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 14630469643) (lf 7453367402570055188518) (lf 120409073885339)) (node (lf 141300197744817) (lf 12214255668) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930430971973) (lf 137998104870924) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391797) (lf 7453232278088559411208) (lf 3391797) (lf 3391797))) (node (node (lf 94569074278532) (lf 7527109337371195686940) (lf 1044942872669454404) (lf 94569074278532)) (node (lf 99135754527527676485861384) (lf 9150539923744552026166) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1126030764565946570) (lf 1130507970409906202) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3375461) (lf 693631313126834188) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79174032212100) (lf 123154362794024) (lf 972874282441244692) (lf 79174032212100)) (node (lf 1071961176731410598) (lf 1116994970222805032) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698569875) (lf 1117002666804543560) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 16443179078) (lf 2023655) (lf 2023655))) (node (node (lf 5436219409) (lf 954865384644313146) (lf 972878684917268506) (lf 5436219409)) (node (lf 16644513974) (lf 819749696892747820) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956933029675162) (lf 138001460928574) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 7010393326728413020168) (lf 3244301) (lf 3244301))) (node (node (lf 120956816408716) (lf 136348502524004) (lf 909831583300042794) (lf 120956816408716)) (node (lf 13624713411) (lf 954873077803057204) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 137999715434516) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277119) (lf 101164197216264) (lf 3277119) (lf 3277119))) (node (node (lf 127005875364007) (lf 918820092602056732) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 8043645209526441345082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 1103486373316771876) (lf 15906480301) (lf 15906480301)) (node (lf 3441009) (lf 7453277316283856453644) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 792716001010696212) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 10469802012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124497688531386380) (lf 123157785346106) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7047094321) (lf 1103489671985922086) (lf 7047094321) (lf 7047094321))) (node (node (lf 95117487743109) (lf 981879282806915083) (lf 122052099571732) (lf 95117487743109)) (node (lf 3959873587) (lf 112156897542184) (lf 3959873587) (lf 3959873587)) (node (lf 14967005335) (lf 8634112166567665778764) (lf 14967005335) (lf 14967005335)) (node (lf 2056427) (lf 134702925660222) (lf 2056427) (lf 2056427))) (node (node (lf 10256632915856606773254) (lf 954875276826345483) (lf 792723699068698660) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 918828888695078956) (lf 12953559197) (lf 12953559197)) (node (lf 15101321435) (lf 134702523547656) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 5682272789415183171592) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 954848888546983964) (lf 104465953243198) (lf 14966579351)) (node (lf 954875284611965122) (lf 128649974808628) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8121032805) (lf 138004682096660) (lf 8121032805) (lf 8121032805)) (node (lf 3375437) (lf 8781559980984648679432) (lf 3375437) (lf 3375437)))) (node (node (node (lf 872488965) (lf 900805696709787676) (lf 84667764260884) (lf 872488965)) (node (lf 97318390243469) (lf 1053936877918584872) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 116561118134336) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 138001460477994) (lf 2056437) (lf 2056437))) (node (node (lf 647199) (lf 109955995041803) (lf 828759098526138390) (lf 647199)) (node (lf 34638307581975) (lf 123152013983784) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288969) (lf 136353669906516) (lf 6510288969) (lf 6510288969)) (node (lf 1941725) (lf 16442327110) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 1117009265149542484) (lf 7969786164642314584102) (lf 50031738724379)) (node (lf 864796144299327662) (lf 1053936877919043628) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 140752589652184) (lf 1130525561388253192) (lf 140752589652184) (lf 140752589652184)) (node (lf 3260715) (lf 738665108498317320) (lf 3260715) (lf 3260715))) (node (node (lf 15235063971) (lf 918820090991247388) (lf 1071984267011932264) (lf 15235063971)) (node (lf 48933703852103) (lf 105565330604086) (lf 48933703852103) (lf 48933703852103)) (node (lf 16644907208) (lf 137998776270870) (lf 16644907208) (lf 16644907208)) (node (lf 3391835) (lf 972854491231715340) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 1116978478823964700) (lf 855775192826560532) (lf 1105927)) (node (lf 3154468903) (lf 981884780365135912) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 8265060189303468556360) (lf 6107603027) (lf 6107603027)) (node (lf 958565) (lf 138000521019440) (lf 958565) (lf 958565))) (node (node (lf 1695919) (lf 918834388870463542) (lf 1044917583902015510) (lf 1695919)) (node (lf 105015642742935) (lf 954857684640104492) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 128657893703776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 138003608223824) (lf 3350935) (lf 3350935))) (node (node (lf 8043492070650799079562) (lf 1035951068658057312) (lf 7969903258232626429990) (lf 8043492070650799079562)) (node (lf 9445602264933595545776) (lf 1035930175722176564) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678058756990325784612) (lf 1103486371706159116) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522869) (lf 855758700152176648) (lf 3522869) (lf 3522869))) (node (node (lf 94569074278532) (lf 8633913981795782049820) (lf 127550328799302) (lf 94569074278532)) (node (lf 128107668906121) (lf 1008906378800791606) (lf 128107668906121) (lf 128107668906121)) (node (lf 893035) (lf 137999044706330) (lf 893035) (lf 893035)) (node (lf 3506533) (lf 6493992581253686394892) (lf 3506533) (lf 3506533)))) (node (node (node (lf 109960827576454) (lf 126453166161960) (lf 12348686356) (lf 109960827576454)) (node (lf 35737416605737) (lf 981890277923356712) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308436063486623812) (lf 9150639012831959007304) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466164312) (lf 111063023444042) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 96766755176584) (lf 1008908580441292858) (lf 909811792090808346) (lf 96766755176584)) (node (lf 34638576050203) (lf 837764095402262572) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 1130480481410842632) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 675614712372822024) (lf 3162383) (lf 3162383))) (node (node (lf 120958896808076) (lf 1053968765970890854) (lf 972888576092618794) (lf 120958896808076)) (node (lf 15235375299) (lf 112156897542196) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 134701985955860) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473729) (lf 1071957875511640072) (lf 3473729) (lf 3473729))) (node (node (lf 1035927981531652230) (lf 112160655638556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314784459) (lf 9150449853951027707962) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960527) (lf 134701180829732) (lf 7449960527) (lf 7449960527)) (node (lf 3506547) (lf 909828289194442764) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 7969876222341210996748) (lf 286725)) (node (lf 26940786663433) (lf 116558702215196) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 918836585276473402) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344877774) (lf 1130525563267301412) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 614411) (lf 327691) (lf 909834881834975252) (lf 614411)) (node (lf 106114751783085) (lf 1116998268757737512) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510599237829) (lf 8486457149184428113996) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303956185273) (lf 134704671424600) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013723795) (lf 1116994971498381370) (lf 747687703466000420) (lf 12013723795)) (node (lf 103916399648923) (lf 7822284272944942678060) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 1103464381204840456) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 792708304429285384) (lf 3326223) (lf 3326223))) (node (node (lf 778271) (lf 15704342539) (lf 101166881570864) (lf 778271)) (node (lf 55531042054213) (lf 116554944118836) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365787996326) (lf 107760394469396) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3227973) (lf 7969876220142187741192) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 85771235426332) (lf 909809593067159572) (lf 1204359)) (node (lf 26941055131685) (lf 136349911810076) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 126456320278586) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974947) (lf 1130514568285077542) (lf 974947) (lf 974947))) (node (node (lf 112710479093893) (lf 94564711235595) (lf 693636808805924886) (lf 112710479093893)) (node (lf 12282388627) (lf 1008922871206674472) (lf 12282388627) (lf 12282388627)) (node (lf 135254427451542) (lf 136353133035596) (lf 135254427451542) (lf 135254427451542)) (node (lf 2105595) (lf 1103500668712976446) (lf 2105595) (lf 2105595))) (node (node (lf 188437) (lf 112159514984524) (lf 909828290805055524) (lf 188437)) (node (lf 11732417495893935505438) (lf 954857685714108460) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070879) (lf 1103489669972656136) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 7231799291609604079624) (lf 3211559) (lf 3211559))) (node (node (lf 794653) (lf 1053928081825529884) (lf 12348686406) (lf 794653)) (node (lf 954875284611965060) (lf 1117021358502264884) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 57731139051561) (lf 1130494776001740822) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178833) (lf 693631310173995020) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 954848892238331932) (lf 101166075904020) (lf 2483134469)) (node (lf 846773498580074636) (lf 112155286732840) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 123158187999296) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 16844980266) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 119852807651339) (lf 7969786155846221561878) (lf 1302673)) (node (lf 11437512780695877238806) (lf 136347495727144) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885013) (lf 14630551642) (lf 16711885013) (lf 16711885013)) (node (lf 17249018049) (lf 138004279394374) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897477251082) (lf 1008926169741606923) (lf 909828290939273254) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 128654404042796) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 134699569807372) (lf 7181492323) (lf 7181492323)) (node (lf 3506477) (lf 7453223270889304653832) (lf 3506477) (lf 3506477))) (node (node (lf 29140078370853) (lf 1053928081825628188) (lf 8191264200311683235902) (lf 29140078370853)) (node (lf 48933703852101) (lf 8486421108292781178934) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261609034) (lf 1130494776270176282) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3162463) (lf 6493929530858903093260) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1122439) (lf 9060122664) (lf 972868784883023892) (lf 1122439)) (node (lf 7449600047) (lf 12214255656) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 9150539933640156676168) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 1130525564072607792) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1008906381418037302) (lf 7453232287984164061210) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 1053936877918650412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 1117021358502264932) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 138004682096720) (lf 3178761) (lf 3178761))) (node (node (lf 1946378261) (lf 1117015862219309152) (lf 8781623047872106397734) (lf 1946378261)) (node (lf 1597507) (lf 1008911876090232884) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 1130525561656688652) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391803) (lf 792708305905909768) (lf 3391803) (lf 3391803))) (node (node (lf 88858040197222780681601030) (lf 864776897073512476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1053942375477182518) (lf 1663051) (lf 1663051)) (node (lf 893005) (lf 1103473179177041956) (lf 893005) (lf 893005)) (node (lf 3359083) (lf 828753600296828940) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 8191264172823892541452) (lf 286731)) (node (lf 57727649128485) (lf 1008892085149630492) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 954865382295502906) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 134701314818086) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 819749699509993516) (lf 5369282580) (lf 1155085)) (node (lf 97318457409680) (lf 109957874253864) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098999269653364932) (lf 8486511192379956658252) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445854497302812229816) (lf 122058139721822) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 945853788618670227) (lf 954873081225707592) (lf 101166075953188) (lf 945853788618670227)) (node (lf 1126004373065261210) (lf 8486367059599694495788) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832738461) (lf 1130493675550572552) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 74771488473096) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 16644137080) (lf 7453340386469849055280) (lf 4228112407)) (node (lf 112713432342723) (lf 14227767348) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500755045) (lf 16442327060) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260743) (lf 972852292208869384) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 85770967089180) (lf 738675003700232212) (lf 1335435)) (node (lf 59926403964941) (lf 864785690750451752) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 9150485886046581620800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007699) (lf 1130525563401519142) (lf 1007699) (lf 1007699))) (node (node (lf 7526974222789667537028) (lf 1116987274648551468) (lf 828752501456273430) (lf 7526974222789667537028)) (node (lf 1387172460461703204) (lf 1117009263874179112) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287332425) (lf 123159530176596) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105589) (lf 134703328395332) (lf 2105589) (lf 2105589))) (node (node (lf 729111) (lf 13690830859) (lf 7453340379872779288612) (lf 729111)) (node (lf 106115691405487) (lf 8634058105779951190060) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510338129) (lf 1103492968507588616) (lf 6510338129) (lf 6510338129)) (node (lf 3326247) (lf 7969669054559328321544) (lf 3326247) (lf 3326247))) (node (node (lf 10625756967207314882576) (lf 7822194192156302082076) (lf 1044946176573243466) (lf 10625756967207314882576)) (node (lf 12027736546106405347334) (lf 8043618185729653817398) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500509225) (lf 101165137092630) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375445) (lf 792710503452540940) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630814725) (lf 1008892087766876188) (lf 909817289648668692) (lf 4630814725)) (node (lf 1062952877763625100) (lf 6711312424) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783569098) (lf 12885721152) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056403) (lf 134702523875376) (lf 2056403) (lf 2056403))) (node (node (lf 1433739) (lf 6711312395) (lf 1044936278686892054) (lf 1433739)) (node (lf 105015777091735) (lf 1117021358502264872) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493385) (lf 128657491050586) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 138002265931850) (lf 3187075) (lf 3187075))) (node (node (lf 120407194837147) (lf 1053962168901124186) (lf 1044936279760633894) (lf 120407194837147)) (node (lf 106115691421873) (lf 954863182198259764) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442819) (lf 1103472078054785036) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 6494001586253917896712) (lf 3244337) (lf 3244337))) (node (node (lf 55528894275589) (lf 819740900799725596) (lf 1044942872669372484) (lf 55528894275589)) (node (lf 57729259970569) (lf 954863183272247350) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962059) (lf 1130500273828397082) (lf 131407411962059) (lf 131407411962059)) (node (lf 3440993) (lf 693631311247785996) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2751602697) (lf 116553870016519) (lf 882802288551657492) (lf 2751602697)) (node (lf 12819226791) (lf 981886979388424232) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 1008916274405441608) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 138001461477438) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 1116992772475125814) (lf 7453277323980437848090) (lf 5435957257)) (node (lf 12886417590) (lf 7527091331768779194412) (lf 12886417590) (lf 12886417590)) (node (lf 122610245001371) (lf 136354877866086) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 630578715964833800) (lf 3326217) (lf 3326217))) (node (node (lf 1279038238836817932) (lf 126452897726564) (lf 1044931877552914474) (lf 1279038238836817932)) (node (lf 5033746499) (lf 1116998268757737524) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 137998775795732) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522875) (lf 882806691161735176) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952352403462) (lf 9150485866255372320796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 136351656640566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 1130500274499485732) (lf 7315497005) (lf 7315497005)) (node (lf 3285391) (lf 909804095509184524) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 738672804676943892) (lf 548899)) (node (lf 10920940888539839889416) (lf 1035913683048103964) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 44535388872717) (lf 8486484160886587736122) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944113) (lf 134702523793446) (lf 7449944113) (lf 7449944113))) (node (node (lf 80999653353768227677749252) (lf 918828891312324652) (lf 1044946171204288532) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 954875276826345512) (lf 3691421747) (lf 3691421747)) (node (lf 16577716441) (lf 1053954470105088076) (lf 16577716441) (lf 16577716441)) (node (lf 1007723) (lf 138004682702958) (lf 1007723) (lf 1007723))) (node (node (lf 5704687637) (lf 1035937874786959432) (lf 828759099465662500) (lf 5704687637)) (node (lf 12685107373) (lf 8265042159511796252716) (lf 12685107373) (lf 12685107373)) (node (lf 12913153249393756454942) (lf 137997836435464) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 999873890375335944) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 837755296490520604) (lf 7969903263730184568880) (lf 12819095707)) (node (lf 112713432342661) (lf 1053965465221333044) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274569) (lf 138003608223764) (lf 7047274569) (lf 7047274569)) (node (lf 3195211) (lf 909801896888844296) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 837755301658050588) (lf 882790193923571732) (lf 1597603)) (node (lf 11068532859376786292748) (lf 1008900880973791272) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465223) (lf 8486421113790339317824) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 138000520839210) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 102263641554996) (lf 7453232285785140805654) (lf 253969)) (node (lf 1499191) (lf 1053962166686400552) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 14227898452) (lf 5973385289) (lf 5973385289)) (node (lf 2007277) (lf 1103512763743715396) (lf 2007277) (lf 2007277))) (node (node (lf 5972860937) (lf 1008922874092453972) (lf 909818389160345638) (lf 5972860937)) (node (lf 105015911309487) (lf 8634085127377715462188) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564942040) (lf 1103500665089097736) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162411) (lf 693629114103578632) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 94568469331996) (lf 1044953873154637912) (lf 2886000675)) (node (lf 48933166964805) (lf 102266795671606) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638249672) (lf 137998776188950) (lf 15638249672) (lf 15638249672)) (node (lf 3490133) (lf 76970511728652) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 1053928083772227612) (lf 1071946878649925652) (lf 11074117765)) (node (lf 3288719399) (lf 864791188308672552) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 128655746220096) (lf 6510223433) (lf 6510223433)) (node (lf 1728691) (lf 1103489672657010736) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 425995) (lf 8560172038198548529174) (lf 1695879)) (node (lf 105015642841255) (lf 837764092583641132) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454554312) (lf 1117015860944076896) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3252619) (lf 1130534361910591562) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 14630871130) (lf 909818389160575014) (lf 120409073901723)) (node (lf 106115557171377) (lf 864793387331960884) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162274341) (lf 1103478675124649996) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424565) (lf 747672310303211528) (lf 3424565) (lf 3424565))) (node (node (lf 11544076450) (lf 7822257242551085383708) (lf 111056043720774) (lf 11544076450)) (node (lf 128107668906181) (lf 116560447045686) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126029664987136202) (lf 1130511268944838682) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 3391845) (lf 7453178237092054122508) (lf 3391845) (lf 3391845)))) (node (node (node (lf 900799099506311300) (lf 9060515880) (lf 1044931877552914452) (lf 900799099506311300)) (node (lf 1450033) (lf 12482723880) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 13422592072) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 12349038662) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 981886979388424203) (lf 1044936278955327514) (lf 9731940489)) (node (lf 136352328261814) (lf 100067101294636) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029609626) (lf 16845283398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260685) (lf 630578719320277000) (lf 3260685) (lf 3260685))) (node (node (lf 120958896808090) (lf 136348770959460) (lf 909834881834975274) (lf 120958896808090)) (node (lf 14161584323) (lf 1008916274136809524) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 134701314785300) (lf 135805726957799) (lf 135805726957799)) (node (lf 3350935) (lf 972878683709308936) (lf 3350935) (lf 3350935))) (node (node (lf 819750800901554310) (lf 8486421093999130017820) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509478091) (lf 864793389747929146) (lf 129206509478091) (lf 129206509478091)) (node (lf 130307833036972) (lf 1130507971080994852) (lf 130307833036972) (lf 130307833036972)) (node (lf 3457393) (lf 7969786150348663422988) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 101165136265236) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 8634112140179386712092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124496039062568972) (lf 1053944574500438074) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657385143260479568) (lf 1130511269750145062) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 95118293082253) (lf 981879286095626284) (lf 127550328799252) (lf 95118293082253)) (node (lf 3959840803) (lf 1035940071326973992) (lf 3959840803) (lf 3959840803)) (node (lf 16577716375) (lf 9150621000632472748108) (lf 16577716375) (lf 16577716375)) (node (lf 2056411) (lf 138001460543550) (lf 2056411) (lf 2056411))) (node (node (lf 10671546515) (lf 954875280517398604) (lf 7453277329477995986980) (lf 10671546515)) (node (lf 12684992669) (lf 8486421102795223040044) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195727) (lf 101164197568520) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 6051207670890045292552) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 981870486713860124) (lf 107764488126532) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 136347495727156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258185) (lf 1130488178931875862) (lf 7047258185) (lf 7047258185)) (node (lf 3440973) (lf 972852292208951304) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409359877) (lf 918820090991050763) (lf 972862187813158932) (lf 1409359877)) (node (lf 130304007577765) (lf 1116987273641295912) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989323) (lf 8265123235300205346880) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 138001863180330) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 112155286732811) (lf 7231916392896497319958) (lf 647215)) (node (lf 65425170161703) (lf 1035951066443415592) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120967257) (lf 1008926170010091610) (lf 8120967257) (lf 8120967257)) (node (lf 1941693) (lf 16844980294) (lf 1941693) (lf 1941693))) (node (node (lf 50031738740763) (lf 14227767303) (lf 8560081975002093977638) (lf 50031738740763)) (node (lf 864796144299327646) (lf 1116987273641754668) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859683) (lf 1103509461182251016) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 6493992579054663139336) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 954848888547082268) (lf 7453367415764194721854) (lf 12013854883)) (node (lf 57729796874311) (lf 8633977046484216512566) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 1130525562327777302) (lf 1925227) (lf 1925227)) (node (lf 3440987) (lf 999876089398591500) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 10469212171) (lf 882796790993436692) (lf 73735)) (node (lf 4228243499) (lf 1008906378532012072) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 918844281857867848) (lf 5704933395) (lf 5704933395)) (node (lf 958549) (lf 1130514568956166192) (lf 958549) (lf 958549))) (node (node (lf 7600842271574581133446) (lf 954863185621057590) (lf 6493992588950267789338) (lf 7600842271574581133446)) (node (lf 135802505322647) (lf 981879282806980652) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 136354475212896) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 134705744511056) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539944263818) (lf 1053965465221333003) (lf 8191264187117543702566) (lf 8043618172539944263818)) (node (lf 1153027620231151800) (lf 12482723892) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076771388835266596) (lf 1130507969470382092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 74771488653320) (lf 3359031) (lf 3359031))) (node (node (lf 11544076420) (lf 9150422815860589019164) (lf 999910174259544138) (lf 11544076420)) (node (lf 118760746287240) (lf 8634085132875273601078) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315742821) (lf 1130522264061280282) (lf 7315742821) (lf 7315742821)) (node (lf 3539301) (lf 828752500785184780) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1138699) (lf 128649974317067) (lf 127555697704980) (lf 1138699)) (node (lf 3288703017) (lf 1008911876090232872) (lf 3288703017) (lf 3288703017)) (node (lf 12544308436063486623764) (lf 128656283091016) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693419988264583272) (lf 138002266783818) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1204243) (lf 102263910334522) (lf 909811792493494298) (lf 1204243)) (node (lf 32439015923739) (lf 8633913990591875072044) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 74774642589704) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 693629111150739464) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1117019160754192486) (lf 855785096081817648) (lf 1302559)) (node (lf 1613893) (lf 1035940071326974004) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 138000520839188) (lf 135805726941351) (lf 135805726941351)) (node (lf 3522881) (lf 855758700689211400) (lf 3522881) (lf 3522881))) (node (node (lf 8486322024707295297670) (lf 954848889621086236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 105565599039546) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960495) (lf 1130514568150859812) (lf 7449960495) (lf 7449960495)) (node (lf 3252619) (lf 101164465651724) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 909804095509413900) (lf 548869)) (node (lf 57727649128487) (lf 8486484144393913319452) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058124478226456714) (lf 9150503897146556252218) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407344877742) (lf 1103509463061299236) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155211) (lf 1138728) (lf 107757508788244) (lf 1155211)) (node (lf 106114751766673) (lf 12885426216) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406084) (lf 9150539935839179931724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136904835801273) (lf 118759604838488) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161207443) (lf 12482723851) (lf 7969741127546529169444) (lf 14161207443)) (node (lf 105015911276699) (lf 8043645201829859950636) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 1130485978969063432) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 101164196724744) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 15704612970) (lf 972878686393663536) (lf 2080595991)) (node (lf 55531042086981) (lf 1035944469373550644) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 138001863180308) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162439) (lf 8560172030501967134728) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 774704906874748956) (lf 82468740972564) (lf 1335431)) (node (lf 26941055131661) (lf 94561490010152) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 9150639005135377612858) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 134701315129382) (lf 974931) (lf 974931))) (node (node (lf 112711552835717) (lf 1053936877918584843) (lf 828747003898052630) (lf 112711552835717)) (node (lf 12550824099) (lf 116554944118824) (lf 12550824099) (lf 12550824099)) (node (lf 135254830153878) (lf 119860995244116) (lf 135254830153878) (lf 135254830153878)) (node (lf 2056429) (lf 1130525565012131902) (lf 2056429) (lf 2056429))) (node (node (lf 1543675913) (lf 1053954470104891403) (lf 101166076264484) (lf 1543675913)) (node (lf 11732417495893667069982) (lf 8634031084182186917932) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008928926708908190) (lf 1130511267736879112) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 675614715594063880) (lf 3227943) (lf 3227943))) (node (node (lf 6510092317) (lf 1116978477548240924) (lf 118759604551750) (lf 6510092317)) (node (lf 12027628456416746422278) (lf 15704342580) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121032777) (lf 137998775959574) (lf 8121032777) (lf 8121032777)) (node (lf 3211601) (lf 738667307118788620) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 981870486713761803) (lf 855774093314916372) (lf 4630618117)) (node (lf 1062952877965025444) (lf 116553870114856) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14966972619) (lf 1035933474257403968) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 138003608223786) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 119856096297012) (lf 882806692101259286) (lf 1433745)) (node (lf 101717107957927) (lf 819240) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 8634112174264247173210) (lf 15101272265) (lf 15101272265)) (node (lf 17248821441) (lf 134706147213382) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590957989897410068490) (lf 1008926172627337306) (lf 101166210482214) (lf 85232590957989897410068490)) (node (lf 4362592305) (lf 136350985551916) (lf 4362592305) (lf 4362592305)) (node (lf 15772475619) (lf 137998104690700) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 738665111048454152) (lf 3522861) (lf 3522861))) (node (node (lf 55528357437477) (lf 1116978477548339228) (lf 8560199081786545356862) (lf 55528357437477)) (node (lf 57729796874309) (lf 8633995060882726027318) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261609002) (lf 84670247419930) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3277151) (lf 7453160222693544607756) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 102263909990440) (lf 12348375060) (lf 1237127)) (node (lf 11879702695) (lf 864793387331960872) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 116561655005256) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 1103509463866605616) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 100064887078966) (lf 101165404864538) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 1116987273641361452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350171) (lf 15704342628) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 1130534363252768862) (lf 3211529) (lf 3211529))) (node (node (lf 1946378253) (lf 15033491552) (lf 101166881308714) (lf 1946378253)) (node (lf 4765294659) (lf 105559827677236) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1103512759985618956) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 7453277314084833198088) (lf 3440955) (lf 3440955))) (node (node (lf 88859811084653856798556166) (lf 8486367050803601473564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 12214632502) (lf 58829979623499) (lf 58829979623499)) (node (lf 892973) (lf 137999715483684) (lf 892973) (lf 892973)) (node (lf 3391851) (lf 7453232280287582666764) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 8560199054298754662412) (lf 548875)) (node (lf 57727112224777) (lf 8634085118581622439964) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 9150539925943575281722) (lf 44535388921925) (lf 44535388921925)) (node (lf 1076488969238724782) (lf 137999849701414) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 24740957921293) (lf 837764098019508268) (lf 111056043720724) (lf 24740957921293)) (node (lf 105564995960976) (lf 1035937872303685672) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098999269854716100) (lf 9150593979034708475980) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9187586568371679461560) (lf 138003608961118) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 29139004465171) (lf 981894675969933323) (lf 909817289648717860) (lf 29139004465171)) (node (lf 1126003273486450842) (lf 9150449846254446313516) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 1103473177297993736) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 909801896485748744) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 774704900767809564) (lf 7453367408067613327408) (lf 6375596055)) (node (lf 117111478853827) (lf 1117012562409111604) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498697) (lf 16844980244) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293511) (lf 999873890375745544) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 85765396856843) (lf 747682203089190932) (lf 1597579)) (node (lf 26941055082509) (lf 918828887084204072) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 109964048269376) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1007667) (lf 1103509463195516966) (lf 1007667) (lf 1007667))) (node (node (lf 7527046280383705464964) (lf 1116987274916986924) (lf 7969732112650693017622) (lf 7527046280383705464964)) (node (lf 1387172460461703188) (lf 14227767336) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769429) (lf 1035944469373681748) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105581) (lf 107760394567748) (lf 2105581) (lf 2105581))) (node (node (lf 5972877321) (lf 981901273039798283) (lf 7969876235535350530084) (lf 5972877321)) (node (lf 106115691405471) (lf 9150566939844758159404) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510288977) (lf 1130514566271811592) (lf 6510288977) (lf 6510288977)) (node (lf 3408169) (lf 8191029983444245594120) (lf 3408169) (lf 3408169))) (node (node (lf 1335331) (lf 8043555121041219354652) (lf 118759604551760) (lf 1335331)) (node (lf 12027736546106338197510) (lf 837769592960401462) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915977) (lf 138001058545686) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391829) (lf 101164465160204) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 85770967482396) (lf 90165322481684) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 136347495333928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 8634112159970596012096) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056371) (lf 101166881923120) (lf 2056371) (lf 2056371))) (node (node (lf 1695883) (lf 126452897726516) (lf 7453340372176197894166) (lf 1695883)) (node (lf 135802505339063) (lf 15704342568) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930389) (lf 136354072559706) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 1130525565817438282) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 1117012563415990362) (lf 1071957877524906022) (lf 102814874558611)) (node (lf 106115691389105) (lf 1008906378532012084) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442787) (lf 1130493675819008012) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 828753600028393480) (lf 3309873) (lf 3309873))) (node (node (lf 88253503491431971867082756) (lf 8486322014807327686684) (lf 7969903274725300846660) (lf 88253503491431971867082756)) (node (lf 48933703852041) (lf 8486457137089800208438) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234498250) (lf 101165405528090) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3490145) (lf 828747003226963980) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4899282953) (lf 116557292929064) (lf 909823886718533652) (lf 4899282953)) (node (lf 16040452263) (lf 102261292744744) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 9150593976835685220424) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 134703329247300) (lf 2040055) (lf 2040055))) (node (node (lf 401425) (lf 12214919222) (lf 909828290133966874) (lf 401425)) (node (lf 136352328261814) (lf 7822239236948668891180) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 136355146301546) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 5534653800828964536328) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 126453166162020) (lf 111063023042602) (lf 121506572230797)) (node (lf 5570617411) (lf 12885426228) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798886) (lf 137999044263956) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211583) (lf 101164197134344) (lf 3211583) (lf 3211583))) (node (node (lf 100617059360931) (lf 109961632350236) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291179273090748661770) (lf 7379562422871689527354) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 134702523777060) (lf 15906726093) (lf 15906726093)) (node (lf 3309935) (lf 972854491231895564) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 747680004065902612) (lf 77978150488493595035746308)) (node (lf 10920940892388331913224) (lf 1053928081826021404) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12249124497688531386436) (lf 8634058113476532584506) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449747505) (lf 138001058676774) (lf 7449747505) (lf 7449747505))) (node (node (lf 81000833945388945089052676) (lf 954857688331354156) (lf 1071967769371164692) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 981896874993221672) (lf 3959857203) (lf 3959857203)) (node (lf 14967054487) (lf 1117004865827799116) (lf 14967054487) (lf 14967054487)) (node (lf 1007707) (lf 1103489673596534846) (lf 1007707) (lf 1007707))) (node (node (lf 46732801187861) (lf 1117002668079775816) (lf 7010555471708161441828) (lf 46732801187861)) (node (lf 12685107357) (lf 109962706092076) (lf 12685107357) (lf 12685107357)) (node (lf 1576312652513787934) (lf 1103478674856214536) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3490077) (lf 1044909887320129544) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 864776894657396764) (lf 1044931877553176624) (lf 14966579355)) (node (lf 117111478853765) (lf 15033172020) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274537) (lf 134705744510996) (lf 7047274537) (lf 7047274537)) (node (lf 3244363) (lf 7969903241739952013320) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 837755301926486044) (lf 84667093172244) (lf 7158066364012550996100)) (node (lf 11068532857727317475340) (lf 94564711235624) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6376005711) (lf 112163071557696) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 12349038634) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 253959) (lf 102263909990452) (lf 7969741119849947774998) (lf 253959)) (node (lf 34638307680295) (lf 1117012562409111592) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 126458065109076) (lf 8120901717) (lf 8120901717)) (node (lf 2007261) (lf 1130534361507938372) (lf 2007261) (lf 2007261))) (node (node (lf 729097) (lf 1035944471588290644) (lf 828759099599880230) (lf 729097)) (node (lf 105015911309471) (lf 9150593961442522431532) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589668572) (lf 1130522262853320712) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195179) (lf 7453178234893030866952) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 819740897712701468) (lf 1071975470918910040) (lf 11208532131)) (node (lf 57729259987013) (lf 7379562420672666271798) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093896) (lf 1130514567211335702) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539285) (lf 909804095509004300) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 1053928084040663068) (lf 792724797103849492) (lf 13221601413)) (node (lf 4228259887) (lf 918834384642424872) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 136352327729216) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224480056518695862450) (lf 1130511270421233712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433759) (lf 1138740) (lf 82468741365782) (lf 1433759)) (node (lf 105015642841239) (lf 864785690750517292) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 15033204832) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 118755510911056) (lf 3285391) (lf 3285391))) (node (node (lf 120409073868947) (lf 123152013983755) (lf 972868784883286054) (lf 120409073868947)) (node (lf 141300197695665) (lf 918836583665713204) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304280644) (lf 1130500272888872972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 7969741112153366380552) (lf 3473717) (lf 3473717))) (node (node (lf 94569074278532) (lf 8043618171436002656284) (lf 999910174259494982) (lf 94569074278532)) (node (lf 119310502109321) (lf 8634058111277509328950) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126030764498763978) (lf 137999044624410) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3424613) (lf 693631313797922828) (lf 3424613) (lf 3424613)))) (node (node (node (lf 900799099506311300) (lf 9328951336) (lf 12348604436) (lf 900799099506311300)) (node (lf 3288719401) (lf 918839882200645672) (lf 3288719401) (lf 3288719401)) (node (lf 46734814781461) (lf 9150620998433449492552) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023607) (lf 16845832262) (lf 2023607) (lf 2023607))) (node (node (lf 11879456909) (lf 981886982677020730) (lf 7453340374375221149722) (lf 11879456909)) (node (lf 16644571321) (lf 7084387488397454164012) (lf 16644571321) (lf 16644571321)) (node (lf 9224362949183415074970) (lf 138002266234954) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293453) (lf 7453115184498247565320) (lf 3293453) (lf 3293453))) (node (node (lf 990895282651873420) (lf 819211) (lf 111055641034794) (lf 990895282651873420)) (node (lf 15235326147) (lf 13422362676) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 137999849668628) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408193) (lf 999900281473581064) (lf 3408193) (lf 3408193))) (node (node (lf 1035923583015338118) (lf 8633995046589074866204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 8486367067296275890234) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 1103489671851704356) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 8560081960708442816524) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 855766396733407252) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 126454307012636) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124497688531337228) (lf 1116994970223149114) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1657385143260479536) (lf 134701315047462) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 112710479126669) (lf 1008900880973791243) (lf 999917870841004052) (lf 112710479126669)) (node (lf 3959840787) (lf 1117004865827602472) (lf 3959840787) (lf 3959840787)) (node (lf 135254830153938) (lf 126457528238156) (lf 135254830153938) (lf 135254830153938)) (node (lf 2056379) (lf 1130514569895690302) (lf 2056379) (lf 2056379))) (node (node (lf 12282159251) (lf 981896874993221643) (lf 792723699739787300) (lf 12282159251)) (node (lf 1564735) (lf 8633995055385167888428) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 138001058430984) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195173) (lf 6124994647185017716744) (lf 3195173) (lf 3195173))) (node (node (lf 999903581552459926) (lf 1008892084880736284) (lf 107764488208452) (lf 999903581552459926)) (node (lf 918844288368394372) (lf 819252) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258153) (lf 1103472078725873686) (lf 7047258153) (lf 7047258153)) (node (lf 3457357) (lf 1044909887320621064) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 918820095219302428) (lf 747687700647411732) (lf 2483101701)) (node (lf 130304007577741) (lf 11543085096) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 119859653066816) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 16844898346) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 116557292929076) (lf 792716002487304214) (lf 81605370723245044590002182)) (node (lf 65424633159703) (lf 15033172008) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 8634085152666482901082) (lf 8120901705) (lf 8120901705)) (node (lf 1810621) (lf 138003205521478) (lf 1810621) (lf 1810621))) (node (node (lf 50031738707987) (lf 14228185172) (lf 855785095410728998) (lf 50031738707987)) (node (lf 864796144299262110) (lf 11543543852) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 1130531058946473992) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 828752500516749320) (lf 3375405) (lf 3375405))) (node (node (lf 15235080355) (lf 981870486713958428) (lf 909831583300108350) (lf 15235080355)) (node (lf 44535120453641) (lf 109963377180726) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030211084331) (lf 1103509462121775126) (lf 61030211084331) (lf 61030211084331)) (node (lf 3473755) (lf 1044912086343385100) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 10470121500) (lf 91264163037204) (lf 188423)) (node (lf 7449468971) (lf 100062269456424) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 9150503904843137646664) (lf 6107586627) (lf 6107586627)) (node (lf 958517) (lf 134701986218032) (lf 958517) (lf 958517))) (node (node (lf 1187857) (lf 954863185889493046) (lf 828752501724708890) (lf 1187857)) (node (lf 7010591510958326464662) (lf 1008900880973856812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844703002698) (lf 1053968763756265572) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3482023) (lf 127551604064336) (lf 3482023) (lf 3482023))) (node (node (lf 8043618171440365453450) (lf 1053965467436007520) (lf 972868784883367974) (lf 8043618171440365453450)) (node (lf 1153027620231151792) (lf 900825483422728244) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 107598678076773038304034852) (lf 137998105100300) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408183) (lf 909801896485928968) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 102265050841116) (lf 1044946171204337738) (lf 1368103)) (node (lf 127556839309448) (lf 9150593966940080570422) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315742797) (lf 1130525562596212762) (lf 7315742797) (lf 7315742797)) (node (lf 3359079) (lf 7453223273088327909388) (lf 3359079) (lf 3359079)))) (node (node (node (lf 106507) (lf 128652189450280) (lf 909831583300042772) (lf 106507)) (node (lf 4362477613) (lf 105559827677224) (lf 4362477613) (lf 4362477613)) (node (lf 102762974708232082422267924) (lf 136352864600136) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988264583256) (lf 16443179088) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812111379) (lf 1035930178205564986) (lf 6494001601647080685604) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 9150422824656682041388) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853197) (lf 134699301371912) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 738665108095533064) (lf 3244303) (lf 3244303))) (node (node (lf 253979) (lf 15435874315) (lf 882806693846089776) (lf 253979)) (node (lf 55530505150531) (lf 1117004865827602484) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365787996386) (lf 16443179028) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3547567) (lf 7453340364479616499720) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663461) (lf 8486457122796149047324) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 7527172404258653405242) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503516619794991923246) (lf 134701180911652) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 1044936278015803404) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p37853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49763f687109c0b082c11286d100e634ba368c25f010610fc2e1821d0e6e1b4437e80ef017d00266f68dc31c0a37f408080ef0011394613680690d3e0d0c165925d00e637c4728820b1a3d4ade35586a704da091c34f92b506860b2c16d8daea56b00c494a80350d3a1a6c06c819d0332102c6d48da11b3a36dc6de82250b86136c596528ba516369a44cc6ab0d4e091c9438899059628fc959928f1c71497635586a50d3e031492e52b38d362b3a947c69f043229d244cc031252a00d400f86ab0d4e09b404382470d3e1a7434d833b24ce0d0c1a280af015603640be819d033210340b1840b251e36a46d38dbd1b4236746db8259010603bc22284db044a22643a4528f80be4a2c94792ad84be020c72e8dfd1d9e089407784450e914a3e34d85c3159d4a2e71a8dcb1c8e390c077825901020404004c44509b60022943c6ab0d4e4a2c94782471c1649bc74a52798ac20eba937c69f069e0b2c19d4e0ba51e382c956926f1c6249e410092b4a4f349e4943523da47a0a0a943d28f1c1638c40d88061255a021c937869f256639a41348e4b0106096c95b928706860cfc15a834f03ca1c9c3fe92690dfe037421880bea50f392c12d808300c21a7c0ce8ee724d602fc37f86d50e4e49d415a9286a56f4ab493780e9256b350c0279216a50f4a1c19d52b3a51e4a2c35586a7256309d4123529184aa018434f80bf0e921bfc1a286d506761c9c15a81e4a51f4ab4937928b04461a7c11d80551c9639a40418253252203440be819d03323b9c6e0926b00be03bc05f86ff0daa1c9c9588e31251e1d2493a8345056a0cea947c205251d4a369468722a5634ab494ec055036e0762948d29d01a64a446a192ad00aa49bc03952af901a1c8a94ed2ad251608ec02a926f0d561a9434f833f06c64a7490b8d42a55b4ab40cc8dc1024a366a956d28b255209a434f9287067d4aae407870ea5531aac353824aa4df4a2c35586a70d3e0314063833f050e092c945869f018a031c19f82871cd20d1493380c90182088c35586a50d3a1a6c05080f5080e3b941b18d431daa49e4165805d010a38c412a820524dd4a9e4068786a54b10d4031818b254702fc37f87998daa1e2c1d346d7901e1bf2004c1430e1e1c4436886d70dfa1e6405f800907d94a2e9458e94a5431c443f68798a4bf1aac352869f24bd49c605f92710e354a7e34f869d252702240ae52698c9e190c033806905ca49a2945d28b00ca034c94f528b8d3e4a4c9458e69069e0cfc0628288a517392c94582251c16089c6b4929325324a7e6a1929da53a066494d529d8d3e0d0c166929b8256370294cc055252f03d40395295832a495a949d28b1c96031c1348e69044a089c7058d6900aa4a3c948c1311b354a3e0398d428e131c243f68728a51b2034372528ba51a3a541a78e69250628fc34f81d51c1607fc718928b05960d0a946d2830d3e0cfc945ca3f04da09a47188e6903fe07547055289903e1fe2943c34f1d2948860459220a50b1b6439552838c9a190c0ce819909514a0602780728fcf20543f3527f859a048a93ec72b017e1b6438152738d3e1a7493941d583aa007c0ee527b87ae498293cc17d0d3e1a740bf81811bc6370493bc08924e502de05c80b724eb06d40f25273820605823a4c283017e1d24938c80d0df549be07982830e921b3437d80bf086a3b22936c1651b3549ae2208ec8a4d31a7c06880d30685499e34f9265818a031c1a15263836e07d2930c06500f11fd630f86df8dbe1fd292fc0c701f249761b1833ea4b7008401a81d290232044351525981f20a3292bc69f0d3a0cf6044816086770cf406b833a8727198c1c98509090d493e92787629013198c262868c8dc306f40df86568cff11f43da867f0dc2202292ac09f085d492692487628ef320043a9c8150ea51b7640186dd0ef20d22929c2750691494633886610d8a0bac346475d903e1d72927c81f0ea1489615787558d4648943aa524d8cb219fa3d8c8050f61492e3d687b9903e1ee2924c81f0ffd0c3634f830c8e2b1c54923c8050ea9491601880330aa11b8e18d86c086d71a8c40888170dc61b743dc87df0fae137c2ab85590c4e0dac026856f0362490e22d84610712005c3c0880d0d9549062f784ff07f610923e6c531100620143e6523f80ca03e40394c9d80ca0f6c03c4c939926162c2cd8c9c9927325c2c98c928d231b0c348523d8e4648ee4068748861f1a7c18a830ea4731a7c1875237818a032429352358cde1a3a919c3190d8148c63c6922f8fda1c22916c0cf01aa00da915c5e32453196c2af92278d461f5c912c805102d488e0dc81bb0cad4886223840aa43f19bc344521d8896037290dc50508554866336868ea42f019403947c5901a1f1290ac505085d484e34d869f1851484603280f900ed483e032920d87b201da905c4570f0e20343d2520984d61832253c4a70c8e1282903c6a50d5214ea902cd2f09b634ea3bbc6a30692204c40a8776a40719a425e867ea40317cc326863f23ff143418e86c0a3fb143436051fb8d2e0f9c2ef91f989be1a8c3dc91f7903e20428fac6590cfa15648f9c8010fab20543ea51f18d461d0c3fb8818a3df1a5c1f384e2a3db042c0ad51eb8cb219a433f446988ce11a401b51e98d320a6c19082fea3cf179420b51e583c2084a33dc6590cf5478e2288455191d) (ReplayFast.packedGroup 6 0x16348fa4e05832638126f8cdcb0b8637620eecdf1250e0774945525f818a497a6f8c1dd04e24a0c51f8e1703fe08146f88d1f00a24c02902d2051a114a0e34f827125060d0c16d86430c9a12a4996c69b2657112c305532984a60954707530d8896149a368c05f1c8e1b440c7811a83bb09d40ee930d10a54c7e98f8342a61b09c498886430d3e193498682cb0686067425453118d3e066497dc2cd06854a46138923d8d36182a6fccdf91a8e05946a54df982d6059c6b74d738cbe4bea0eec1dd247a37e413886ab0d5218ec3269301003a013c0288053252a49fc0bb848d01de35cc44c81ff252135ce6b981251b414a46948898f1462044c6bc530180ca1a6c03980c90c15077691e8df901de077400e9295113249fc9809291040a4c1e68381251a05077698381dd24ff019c0cc927e83bb4c1c94a88991bf203bc91e93012522077498853278d36181a980d31b1a294a46138869b036a4c0494853079bf209c434d9307263f03643055307806237e413880ef247a0954030869b0d3e0cfc1a281d3262221843a493018862182a91ecdf904e2095435586a90d3a1a7c0be80b51a9e0d0c19f82b5059a0d1495e808924ae05740188025003a05ec0e99297262248f405b4df98c2a37e4980817d24ae0074044869d0d3e057403286ab0d524a5c0bd5303830236da980c06502fa4c0400e927f25794c060329300a5ff019497f5301a57a4bfe166926700e54bee14b93029bf318540be8df9257a495c018801d03a64c4451f52bd830205fc6ce4df98c2a05f4702817f1a12081451f4d4f82fa05fc0c08dcb1c0a369a30ac2750c29269610e86cd817e1b5c39b4615a50e214c030825901de4af498f92ff010a02fc37d86cd0dde185401c804f00a2014c95489a5147e07fc6a78df9082602624d2d30725f6354a30ac643257a4a1c42989a500ca193403c861507b6129297fd2bd00ca214c00492870d521a9c34e869b0c96190c2c392ff2602022c205840700420dcc94b842ea603185c7664c9d80a2327297fc0650d521a9c34f869d0d36032406780d901b601cc1a1833f0042013c028805305d64aa421785b308124c0497f8b40a63f10e498ec4431d794af69438853134a4af498f931d264b110c9905323825636da990c12b1b694c7e041931aa63b0814077928f263704ac6d3528f8d3606d4948928f159d4c660da856d03d94c5e9619274a62b1ff4393531382024b0297fd2ff1bf94c460ff82051a194c1e11782271bcd269634f8199059a499c1a180cd01b6019c4d28123003a01cc6c5cd7902623452374c7fd0dd126964d28e0500ce048c00e8073141335bc0988d08934b381403386ab0d521a7c34e869b024600740198073081605d45048d031b1608142e18a71156a04ec4d24a098d3a1a6c0b28131026634bc69b85c3092e48145044853a50e0964004869f260e4c4c988806703320b3419d8343068a033406d8e0f024638146e2817f26121aac354869d0d3600cc2058d7702ea38940b285c310a6282405f84db0df638b436685270e3614a40d653138106383a983c0df01d634440329306a6230024986d30d1b494c3e15a92c0a61b04946bb530b8b863892984c4431c414b0602f92c0a60f03ac0728d1125023542982c0f3017d4c0e156924f06013b8640f87628c2b185c30a8ee0a60315942b68ec4a5ff089472152fd81b20d0a97dc2251a9d4be634d8beaa5ef38942b68eb88de3203c37852f5856a49d2979cdc50ada375a8fbc6370d4647dc3fc52898ab218dc94487d2a5e317e466652ef80aa02aa976c08300c206d4963821d25d71c94974c80f0e6d4b0e9618726a5cf018496352e582fe059c971c0bf012e4b8637d880d0ddd4b7e043804f01554b7634f8c24a5b7019c03a92d98d561aa40278178a54310fc2218eb88db71e4405f86db0e091b66391872b0d9a1b64372878f25411b5636a92d78dfe02fa96ac6171c894b4e05f86fb0dfe1b3436a86e50f164a869508070a5a302fc1d486ff259f1ff43c552cd8e561f243c752cb80c2018c71052c984b2185c7148ebd258e110c39586d90f1e0eb2963c1b503cd4b162b692b586da0eba956c4431cb549ce2e1836d09b60fca702c08924e51b4607e8101252a372a004d28700121b4435586a50d3e0d8c19d82db1b5e04946c04ded812a0a0c378874b901e1d2a368d2a904da01a435586a90d3e1a7434d82cb0676499c1a181f5068a032c06c817d033a065400f8035035e06dc0bb840b256a1b446e68d571bda38d47328e5d02ce136c11489ae8da3017c9628e050da208941138d4e9c0b017c6fe8e0525594b1635586a902ee1a746a98de71b96390c723822f02ce136c4d752b58332032c95a8da6a5871ff437f4009a53a0022960c0bf0dfe4afe36a870702354af630b8d328e9f1b643a752bb8c2e376a95cd2b71bbe063c6ce52b7830e062c6de52a1800e0ea244cc0810106372a004c26d0d561a9434f8009067e0d0c16583628013066406280091b5204ac68c804f00d201ca004d28704da002403488992517185c7414e5184da01a444cc2cb03e9002635586a7010e091c943869d0d36007c0188035252a226472880c501b205f40ce80af0156102c206816300120664945400980624a540d7801f00d2020c12f92b700be00247028dcd1cca3974080844509b6170c1f892a10285)) (q (ReplayFast.packedGroup 6 0x4a84764843b1da94e76753819b1b614e5e37d80be95ef0d1c17d8af6a4c737d473682d124c54dfe9c182571c751dc606c80d70d36182c3b8534b9132372c0da927c8ee34d2c0cc877124d749ac13182651c3149ae71882611d511dc6074934b03321dc49bf8ea91dce392c9c38de3010205f402e926b017e1bf4407870f01b2032c34e869b05f649b40a081450026136c76a840b1d920dcc75b83b9254a3b929bfc0e9269606643b89387272e38b47538ddf1c8e0bec9bf84431d814dfe72381b5270e377c040817d01b2032c02e869d0d3602fc37e86ff101e1ff439b878b0442170c767840b1d820d941b9856d26fe3aca9cbc44501d24e1c0be80d90196017434e869b272e4bbc44c8df1017e102c37f92f31bae0d941b987fd1baa1e2c9bf5397888a03a40be805d010202fc37f87fd0f164e5c9ce87010fda1f1c9d084db1c854e860be8518a73f1a7472184db19914e7606c80cb00ba1a7434d840b06ca0dcc71e8e0f273238fa9cbc0e90c96190c2c39396a73315b49bf53978ee24d2c35286a90a6e1a6c065869d01b20664222817d00ba020405f87010fda1dcc9cb8407081a1bec40687a50d3e4e6417d8c25183614b475e939b8ada38a29cccea31d3a14b41df8456a72f05f434e869b272a4e5c74f53958d3a1a4c34d869f05f630641948c2909b613642e085bf1c4a33dc9b6c2bd056e47da9a5c12b2696369a93ed27d03cd4d2e09580d901ae1a6c9a5812b1b4a096c3b88dbd26da4e1c6ce869d0d364e546db939789b6170c6665395a70e3674040817d01b2032c02e869d0d36102c6da836506e615b46d983b907521e2c3fe86ff01d202fa3b8c12b270e193c321869f033a066c1748db11b3a36943b88da705f64e540f08bb4a72b04ac0cd9389270e36740ce8db11b4e0bec34f932518494e4e32586430d361a7c2c38c22a64b192c32185868ee304ac0cd8da5033a36c406c80d70d361dc49a59393270e3674040826101d205f402e93950e561f243819325017d4e56130869f03ca0c8453a47718256066c6d29393033a36c413080d901ae017434d877103ce15843078dc10ada36d29c9c1b51b4d1dc60cd812b270e36746d2819d1b6209840be87270ffa1dc46d382fb06494e4606b860aa71f079439587c90e16046a9c6c1b505f6088c10d53778d3a1a7c9bb8321183130fe34e8c3ea7170bec191538981b2035c91e5387832e4e16702934ca70709741298e52a70309947254de79bce498e06b80d124c54dfe1dc83a8a6fb15840fb537b864e4de61a2828ea587111493541eba58607aa9bbc69d17b14dd63f68772a6e7031406b828ea6e30d149b7c22305114db62208db4a6d710f405f528b8d3e09a494546d7802e02fc36b86cea6d31f2439e47918f22378a6fec40b1bf91e4617d8e4a8f0b1ff43c247758eea1e429b3c34f051d4d96135860aa5c34b8405f53638dfa02fa9b0ce3505f6394a9afc34f05d139460db8e50a6bb0bec10d534f8d3e4d3a9aac06926914d3e0ca8269067d4d16041821aa66b022435586a90d3a1a7c00e8055269d1d9640a8764a5ff1fb439d52ef82ba4ace70281311b4304ac6b64d6f818a0a3a0aec15d1add2e6e07b93448f571a1c17b46f98f561dd437c4b898e7a1f2437b4a0184ce0a3a3b1c08701ee08ec977415d9ba205746e1869b0ec634240328a0100a24a5c4e2cdf914451d8e3b1814925660bdc09381351b3a377416886871b8a08246f0415d8ec6052495989c51ba20bdc0ae8d090402371416881271b390576354863b0d3619340328a0102ba122424684d100a601e2500c0650d561aa40bc92d9252d271634d8ba68ec70524959869b1ba20bac0988d0900ca27145d287631b862e6c6f08a0101f201ec09983db1bb9280635586a51401271695981110ec6370c0e489c4940337340ff8dc505960d7a4e2c6ab0d521a6c0ba8a168ec704c46848dd125fe1aac3528763247e0d7a3b1c6ab0d5218ec34d864d00b20154246817902ba2e2408989c482bb044408a8a0082931aac354869b029235bc0ba8a2302222e9a0a4d2b30ec6484c34d8beb1c0a4d540ae80c501ae022435286ab266a4ce418f835f0d521a7434f814902be05ec6d086a50d564cd499c831f06be4d1611d828c829303147028d6d01121a6c00e81491b42288c0b58d49047602aa0aece0526aa1a94355933526720c7c1af815d1b431a6c6d09345174d4d6e13381f4a6b319f49abc6a31002205440953558d4a1aac99a9339063e0d7c34d8ba70cbe0aec14d82750d36339c0e4859f055a084c9a9c7570e631fdc3985351803a013c9a7c17b02bd4d36321864d095149c693881aca697182c6e0467f8cb2116c25b867ea693099c93147638ec6484a97cc69f069e0cea3b1c76325f14d1e018801d03b10576044869d0d3e05840ae86ab0d5200c400e81d3047605ea429c8531c251eee40a87ba97371a6c2d18b9aa5ff35bc09281311b3a342402892fe8ec70a6c34d8ba70cbe4acc34983010ec6207c3a8869b174e0ab49a2c1c919cd4d0e14083489007201440153418e0602fa99fcdd31c0a36c299ece051ba11ebe40a87aea677197c14b82aea66b0d1499a9212a4771cd491d8282a6731a6c34f933517f14cde1a78dd0a66b1a6c97c832118a94cce96393318ac21812997c29705594c0674f843f1d514a2e0ca8342a507) (q (ReplayFast.packedGroup 6 0x17ec05f5263831602049d38e291cc23af4758820501d611041dc9262a74f062c040805d01da10dc9d78e211cb606d4102927c9b1f017434d8ecd1cba38940768437036a08146b0d33124f902c634d860b0162136c321864d08924f0425440b18d364f149c3825d274e136c0c58d8f0102017434d87711d9a04040768437017e1bf437f880f0ffa1c3c39b878b02824f447668437019e03540648eb9077e3584058821aa70f136c34e869b1c864e1c04584490052102a57bc22715ed4e9e0338d8f0d364e1c12e93c509b6062c040805d0d363b340768437017e1bfc3fe878b274e4f4630785611d724f3e21b93c980ba4f1e1df83aca74f020426d8ecd01da062c02e8437017e1bfc3fe878b0dfa203c39b870f00ce033c0648eb9077e358410d80b102824df600983a69ac301740d78015036a0ea49be8e248163058c35486a70446358405580b100ae10926b0c6a90d4e1a7c2158d61012630229c3d3871c7d363e9e393a71b1d4eae01480dca74f4e9c040869d0d364f24045844908160d949e7825104e23a8c9d58e9ca79f1a6c9e293c8a79b08940ee53c9a78e4ee60958770a74f136c34e869b05f64ee4011802901aa4e9a9e3d3c727923a9c13893cba6223a3a9e4c2fb1c8d4f1e03393b927923a7413893c6a793136c03393b90d3a1a6c9e0808b0892102c1b293c704a209c49d78ea2a78f1a6c26d93c1278b112430553c19d3e09c49e053c384e2182a9e0d3111cf94ee617d8e3f05f64e1e26d819f0d521a74353869b1c86022c224840708160d941b9842f270e4ede72293af81024eae07683bf25494e1e128825701ba03dc71a45fb8dfe1ba4038419f81d24e1c0cf85fb1bad4ea617d8146a73b3b2421c8ebca6e33a74969c69d0d3e49ce17d8c188e0b1c1405f4db385f61a6c34f93a08ee336f426d8db68bf717ec0cd87709b434e049ce4d8f825636f22fdc5fb0ee3067c99045fb833e363c71f9387113205f402e81991d3a0bec12e80bf0ee21bf4407870f0e6e0504008821b04464e1c44c817d00ba02fc38087ed0ee617ec06280d727720c926c7c0d901ae48f49618ec08ee3067c71f81991d3a09749c3889902fa017405f87010fda1dcc74e825d05f6068c192419fa70e22640be805d27124ea40cf8de31b96368412f80be833f4dc49398d8f27524e249c3889902fa01740cf8771017e4eac9a64771a4e6363c2fd93870ee222640be86fd101e1c3c0a1810125a636c20cfd2731b1e4ea49c49387113205f402e8db3017e067c9d5c19d273b38ec12f8ea8833f4e1c0cf928704be4c6a6d9cd8f1b66143c0ce812b273936ce095927327521dc406c80d701a2032c34e869b1b7a136c6db840b27560dcc6d952739b1e4ea49c49387113205f402e811903324e7471d8ea904be02fc37e880f0f2a4ebc9398e9ea75f4e1c3b88899275205f402e8d8f27123aa471d825f017e036406b80d101961a7434d840b27560dcc74c5371a6e206642fd877124de36be0958daea6e3363c0b28d829b1f4e249c38899275205f402e9381017e363c6d0d3a927121dc49c380d901ae0344065869d0d364edc20593ab06e637526c7d38711324ea40be805d27124e0405f87010fda1f1c6c78e451b424ebc72385158a5a14526c7cd8f270e22649d4817d00ba4e249c080bf0dfa203c39b870f0bf6031406b82fb0282004410d8223051936869c38899275205f402e9389270202fc37d880d0f4a0364065869d0d3639141df93af1c8e136c2968e4308ae10342034d8fa70e1dc444c93a902fa01749c49381017e1bf440787370e1e17ec06280d701a2032c0b18d8f1bf235e417d9371028e004407f821b1b0e088c02b80aa9af305946bc4d95881a069422b4d8f8d521a946c78d950a6d363e6c78d95833605946d04d8f8276059434f8d8f1b2a4efe2968c1aa77b031406b828ca77707ec14482b5068a0c8a9b8c05d017e1c043f687730dfe1ff43c586fd101e1cdc1dc8367075215840fb81fb035e0ad410d937106454ee61a28288a76f4e1c9dad2ef276737c46f153b18b860fca9d7c19b26354e0612e9380a75b143c9a653ab8dfe1ff43c58365006a01741dc937d07514ea69c4844308823b9c0cd929aa74f102c72153a5a4de3a3a969d26f1b5d17ee2fd92d31ca606646d452d38bf6036406b869b25a64ab43058e68a743170c614533984ba0bec0098015028e0fac11052d3a70e22642fd8e3504ba05f402e80bf0e021fb43b993870bf637343b8817d01b2035c06880cb25a639940cd8da9825636a2969ce3504ba0bec34e869b0d3e306419484db056a3974205803503e9498e02e92d29d6f1b6c1d64e9585f62ff26fec3a707723ada6f3d3131b4d17ee3b880d901ae032c355869d0d4a1a9c34d860b00120d7c9d185fb068e0a047548e3b1cda379c01a81b70816091c74f85c31475379e3b880d701a207d416893a08bf71dc406c869b01ae182c00486a50d560d7c9d1937f270e1a9c34f92630bf6378c7258af7048e06dc3b880d701a207d474a82d1253517ee9c38771113205f406c80d701a2032c02e869d0d3617ec3a4820b274a07d46f39339006a06dc2e18dfca74b4e1c44c817d00ba17ec05f87010fda1dcc15a8326a4c74e1c3b8889902fa017475485fb24c61d222fdc69b0bf631529d1c27d04fe2a1a931c20b24c64e860958db0a543) (ReplayFast.packedGroup 6 0x4b02058c0b105fa15a47609263251e37f4753817f0bf73b9c368825f0886020402e81b50bf615b474c927c9bfb4a3c040818905f637f2947c0ed1db537f67738dfd1cca185c76d4dfd9bfa3b9c760844304be017405f86ff0ffa1e2c94780690e021fb43b982671db64b0c9e5856103f60ad419452c384ce022c34e869b06ca102c0649378a51f3b9c760844300ba38b42b683aca4c70bf47234e99840a39926fecec1077e3b6a6c7ce2d1dce192c321869b0d3e3b04679c5870c2315b4611456981620bf47738ecf0ad23a9c72385c30c221b4671693a50011184617e869b0bf639941028ace8bf7067c34f826927820cfa2b5c17f017d15a605882fd1dce36cc72342fd81d21b4405885fb1bfa1b5417e800909b3394c30b8ea285fb02c496186d10bf637f436a82fd26da15a2268c5f927910bf6040818b04be136409d82fd09a215a6751926f1d051346133805d017e1bec406871b033e4edc1df8d8f0ad615a431d86430d261a9434d85f90c2231f48fb86590cba33cc6778cb924de13443464dfd8316020417d8dfd04ce4dec6fe826704ba4b0c02e80bf24c61bfc38087fd0fda1e2c3b98e989bfb37f434f806d14e937f612e92c300ba02fc37f87010ffa1fb43c587731bfa498c74cc325251e1a7c74c8e60a51f1a6c34f8c29258601742fc8617278e396a931d2c304ba017405f87010fda1dcc34f8e69064a3a661408a749bfb4b0c02e80bf0e021fb43b98329064a0ad41a280690d561a9c14780f7269209341454d8f80ba02fc37f87fd0f164f3a2fdc6d10bf602c49318dfd1b1e03ac0768ea304d239826c7c0b10bf61b449318dfd0daa022c34e869b01b6102c1b9836504a24b0c0c5808100ba02fc37f87fd0f163a64134928f1b1e15b44294e9981621b5402e8e9d1c324e6474c4dfd81161a7434d80db08160dcc1b282510c86192c2c392c30316020402e869f05f637f405f80ed1d7a3b949cd8c249bfb190c32585870d361a7c9ea86ff0ffa1e2c961805d1bfa3b22931c0e90da202c493186d504be4b0c0c5808100ba02fc37f87fd0e4e4f6494793bf258602040c586d504be017405f86ff0ffa1e2c9ee856d279d4f7670c885390a6385a947ce9d1c424a3c72d53d981624b0c040818b0da2498c36a825f00ba02fc37f87fd0e4e190c34d864b0b0e1a7c9ee93d50102062c12f805d017e04ec9ec93daa7bf3a7419f834f1ced4f769df8ebca7b31bec406871b033e4f649dbc52d276d4f6e0cf869f0e0f3864383833ea7b31bfc3fe878b0ada4f229ebc2b506854efe12f819f00ba1a7c7148ea3036a15b41a182b503d94ede34f8e9d067e0d140d652638162190c34d864b0b0e1b440c580810d3e0bec9ea9262a7570dcc07b842ea4c7498c0768ee4a4c738c412e86430c96161c961805d017e1c043f6877324c54c469d5840aa4c71a7c612832903c229d2368c19f0c861a7c32692630da238ec1368ea986860b6c2544707869e385a36ad2871d511b4693180b12586062c040805d1c96383c71d82630e0e4f5c36a86d08e0f02c47258e0f04c638fc2fd808b0d3a1a6c06d840b06ca4eda368c707033e1a7c1a182b50da2369c9888e38a6f703ac0768e60a4c717ec045869d0d36498c06d840b06ca09449db8e3ea4c717ec05893d7277e38fc9c0808b0d3a1a6c722937b0192498a9bcd38126f20c929bdce45258602040c5805d270202fc38087ed0ee61bfc3fe878b1c964f242b0937b0c2e38d29bdc06903f60ad49bd53d781da39129dfc0b1277e392a9eacc290bf230929e9c5f9143d4efe05892c30102062c18f926b00ba02fc37f87fd0f1638fc707856d27923912759c2fb1d654ebe1a38324a72b03241474eb39daa192c321869f272917ee05884db2586062c040805d1d9a03b47598251017e1c043f687731c8617ec74f826d04d2389472e928f840a4a3a2fdc4db1d9a3b542fd8267277d17ee26d85fb1da94e562c392f718493ace26d8ecd01da02c476a84d92586062c040819f00ba1a7c721825f017e1bf437f8701101e1ff43f687370e4e1dcc75993951d3e4ebc1a1539585f64e529dfc6171cb94e56766936d8d521a9434f8537277d3ace12f819f0d3e38947598e9f06860cfc15a8e569d6738940da825f19ee062c040869305f6086c11083290bc217049b64e5780ba49d41028e7d069e39722fdc18b04be4e52058c69d0d3602c472b808b0892102c76083731d6601041dc85fb1db54f46224923c8bf7020402e80ed086a48f4128826b04de09c47328e2d1d4e08140c485fa9caf02c4767808100ba1a6c76d80ed0866395c06d825104d609bc1388e651c5a3a9c7238205036a06246b053a7886601741b693a6a79701749d3c3bf0751395e0588ecf1db63b049d38ea71c8e395c9e592b6a77349d470e86d89caf1a7c0cf8343077e02c4767836d0866017434d93b91cad4f061a78e8ea7733b3c21980ed010201743c587fd0dfe02fc12d8e2d275f0b6c9dc53a781623b041df836d086603b4040805d0d360624723825d270f02fc37f87fd0f16395e1d48e1d8ac2181a6c7c05d08821b5402e878b0e4e0ea41dc8e1d1cae06d410281e6816302c4138825101b6033426d869d0d36363c74e8e9f1d46498e2058365275d363e058826f04d6094406d80cd09b6062c040869d0d364e1c6c7840b06ca0dcc99892628bf7)))) (q (q (ReplayFast.packedGroup 6 0xe7634e80b1033e1c1c29382730102017490993c1130e4f3c36a92a11c8a097c0bf80bf1d9a170c1ce4c0185b60d0a1cec36d04ce01a402e86a90d4a1bf437f880f0ffa1e543c583ef074e0ebc20683b1077215840fb801f006a14ec75884c10739261e9098267033e1a7405887070a4e4f0413980810d3e10d491e86d5130e3a7c721834304be0ad416d817f262636da4c3c27300ba1c1c058869d033e149c294921304ce0efc91e86d5086a020435486a50d361a7c1b683a70f0e1e2c40687fd0f4a1bfc22b841107ce261c05f813d18024e6e263853a930f1a6c12f8d53130e03dc39a52138e0e09cc040805d0da21b54221921327364b0c2b5c78b0ffa1bfc2b552c388860174961836506da4f9c97b93b707594f9e34e869b27cb022c205539b84be098c70752c3888601749cd83aea42709cc38386d10daa110c34e80b1033e149c294808100ba0efc909840125864f6c12f856aa587017438380b10d3a067c293852904e61b4436a83bf2426100422186430c96161c04092c325b94f6e2b68e0e8803110c34e869b0df61bfc40687fd0f4a1e2c22b83a7075a10341b2840125ed484e1df82730e0e1b4436a84430d3a02c40cf85270a52020402e836d074e1e1c3c5880d0ffa1e9437f845707ce484c961c13d017e094413193da8e0f09cc058844b0daa1c1c75e92c327bf185c72d52c3833e036c34f827327be1c1e13980b108961b5432586430e0e3a8c9618e61001238a42c3856d040a2b2a961c19f01b61a7c13987071d460cfc1a78e828e0f09cc058844b0daa1c1c96193d78012185c72952c38162112c38382730daa4b0c12f83bf088e10c4040805d0d361a7c96485c31cfa02fc09e8c28a593017472e8e2525ee08149644e7d8dfe1ff43c58799877e01749eb470784e602c422387070f323a7c9378e7c8f334f9438382730162112c36a92c304be0efc21880c901b60354040805d06da170c9f381f7035e08843cc8738a7cf15849d38789051a203c1118737043d4f9638380b1088e036c139819f0d3e4f9474f834305b64c8a9f2c431010209cc058844b0daa4b0c12f805d027a4f8e05f86ff0ffa1e2c1df93d786da0e9a383c27301624b0c22380db033e1a7c9eb87071d3e0cfc1a78e7c8e0f02c422586430c96161c13986d501b6067c34d869f0b86308c2b68706a7af09cc058844b0daa4b0c12f84470862036c040819f00ba1a7c09e80bf0dfe1ff43c5872727b606d42b693a703da4f5c74f52c38162112c961827326f21b529f0d2dd0ada185c709539d84b2098c7095379a5aa38d2961c27301b6067c34f8e3b24c70cfc1a78e3884e703a41394cf5857633ce2e18bb28e6b01a413380dc86d73b3477285c30c96190c34d869f19e638a2139c0b124c6097417d8273088e4b0c9f0836b1d7a1b9e34d843926f23b221b5c08b0d3a1a6c058844708160dcc7558cf506ca101c20683e50a1e02043498e21273a17dc3688e5b1d7a08140da804100ba0f2403886e50dce203440787230e6a1e0c0f3822104360e2c2a285e10b160daa9f0d2c3016209cc22392630d36110c21a8ee526f24f76045869d0d36111c205837306ca00cc01486d104ba02040cf805d1c52398475881b5040a01041dc80710dca20343658723002e49d408082b5024636ea961c69d0162067c13984470a4e14a4045869b08160dcc1b28407081a498c12e81890102017405f86fb0dfe20343fe87a50f164b0c7558ebd27b30f2422b53c181161a7434d840b06e600a420386a704ce037407b9214a587017496183a707723ac2139c27327823ae4931827327820bec1f4843127b21b4495053d9863e1aac352869b0d3e396c1af93d5868e2fe29e0c43b086a3b32139d26304e64f046d98eb8a78309cc05893bf1d924f049e8c69b26f14f3e133923ca78302c49df926304ba02040c4869b1c4206d476493c10c0a4f1e02e856124fa081472d53c184d64f022b4c189010215a29e0d3bf247a3b229dfc44b1d9109ce931825d0102062402e80bf0dfe1ff43c586fd101e0bec058850f0d2609cc6d98cf7276e4e941d353b7877e3b329d2c737010200541b782210b7e47e29ccc0c926cb036c146427381621a6c13993651daa112c9bc5365a4c60974040818900ba02fc37f87fd0f161bf440787370e1e4ce49d2826f074e0efc7724273a6ca498c17d869f04e6389472e820514e909ce931825d0102062402e80bf0dfe1ff43c586fd101e1cdc387831f01621a6c99c92c326f64e641399331075d4e96931825d0102062402e80bf0dfe1ff43c586fd101e1cdc38780b126724b0c9cc536581621a6c9d28ed508964d929d2d26304ba02040c4805d017e1bfc3fe878b0dfa203c39b870f01624ce4961939904d63b929ccc05d0d364dec1d785610c1e3b929bdc44b1dc94b0e02e9398a4c7062405880812586498c9b6ce3f086a3912931c69d088e022c34d840b06ca017471f92630f161ff437f80bf04a24f449c052c381624db4950937b04ca4b0a931c05d24c54e661df83a6a58b0994040818900ba02fc37f87fd0f16390c7078e3f00ba4b129bdc0b11c964db634d844b26da4de6137860aa6db3a649a492c31c7e10ec721534984ae098470952c38312020402e80bf0dfe1ff43c58e3f251f0174721836d24c70e9c1df8e449d33112c368c69b26c915a608082fd8576) (q (ReplayFast.packedGroup 6 0x49cc722451982fe14641f8819f04ce1a7c6d745198a320fc46fe926f27a23a74058819f0d3a1a6c34f8ec10a4e3b249e08e3f05f6305c2e18eb89bfb14641f880b10102067c02e869d077e49bc7558da1017e1bf440787951bfa38ec36a8ea71b62149c9e08e9e9bfb1bfc3fe878b0dfa203c3ca870f07e202c4040819f00ba1a746fe852727820e9c91e8013275137f605880811dce391c6fe8db11d9d49be040805d24de368405f87010fda1f1c0588514a4df1464755d3cf07e114661f88267033e1a7c28c8daf868649bc16d8dae9b630db49d845fb8bf6391a3ccc44b0951146628c8e9d271a14663cc83f10162020402e83bf0a3206240c38e170daa36c42238e9f06da4f7c3cb87fd0f163aaa28cc7991b4202c4040805d017e146437e880f0f2a4a3c75386d5088e3a7c1b693dea51f0fc43cc8da10102017405f87010fda1dcc37f87fd0f161bf440787370e1e1464064826700d202c494782fb028e004c00893cb0436158411193baa51f391c223923d8dfe1ff43c5928e9d573aac73645198102017405f87010fda1f1c28c4eab84ce01a416881fb0ac20eb23ccc0b10d3a1a7c2258e170f323aac74e4e178312062c7534cc18d521a94296853719811e66224844b0162020402e86a90d4a14dc3cc80bf198214b4753825d1c8d330634e8cc08f330fc4133869b073b387437f87fd0f161bf4407870f274e4f2c1ce8e9e87e3067c1f887990862385c368931d250d385e2188435247a4f823ccc3f10d3e09a40cf833f069e39dc1f8869f04d2067c19f834f1c2e190c3cc864b0b0e0fc494380b10d3a332296ec6a90d3a1a9429b8e2d258714b46604799833e0fc4134869f067e0d3c3cc8e8283d707ac05f479987e205fc34f8269033e0cfc1a78e7707e21a7c134819f067e0d3c3cc8e16a4c7096c93a479987e202043cc825b0d3e09a40cf92628f33067c134869f06860ad402e80bf0dfe1ff43c587270f324f2c00a81ec8f3309a43cc4d958daa4efc70c43f187e23a8c1f88d9508621b4475e84431dc936566ca83f125ba0624040805d0da249ac05f86ff0ffa1e2c77292c31d794b76058869d0c96190c225937b1d7a4c4c7144d9581621a7434f8d9518320bec7074d959b2a1b4496e45198162146296ec0b10d3a192c321858725ba4bc26cacd9524d64e340c4808100ba02fc38087ed0f8e02c432586430b0e4edc058869d25bb4b74664c56d19914b76058869d0d3e49cc7254d9581b606241f8808100ba11247668e291d7a0db413080bf0dfe1ff43c583af0f331a6c70e43f18f320fc470c8d9501624b7436886d51d3a4efe34e864b0c864c4e2b6858719914b7605880810896111c74e86d51d3e15b41b693a727be3afe3c48d5f901e1e521f8c3f10f3310c421a84390da23b221f8cd9507e21b44935869d033e1b44040818900ba02fc37f87fd0f161e6437e880f0f2a1cdc38786fb101a1e9429385290d36388476485691b6a125c75f83cf08ae10346af8eb9258b022c2034d5f8162020498993b11c7d1e6602e83bf25b90fc60c48d9501020174225844724d602fc37f87fd0f160fc471087991c490fc6040818900ba02fc37e880f0f2a1cdc22380b1258a0efc9df8eb91abe0fc42e18e3ea58b02040c4805d017e1bf440787950e6e1c3c225844701624b1475c8d5f26260fb2962c0810312017405f86ff0ffa1e2c37e880f0e1e02c496282fb26fb4df40a352c5a58a392a9f0c4371d814bc634e864b0c861a6c764858725e233229ebc05d017e1bec40686e500e2001493e4d959b2a4f5c74e53dfa76238ea9ebcd9527194ede28c8e2ca71b02c434e869f1d57306417d8e3e9abf098406480cf0102103420784111d56357c02b8e3f271a02ba989c18901024ce471f4d958102017421a83bf1b2a1b4493593b71d4e062c98953b79b2a1b4493583bf086a020402e8189262702fc37f87fd0f164b761d383ad06ca0db49f392f71da936561df8435010201746ca8ea71c32062c96e86d524d615b475b52dd81b610d4040805d0d36112474f92dd1c3a4e9a96ec78b0ffa1bfc05f825b1c75365621a808100ba062496e926b089a02fc37f87fd0f161bf4407870f0df620343d28189019e0efc21a80b10102017434e869b074e0d9400984091b2a050a96ec44903120efc21a808100ba15ac05f8d7984ba1c1e1308e0e8ad7017437e86ff101e1ff4387878b073a0e9a200c189010203f40a3814305f635e21cec18901620204009836d028e0bec72140b181d202c41ce8ebc84e74a4436a40b18e0e02c49e8827300121002139c2730e0e067c1ce80b127a21b5421c80810d3e099c2008343056a0b6c0bf8e3f1b6a097c98940b1873a02c40cf870704e615ac36a840127be48f634e85270d52193c32186a50d3e09a419f83430a760d3c24b82e48ad71c1c9488401873a09cc74e439d8e0e09cc1ce84010ad64f440048ea29cfb001c1d3456b88020e7438382730102017473e86d508864b0c9ce856aa42715b496e4e7d88021c1c139869b27863a8a200c39d0e0e09cc20093d127ae1b52200c3bf086a0e7434e80b1033e1c1c293852904e6020402e8eb10daa4e74909813d017e39f420052138c86192c2c393e09d630efc21a805d247a09441388e3b1c32394c0da8205130e0e9c1b2836d27ce3a7a4c3c69b0f1e1f24395933103cd) (ReplayFast.packedGroup 6 0x102c6eb803302c10af615b82fd1b5e214a15bc2fd24d61344004819f00ba1a7434d8df10116101c205840d00660d941b992571baa378c6e292f300820ee422183af0f0e1e243c7880d101e1f243c086cf0e560e2c1c4800925de17742a08cf100ba1a4c44c8dcb036a4b1c98c80170412080415e82b708ba4a226f8c2fd187f4acc38146e78d561aa434e869f0dcd13462688c3f00124bbc9bd84471d9a170c7224c3f8c861344004864d187d36be7028dae8e0700249da44d189a21c0a6d7c00925de4c6c94d85c32645214e0048dd689a3036c06a80cf05fa0024977819f0d3a1a7c2688e0502c200c49c0885303ee158471084471be236ba710c2fd270a1342429ce0500124bbc9c2844710a637c60c68dc11b6e379e2e18da690a74e0400492ef1b5e360c429856d253536be0768431073a4c8a6c1d3db1c951346076843100124bbc02e8de304ca22646f884470a3202fc37f87fd0f1613424bfc0091bc637142b686430c96161c13280ed0862017428c897f1af302fc37f87fd0f164f2217ec2fd0012332699f81271b050bf634d826b0c160024321864d08961c0c17e8c3f87e2376a381c0090df7375c702932085fb002422584490c86193417e8dd907e3381425442fd85fa002422585190862035406780e904d6067c34e869f07e238140b0803103ee15841ce825d26350fc6004844b0a3210c4074826b1b9609741f842fd8012112c28c84490862033c074819f0d3a1a7c37d8e251c863764130808305f91bee004844b0a3210c46bc836d010a0efc074805d25451b9e044929f02c2009437380dc85fb38140b08db701fa0bf2373c0f702f515ae95386e48a3306340c88dbd1c0a377a1f8c69b1c3a0e7602e80850db64e9a004c0e9001102c670c86d50d3a192c321869b0b0e3a742b68cc6801302c41f88519073a1b9c94380090ad61bec98446e7873a14642189290873b02c434e869f0dce49cc28c8703073a4c7436a4791868e2fca381c6e7073a3a8c75e851908624f441ce843b08823b349ee8eda8bf70d1c61f456ba55a39a228cc3f1016214642fd8703001215ac34e8ab88e0717ec138839d033e1a7c1a185190dce094c38182b5010238a416d8dbb0202061c96047038a321b9c129819f0bf61a7c1388343056a0e74040805d0d36081493a872b0f921c0c05f818b1bfa182a2fdc39d1d461e4471c85fb1c7605fc28c83f126fe02c435586a5199236869bb835f187d332604082b505a2379a429d30b1c611e4605892d28df71a741028ab88bf71b9c28c839d01621a7434f8e290bf63a8a373c39d1c8914661ce83f11cc10e761f8839d086210d421c8ec90dce4a4472d843501621a7434f8e211d3a081428c936c8bf7081428c456b840a214a1cec5fb0ad60e7430b8ec88bf70fc41ce8e5a8ad70e740cf869f0ad609c41a185fb059639da2fdc3f11cb64a440cf869f04e20d0c15a808100ba112c7108ec1040a09540c580bf262e38fa2b5c5fb073b0fc4058869d0c96190c1ce856b0012382c2c386171992384a2b5c3f1073a02c46d78ea9073a02c41f88790873b0e7434d93c307e20e749e8856b03123ac22b5c3bf07e2020402e856b270602fc37d86fd0dfe203440787fd0dca1c3c39b878b1b42395c17d8e19040a39f40384da1810201741f89383017e1bfc3fe878b0dfa203c38780b126c24df22b5c3f10ad636849a482551c3136862b5839d077e020434d8e0f040a4cc49eb456b87e238d21cec3f1016215ac1ce80091b5e3684754c1891d51368605883f10ad60e7400487919b5e36841df808100ba02fc37d86fd101a203c372870f0e6e1e4472b82fb1d53185c36a4e578162020402e814700060044038827d043536be34e869f26c230623c8ce350c2e392a1cec56b01b6067c34f844b073a385c60092b6873b112c2b580db033e190c34f864d1d520e722b5c3bf07e202c434e864b0c861a6c2b585870f2206240c586d50c2e384c7328e350ada111c66385c325911e461f8856b1cae036c040819f00ba1a7c05f8daf0dfe1ff439387910686382c15a931910a51e462b58daf077e0fc472b80b11d561e449698e188f23020402e80bf0dfa203c38786fb101a1b940588139040a4f5c038856d00061b543c881469d574b4c7294e57a4d64e747054daf87e215ac3ccd3791c9515ae06d83bf07e2067c02e869b0d3e112c2b580b90316385c7168e650686081415a93b91c8d15ae1f8856b0f3229b6994825b1c251e662b5819f01b61a7c1ce8343056a0cfc224808100ba02fc37f87fd0e4e1e6472b8e248f33020402e93e28ad7036c1df83f101021a6c71a8e0f04aa081470e93d68a330bec536439d877e146422480db07e2020402e869b27060e7405f451988920fc4040805d1c6a38ec12b856b017d0fc60cf83f10a321e6475e8799086210ec220869d1db63b349e085268f3310c434e843508664f8429393c11d7114660bf83f104ce067c34f85190f320d0c16d93208f3314642fdc0b126e238fa28cc51907e2099c040819f0d3e36bc1a182b50bf61b44943923d0202391412f92c08bf736bc1f8819f04ce1a7c1a182db0a3202c4040805d0f324a1c9d685fb088e3914766825f1d5548f66d783f1033e099c34f834305b614646dd4eab817e36c46af86fc8f33190c32687989bfb112c76d4daf8a3202c434e869f1d46))) (q (ReplayFast.packedGroup 6 0xaec6da8dc109a215b49c9472381920354321864b0b0e1aa4353869b0d3e2ecc5d885c307ce38c47648bab0ace10ac2128eeb009e4832383c0090d361a7c6888d0719ea350a381c0b90c9e190c05b82e91c76383c6d382bb02c3192c3218e3f0b0e360c5f440b9816e190c3268e99095102de0b080b70d2602e4321864b0b0e1c1c07c80670d361a7c3818e9f1c323a7436a870b9b2a15b42e18c230276287496c80728e07190c325858705f61c0c7128eb924263b52381c6a90d3a1a943738527092e14ea373c2fb0d361a7c9d0840b1dcd1a4e9d9815c8173058405b87070862032403380b911321a7432586430d261a7c385850f2596161c3738e9f19ee389475c87031daa0bec2b680bf182a1bf437f880f0ffa4e943c583a9076201ea373c643016e192c44c81610e0e161c9658431019202e434d869f0e46386474e86e70daa0db42b680bf0b861bfc0588c230ffa04ec3c58a1d07520ec496d472385f61c8c1b5c36b1d791c8e17d92cb1b6610c407880bf0dfa203c387926d028203fc6cd470b8e163acc74f470b8e163a9c77382fb0b86363a385c4db25a602c42e186d48e0f002432586430d361a7c6888d231a5e350c17d85c30b0e184469540b781721c1c6ed80f1016e1b42383c6d102c202e405b86e70e06102c0788dfc8e0703c476646e781e23a8a205c4db25a5100600480f11a650ade32586431c7e161c6c1939e82c3390c0b08e4b087e383c03080091a2a03e403380b911320adc05f80e32502354a15bce4b087e383c03086ff0ffa1e2c71f836d1b060eba0b0c0670da2390c72284331c1e01840048d15017222642258161017e039c6a98273809e4a5a0b0ce431c7e0db46e58e4709b610cc0048d1511321bf4407879507da103c2088e3d1aa6014c94b40b98172097412d8e1881731c1c71d40b7a596112c2188899017e1bf437f8701101e1ff43f6870f0e4e1dcc05b80b902c1067e26d8e8e82c3032405dc26b051d02e622580c900ce002405c82b50176058468440bb8192019c00480bb1a460586039801d024502ee06480670012048c00e840100e6481205cc345259602ec9c580b91b8902ee9658e19017309ac34d81b51c3a07b205bc7010fda1f1c2188e431b96391472380b589b61452004c69f033e0adc139800904da0d0c16d80b5016e4af438584470dcd02de05a8723001102d615b8009033e1a7c136834305960cfc35586a506c602d415b8009033e1a7c136834305b61b9c429870b08964a1a05ac2b70012067c34f826d06860b6c13992b90df61c0a004c19f0d3a1a6c34f80b7011600240b080330816111c38540098012372c3c080091b9a371410280b71bae09cc05d80b501720adc02e872b250e4bcc96386d9077e376a395c2b70d3609c49e240b7816e381415b872b250e214e139800925de353c2e193028e570adc34d827126561c2e7028273025606146de40b78f0200246e28dcd040a00246ec8273056e067c34d869f0e06372c1388343056a02dc39586070f9215843c78ddb274e375a139d2b3033e0adc0748853256609cc3c082b7001201746e28dd71b9a081412a870b250e110c2b6934a84e74acc15b8273033e214e34f826d06860b2c0048dd084e703a41394787a69e4a2c1a782e484e70adc0cf864f0c861a7c1398251067e0d0c3c38e0505ca0d3c536931a8f0f1a7c15b819f04a20cfc0048dc504aa4cdc6e64273a5661e0415b831f001237346ec8dc50f0e10c421f82728f0f08140048dd9010a0adc0cf805d0d3e02fc37f87031b961ff4138872725ea0d0a3c0c2b70012067c32786430d3e09a419f8343069e4cf417242b780120adc66446fb88964f4217ec43b1d390ade15b82fd0df61c8e391869b0d3a022c0cf86430d3e193442987810f0d214e70287878012378c95d8dcc8e4711249e846fb8306002437d82b705fa1a6c34e808b033e190c34f864d0e4638143c0c1610066102c22384a88e474d24385800900ba378c6e68dc525e6110c07582050e464f9c1b98dd507724f5c36c800d03cd1c8e004844712fe376a385c69b0012067c02e844927ce00cc1b992571baa37346eb8dc51b9601041dc80eb040a01c4372880d0e464cca17ec2fd187d13466f38dc088bb397471a85c31cd10bf617e93d1030611744298e050f0e0bf434d86050d3a067c15b845d10a6022470280e90d3e058407e934900ba1584268820526364b1c04181b50e564f1c3e4870b0f0236dc15d811a8f03193c32182e9056e002497786ab0d4a0fa46d044d1856e36a222ec2fd27a211747028183056e03a4991836d087602149a48e0500ba02fc37e86ff101e1ff4367872709a21e043c3cda5024e35da3c0c69d0d3e02240cf816101fa381402e81b5002e00f46be8d6d040a0aec93a44d19c0a4c6a22ec2fd001237649e8836d08760adc0048dcd04ae067c355869d0c9e190c3528dc5040a372c0da845d0a4e13446ee8497098e36741748ddb06be0aec1df8347176d134602e83c1130e0e9a22ec0091b8a08146e581b50876021412b80eb00ba1a6c28c8d60880f4e0c9bf8e3485fb0adc22593850012112c28c80e9086201746e68dd91bb6375c12b808527c50af61b692a2856f002466482fd033e1aa434e86a70d36134415b82670dce1c0c045840708164eac39a42b789a200240cf869d0d361a7c15b82bd0116) (q (ReplayFast.packedGroup 6 0xdb421d826f1ba6372c12e8899016a376c6f083bd00c61a6c0c180f1270d0516133828c816b099c34d85770c0d01d603a8e9f016222641f484d905fa05fc72980ef080e3a7403180bf0e021fb43e38ea327a2112c05a8ea680eb1a9435583e906be1a7c03a8e5d1c860d1c74a407581620fa435286ab06be051403a879905f6058415b806900e61aa434e86a5018a0324293853b098e01e215bc2b708160bec732834706d50586354869d0d4e1a6c34f804f25b2014c6fc842d13ae276c1f389d280eb02c413783e90d4a1aac1af81450312101c44c869b27a203242258161056e11743b9804f0e061bf437f880f0ffa1c3c39b878b2672181c22e80690ac215dc03a85fb07523af430d8ec4828b002468c81450df61e421f4c4d1016200241f48d2289a313440048d2f07d202c2268c0b109a20fa40048d431b663452268c4d10162099c99645fb887610cc75e44d189a23a7c75384db1d4e330475144d181620fa426845158d9a088222ec6a50d5214dc34f80631c7e3b0475e82fb0a5a23e21f4c6ab016e03e413380690d4e0a34940824c816f014491f40b1816e37640588dd32692373435586a506be11743498dd31b8a057428a83e90bf51456077818300c2021405f86ff0ffa1e2c225869b0c0a158495a8dd688bb02c405b8dd30d4a1aac1af8dcd068e377c0048d0900ca37640ae86a90d3a1a943538ddb0a6e14b461e83e7186209cc21540b7816e02c474f808102fe11749808e5301de38640308255017e1bf440787370daa38ec12a80091a4601940da85c3043a08941138df52532357226cc4d90da911767368e190a2a1172373c06500a201da28ac44b0d4a1aac1af869b27221aa434e864f0c861a94293853b0992125c17482f488bb05fc0408e5301de018412a8ea7087a02fc38087ed0f8e136c28a8ea286d71a7434d869f17e62fe426d821b8b863b9a05bc0b10e461a9435580b106be02dc9a48189010211743c886e725961cac17d836b0e161bf44078737043606d43c0421b81ea013c04386a90d4e086c11082230b8602bc212920f0c363baa395d2d51c951b9e05880b70d4a1aac1af845d0d521a9c34f824b02ee1e5439580b1016e1a94355835f08ba1aa40bb8795036a018417d934903120204429880f0dfa1b9c1b5485385f6020439b8db30436089c6b447959aa60d1c0b389ea8f23002434d869f1a8634542e182fb27a9117634d869f08ba4d8461447738d521a743528e6509b614dc9618e60816f1a6c05b877181b24e42395caf71aa102de05880b70e47390c17d8e5d0d561a941af83470d3e2ff2308c701017d058635586a90d4e1a7c125817702c20bec308872309b62bdc6b247238d3a1a7c3c846118d3a1a7c6ab8e6502ce136c4eb41618d3a38d46a98e4702ce0d1c26d89e2828b002434e869f1a2a346490282fb0f2102de0a28e0f05f602c470980b700ca1aac354869d0d4a1a7c1af816101ea013c1a38bf309b61844716470b88664c1203ac3b100e91c1e0278065252d051605880b700ca4d2435586a90d3a1a941af816101ea013c0a286118896149c29d84c700e9051607a80610312020415b82fb036a1c0c37e880f0e1e1cdc10d822325be18440b18145028204043b847038dce398476d80ef26d51b9e21980f1017d184602780f5010e1aa432186a70c9a4b7c05792db084a0f5c24f42b78d4a1aa429b869d1c6a391c722834709b614b461e41618d4a1aac058835f0d521a7432786430d4e10ac0bb82b70896149c29d849705d2058215bc6a90d3a1a9434f8537056e0bec30884db13ae304c0d38bf2856f1a9435485371c6a354c7238e4508220d1c2968c30816f4d240c48081001234446998d151a3201840798433017e1c043f6877305f6062400486a90d3a1a9415b83470896149c9c5853b0576125c68340b1816e02c49c4869289a3002490292d31a29058635586a90d4e1a7c21581770dce0bec0b08703057638a42688d508e071a7c6dd84d11a911b9e7228e0f1aa6369c20881670576272a308c69f1aca3b6c268c1670822274a15bc6a50d5214dc004869d0d3e481469d8d330a5a304a0b0c69d0d361a7c5d98bad07ce2eaa058c0b701b21b440b08e9f0daa0adc3218e1901b21b4436a8e9d0ada192c2c386ab0d521a6c34f80b1184604ec0ba8a1c856f170c71d41618c8602dc06c86d10c96161c32781611c4a3b5497b82b705d236dc15d8be8856f3b3435486a5033614dc767852d19b1058605b80d90da249ac321864b0b0e05f432782b705d218440b084d11b66383a268c2bb09a20bec6d341618d361a7c0b082fb19e5184695080811c62370477282bb020203c496042b7816e0364368819b0dce0adc7234519804e007c03940b9a5c2026205bc64b0c861a6c34f80b701721a4c0c48e9f1c3238ec36a85c30b0e3a74058856d027a308a05cc0b91ba63a6428c40b99d32385a05bc70301721a4c32180090c961a6c34f8587016e348c74f8e191d3a1b5403280f90e1502de32180b90c96161c38186930c9e02dc174869f05f618447128db71daa4bdc15d8bb08c231c0c05c869305f6193c32180b705d24d34383872301f2019434e86430c9a149c25284c700f5134634d869f057636d46e084d10c211c8e17d869d0d361a7c3918c17175a170c3958e308e470bec38387230e561e066d98e308e57) (ReplayFast.packedGroup 6 0x1df23b6c77f0ed91d6e3bf875a8e8f1dfc3a347338efe1cca38cc77f0e311f3e3e887ce8f831f443e047b58fa21ed23d0c7d10f411c5e3e887168fd71fdc3f547e38fee1f8a3cfc7f70f3d1f663fb87d88da7207c36947e5903e1f923efc81f0fbd1f263e487ee8e431f2439047c78fda1f1a38ec7ed0e391b3e40786ce8f07203c3c1471f901e1c7a351c81d0d45205e40d86a29027204c35147fb90321a8a3fcc8170d4518de3fd86368da71fe431b40178da6005a367c6cf002d1b2e365801693970bec0c4825d064527160309262935f01a49ad49878cbe4cba404c66f10111a46330869092ff198490c44038116100a059c087016502be04380ae83eb01a40fa440581161012204c08b0811174634d85d083fb01a40fe41f980d207e20fbc06903ed07ee03481fa86171a7c18546898cc21a22244c663091113ce34e84f28bab1a6c2ea44f58d3a13d227bc69d09ed13c634e84f08247019c091407b80ca01ea056c087015902ae04380aa891f198c247448b8cc6122a243c663090d1236331848c8ba71a6c2e945d78d36175a2e7c69b0b9d01de03280768d171984345468f8cc21a3a346c6610d190c4634f831086131a7c18448f9811247b20adc08902b50566044815882bf02240af44f98d3a13e2039c3e500e5214e02892108f3300246a14795801234ea3c8c0091a6d1e2e0048d328f0f00246974781801234aa3b9c0091a4d1d2e0048d188e870024688473d8012343239bc0091a0d1cae0048d0289a3002467d445d8012348a0aec0091a7d02fe0ae80bf22a2463487b917300c2095404081b502fe03bc22e84d11efe1c9e098907e8e4748ec10e4713888246fa388d22303b517ee12b85fb1ded1c3e11181d2817f02fc8769139080f45a4040818905f609840da82210e7a1f24389906f010203fc0b28140817f02fc203870d9ebe1c2e09890688e07153401b47018eae1bfe3fb8742880f02fc26c84070dfb3cdc37dc131207113667a9813120c102fe0ae80bf21da44e48b48261036a13447f9816706b203fc83740bf82ba095c26c80bf21d20204077834709a23fb40b381738dfa1bea0b8c1730d7e05c237ec03900a2443c0ff822f1bd91bee0308fed20d243a4077807980f204cc8bd46d58be6091a366c4cb243d02fe0308257010606d426884071faa03941138183043a1cdc40786fd017e43f421a90fa8bf7039411381670bf51a4e0b381651f6d101e12b84068bf7020c17d82210e7a1f2437b8359000602521acc08303120bec1ac814089b3095c89a90e50106062417d80ef09a23f9c1138167043e1cf43e486f70e261362268c04f00ce4a5a205c74b0e6d05760ae840b22a2463487b9173219e018412a8081030e06d4077870708bb4004113821d0e6e203c37e80bf238210d48df440b88ba43b489c9169218202040c482fb0202018413081b50576102a22ec2570e0e117403084d121d242e47f6818902020aec07285fb221e0144096917b00f30204032807907ae45e48ba9177082a011c21a92e48bf701840d881ff271d134612b8083036a13448548fc703120bec072822704421cf43e486f70e26059c26cc09500060502268c1b50106095c0c682bb09a23f541138347043a1cdc407876f064d134615d818d036a020c12b82fb04421cdc407876f068e4e2a22ec257226a439485a8fe70106062417d8101044e087c39e87c90e26059c0a0415d82ba3dfc09590ce86c302041b0415d82ba3d4c09590b482bb09840ae82bb2152430485c84078102062417d81b504421cdc407876f275d05760ae8f37025642a20aec26100c202040c4840705f606d411087390e6e1ff440787270ede49d49c5815d068a0bb2205c221257e1ce2203d0b902563d7a1b0c14706b3086c11042738a4e11ac27b421ba5fe1c420cfc6b10d7e0d6a0aed183040a3dc2058c3610d660d62039c0750c9e190c0398e050f0d01ce039821b02ba01d4134869f06861a7434d8bd7033a2ad40589325198e078496e8e2882bb086c0ae807504d21a7c039819e816301d4134869f01620d0a10dc07300ea4be4134869f0686036434d8e390b86182c705419f8686067497c819e80e7102c203821b00e61aac35481770d36271210dc07524d209ca039c0750c861aac354869d0c961a9c0bb80731d32161c94386930b86383c6a98e3f02ce15b450383e7085627d2039c6ab0d5205dc35286a700e6377c6a5842b1bb614dc29684111bf227c2039c07504d201cc35586a902ee1a7410d84db1bf2212210dc0cf0d36182c10d407380ea102c321864f080e0b940cc926900e6101c20586ab0d5205dc34e86a70d3e38e46fc89d7043226bc05b824c80e709a407c80dd0862021426d83e71c5a391c6b2806104b6038c972803900e5102e15b840780ea1a7c134834f1ade0cfa0b0c80d0e1902d603f80e5045e011404a407580ea02d47028009260d02d60b080650d561aa40399297018a02d21f4c24d06d703dc147421b8436391a17ec03307450ade0048d1e82c3022435586a90d3a1a7c9a840b582f64a7a058c0d90da101d605880751bb21a4c6eb843b06da02d444c8dd30306375c0318dcb04ba373407780bf0dfe1ff43c583470d4a1aac1af826f00d205840db927903ed05866e6826f1b961aac3538dc3048e08945169327041a15dc6f040b580ea376405886931bae))))) (q (q (q (ReplayFast.packedGroup 6 0x86e03c8ffb00f21c1c7b880bf826241e203cc21b00f244e487691691fe6096c0da816701c60ca488e8377017e3d9a1bbcff32272096c876816701c60ca488e8051010201848378043026649848ca83d72326463c8c88415086a2072194c22906ed02fe203803b01c20dd203cc21b017e1bf412a807921d23f540da903901de05ac02189da80f301e4194870a93c70a5c17f432984aa06d4194803b13c50ca60988fb680f303bc12a806106523fb47af8bb3217249fc834801d00f12ece09290688e47105404b432999ea00e40018c3f0652059c02180470e46081c930909507b24212194c32902663eda391c0ef044e06d412a821d0e724c5439189c5068a2f5a194d00b19e606d40bf808101de09541948fdf193a403c8048bb3200d33d60da817f010203bc12a806113c63bdc67a8fc724fe3edc00e80fd0266402c24b900d200e110496b801706ce49ec8014cf584aa06d44f181251f6d33ce103926107b6403a194c1b502fe03bc12a8225065208741a281a30e72050490b931505f2031c06289c5056a0ce2678c3d924c133662848488987f3bdc0218f0e93c703bc0b389db844e0dd237ed0e513b644d210dc70704363d9c098906e84871a1c2dd421b8e0e086c38642418486090436045b98ac216e210dcc3f036a1c1c05f821b018e031437e82051e6e278c787435186a21b024f1c17f04a6059407f814105f2049497d8f288dfb1c1c4f186fc97e73b8440849e3843630fc4f18bf29993076c663c035073d278e0bf80df00c2094c04189e30262422c21a83bf19831dfc38286e50eea33024f1c131211d086e61f81b500c2094c0418707198e081479b8f9502fe03cc4f1821a998f1c1c37e8c3f017e2fcc0bf80ef00c2094c0418087026204ac847902500ce10e43bf870521161b943ba83bf198301c400383a6975717bc5d54c3f93b643925f9c9db17e602fa61ec2710c19278e21a8f88887310c484784370872424c84b819d13c52fce077817f036a0184129808317e6031c06280f51e1e3e540b280ff02820be409281331e523e5c1668339092e0d147c48f99088214b49384bf3836a094c5f9821d0442088c11282f90e0e3c3c7a2812500aa3ca405580af059a14340ba831b06752fce04380ef02fe0184129808325d24da49b187071e1e04940998f291f2e019c0cc849717e63e642228f9a84374d049b4821a9863009c0e9421b84fa08720a0c1410436088260ac0c50685304e038928d13892fe6028921697e709c406e843108964d040c58f9897af0ad41764bb38ace10d440f4bb18ace2eb61b383a8849317c4123424584921af41224bab83a606ec2ea4b898bc61f4257bc5ef0d812876913855c93c709c406e49db89b203bc12987071fce089c0b3837722060144930915920c20ec40928133216a456c1eb849722a645748aa836713c51f3e9b4821c8e47089c129808313b6001439147138be2092a1bbc04503660dd604a8b8904390ca6041822503661c8a10fc37706ea195a0b9c271068102fe05f82b5043e05cc8c690ed22d2097417d8189036a088439d93750651101e11181d4864f05a41734173880e087c193817322e517ee40b87cf0a6105ce3868fed068e43a40b380e5010209540b94327843e095420380bf056a06d4389873b26ea17ec19390f68bf7087c05f82b5036a095420387130e724c540f28207040a07fc9b486f70e764dd450e85fb1efd287657b80e5044e287489691c702ce014404a9261008e0f648de4af7943a4002389c21d0e26089c7ea4a6d8f42205a394c729245e046a389c221043a0bec1139000880f087c389918d080e43b2389c7070e261c324e5c6870b711dbe33b82e88e27087c12a870700c202fc15a80830ede3dfc87b820501d604ac0bf89c5219e4a149a081372386125c38991c48edf06d412a82b514da081479b834705f6272c11092e90edd29b612a82b5138a1ca49ba8327868e060c19342e781fe0d6216fc2df0c920b9a4f8d2cd0751087e05f82b521ca454489a913905f609744f88fe7044e087c39d9375143b0d1c4e54a078202046a4f8c70709b1278e04092a48e47094c39149db80fe37b205cc07f0171207e030927c83d701840f5481d81c64b9222fc45f24850e7621d839c8db3018c36c435984ba0d6240dc08326b9206607693d8902b02146d8456984c215a2409c0632631203e21e92b4901b198491a480581f24a023fec25b25d91fde34c8d728fdf0024902407180ba01c22e4c6950b91171e34a85c68b8b1a542e244df8d2e137a2adc65b0ab5157632d855c828302040a041e580c2079204cc07f01310876041821c828702040a141478102051a1d5c06307550ea603183a8812b01fc04a43ef810a0fba1d3c063074d0ebe03183ae875b018c1d641e980c207a20f6c06103d9079e03081e68237017c08d43ed810a0fb204bc07f012d1fb622991e68563197c15842af8cbe0aba159c65f056511fe32e847e8907197424144818cba120223ec65d08f90ab632f82ac8443020c11043f3810a0fca33ec6590cf90bfe34c82fe89c71a5c27144e18d2e1382181c69906050c0634c83008d031964340447b8cba11ea10fc083043d157e32d855e8aaf196c2ab45598cb61562366c6610d991f8640287e08faf20143eb47d1902a204a00bc7fd002d1dfe40693968d972034365477d8efe) (ReplayFast.packedGroup 6 0xa6c15787510eb21d743da82c31e023bec15d83431e110b0e14d812b026e3f1c161862708f922de7648955116e0a5415787590f6a25ac045808701123f5c19288f708b63f7e096847c92d7069447d49558036030490b8ec9010e02244b589551fae3f7c09d812b1df93f9e09d8fdf834a251a7ebd01302ce3e8a4aac0cd005a07d4060801b242e132476480cd019602241a189551f8e407a4aac0891fbe0aec7eb89549fbf3c2409790809faf04ec8174fc7a0320bec809496b9d9e13ec0d2896a9f3711f47ccc2af1f2b1d6c3db4f7f810e02240b84f7188ca13da7b3c28f048915c62b886569b8f1fec36f861c97e71a6404483031b8e2fca3fac7f50ff53d7e3fd8f538fb2155a7a2c08701123f340b590309a6f10ec69b4f37803600b40ec4f0f8276253277bc6990fa13bae045889d064a2282454c5db0bce22a217fc69905fd3b9e2f288169d571d6c7554ee5810e02247e7816b20653b6e2f588e69dab0a5c9124ecf81160224766c46b09ed3b2601580cb02453b16337868c9d8305ac0b28fd69b5f36bc3fc4ebd9bbe11ea75cc6970fa13ace32c867b10023ac63ea87d10c561562755c80b0cf93aa61338ea695172a9c54a838315150bfe2f0821910223b8417f4ea7836e07da365c06103621b2a751c56d07593a7e20293e51d3b13fc6ce4e9984c2064496b4e958bc637f2747c45b09c139f62cd855f1cef47cc33e4e6d80ce129a734c5410ab9399604492389cc310442078fb29cbb4d5c8f54e5b84fe1dda72bc61f1ca71b7c4034e4b9f7604bc7d14e458bae17bc2014e3f8d8619bc26482ed0d1938f621a83bf1a5f34bc1d646f5a4ba1bd404b4e3b8bde174271cc26d03e938d613483409c6301640ec4e2d80b200da714c1b304524d12712c5490cea195a710c0c9018e182a70ec287063217cc050824a8817094c141840b2689158e221856307510a4607b80ae85170a44063828a9c330cac15083089c2f1434054817a9c27384c527859f1739384e2d4859b1499383e13483429c17112c9044dfd8a7e15626fcc6c50d8137d628184869be3178c4084ded88ca121a6f3c5b50d110e9615886330ab90e6e1cd80210749378e3fd86df0c41378614a875b0559377e3da88169bbb1b0c6edc51b0a69376627e84650911375e2ee8d649bab1ebc3ea85570c6211ea6e9c463098212226e8c465091937362f28d5c9b97054c0bc4dc58cee12a26e1c67705c53706231848a9b7b140c6ddc463091136de1fd83248ecf1d9c923933a9b6b13fc1fd84f09b6714040a984f29b6302040428d5308b61ef46d7c7b108f936a6401847d0c4e49326d2c4530bca106a6d0c1531b3b11ac2794d9b862a1b026cac27f0469363e08b816c9b071e8c3a382369afb1fac3fd4d778d46188c9264d7390220a5c77083029adf4d5c33d4d6d8f3e1efa6b4c29706053576042807f1ab9359604280831aad35869ab924c9abb114c20d4d578a8217226a9c45b09c53546030878f259e4a1496b800d03cd353e35e86bf0849352e27f84f69a93015c0564d3f8de21e2269bc36d078634ce1d48d2f8ad601c2407c05f101e48c408d481d82d60252191c257068e0c8a402c5470b9d1cee283817a8e4f148c23584f08e1b064c08181588e0717cc21646fb89d623e229cc5470c1514ce29c86b10a651bde134828c8d2703e428ac053241d0dd60c98122864b11ac27d851b09e1050612d81b506e902fe0738047082a026203cc079017e44d40a0870c84371b940384141a1d245bc05b910f01f201940408061100a41a490b8fed02660494024801d00a645ec85c927f092e45d48b9832522f2098420a881c817f02fc07480bf00f234dc10d80f11f2902fe0a080bf0df51366062828c817f050426c80bf00f110e601f8070864f153c3814325864a10dc22091d4864b477421a91d6817f096c0da8439017e0c9469781b500c204c421c81372122125c1934325817e0d3c1a2817f0e4e0bec110873b26ea0c9221cc12b02624092194c5510cad0c9e83f90932116062422085148283136412d81b500f20c9c0a08f3685cf142c360414182fe3c3c699812502820b9a193c07909b2096c19380b72072438410d8fd502d60ca2193c0b704b606d403083270e0e1a4c6a44327816e03e40328083100a485c349801b00720c9c69f8269069e3444144817f04460874974936926c61bdc21c8095024a3f1a6a4cffb0652449269fd001065244b2193c359064e03fc1948fb689b334fc26c4d438eea0e9a28ac08304ba0bec28a4d3f80f202dc88181b301f2439483080ff024a05948a290b506b234448a84d3ba51a079a69bc0e301e24022173cf7f05ce3c3a699c1651e1d34be1348199059a0d02695d28d03c9349e17c83429a4710dc3bf4d1f80ce066406e435586aa1b02193cfdf064e413268cc19b024534562f785d482833ca47b88d0d1e1e0be407f81409a2349fc00e92169a1b0664134834f059a0ce2684c33f06820c5c67d4d0784d60a32681c5090d8133ee150923899ef09a41474cf5865e0372679c1bb03b10dde0ce8376987f18343058bd78a8e17525d9c4c308c60e4a4edc52f08ad1c2e1b383a684370194402407980f2460c03c821b22dd1bf610f83a0880f112c61e437784e2487210dc07921de1bf40da82550436089c10e936901ca020c030807902fe4d048d584352345)) (q (ReplayFast.packedGroup 6 0x7d4161897d11da220441bc1e1229920ce2f885d2904b0b0c2c48825106617ec41b897d0b2e2202419c825106620de2d4859310f520ce41288330cde2202419c5890b56165c4be891510631b143664825904a19b44158820904b2094415c59b0b5221da412c2c30b1217ec410c8810b3e25d231bc65f06c117f633685fb8d8a1a2a1b0c7f903af491c156408f8fa218b423e407980f2023c48282c311b219a476481d7063e40c43348659111e404c04488010ffe1d743e886970c5e1a5471b8dad1b9e0b0412d81b5030e04041b041d780f20b0c46c888f1d920334060802d03ae219a1f5cd3b00e1075e13e81f5051a42ec89b82bb22f9023e03c88d905861b1414f808f0cde1a2c1f588ff11fa223c06680c1003600b4433828d03ae09f40e381e121fd0fae47d888f019a030400d802d0b5e219c478828d11fa075c13e81c708aa447a047c6c50586024203cc2c300f21b1c048808f131901e60478079131908ae1178fea80f33dfc03c41db838e157a03cc2c30d8a202403c86c50d320b0c0ed884d1d8a0e4c25588450cba20ac44e85fb08aa20ea0edc2c304563f9c772407984560b0c76483eb0bfa01e44a381a5109101e614f808b011201e426d8ee503b620aa2fec8a104323d1442f44dd8116174c06780cd011630fa1f5c31b0d8a0b0c06680cb01820d0c146835a8727132c762429f819a0a7601681f4845b0aac32b422b8d8a0b0c06680cb1d9e1afc41f419f9bbe25aa048c4c91d89023e1618ec901160e4c1158637033e20cc472822d116e237c76d86590d32021c044813b08b61a8c40887190f721f946a984e1011e236c0498fc3024a05b2047c43d02763b6c410808700fa022428282ff11d608641f58fcd214a2fcc0478091031e18cc14f829d0b8e1b3c2fe9362845b230c470813b0116021c00d808921ce3f3c10c8093045223ac46d8bab21bd067e76482c3072608ac31b819f09ba08b42f388c3118e196434c86a30eb620dc99d422d8cb20334043802d011204ec14d869921ce3f3c853822d0d461db418082bb03ea438a26ec831113a196434c86a30eb622cc428419f872608ac1618637104a067c10c85e10536021c5f98feb02d2419a0cfc3930456196434c819f12b217ac351875b116623220cfc9430d32067c334865911521f4440084b72499067e1c9822b058618dc0cf882505fe137435e86c705860334065883f86860d7226ec08b0112175432884f709b90bfe04580870bde10aa0cfc2c3072608ac31b808b124613ec28288570432067c424907f107d067e14d86590432178434c82ff0d462fcc18f8747033e402242bc39304560b0c31b89230a0a13ec35d829b0cd2196434c84dd01162274422884910ae116c2ea853d23ed137614d8699010e022426e89291e1e222a26ec6690cb203340458087005a02242ea853d0a8e07f403c891d0bda024c3fc91f71f9e1f5c26e89311296166c1c38556923b249448e91f708b62482491c6bb053619a432c86990116213449a892309fe251c22d813b1dd6257c2ea89590a7a17ac8fb4eeb853617848034923858621344918093126a021c017801b12b20e8c1c38ff88c6f22347f6893511ca0a6c33486590d32022c25b8eeb0d7614342808923128e116c31b895f043241fe1f3916e8c6f022c2ea89590a7a0e1c31b90338f6a11ea44ac7b50c6d223618d80870112142c0bc422b8726069444a888d045522ce0e58986911b196434c888d240620043e8889d8bd62142446c6590d322234285808b010e17642f6842b124908ae7bf822a84631434215422b8586225433486590d32021c42284af1062493440087530fa2261c118822b1fd52256419831b116522363e88801240508d630685d6833f067c04982750469222e0498fce872722341c9888a912340cc0b38fae87270b0c1c9850b0a0622821c9c8c3113a022c04380891dd620ac09d8fcf21de118c45084c121e612fc4488393112a104487848a1905606944504eeb810e022418d8178912f20043a9933a9117222c14d8659112e12dc08a82af0eb21d6c3da880b08fa480c22d8eeaa0f30abc837c75b10164932834c0871e6e0912830c4cd090d41362ac90398fb21d5a818cff310cd409614a8111055d407e14a82ae9fdb0c6c04380891fd9406633984a4a02717ac47e48f78a06374a459c6990cb23b6c45988f71da920de41b88c30222231a0edc8310446006c016808903b621440e5902d024a428a807c1671f4d23a6334866711d140363aa8986a01730fc2e95009907e04ec4904825904a20c433481c5130e1d6c4058ff285870b0c179500784322fca800c6592001400e2a085589e8b3d140b38f45010e05947d55001a6ae3fca7fdc4c10a753fce2d4867c9e1f3c3c42b4fed8a0e05da6d4c8170ff21ed46d449258bd62492161cf7f05853f7e34b86a29faf0f9c2e24fc78b3e15627b8c115055e3e544b5c4b112ab116c23e48f7810e022408a81790a16237a161cec905861314231866f0949230e045808909fa3dc2161cec9010e022441b82c311b220cc45988df052e0abc3ac87b51fae3f7c045845b11c20c940d288e4916f0c944704837906e044c08888c2906f20c408a884485870b0c76488450182006c90b808701123f5c096812b034a3c4c26489348587006c066802d03ea030490b8ec90196022445b88371062) (q (ReplayFast.packedGroup 6 0x207a714c25b1c513c362f581cb1e170acc6fad0390abd34ce12d92e699fb104c1f6433986723df24b0c4631be916e603285b90e95256e78e812d1e9121ce755901e90474f346c545b981aa01a4032802927ce01ce03987868b0b054c150830a892341bc99d4371876216ea1b7c629055d0afe4008753203d016e02d82b980ca3c34033812b2045016e02d858505720efc15f8929209d0afe0349063040221ca15cc3b100b60ee41df88f71f9a421a02dc06500b621942648f13076a0ae4785405b80ca3c542c2806500b60ed478582b9097e258215cc3b111ee3f3202dc06507623c4c248849500b623dc7888fcd1ff1016e03283b112c23c446998435077a0ae407885b91046016c4ad42b980ce01940c08efa80b70194783836f1a0201a478080671df633f467f872b00b60ae415f8f19052615c21b7c06500d23c0406980c304c2095478493671e090afe96b92cf075e004c1b8836f25820afc84a42b98ada098c96b92cf075e004c1b8836f25820afc15c90958cf61b4c3ff458580ca14a422a85851e21424e1db8f82a12315042ee85589eb3194432284a49c3338647ac508b89da149a83fc53f0aad2eae3398ee48b0b115483f8bab0b09420e3a982b2a03b40741d7458588aa42322c0c5850c8a1602840c5091b7541fe1d888650b75419e1dc919e9fa705ac0b28fd2a0a70c1c155503187f6173a813c5f3015210ba80ecebf07d9405e1b683ec92e722b446881cb12e5404e400900d8ea60ab2804c1c9130d225e44b86809de33bc47768f3182ce3bf2778c16b02ca3bc276dc1cb0bd6157a6d6cfeb1edd34ce0328f17077a3c324a3c015000a34ca49bc06700ca3cc41de8f2691730c5c6d641db8bd6076a432cedb128e019c03288650d0e24dc26588b91f9a3fe4804900d07663dba806c0651ed940261e48127218d3fe67fc9007877e0f248414ff980ca3b2678683b31e15243603380651d9122e60338065121a22e408a8bf31e0d24de2628eda90df24dc4374feb877e0f248ce4fe78dca4a9c1d34d3f9a7e025a7e6c02900320e82432cedb09962192434c67105d617ea432cedb128e21a40338865077e01941de89119e62049478b486580ca24447c885ab00ca2194262886f022a3c32488c06707a204ac86c48699db624440348067098a243445c811510d2405a488c06900ca131448688b9022a21a40958f0090d322e443480650032009c48881d903923bfc10490529f8704542414f4783fe08047b44f459d2a3c8e81c82ac9e1f19bc7724eeb80d2019c0328f57025642da094c06900ce01940948f1f026a405a094c06900ca04bc0948f009dcb019c23184a4926f24dc0f088dc8a73160c29c8584928f251c76dce6d01aa034403385270cde11ac2524ecf8d8a3b12764cbf31e0e019c0328e37824a3c8a5f9c12b026240724a3c4cb128d1ca639481ec940f3cac0928f10928f13144a3907b00ce01947b981272191251e3438947140e2fcc4344e1983fe3daa6e7c31d1c2d36b6280815302e934ee3a982ae980304ac098902697e721944378115211a2eae1e1909c940f21a4032802900323e2c7cf83b71f0613141d049478032009c0ec894692fb034c061828e92f70c4c1af496fa086414c4afc2111dfd23ce0e281c9114522d647981151169256628086c092973e5499d494780d201944a3894b220a08247a3494b80d20194101820f1ea9251e03480651f3e45841009130928708141009114926b207c00a83ae926308148c049298032009c0ec492587b601ea491d217003e07d2191c18306451b6636c81e6924304240ba491d86ce0ed41d34915836223fe13181e691b7013c46d48fd80a649ea3c2c7850f2d23ee1368c0091e30dcc20144eb89d60cf2476c6e103e923ae18b91fc91d3136c0a348e7830e281a472c46d06f6195a470c25b03d9237e0c6811a91b703d403b48d9863a1cea465c7fb0fd61712464c7eb0f7d231e1898e18917f22fc088811513f922fe4e08113170922de45b882d022a210245bc113022222fa43ac8b710ea071446548b78396071c43248b380d207dc01680dc915320043ea855691431a7c18986c0913b118c447c6770cad217e2f4885e91171b1c919447f8ce2379a1d2c385074a11fc31886350aba40e415743a58f661edc3ec875b074922062a0855690ff189c3148f9a90cf141c29b485f870616842ab48578b36215c3ec85590c4a18cc33e87790561215e3ab8807056218a433e48518bc6072415887570eb21f643da85590c6211f2426c5e3095a16741c28dd488ef18c423b855c90931fc431048458ff61e7c20f47ed94da1fb241dc31d0be602a412542fd803a0bf2419c08b17ad209613a861e8c13197c8064079858601e4304866f00f1182636285fb0d1a132c2da40798b66209403c83190586022c043883b106618242f885d510ee092c12685d30a7a178c13a81c30bee187c41f85588c1321ec06780cd10fe18242fc91ba906723a4412807906320b0c06780cd011620cc8b891ad0cfa20043ea88450c1225ec2e191ba908b022c04385f10baa25bc126853d0bc6070c2ac4833904a033401681f500f20c6416180cf106e20cc30488450bc6239a419c0cd005a07d441b88332375211641980870be2239c125824d04ea070c30f8e95107f1f5c3f94833811617dc2fc883311d520ee41280cd005a) (ReplayFast.packedGroup 6 0xa541585213822a0aba908c6610d861b0233fc1150cfd355e2ee8d56a41f052c0bb520d8ce6127a902c6730b0d480e337849ea3fb1a6476ac65f1da947de24091f38f6a1f6a8f6c1930206056a8f3d24d1f8720043a987af1f85477631a847ca3af12ac7cd51d5a0261a028e6c59b1d45471e400868086df1f443fc8801248e0dbc33e51c591ca4f928e1c53f0b16178c7af51c19bbe12028dfc7e7237b1fc430e51ab8cde132c24f51a3a48e0aca8cec3790066198434f866f095223941508122a32b420c4005193806e0aa48c8c46f0cad463e22d8d53249611ea8c6c6510951460e237811f1b8946066ea8800a2fb047c8bdc46f021945e601081d8a2ef166c8fa516f850e093a6fcc6611bf135a66b4924f130d43862fc8cb69ff3176c7fc50cf80b210ba860c395085d0afe15f91eaa14b491c157509f8cb219745c543038c660c0a845c4ad095e31ca830c2811bc5409e400867a9ff311546f14fc7a13214b484f4fc388fa3d1631a82ae9ae71a646b94f0f8bc63392751d3570d013a663348b5290af162c7a2437181de0dc241bc5e310ad16662cc88369d2b018474c4e3d81da38f2407c18f101d0e76076839c9cd3178c7e34099808a0262720c267124537261e18ff891d3062c474489d8cc622726d0c4431d451c8e0738722903b010c40e481b84ba206a6c1c1192759205621d88149027097c4094d7d8a0641823a0c5010e8135960de916e87db10cc1f64d5d84ce4382688c197211529b60cb90c092e323dc85c495d808642924abc50d204d0bfe28282fe9293177473448fb833223ea0a2c0f9028924ce2c58e94924f06740b949138a0236821bac10306e9229e07c8d10913f1a7434f815f00661a6c94980d927ca065403a45b98d3e1a6c069802501a2495c44c806700ca1cdc50481010f0200a434e80d527ca1e1c21d85b900d21d0c12a818700ea03bc987834289d7065c275489b8ae6433a435c4c51e1d024636180908df7065c37d47e9a58a1014232837309191e8e2b686d88f3b18c4271474182a613d239fc4c3091d1c5604080831ad1107638a82ae846f235411b889e8837114c298423791aa1d042ec808500fe020c2f8841b0d2e1e7444d89490f46072c1c382370e7e10723cec79d083621ac042808309da39023d1c5f10bb201fc041889b129224bc0e58d83114d1cfe3a387a28837235432f85d914da23543f487410d761abc2ec808500fe357420e873f114e14ec20d8940914f17643a087e91aba1cfc35d86af1ff5227e3f4898490d702040418dc890c31a5c4a9441b870e106a3cec8d50fd21d042ec886b0e7e35743cf87a30e8e1e743eb886090fb197c34c87fa90c3197c2ec87fb0c56218403f80831162224c4bb48618fd217642f888611f8e21f2449c1cb046d106e255808500fe131c48984510702106c3ce87b11f8521ae35d86af0a6d21862f889708e7f1d0435d85d9010a01fc041895d0be2227c4ab81cb046e1cfc3a287b90f4210741be838712661234040808508b2119427189448fd317643f48d6512ed1fa62ec86950cbe35f23a0c9770bb21d0443085f10be6249c6b285410fd21f5c7e3886a8e831764041807f039608dc3a092470e8e197c156862f0d4521862ec88930bde229c6b285410fd21f5c4308fc783923f1a2c8c591038e17ac6fe517584ce07ea8b9c7d50e5d45be16381f8a2d306dc0fc515d8efe456600783a6a2ab178c2ab4947928e07a28a9c6530b05391672285d0a2a318847298680a27303ac36c51358caa0b921d5c36707551b664a386d8a25b112c887c19d0a4d23860da88e0a20b176c2f285e31929440e2818488a1e716748794c9b8bc63a542ac8541193516562ce85950b4e338287ec3bf079931de63c85f918f92a3e63b85930b522a3a63bca910b2e31da87dc0f9051d43de8798c730b522a32879c5ab0b4e2b12544c387070a2a22275c10b09d543c623284f2a1df195c10f90ed8a9600da1f6c369081e0fb2874c3430682439e1899238a1cb042c277833ca1c315dc0fd508b888e422a86fc10324fd27062f7854d07f2173a4d8d0df138226ac0e489b0938307140e389c0a1bf263c4d081cb13214366339857e8c0f06641a046058c0a036c30350cf8c8a18f432586510dc21e0e13381f687130f1420a804701ce10d41b3891d0f124b3c3c187a9071212c422b50b786ce10d405f86f3216b4b3c1d350a981f2249247fc5e90aad090e2b688fe80b7090c85b805b0262019c03281331e5924de286817a86e305ac85a424380ce42dc03283711e560ec44868243126d0dc685490b700ce24341df83c321b61a1c85b90a90786019c1df837121b5431e22d847aa18313b40ad50bb8c7e18e42544fd982d605947ec50b980ce129c06a80d11bb2149a85bc12500b542d61178094879b42d41e483cd23b542d68e483d1239942a602d8131215130c600c8c30a153019402d8067214f049479350a582d6038c04b50a38a12425e231848ca12b0f1c7c5509387663caa7fcc3bd2125026611780988573201c340405ba12e0ae47fc805b21460f0c84a909c86ab0d5c1aa50a380ca3c4284bc2b9077e3fe41de80651e2e016c84ac68706e141de0d881e4a0df1d6c1594ff9a0f641dc03283bf1e0d39b632a86490951016e02d850f1cd91de633e8779055d3f361df91ae9e330f3c8d24f15836a)))) (q (q (ReplayFast.packedGroup 6 0x75c9f682930cb614c49dc8ba8833f4fac0eb93ed2782196c2988ba9033e333a9fac7b112d54fce5d492a517d94f060a993c0a7e311ac6a553ed8bd617745a153eb83ae32ea94fc65b0bd6072c94b929f1aed1be637c8456a79f194c86c53239cd228f215cc7d905714c462f5865b0fa2204493587f10fca187c11293cea5ff2524978c479056547967ca848098870e1c1c28c5a972b1f7439991e486c347cc4a441d786c2075c66b436183ae196c97f8b350bd62e540e58c43118e2f7414a88b9197e0d8272dc32d0619310e45c81d725fe310c59a8b95062e32fc0e585eb0cb64bc472d8bdca5ff075c97f8adf0a82177434a865b26214bfe0eb932303964bfa991c65b24d6167c55f53118ff61f647348a349bc3029449b4ca781164c4262ac7d71265075e0eb8ce703ae315436286610d2a378445c8b9f0cbe1fe43d88cc512d632d464ac50b27bd121e14a921283af22e4999865b18aa231c9f581d726462d1464a8bea83af1b142ee84870bba196c3fc92470f62329c9f6829503ae4fbe0e592bea7db25ac5ea4ca79662329c0e59396a7d7196c3628ba715d22e442ee8487171a294425881c725aa49ac1c285890d9a2dda6f0c5d911d63782987c1c9261d4fa609c817490a3167c42853e3a07239a29f0c5af0d994afe95f8ae8890f19bc32d850b098a121c344837d0b124b7a62acc55035631329efc4c51b754f76258811523bb1fe491287b123b9396e1508309063e396a9ecc28127b1067e08a819ea7b7132c34753d98b3e187a9eac3e504fe196c3518747047202343fd87d912920df42134c558356196c5888c5516de4b1c2cf8a86a7a3176c99153cf8a82171a9e6c5f917454b7e34a92dea7970a540e590039e46400a3bdc77b069146f641f8620909b21348de53c78a8a19ac2fc856f83c215ba9e0c31724714efe46485c4a77712048f98880a773072c1b0441787ce105a1d2c11503960e929dbc115270d4ed66ea879307a54ece1f38387231e04e491c4de388a6378a9d8c65b258d2c1e176839294f72c1c0e38a7aa75f196c93551cfa3e6157a802c38123a2473c2089004a75b09bc4764f71852a3dc296cc69525b11dee36f877aa75712d45ba53a984fe09f453c53a5888e4b129d0c27d0c3d454613e9150a73f09fc30f539384fe4e4a9cec11524494e5e08a82b2a72709f453e539186820c32298c69519dd023e29887cb0f5e023a9c7c44708094e3634a87d0a717201c3f1856e92d704544b553898ce6160a9c3c2952449005e0d980170e724d129c2c4b725954cbe9978be0a7071e7c3d953818d2a4cba3e6c7cd249932fe34b8695197d4cce34a93329aef35dc3ad82ad0c5e18a46b0537f8c5e0ab29beccad0972319a9bdc4bd19594de62258586a6ef0a5433482c0a6e3021c045842aa6db4d2c184536b8cd2199c5f4536188a611545b8535d88a618729adc31702e94d4632c8ea2a69f0224186534d829e48e29a5c2a7055200da912c65f24494d2634b8695199535de4058d76a67f20443dc91ee965b176c2f38b2c963f176c58f533d838a0ab299cc13923dd121e2318486a66f04e427153338d2e3332998c1c525414cbe3349270a5ab1a5c96a532d86e61022901c46324054ca63348beaa14b4294311862f20f140368fa88010c66403273ec1cb0b36179c73e8edb264f18a47914c9583963252992c1c905654c8e5a285eb19cd4c8631782aea60f072c983531d8396072451a5203898a480a243c4c5090d4c6e0e592f0a633072c0e48a3ca62f03dc05550a58cb24292989c6591ac14c3e0e58a329adf19646b7530b8956123a984c65306114c1e3fc87d7260b4bec2ae441d852a044420e816ca607071c52850a5a4e21fe431490a4a603071455d52ff838e292a97dc37d09194be682682b2a5ef0a8419a8308a5eb13f423292f380b21232978c65f19294bbe32f87d08dbb1b7433e52ed85420c42973c5dd1cee2202972c5eb0fa140ce81987daa5c3072c0e48a2ca4ab143492a52dfa44e220223dc4ad070a11ea96ec1f50b0523ae34f88eaa5b701641d052d98bc2205a96ac45b1d794b4e1c38dd4a59b071c8fa52cb822a479a82ad03f20aa15b482552c9895e2f6a963c1cb24d54b0e0e28aa69c8303e47204f999f32120a93dd27b0fb54afe0e48a3ea57b19c417582e0a50714fc33392828da70a5433586d2a4a70c7c92952bb839228c295cc1c7148d4ade81c82b2a56b168c55752b389de195a75ec65d1d791636333858ca55b015405952a583964a8614a82aca53f11e44a4506fa0de1a8a94dc3131bf14a669488cd6a52f072c1594de18bba4a5a64acde10d452cee18982a106560c2a58fcb3b0bd617a458f4b3b967617b464a52978bc2177c58d5291895e4a3e08b91e6a51701540565289a0720ac293ec7db0fba1d6c3da927d05614a0625791e790fe479a93ec635090149ee3da8482a4f3070c156458d8b1a19f293ac7590eb61ed4351862d090149ce7a28480a4e3197c6b04ddf9bbe120a937c2a1066e0c22936c309032a056a935c6950a821774934d2270ab1498e053824a91971a542a085dd1195493e33986569b371a7c6cd524ba6760abc14a8baea32b46549265243834a279291fc4bd097e31b291ec0d9068148ee2848399091948d618c8df8a467196432d8b9ca43f016c48c521d895e47362f191cca433) (q (ReplayFast.packedGroup 6 0x13ca9bec03f1c794d2633a92d50cad47160e28d689287471479f894322014cbe0e28212a64b07144c35323833a129a98dc2c909494c461de83d11edd4c1e33b9190a5ab0a8c96a52ff8592195a978c4992573124c32b5249a4921a028e2d2b923894b561528036a57f09bc0fb52bb85ee0ada95cc20b03fe3d3a95acf7924d74624102914ca19b3de409590cca45349ac914937c8edf44b4293819b0edd08c60548230a53f19dc32a82e09ae7197c6b9526b98fe32ec2568cdca45312cc2578c70a38b44dc4a18f60a2ef0aac10f50d382423712868c50724212dae5b5913704123d82047c65d011d1c0e28687029cfb195c08284a49beb1a1c8cf4cf5852e12bc8ea4ca1813a05da629c0dd013a23625d2c47309e52dae10382111e9d2cbe0f08b4895cb12b48e847f585021fd2408c32d19e91f062f8869b0a0e222a271c31d013a0a1c1254239833e141c1d284ab19422e3c9e884e30f8208e459390d12666196c57287f9248e28ec08a932484730e943e0823919722e9c0e58e7d08f220da11cc19f074a12ac27190d126664f4433b87c119722cbc150865b0a0e1a7c13f8811174a072c3fd86ff047202348e24811874a12ac408819e965f12ac32d8b6b18a6072c36186890b121fe4914924725e11f069e883a50f8237d425b85410b362e340e591770c52400a3e0c54109c64f441d290d12666196c0cf87c125fe19dc25586c30d12162432d92bf24d51f0686983a509c64f4425582a1033e141c94f93f718ae4344999865b0d461df440b87c108b60a840cf831704fe2cba94fc4ab239b1b0c29d50d3a53e32ea868c2a127812cbe1a4831f260e0c2a271cb8f165e0e942718df5896e2caa271cb2f074a4f442718df49c7f12fc5b94df5896e32e2271c4b70b36138a589c4b7097e2c4a597d3d11c7e2d1c298865b165d36ce6fa82ac9997434c79283bf21a1329e2838ca18d8e14ea63dc4a51a32127a634c54110bd2f4e0a984f6874b0e945c7c8f7033d2cd606380c506812c7e2a085c48f73112465343a58f720e949998f228f731ee40cf45f5870e2cd21d2c3a525724fb4320819f0a0e0c5c34f8b1f0bea1b045c78cbb199e4b541c38ca4971f067c36382a10caa141c18b81531b6613dc28f851d080a05dc9c88021018e02ba58fc19f0f724d249f682a10cb6141c18b8b1f199e116c96a881706fa1f040ba813909c2354c28783e510ce1abc2124b2f8d461d6c9f94b1fa6924fb45948b8b26362f4a408c6c325691ec60e592ba89c72e349e58bd4874b196c0cf83a509c61ee44089349165e32846658387218e1ec458f87f8965f0e942718811033e1ee418b91cc90230e942718cba8f73146c48944e3833e141c18b869f0bea48421d2d2b909c632ec0cf86c727824fb4283831710ce14ec28784c702ea04e43dc8b2f171e0e9463447b988b613843de87b1218e0e1463f44e38a624fb432d819f0a0e4f0465d84e31996204496a87b9070a31ec263935b08b64c1e09c84e1260b143c299436186c2431a97fcae70ff61f6499144e399764fdc22d84e2a38b14cc29d85210d5e1ab48e2921aa5b31b0c963c4c925694ae60cf86c30992067c95ac5070a7538fe71f819ea53f067c361866f09921a242c48b2b0cb649ac96392b8a39b333c9d98ca489c72d1c62b853127da196c0cf85072782333c96c87c126b604e427193d503962ea272ecd5f0f4d358633686c309a632fe2d7868897971b0c269853a966b0e1462f4b2d8b1617e498848c98a1612220ebc8c923dd067e0cf8cd7033e339c0eb819f165a178459f4b2d897a19645cf8b3f1aee071456341d7833e075c674419fa53e336c5968655033e142c95a8bcb197e2cd25e5cb2d253e2cd41508b4f0cd235820cfd1cd1cba4a7c59682a1179639740cf929f16452f2e2ee869525fe4c6c5e551cd833e4a7c59682a115be2d3c33491cc9cbb067c94f8b2d054239742ee8695265d397672e819ea56b12ac244529f965a0a8494f92b511722d1499985eb26362faa95ad29f174d32fe59682a1052632fc95a8af4997f177434a8cbe9cbb2cb41508e5ca53f4a7c59a52b58bba4e0294fc4bd253d39762ee86950cb6397294fc6951e4532fe32d93b8966b32fc0cf8b2d0caa075c5a3850b166932fe0eb8ba8966b15042ee86950cb64c1a596d29f0a164ad459693c1260a32fc59a85eb27f54cfe34a933ea60b2cb459c929f08c6177434a92b50a164c12993d3270ab14fee2319304a7f319cc32b90ed8a9243b294fcb2d19b6067c95a8b2d253d4bfe2ee86950cb6072c3fc92470fae4bfa6b0c5dd0d2a196c6b0529f8bba1a5432d8cad16721fe492387d7253d47368e68a4a964712dc59153198722123295acb2d172d332602c8cc8a43b17ac98251cd8a82177495a4b2da63212f4596869726323c8e32d91cc9cbb39745a942b985721562596c317243a118c91c815326663c8c2858b2d260a2cc2791c3172472054c5c849499e46252298cc1d7033e4c649fc53058cb64c1298cc69708c6142c9f6865b26322ea2982c1cb260a1fe298cc7f926324c163eb9247055a18cc98253f983ae4fde18b923902a6333a966c4c31b751c4602c8710a56b168c966521d833e19649e09333243a4ad29fac5a3147d4ad632c8b2b19722e3495a92c6833f075c67481d719ba075c0cf8b46a7d74fd43de419f833e) (ReplayFast.packedGroup 6 0x52a476e45cf87ea173aa54c3bf1d85529e2f4900c81d703b40758e5e83d306c410081e8a63b286c0e489a8972719a475592a095bf15ac1d64a4b94962e4c0e38adea6034c749808b32a94b18cc15654a3838e2b6aa50c1531675527e0e4922b8bc6157c3ee875b26fe48aaa4ec5f72845526e2f1900ca90317aca4054998362079e12a81e6a92f00540f3549588460e8a69fc0e7286e104469f54938bc6524629f8f5ea5bf177496f548f9422045c655508b9966422c66a4c6d8966523a631cc6d2116318aa47c4b9195152365018115138d522e08b899ea913045452754878cea0ba22b7c66b0add4cbe9a9932e8fbf1f7c3a8548586424ac41a4542984ea50a2a41c663063a0b9a1bcc37909d24f92a40c1cb201937d66fa91d0a8ff37548134cc7803e331a16ac2d503e946f60e4900ca27b1a5c3fc5109a37a157a3a0c3fb0e813fbe0cb8fee9e9711ac9e04e19a21238647a55109a21208141009122a2134424105913c90471aac3538247104551f61408a3097432b8c5ad8219174151ee29681aca8f3124c4765477806a00b4013801f062e4db23c2c6630d3a13f436043ef89f6141c0ad438b8d761afc125436986d20fbc3c2838a95ab2bec56a81c9145551d69e5837300e94ace34f92b324713fce3348ff294db17c418683090ca6042453685d4a787112c9e14543845e005400387250de21c7c04c81d10bc6150c1bf8f5ea8e7142c24650f982fe06140c190f899c305ac6704fcb82d605947e547a388861e8aa38c18301e21c12a37d46f225646240ff914ca8df51bc1068203226d51be88a8207220151b61c188fea8d719743e854698d86133c34454678b364b7a7e8c16502d63f42862d02f1f6942be7e78fa8a06f3eec0b3903ca06b059c81a502f82ce40da7e7c167205d27c67d98fa91f6a110c0d88367076a27c2670c1651f9d2b268578ce1158a162c5644b9d838a071c5ce4e539ca61882857c5a90b36164c5604ad395a62d440e28af295a707240e38ad299c3167c2cb8ce0853b0a7406e4f219e4204dc09590c49e43519c790495b92b604dc8575467825a3da2a32c02f073d518e34b92249f1f3e3c26d8f88a8c3111c478545f89ae056aa2ec2610efd516e1b6843b07513fee36385031ff551660ac9455803a5152180c29b0601515e46382f2a817065c0ac501ba036502c782545580660e7a8bbc035006645daa29c1251f5d514602881d8a1a30c742f890d0a89f50ec0fd810701ae048a622c0f91401003e6a883a9001e005440f4a13942631140d289ea942706ac0d18a12a89b09ac9ca920893b70eec4ed538f86e64e3aa25c3fb1a954c9e13781faa01b40343129326a01b403433e541d8d8650729edc66f27b5512608984828a9315242c14eb38b36178c32d8eb30c4a188c93454478ca213cc27b837b271d51162238402a8872ca42588b36964712f459154418d3617bc6fc543f87fe13c2a1ec46f094950a62a087d9285215628dfd1bf0b894886910849e89a71b0c2698688a4d701ac5b5926aa273095489c543b8dc207e2a1cc087048a218a48ec441123950de21d836d074d50d60818a6c8237063c08d501b826204ac80d50f189fa43c2426c4550bc62132857c12b215d50ce07580708437080410d54318392215aa17c54728451fb62f287eca85b054c32a830aa49b0c844c4521f862e0c2a909c117203d262614b830092e312f4a0c48dd8772474a332c665243e130c4b8466592ce2374332806700ca12f479648dd8cca19bc4b3806700ca24e42588f2c8ccb19bc4c488d3095619dc33292cb11b9199614a893f0cca12ac92688010ea6484a772c4c31dc9394e729867c8d973d3c2b68f6e843700fc365821aa8570a6c19082c0a853070c123540380d2019c33a94030ca60ba2a13c3150611509698494238be217421b8c04306e15076337941c8e0702a43814bcb8a0a2f2a58fc5dd163d2f4e2808bd2a8431b1c43348818bba220294ac315049102660728098903b038c40e4e3789f638da5d2c501174937b627e8deca467197c91944298d3e4a52213c4290d76109a4f8c56d13e2090a972c65b25c9377e32e8dde9d63196c758541f850e0a1406e541d89921a22a0dc117267550660889078a2df02748b7541780a64982a0ac087011610b2a09c089011613daa08c11f0949503e08f82e4a81b191c324810c9a130c5c04480cb019a34249a7540b8262049479054098afa195aa03c31b0e75501622d8480a80719d42c15401881201d29c8c2a5067946469c88c56a2d700dc0a7830c9d47053c0864c81897a3202119c219046538de28d8d9c97e72fcc71b8f0689a316b475141dd8e9607742685167844a0d22888c6990d2a30a260cc6970d323062886c673232140a6359817a8457459c115910c9feb022c8144fef833a0c2a7f0cfe122d63fd411491209fc33f84112822f1fdd3f867f082272221208e3a5807510461cf29ffc0c1019a0a229fec2f705c12e960a88ba4911f11ac44753fb84e613d29fbc26b0ba109ee13d821683bb07741138d8a8e47011c39153f3832a0cf29f6c2191ad140a61b980369e5b3cb4789812b20513cb609281311e594f562e1821ca52b00d4018869d067a4a5406c93cba7ce01d29e0c37908054ee67ba9187040a452284fc65f213d4ece13681f68c1f09c4307539198560c845f65381829a))) (q (ReplayFast.packedGroup 6 0x60c12e815926c63c6c7d24c45836e311412249f18e6a3ea44f882031f553d3607680709e870b447d74379888e0de27a0c2cb1f5d3c560418f149ddf125c7d147a38c2e3ee2079c0f304c608141df87a28acb10d47dc43eb8aca3bbc000800d07d53cee0be818102fe3e8c7d2810309da50d419e8317126d3ce696783ac9213125c7dd83bb1f71229e0bf83751f49080e4538fbf040602dc7d348a79f6a1a4c7d980f90106098c030856d08860d9c7d788a71f6201ec1d883a912123ee22bac56d06ce110c1d745718aea15c279acf351f0a0efc8e84f3587660ee47ce4c178d2a305a654c4b7097a32a2448cce1112135365f38c4d0642308261fd1eb17cd30e66ff8df7082a35325b6c315187d2c8e61c89e9022e2db256dcb23288526b656d89ad022a26aa56dc11102262b6a799c5012701305e34b8699182d3cbe28684249e5739848434f299e52423c2098fb89e5310542078fb69e4b1adc35686610cc614dc26a4d2d9a4a3bcc6964e659cca3a1278dd2e910353bd633082f71ab13bce02b866306e65252777c26304124f5a766c66105ee35fa10dc36d043539960998d7e9c530bdc6e14e198cc20bbc748401380260e9a6a5ccfd225645341008f7899fb33f410482031e7d33f6880820f1e9d30fe187819506112dae5b592b494fb065c27392929307070c94a496592ca06ac0d2899692cb29f40d1899e9043149c41080dc8a7304240ac420d9c32083429c89651c32083429c8f3c9303290c9708a7e92eb19bc2628688841b3864106820f04063d324b2c2071e71254634c8c0292770efc1d98f8689cb03e403d442188421394a30492b8bbe4cfa48bc463249d235e08b9224910f3f6481b482b82224292011c82b004521de266910289bf0f9c2ef93bf09bd208634e80cf0196022c04493fa8db7021c35786b3049917ee1898e64879b17c441940798cb6232a017c5f323fd00b62c483c30799008e01780cd0182208403c8023051e41a2011c887004601e406080cd0512083c108805d0116021c03e801b005a02240e985fb222a447486e911b1fb6442c0fb82d1059610ec1b683c301c2158485591170752061c12e86da90c7403c816402380f20bb401145fb819a030400d802d0512074c29c40238046032c06780c1019a0a7403c8589019a0304147926b110d01e62c488690bf60b0c2fe80788bf7008c06580cf018203342c48869053a006c0168089120a43a432485fb069e41a40e988870a730824108820f21fd0f86967943687470a84732433981120a8418742d59fa6431214fc64922a500be01780c10036485a017c02f10ee260211ac0cf019a022c11a402f819a032c044829f005e192433a90e8805f00bc46b83e10232162416a918d0afd0b562c48339053e033401682d507450ce606780cd0a7100be045808909f20a7c4958589005e1a7419c80cf019a032c045808904e61aec358867310c630fc6e485810afe245c3298ef50d1524ae04580890b1213ec27b86470ca219542bf858307473bd406780cd0116162461f86af0d162082017c8c3011600bc00d808927e20e8a1f0c561067225441f088d71186135c0458f2906da10ec0438eef005e006c044846b075e352c3c483a31abe33f479248d787c20ce406780cb005e006c2c4852711ae19cc24d892b098e0e846e489168937118c26084a487c31624339849b092e0f8446b892b92ea16242ce83e3122d0f860458087005e006c04488c31d9a38dc6a586b107461a241f0893b12ca24ac48b84ad200925464a88589053e032c0158123019e033433a82db0a7125462b083390116022478d8f2f1e52136c220836d203a022c79480871dde1044795429f853e20824a6d2cf075124263ba947091af033c065941d0a4d0a7e2c488d70cda033c066829f0a71235e04492ed0b1221a44a8801b005a076404489791212221c46b81c91299254600d802d03b2021c7798f5b1e8208a44a88f41019a0304106828f1ec5254606680c1051e50e24a6cf3305f63cea482c08910f70c4c1864863805e006c46184ff10b70e8c1ef43398b1221ec19c8f6f10b61aec419886290b72534a09895101123cd47ae94b90ce6260c482885b05f63df24c1c0cd005a260c32982a125b9260e69487810112195c91c85470d7a218e4318982929b033406580890c8e194432a85831c52022479a8f5d1efa0c444a64ef5819a032c0448e29859643a242dc0cd0196241419f813b1fda216a4a6c2fb1209218e7ae808b1f12170c7c980cf019a30fa19cc0891e6a3d740458f890f02033c06680cb0b1219b419c868b0d5e1ac43618833187e09cc7c98f8f09ea253219cc087019a030400d802d0b120ce443481d91e863d9c0438ef51eba08a49ff8863041a3d9219cc66d0ac2033401680890b1207d42c186530672439c1614339819a00b40fa8f51003652dc7ae820306724bac69943399eba06d40448f35010e3bd406680cb045238a440d82f9067121ee43d88778b16165c43b54b992ea1e0406780cb011600bc00d8089297209cc29384ff118624ac1d1893b070e3e02a5cc0891e6a022c7c7895109f311ac27c494d8b86253243dc87b019a006c01681f71ea2080ca5bc1d91e85502e01984711a96502c27854b5862a09a491c819501b946f62d191bca9670c5494a94b1849a52be07b80aca95b0e1c44054ab9a7a) (q (ReplayFast.packedGroup 6 0xa247e0844b08920af47dc42898f463eb47d78d0d069e0c3c14442bd9f7a3edc0c588fb05791f260748eec802b040c7d280fd002a1f2492e881f089611247de8fb711d20bec7d5481f8f92497400a857502063e9408d8fa9020e04140158d471a8a207c2b085711f6a3efc6938fab031202f407e8033036a0bec78a8d33028e10ec39284d71f6e4ba49f285bd0441349e005820704123eb47c48eec903f183400a47c98aea040c7d2818902363ea40308081017a423c3084015802a15d60788fb8802b3f040818fa50312046c7d48061010202f47b192d7259e3ed42b685751b420ebc7d983b1002a207ca0b806f1dd9046e7a1811a84a300c40fb411b806207d205ecf6504a200c40fa8f65017a3f041329116817b3d9412880fd0062349c22584491f723ed47de8fb7017a07f415a88fb0f923e8c08d9231286d1f260188f6504a202f40fe82db0f923ec247dc3bf1e363bb205ecd271f6a11247db836d08963ef47dc8f65017a03f4019801d004a00ac6a38d450ac215dc7df83bd07521e2495588fb05f24d2c4748bb102163e9247dcd270ac211247db844b1f7a3ed47b2825101fa002c7d5825d1f620d0c47d82b5101f203c7d14d279eca0944012802b0062002c06e8fab04ba3ec40fb90c51ca12ec62bd94089397349c4744607859a09447a88fad069e181a4a6c4490b9a3a7a48ec5b315923efa3e4c25d1f551dfe0c18fb08bff0814a1945178a5a06147da84350c263efc1ed85171f7514667d98fb506ce10d4031808b076203c400584470bfe3f0428c80f91f121cd41348fa91f563ec42b68183129a3d9a28cceed0a320f722ffc447001609ac7c483dd0016111c1358f891dda14660958eee886703c47db8f290866115a009c5610ace3efc1ed89ca802306141df80f10886018c12f80830c221dfc382922f0dca1dd428c85ff0ada3ea475491751f4e0ad401f807100223e8c009811a8bff020c12f844300c603c46bc451980c603c438287750a310fae21a844702fa3edc9d3878f0f923eac12f85c30bfd066612f93d482fb15840be8fa904ce45d414785b305d63eba0bec5610ada382c7e0400b9f6a0fac7d4800b1f4606647d8826102fa064c7d280811f7203c4030891d1dda0efc21a92d7259e036406b8bb0923b440c48e470b87661c2a881cfb9086a002c7d181931f4a02040be83eb1f52018407881991f62098496b92cf01b2035c1d88bb1875a36842b0860d1f8124961d883db07ae3efc5d88fb280173ee4078843507d63ea4030817d018a04ac776800b1f6206547d28081124a440c96b92cf075a0ec403d510387d63d967b28fa8924b04ac776812d1f760fac7d480c51249002e7dc843501e204ac776812d1f760fac7d480c504c2002c492c567124a3efa491c5671f692476062807a87d724741f58eed1e86248a1f5c91d01ae351c6a283eb1fa63f047d782d103f615f4a3c491da2063e8c062891d2216248a88bcf411f61440e8818fc107d63bb2881cfa301ae440c0fb81f50aee4074885cfbf03da4372881c0c5003e485c77690ff82563e8a515cfab1f4e3eb412282251455248e06280d712452476096807b07b63eea3e3c28d1f5915e60cc93228a2f247428b87c70f190fae7e983eb1f7e035c6a38d4502563e8c7d790ff1f520b440fd81f50af2124c37050ff9ec604ac7d18fb501d205f402e81991f6209940c98fa501024b5c98a92cf21ce36841d7806f292d439e2b68fb487d73ebc7b185890bee035c1f58fa902563e8c16881f503f606fc86c4f6388863ed21f5c20904c605f407483eb07863ed24a3c2b503e91ca61e182090ace251a28cc56127910f1e2238fbc83db03e490b8fa321ce014c7d782cb1f623ecc7df8fb9078e03c402f80f91f6a10d41b38519259e3d9c7d5401184ce3aa40fd8f631f4d00367a6820f1f4e3ebc16893548017063402f82bb00164b5c9609315002207b2005c00b001a1ca275bc56107623ed40318eb68e13094413382691f523ec40da82bb03da1c2447350e78302060c7d182db1f6143162bb8fbf0192031406380c1218a3bb47c490dca18b15dc7df820f218943767d6861b1f7143167dc803f0ac238f47da508f9f7210d47da5037a51a01c280ec12b1dd9403e09581231f4540161368d471a8a00c408490050cae4c1c33981fca00b00c4136857b1e8207f27e9c1371f7539467d78e511f4d3e4e04580231f6e3efc7dc8f8f87c23ed27c4c06501f2037212bc18304ae1dfa7becfa505f205627b3c08304ba4b5a7b2c25b1f553d8e1008e2d9f5e0b447d44563843e38b228cc3a90ac615842b38fc11f52146495f4f5d8c363efa1f0cf1b01e20db40318433010a01947ae8fad1ea20f843cb92d702fa060c0c2818102fe3ec47de8fa31f4a022421986171f820ddc71085bd07e6135c8f69277225a0c5c39d4f5d8d263984078843321523eec4ed83e10f513d461298faa9e370ecc7d98053076249826aec6171f5906f67dc81bd061e00c418a81b7049a1aec0bd815b0be6088c7d5856105f206bc21a80f11aba3f0412f8f5107620ecc6638fb29abb0c540db82451a8a3e9c0f88561037a06fc6ae857d1f7e31149598eed1f6e083c01f8d36988b06dc1228fb9086a018c11180f1188a0c6412686bb02f63c6c7adc34f1f5d3d469a28f390e713c6e7d58083037a06bc0188fb10612) (ReplayFast.packedGroup 6 0x34144c1871f5109be37081f68407004c77683c3007e10c4697400d80063f040098eed04c61f247da844307861b62001c02300263bb4005826b1f720374078843108923ed47db93a70f1e4a14001800d1a6e00fc7d38ea904063ea2006c0131dda08241078fa91d523e9a001c0231f72004c77684491f6e3ed49d387750dda1e3c942844b1f7a10c41e880f104063ea42be8003001a43fa001c0131dda003c6a38d450006010401f8fb31f4e4d540db8563056a0b64407420380263bb4007800b0e5201b615a900e8027080c2b08289002601b47d640139f72004c7ae420380263efc1018fb500263efc1378fa90ace4374036cfb500da3f040098fbf00460194005826b06223ee406e8fb701e210d41de844b06da3ef41d4852d259e1ea422b8e6100a6485a137cfb500da3f040098fbf001609bc95f82891f72311430d87c68513004c7df820381f24372036c06d1f7107b61e38fb680db004c0f6405f836e5142009cfb506463eb47a88fb901e20a247d1818100be10d40968fbb07b6514ca0b8fb300da4b5c96782030486004c7d443239f260d0c1918fc086873ee4005831106850c8e27286931f663ee47da851707c23ef428c8fb685133ee4007800b1a8e35141448185030605fc7de8fb11f4a12747da83e11f6e111c79d84ed08060cf418388e48513002c1448fad0d2603e47c9834306220c8c7e08fbd092e111c7dd851913e2214c7d343439f1e3eda191c2891f5a3e4c00583111f820a247d686931f6603e428b807a862311241358f8885133ed41448fb3057b014c6784289886a3d4407883b306ce0af424b8fbd0a5a0a2215ec367076610d47a880f11f7614bc144cfaf00c6003c005812324fe0ad47d883a7068e1e34967871d26ea4b5c0d683230102058c7be425182b23e92121c43507662eb2101c43500f623f493080c71f66007c1d9836703ee15841d441fd9f6a3ea412a806301e210c430b8fc10892112c7db8fbd010a0db447d8185254507b63098fbe830f45d40a3cfaf05a243fa002c255001e002c3749315000a392c15a81228237048c249849925fd02f609b8eec802b09bc2bb88b2801f3ed42b2806d0aea00547d48fb5001e3e8c02f80bd003a060409592d71dda04b49678146802b005408d8fab010602f41338fad01de003c7d1826d1f62063400e812b1dda3adc930411b802a099c7d680ef001e3e8c1368fb1031a3eac041811a802b00547d2810b0212003c7d180bd01fa00c46a38d450aea061c7e08bb100da07f415a92c1031a40147d841879f723ed40078fa301fa00c40c38eed077e09442b083ad0f1a48bc0fa82b511be445a0c3c0151f4a042c0078033003a009401580311a8e35140fa81f7269215cc0f68d5c828f3eec492926080db020c7d540159f6a159400a8fb1005601b47d68147004a002c0078139006600740c382b506864d2c8bd41878102003c7d1818700da3eb40778202802b01b400a8fac80db01b47e0800f1f4600ac005826b0aea090c0368fc1001e3e8c0c380811f6a017c05e843108921c147db8fb90eea0db447d83a6802b03bc00a8fa9001e3e8c8478568828f03bc0368fc1002a3ea40078fa31f6a09c47d882bb0aca0af2036c14700da3ed400a8fa90ada003c7d187091f5501b62ba806d028f1e8c7d6406d801e3e8c00a8fa9028e3ebc15d8fb100da002c14441eba74e3eda0a3c3111f6901b67da8443001e3e8c0c38081017a03f415a8575258100560188147002a03bc3c18fac802b04e40a38015006201b415e40159f6a003c01884431f8209bc00a81fc828f00c40a3826d1e8207d20a3c5750ac23ec40f58fbf0ae615dc0a38fb51f820c4622182bd801e3e8c0408187040703f405e92c0828f3ed47e08443001e3e8c0c3808100be02f407e803300620ad41018fad01de07d49b1870501b63eac955877505f6051c26b8e4527ca3edc1b683ae83d73ed42b2800f0272162415e826f0aea3e8c0c3808100be02f4308922f03d6239a15ed40d279e15fc328810c85130d3c1a04005840a17fc00281e484873e2480e420384ce07ae0188946823702f407e8031258201b615a81f8802b0a948bd400f9f6a003c0368fc104de3ea41358fad017a0184077801502063e94040811b0aca4d8a08dc00f00da3f041358271020a040c1888fa51f623eac17d801d018e3eb41378fa9023628ac0da803125d21c3c40d411b840a485c776406d82361c9400787a31f5a099c7d4806102063e947d581b5002a020405e8f6326c63ed4121820300da3bb208dc1031f4a003c3d18fad04d23ec47d582fb04ce3ea40da801501b602f407e803325d24aac11081470b7a170c26b93e51f6d0056081817f1f49003e7da800f1f82207c015802500160a2406e80df02363ea40818fa5010202f42b6844302fe354449a400f851218346a28d470016040c0828107002a3ec40f582bd1f6e15840078fb4857b173415e865683d70a24305400f903e00ac012800b0512037406f80151f62046c7d481031f4a02f407e843b03d63ef40bf8909001d07ae0308081031607ac30882b524ba272a40fc02b004a002c14480dd002a3ec440f8fc10f463eb47d782cd069e2cd240fc02b02363ea41448d271f7e041c0828d471a8a15c430642bd85ba43a2144c0151f62046c7d4806102063e940408105017a032421885751f6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8632f93dc8e1f16742cd8c7e867f1c3c19f871d863605ea19fc271033a1c3c19f831702f51c3e280850722591c26088811513a91c1614b8db28deb1a547fc46e98aee4c9a1adc44706b51b660ac815f032e13c2349c6930db22a6a113c08d044e08aa370c38716e51b66545869307022a32349ca891515183e36388a08c0f0c84617417d82fa10d47f345958ff218ac2ab457d870e4eea2bac5f12469159e2f485df19cd134626885670a0613140d28cdc89a3159c28184d1034a336a2b4c1c90b464be2268c56709a214242b484c30956177c4158b768ad3130c63044d189fa4ccc26885db0a1232642d084ab26a1134627e9333095606942ef85030cb2134455f456789fa4ccc5118567098627ba2b3c4c5144a196428489fb0bbe12ac26889a88acb1654547451f8a3e3cca2b1c5ef206114662578d6e808f011c07181670dea050a28bc05124c112662f883150499113632f877688670e1c47f43f38c5647d21f5c31d02e90f863148625198a2e441e3cab903924f8c15643a98bc646f21cec06f1ef10e663bd861e86b70dcc9f24343822636ba173c113022a26fa036c06d1fee3f8c1128ff085770a849c8429d8d8e0c6c1ae42899e6a0f247c6425d8cc219c4362886924a24af4171835b11364ae2128c69b27864a1a118c5e30b1614fc30e883f0aad000e034800284430a54a0c41fd822e252c24141ed8eaa4cc20f5c75b0bce1a8a0f2c5f1285e091c2fb8824837b072455f41998be217520c8c0370a9e063e1fd8d14831717bc2f9819e830f142c05283990859051e18b869f0cc60b9a08dc5f3046103ee329864505c103ce211932c817b0c6c1af406d80da45b4114912280db08bc113911280271ac4814401181e2348a007c0571fe90036302860d08921752005c087062e02948b5400787ea17bc4024005818e07d2001c1b70ac500060098eed21fe000c06f80131dda0174007800b1f720004953908f201e051c7d78fa9059a3ec47da818304c20efc8ae4001800a004c7768d471a8a00047d481870ce6001c7dd84930dc226bc71680018f4a1b940098eed000208241008fbf1f4e3ebc7e980031f72037c06480131dda003c0058d471a8a124c24c84970d0e046c7da92231f7a0efc21a8e310a5a115c7d9840d086624741bd8547080900067dc80131dda04dc7dd84971f6a3ef421a8185000209847d786071f61001e00980bc800b004c07d80028003000c06f80131dda01747dc83bf198200040be40039f6a3ee47d5800d1f52004c7768003040a095421a80ef077e1b642b080f31f8207f40da80071f6209c4008806d1f46347c044808b1f4a3edc0c5836d1f7a125c30780050b7a1ce43cb8221027a0fca036c18f080e3ef2008c00d1f52020c21a80131dda0efc0018255040a03bc02e8cc0800f00347d481b5010610d40098eed077e000c12a820501de0174660843500263bb41df8003001a3ea412a82050022079439692af0dca17fc0038d42802306340084015836e38c2006c0131dda003c0058147201d000e7d68fab1f6a00340098eed1f7201b47db93a70f1e4a140cc80031f52096c4708191073a004615a88a71f45000e0cc8fb5001a004c7768fb900da3edc9d387891abe00440018fbf001601a444d8267053a005439a85d7118e3f04044825f0b8620547d2839d027a24020ccc06d1f6e3ed47dc819914023ea20ccc00d00263bb49d3878925d206d412d839d01763f043bf819904d24dba036cfb51f7210d40098eed077e03c4006805d00da3eac14782691f621dfc79c8f6680db0044005808b0e6a3ea47da800d00da3f0413580dd00ce3e8c7d58191886a004c77680f100ba3ebc1a78fb10efe0aec7b3931511c101b621a80131dda03c402e800f00163ebc1a78fb103063eac7b3931500da204a008cfb501b606441478431001a004c77681bd1f5203a47dc80111f82112c22481eb1f7a3edc96780851d2a3d6c7d8401180263bb41318faf069e3eac3bf8011073a07b20f5c0131dda11240f58fb8837b4d9435f86bb037a08f69aa824c837b004c0a38eec83233ed406d8191051a10c406d80131dda0174007800b04460a2435e828f047a3eac7d38083036608047d48faf069e05ec7d880e90306051c12e934122ea26bc9b481bd10360942144c0db051e351c6a28288832300347da80131dda351c6a28fb90322341c05d84491f6e4e9c3ba86ed02fa00fc7d3823d051106467da80131dda3ee47e081911f6e111c7de80111f550a261aa8fae83233ed40098eed1f723f040018fbf07ca0fac226417d877e3d32006c17d01763f0400690e71f5105f60068fa902fa341c144417d9f6a000c0068fa91f72088c2b08fbf0ada10d40be8fc11f563ef407880131dda0174041825b036a3d6c7d881910c0a4d042de87ce83a308040d8803f1e9a074439086ea864717e45674289a1ce3f02006c5610645000e0098eed0006158400682888647004c0c38eec801b248c001c0131dda000c0348fa90412003443c41e983d2080e01f9036801b3ebc001800d01a64d9a006c0131dda1624007800b2806403a001c0131dda000c104820f1f523e9c0a393548007000c2c4800d0b02003400180230b12002c39a8fb5279e3ee40098eed0786008c0078d471a8a03c41018fa726aa06dc33a85631f66090c02087750dda3d32006c0131dda) (ReplayFast.packedGroup 6 0x9124dcc5e51701255e2cd90f69197178c2f28c0487ef178c3bf42e785ce12ac1fb47098e122d722d3c9d1022e2f52173c2e707ef1afc359853a85cf232c0d1831d1392132418e84c107ee0c541738a0487c3169c9a842e792ae282c4eb83e105ce12424abc95714da27724abc94b25962a324a5c94b12a9232e26084c9063a0c6446589e113d24b2c4dc48cb89822dbc544928f18750fde4ec86b30d7e285c18e83f7094312840898111171912864ab89c887ef232c4ec8a2b0956128435986bf062a285c84f83f70d661afc50b90a516ba2e3434c8da891970c7425086b30d7e0c544ec8a1707ee232a546d48d022604445c54a2b8d661afc6ed89d8942f13046ed49d9863a27c24e5ca2519ba069c62b48cb944a2ea46158cbb0d32285a3e3d1bd14e90c06190830089430c7418a84a10cde11ac71b851b099228aa250c319062a0c741fb84a10f8e2ff44ec87c78d661afc9ef88cb13921a644ea8b6116ca2d8c32e87fb0fb2272c5af93e10d9a2d9c5b485890f8d272e32e8381089e12b46ef816b1089232e9ef869913963b5237ac6991519128633783f7063a0c5418c86b3119612844ba8689283a12ac37a911116aa2fd454689c9186706945cb4bf5971a3b540888a0496ab30445fa89d916a92fd632e870923b92a3e08883430c6a4892546c2972739272e0888957822a2812171c65305c5128618c8315063a0fdc25086870d7e272c4658c3317e51bd6262866f08d60c7418a86b90d5636d4a2585250a72056400e86fd2481128646586bf0cde11ac4ab944b09421bd45008b6e8deb162437a48fb852e072447d46f58cbe44445478a8d158e335c6738c7505021bd2546ca8d1446277c98e829711f52a368888a8d034e4f7c6564a8f950e1dfc6264a8d8cbe045c40b92250f6a18d414b847d180612b460d4a17822e3b524d2c65d0cbe291a465c66f0d7e1acc26586cd09423304366858927c226945008a17159e232c5654a17a222285c546877f18412a3614b8a8d14364c7447d4a8d834e1dfc66b4a179446069c66d4a01939227560d38b96934b2dbc5d991110d9a162432f86a30eb62a1c3bf88bf26762fd21fbc31d062a0c6435985e5142e19dc1fb89a50d9a27546608a0093ab30dc2f181a313e52696546851b063a27542f289a5151e3292622c4b719012a3e5478b80975b41f40988f789537178c54d49a58d720c6418a831d13aa285c546851b0a4a2eb423586ab188a512c4d24c458cee31125d6cbad13493306235944b24821c341ea84a4988b1c3429c82f705c5255e38684a487ef255c4ea846b07ee2802619c6bf0d7a30be46d9417085d2eb62358547289614e421e4957951a146c2f283190bc6322c0d58c328d1716d434543f7863a1afc18a83f707f6255c00e83a1248126fe4df8b9e965b17746514a8f992227ec9488c88951b1afc2f2846b09e228041fd8a8b8bc632624d2c5e30bb62692544c4c918ad27660d581a313b129b638491e68943146c2504a1793aa179418e83150632285a515c70d0945285e2f185db193231342358cb5143630845cf8be719ce045ca25924b02721d44770924c9403176c2f18ce693e30c6450949d5863a0c646ec84c1142512862358d9d0e1a12824e5c4970e1a36724dfccb52532286a4d2ca17174e334c67292911961255e36c84f6929b179c9cf49478bd24b4a453c797114d134628584d086f70dec4a6493b877a24ea48bc663122d0fde1fb940a926b0c5453642338bc208ca492c31b22dd10ee21d9016841f0f4410745358d8e14d22bac69b0ae91c2e21a870a8623022c18849238a124c620eed2a903b9247634d90d08a9319cc2a44909832649da480c3b3216d23ee2ee90028edf112c3b748938cbe35da447c65d24e920662f58892887b1a74447438b871607521f6c43d081e14b41f68e5d10310f2e02b837308460e7a107c03f041e3d321a6c34d06a61b021dac64722690a261448f3507820eec1da8f8285130a2447d83cb078a3e2a47dd1c9079e3e02144c289239523a66d691a491cf0f644ab48cb958e196c2fc85db0d2a16244738b2d25be232c3e88dc70ff628fc1f2840f0fe22a8430f85f31a9e50a2473c65b06fa524a136c26d03f5237e34088010faa200c32c92fb0b2922ce1c384af28fd217e32c87f91ade1f5c312885e9153460434048a7833e17cc47548a184ea02f244dc5f324c64d2a43cc50b0e7d214e6b7867b0c5622a241fc5af0bf9209637d84a4903f17949ae41a183e64caa05cc1a10171206e0f881c08e4b395c33e44e188b64fa427043438cba0d0a24fc67308c6127a29ac5070a691c7e2f98d9a8d9f179c3fc458f8cb6163c29f85e9244e51b2144c28923b1150e77b88008533072c6fe41cf8396215a087cced0bf233ba05ac1ff03620184117804500fe1c942a186f10e3e1b3c05a8099039e0a642f2810f24492056330866f1e96195a155c1050555204e04189a4901f165c9e348058eb63d123f9d2b712651f860e492b71cd10b8e17182e504da09ba348d0b302563d3a267c4cf0d211716140918883af0f9c0eb85c48f9f131492847c982224e1a3e3c53f08651e8e32e8dae8f2f17bc475478d8cd21e0e32c93588eff072439c477b88d636d22b7c7f30fc215ba39cc65f0ff61a8c3ec875b0e711d562f581cb0faa1d4c39cd4a50ab11ca60c786512895)) (q (ReplayFast.packedGroup 6 0xd5e34b8c6b0d8613ec29b4327864e12ac34b8c6b06ae37646334357864e12dc63f432798fe1a845bb83270d2e31ac45c8950864f20ac4f7406788a6019a192cc650bea31ca16fc01908e250fc01b42b9862e372a0c8c019073e512c0ab819083a7195c0acc019064d04be1408398825313fc57b4067870e3aba032c5f10d81016e34b91f88033220c02d891903a605643d5801910d604a404882eb099224a403380651ac221bc467896d022a072477f9015025e41420e9c159003204a43d5809105d607844774159803204a42648ed48253219400cc019110503562cd948081a7469c8a4856d236d03462f4913c81871b1c18d836280d316ec6a5401980b6006448c4027822a1242012c5df1fad006646980250cca2434179801900d23b944b3893f0962045494089031296253a00ccee500320094280802680d31eac034806705420cac17440198032009471640af83fe343a014cf770a5a3dca00cc019004a009e4b38027034a2162013c8b7004e06944204027834a4a044164019914600640128665004e02bc0ec87ab063605ec034806700ca030c0688029203604940988ebe81a31eac2dc806900ce08fc360864126be22b2061c7ab00d2019c061835706a60b7a061c6af048d02be3d5831b003205ec0ba866501a6030c034806700ca009c14681d3015e3a54106802901a20d7c17486af0caa37142528d1107aa3cba068c1390f560c7c19588b511e61fda014c06900ca3adc0148f0103fe3c12014c2010416415a012c8a30f560564012802901a6030c14680d10252234442c8115063633bc06a8938825303440348065004e00640e980d301860a3410685890252209c4169481109d04a60348065004e00640e980d301860a3410685890f561b1c18d80bd02ea3a54094831f065604e409984cd116a49244c440d1804e00640e980d301860a340688e9481ab019c24d40d191e63ada012c7ab01a200941f785030a0e2cec42c882d106a210445b85a9096e225a014c8a30f5624342dc806900ce00a444586410c720ba41a7806900ce019480d80d51b46081468240d58256049467f402982b21764014823f11b2216442791bd105900a601485f301aa17c420287ab0d8e228c494831902b2034401282b9017a0cac0ba8325067904a603280671e42256c79681ff02510ae60348065041a16cc2c485f10bb221644278855105a15040e48837057222dc2558baa915b01a403386410c720b92451c2f312190566486815905e521d625b811319e1056643a892900ce01944518159202a04ac77f48a382c622dc444c4cd1b79056600c87ab02c616e4061806900ca228c0ac80ad0be6222c67f82011ae905663d5802502c6034444488c702b12226000806900ca2222451c16301a2030c0348065004a00641f78505015a0004444d0af04023cc243acc3110ea034c061828d00ce01944568973114521d606980c3051a222443a806700ca228e13e90ab1e7a049c75b488991120ea44514eeb8d2e1e0a75bc06900ca40fc77f820520853a5606980c3051a019c0328e9520353a7e82b8f050402410a74ac27d111125f68f991548f57243474a87ab12f9394627e8dd092fb24a475b888300ca3a7c7a48e5112fa3da274fced5110608144be8e9e9dab3adc7754ebf9e3e07fc78e4eb780ce01944ee4e9f910601a474f812f2242080489d4e9f80d2019c855820121613a56441806900ca034c061828f125208322c2c3170b09398695786e50bfd397626b84029caf0c848b391e89ca301a4032820b03fe3d5a725c7d50ea652947344b5f852a2d7a722c29528c538de18e80a90be6093a705c5e30b16382a459c5e9116538b626190b89c1714fc7a94ddd8a7e4e2a1b4c3691aa5376e1058f569b6b14fc2c585569b670c3c1868653054206740b994229277196c8e148dd92763e7c46e91da8c9f194c324864f0caa160c9d693ce927743f449d8f9097ff11542298bfe9b5f445434391209b53223c157862f0c6a4702525d3011495218e6d488629b5b059c0b280009b5305ac0b28fc8960b05ac7ff4a91a8fa2c123a3c7470465255e4ab90f321ee167c5484da180fe02147ea44e989d2111c9e045c58b5217126cdca9f0b3e325a6bcc4cd12c135de234848c88870d9c031844325a111c62398471006d35be2f99214950b28f413f8a849abf13ec6ee425184a201d226fc5450bf2137a6aec1990892508a6a8c05503b1096e34c8c2a843b06d412d821c9a9f17c42a785d09a8f0c543894d45877e44e2681c6631a05350e18983089a774fbc5288d2f838e072457444a388d6128a2ebc0cf07fa13d427b83770ca2175a693c17102f614049f94d238106094c96b4d1f911e0aba21dc43b1d7e50da686c2b31a0f4d4c10b4cf1870e49ec2194cef8d8e0d8c16780bc99cb065c223925700664f9a2f6cce5192e17b459e4ce58bd617a45904cc18392167c3824c818b3e1dfa602c53f0fc12ff67ca895496e72dcc9d58b8296b31a5c34c8b5897eb196c2f18ef696e712ec2588b7296cb196c96f484d8b3a21325b1c5e30ff12d7e334877896ab114c310436f8cb20dba314c6291a752a2e257895490bf16842f4885e9513006ca3249f1a252461c0ff914885cf0c7417389f094db12ac6dd92289457176c9a849e18892100a4eec137026604b477d49d98bca2a2a4ebc1f704ce) (q (ReplayFast.packedGroup 6 0x156c25e84bf0dba12ac4b388cf11122efa467cbdb119e2d92531c70707b928ae34a878291bf1a542ee878c8dbb259c34a85db0f19156e51586dd174e156c9c28bd08ab728ac36e896714c61a0440087d517ca46f40e485e923aa2f1c319855b06fa428a36ec6dd1456259c334867b10021d4c68e8ba68dbb237c54189670cd219ec405877d0ffe1d7440087650ea628ac5d384870dba2b0c799933115551b76950896714e21b749988efa94e328ec72b8a7095872e3c46fca2b11be2e9a55ac5e31585237e4b386690cf620043a98a2b11be3d0467348df92ce19a433d88010ea6373c51584871892441428588030cb22b0c89e8ab508ca237a624ccb11e822aaa541ca2b1506259c334867b10021d4c6248ba71e8307249504f3b8cb2176c9c646dd8cd24a8436e81ff26ed3ce61ba8bf29457259c34a8a2a9e6b236c0bd4e75a7a21e3256bd2e11302071c56b4897822a225a68ed025144505f668e8e751d020d9c0be4f33890e2c9a78ec455163131068128ba693cb27940d1924318813c1632d8f1c975719148c646498c922eaa36bc4af0dad1d1e286874682531a740944ca1863232826afc4c91abd0fce31183f293b703c44ed4db581e23c126d0c5e31b690ae628082b8864f0c54193492381023682233c46712453c863558f1f8d4e0932437c65f1ded0976175825c8b2b196c2ca484f8d3e213a182c30510dd15f62f4857c90b3021c42c4f1d8bba519a2efc5db237d075e2ef81d682fb0efc0be43f38d420fca110c6690441089e13a82269ba313fc6e8425781de095a008c185002107a610081e89e370f44a544f158be252ca369c65f0da5276e21a89da9e0b0614a3d46098d321822420d34f10813bee1908afc93cb27940d58a0c9ddf04444e64eeda34246a41d991b298a703646294ee58ce6118c2618c7a86b701d41ad84a8926f027c49b496d92ce1a0440087d5100619649a8859512d913362668ca682f30df40bc4b4f8d5e1acc123429184760a4227cc46b09f12d365a784af169924fe363893e89f319cc27c837509513b5614a8db29d7f15aca2d4eb78cd2199c5f14eaf82aa3abc27a86551fdd3abe0aa84f68c9f19043274e959f9642ba73bc6990d2a29c2716c4b71969372e28592cc88db00cc2368c7a9b932f842578bd48af30c6c2bc835e9b7b1bec2534d1f852a045c1c38d1e98471a6434a8c2298e331c41234db3822e3e62681c5f31a05368e179829c916f198c45b402d805a372484a8f8097df4c447b983c3234914e623184fd09e213dc5f785250a7135de3348295022a12dc83c42bf857e2f9a15dc2bb05d1354602a817a98e711bc63946e38a0e1b1c37143518d2a2b3a0fbc1f704ce091a1a5c34b06a133be26383e283bb077403a4c7f823e0ba263cc699182131ce33b941098e34a2c1254c038cee118c6014c6b8bd21f42632c4fb0d8125b634c896c98bb118c2544aa5a9162a92629ce5128b243c2618c46b0a4a434a60ec4631839127e261849e983b130c2454c038cc6195c354848897df198c34e84650cad077603981dc866f0cd419b80dc976f4fd459f4bab8caa0b642544b9585ce093259dc2471aa2092a4b3c59b12cd2c5e34c92e495ef0e342124a178bca44f228ec51d284127be743927092e71a54673496d8d2a3072199c33301b9259e2d48ac692c30c54a12486588da2192247c50b091d256e1a7929492a30bcc8da494f88b6479499d493f8a06285a49cc37d126b13044b049298a0a14ea48cc31d015214340bb4027896e009a486cc7516ee178c8de8a9292071b1c05e48ff822e1de20bcc50d02f123ce300860301b9181e4798bb711e6181c5f748f398060c845df48ef8496488c6a848d98cb63d7a469cb950b21234625588cf86fa370245cc37d261522de2318864916b14f48aa48b38bca178c62e4141829620da070c4db087500ee7ff803b01c20502456d177073d16e618e85b887d30fa412348a3a44638c244dc37502e9220e0e18dfc803300646bb45d78032175a437c019113521ae00c90ec90cb00649fc400b8032002a007c019001d216600c94b490ab00649a4482180322082427c0192325210600c936c906f0064a0f483580323fd2408c019102120b600c92d490570064629482780324d2a3fbc01921dd0dde00c837681bb006406e4037803200da234c01908d11eae0ac94228e8f1c7c3cb82388e1f167c1fb47038be648d236bc38711661894313903311fd19964a39026892312dc2484179863a02a4381817907ca4cda2fac31b0a1a510224dc49b212116e62f980a9049914de36f85e32852187a24dc7470fb904fe082927e827b04f409f86d68923251c8e344718bc61e0a1ccc38712750d5e18a8db2864f4c240cc40678d2e31ac1938c6706ae31d4033847112a21a5463e83990d2e31ac1fd8491126a2c5c4f7862f0d4218ac0c7854718f2162c5bb8117039641341584491862e50b45e944718d2a31f434b877b18d50d5e34b8c6b0a361a5c635869518fa31d43bd8356880b194468a435798ce0d5c63086230c5631fc3878e7708650e6634b8c6b07320c9e238832684e7112c1394399880a0e6434a8c7d0d2e31ac03384078bde0fec0c785d30a8e101a202c3270d2e31ac2028471898a3762202c3990d2e31ac34a8c7d0ef6019e63a8c6718e231841cd806687331a5c635851b064e) (ReplayFast.packedGroup 6 0x249404380a3028220446ae865302b2053c18748778a0e1b1c18c940702ea1c1c09c8989063e240c11f94830c9a21dc7a141478d8e19e40a38f8f047e501a7c7c90301860cac17949399fda1f04320863d12713c5678a8fa9003a00847288fe70ca63e3c1874fe7833235742014fbb8bd24bba634c4b71f7521e6882878290eb133418c8b9f14a22e042d185e910ea3f9c5cb86d7171a12f43408801100e1f5436f8b5504ea09245d38c6911022ddc1be88789fcf21d45cf8a510b462e042488b8d1f6313046534b65971a0e1c25b88a8927317c449292950932357442c814090eb27246198b8113922e7c52885a3099a3ec45d38875171a24e45b24fb193922e045cf8875171a395e3318e56982b031c60a835e82830c9c43d8961089205027cac5f128462db4479800c9e173e545c14b579dee2d5a72bc69b0be2395a266c4cd1e163d344b39481237a28fa57dc3f315f61e0a785c4cd12ce294469783f31e9a196491383f30ab218948004893822e3c2a266cf4d173e2b1c59f81c511262b1c7f38feb099a326459f8f4d12ce3ec463a4feb973e38b64b3887f996a38b443f4fe7967e2e7c56381c51e9a3f9c449ccd7097a224a7f3cffb14362e7c4b38cb51c5a3eea7d8c4bf1f613f8e81c8eda9faf19f4a408e9898cf0e1c1c18c669fab0e1c2af4fd3947e2b1ca408a509fa327240498b809f9b09b46a54fcb9d264d4227ac089011613d24acc31b12b107be0f781f69f871a5c5984fc183e20ba215dc90905750b8e328864b05c53efe285817a9f7b01d41a782b690ff045443f481b8546206a26cc2f309b13eee08b887f90fe3f0c33d48ff8cd223fa4fbc5db0bca27da447c36f111e4c827dcc11723ca484a7dbc5e516a93ed607c824e9f671a5c9a84b7588a24d845ba4fb188a245427d7d3511f5b1a6453a45a78b4e0dba7d5c69519453ea678a8057093107be0f783e89f4f19dc32b84a5059a01d268ec09d014623cc68e4fa5897e12dc6334c658d8e31927d1c4b3218d3e5625b866490eb21d425b86250cc93c2682d8f090402411a0e9c69b03a52c3e104913a950b2c3c5424ab58bb62ad2599c5e718a62ccc2f184af16493e4e47e86bf0d7a1c1c2174f9187b210ba4e2c707016e092a10ec9c525d60872587c281161d3e3e5b6815a8653488c1944cb3955a167c659429180aa0a427c3c5e519152c3e13e8b0e9537179454d4c1f94e6167c60f4f838bce178c51b4af98d2e1a6457c4f818bce17945174c8f99560e1c6474b338bc62cca787c3852769321e2ed8f0e885b23942164c5598aa1fe2192cc870649287632d8a1c98033f4481a8000940f30045034c278d321a546134b4396862d9459e4f7d998e087c2a84f798ba2174c2a6840295f718947ae47298bc62bea180c72906012bee2f38afa9667179c5994dd186fa3742394c1390e51333e34b8cce9eb7196ca484341870e47dc219419586120d04184819524713cae053803698a7179c2f18b3c92233cac48845cb8a9e172a429c62310a5172e2e58d1c8fd34cb49c78c530fd10e361c685ef07f23cba7abc0db247914de2c5853692b31a744ac4b1f8f1a2c7a23bc7fb1bbe3af43ec847698db15347ab460d818e032430645cb8c0a05642e580cd1eb5318e6318c6d21153dde8708cb89edb1a5c5ec4c97a962091a643cc87192e32ca7b4c78d17cd3d9e2cd86d6992f0e041c28c96990f0e0c1c28c8698bf478c62f4f658bca178c64b4f638d861a32632c69d18c93d7632d92689eb7153468e922d0c193d5e1fc8d14888f111c2e94f538bf2338a393c3fd0e4d3d4634c8c209e9b179c58dc5e50bc62c6a7a3d36b0cf93106354869d0d4e1a6c03a947518813d0e2dd8f4297a317bc9b88158833b06745e885268a3319a428c4f458c0a31dc8dd473782fe06045048e050e6d3d0e4ab815c9e6731ec019922090c7218c7784ab7956e2b32795c131025640aa1e4c3c91e6604947644865a21a219401b43b9a00e421c1dc908c9d933b247884f299e523cac8424f33826204ac81083b920453c9e34d8547122d3c6677f81ff1e013a5601983a09bb711542288a989a4f3e1c09590d49997004c693835e98bf317c2298c6e90c7218c1008e94989331246ed43bf877e3d3a1e4cccb0792424c7934efb80b20e7a72bc5031115383e8d991a1082a3ffa6edd1a71f9a3dd21dfd143077e451a006c00d0ba1355e68e9209001a15349164d1d8ba2174c045815899e326bc71c835e996332c47a38f49040a4482658d13b1bb6441a63ec39b11d1310621792c491bb09c498f402d805a23721e4c3c90772435a5f7c78b0ee60ecc3c04bdd97de3102474c8e917ba419c7b94c4998923dcc1dd8f6e98930f0478c4c419ef246cc1df91a8956f2a7c1f38ab697bb3fac1d98f6c97a3036c97e4bc7a7660b925dec72f042d13661b1835d1c1e09a426c456f8ade207a5c7c58b0a7e33c258fd2c917992b0e33e880110061f542ca4a838c621202538c50102a6511a0bcc179218d283e043824c91ff0a5447f40179bae2c7c6ab825f002d0c8619093428dbb0594180455b8ab61b7450784bf096e12f45de8bd111122f72507c6dd0ab612dc65c8a710ab612f425f86dd141e222463e4a0f8cd2259c33e88010ea631045074a718ab612dc36e8cb90ab612ac515c4631191233e2ee8a2a8dbb1b742ad84b717aa)))) (q (q (ReplayFast.packedGroup 6 0x156c2f789eb13be0b9ca4241e58602233c0a4855b11be1fc4400858d17d2178c173900d0386079246fcbf5176922d61be88b4860305242ad88b91d3219f440088030eca237c5b783011832196c5b148df9d3219f44008bf51691233e0a488750cfa20043b288cf29022bd45af8b11136a1b7458048cf829221d433e88010ab622e45a988cf0bc62912467c76516de0c061808b5c90eb19a452a8e988c4f19f4400948125ca1a5c5c841498b360522307c547031d05263078149117214242ee88748c1f183c0a4862713a2150433485dd263a47d2313c8df14cd183e0a48e99119d052645c8a790be6262433185090c4e2e9c511932917d60a540a4860f12e105263318beb052a4ca4614814912e325c466d41498632222c632814902763332313c98914f222e42848a6f15ba290c2f191bd132e189a56ec98911722b662f185090c4e223c6e88c1894df22e432d8e990cfa178c4008ef716ba290c75c8b90931329bc2f1898894df29e45d38ad911722e345378b970bc6290c2578fb317212b6634d88b90be6141417f888b0c8218f45178a6e94f329e456c88738bc621ca56ccba71172196c5748fd70bce20043e8888f0d2e0df49208b90958752045a24a7994f22ba42f5930315f529e6a4088ff95ea2cac47f89b494df3a645ae8a698d3211c2533cc6917a92956a408af4948b196c3e88eb116b2072c57c4a4387f6101c1934a2fa84e357470e8810945b2004500c65b171127eea178603032927561c28fa2932f1a5c55c48b98b3622e405d89398386526a45cc36f117202ec0e189b915f522e62d18a4486df166c2f480bb03862bea05dc36f017632620e0c2a703810dbe05d88b90bca259c1b78111143523462d48a6e917302ec5cf4481870e120243ac6950c4f4d4445c888e817702ec2f185559f1e2e022a1d42724a64a521a4c1170566155493940bb81760d241508967028e15a431389670bd2223c1be8e5110e63c54999854290e7223c1be8e5129023f0c2b346278bd219644e48b6f111e0df41c18b7710e61e0c9a886270cce12ac5d18ded093e3c9c5c8850f23f62e9a439c697172211946be89d48ad3259c2b489670bd246f4439434990ea0d2242ac54710a921d62f491bd12ce223c1be88751ca230642a1c54326a121d62f4896710e7223c1c38aae8693259c1a485e90ad2223c4e4837d126a27522b4c5e916c90d260a383490bd246f45b743498692051c533869912ce17a42b3c88f11a24d422a1c4ab1b810d260a385e912ce223c1c38a78817721cc2a185690b46051c2ad89970cd219f4400880b0ea61df47a089fb0ace126494a80f704ea02ec49c83488acf168c56c88750acd27ee32c89b916ad265e1d48b4a90e7150c2b48147177219a42d18b611d563d022a1c5e90ad2168c447838715f646f42f485a3028e156c2a18d2f1e2a2e322b4c59b132e295c33481471332156c32c867d10021d4c2b48a452902484c5178a951e2a3bdc5344569932e295c334814714ee19f440087651332156c7c08a4510e615a478a86dd14d1265e2cd85e9132e223c1be8387070627ec532878d0d2e019c0d38aaf1ca235e455849fb9336264c728878d0d2e26724cbc14713f6156c52a8147132e17a4a40878d10fe28b434c8a791e2a299a4fdc1470bd2290c447837d070e0e0c5208b77148e1e3434b8a4908ca35f45004939863e2582447c659158618943118f5e90ff17a468f45438cb22d7474c85430cf9214e25c85e910a5217ea408b3890a7217c1c1885290fb311425e8f0a90ef12dc71f48758bd617a456c436f86de188c317877890b30dd46ce41c18a9e070240dc20510b1152e2a5881a827b020409e44f58d3224ea16fc4f505bd101e203877a90b310d46a245d78bc63302182c0c90bad02260448304808f05fc023480581ee21623e3c26d0b661f1c92c946e8f8f16cc7e646db963e4d422bec1c9172515a62f48999152a23fc52b4567838e2bea20fc295052e294a124cafb0f06071c34b8adc828f259c0a3824910ea159c5508351083e2afa2b3c569237a159c5964569993225cc66b841f8ace2d520a3c24910ea133420f85690db6051c888857d154229d42f486790cb21a8c3b688768db7107c124857d15422abc56783871e0915a647b85688afb21d41d4841e8ad3107c12488750ad22a844d48aaf159e045ca56857d100a1f722b4c88f13f6322465181170a8217742b4441f91ee21fc43a424990ea1b6c2f18f8f0db621d43e384cd1272249464883190bc619641248699237a2afc773887d0f421b7c20f42498db621d43e384cd1272249464886630632142c2f8869b183629d422981c904920d548934c91992233d45508c090392182267ac88f155e1b5c55f4c918bd22a846488c091912072467a49398f8e1b6c43a85e3127246f455f84bd1f5d24e636d85e310ea13344638f151311223e2f491bc8f8f1b6c43a84cd1cae24e42f187c71f1e1a648de8aaf070e3c8c099888e9f1f46f45504939899a395c36d88751272231c4ec8989a37a29944d488ff155d1b6e43a84cd0db6335c4ec898918421a645aac4bd26a126264928f1514364a4465a46db90ea276436d8c210d320a5c9a8813324491b6e43a84cd12723c5443f441f8d3617c4a4186db16aa207c22982750bee093c6a7808d0146107c234837d28e524962f892950932) (q (ReplayFast.packedGroup 6 0x237e46f8a7e8c8f19543238fc094ff29fc13e8b0a94f724d47d24a7985da19c417b493997ba24e2537cfd115d10aae0dc82aa94d309540ff907694cf1bcc96782430ac216ca05ac1b1016a07fc0f34a6394be3dc4559498195ae26045b381c51615295625284a708d648da524c6c5017929164d881a51495288e265807b24c2031400e812294072c949618b8493d7016402b824c900b009c2ad47d78cc648ec1ca44178bc63152202c3fb080a20120ebc5410bb647bc0eb87bd0f7e1f5c3cf91550c26105a29bc5f90a6d277e32f906e85e30bc479c47df901e1f7c80f49dd998e38c24eac4152416090a4e8c9dd1e5926d609690bf21863f141c490bc932f036c9ca498998ea319c630497da2ea09124b8c01d1d292396472840289171c1c7da807a88d311a4245494d8ce23d8a49ccc2d034627b237ec01d054a1bf247fc4511e390b868a184412295017e90b805f24be0b82345c3930d15237e140827f146d233e6d68ec1207522e634e84ff0e051d0633b874091370a948be488d8d2e331243ec1ab16cd21de214817490eb197432f8b8490bf4fdc6ab48558cb631aa420c1c929451f1e75e863111b1097634f825c88ef196c23b4741854a503a1dcc3b91d911cee65581a514050cae944893284bb0a84195831304b91c2647284088dbb1abc35e83628b9f33641cf848a8b8b0e1428c45438542509a23bc4770c5618b4819855c88f718ac316806708f616744be451988aa2b92270cca5070e32ea02dc5050bde10941f2930500b5123e1cb8c1c872b1a6c42a40658d3601921c6c0a31f7d0bfe05383951add09269d78ba6846b37841d0417d8292373c0be8bb30491029628680a5219d05f62cd817d091e12ac49486b30a660524013855b0bde138417f838d046a151c68a873b0846298a124c249091d13864868b1310ee1684a4042ff8a1a0294860423582fa1484013855b1b6e0bfc0a484e10469123e0a48dcf02fa123c2608518891f123c28cc679004e0bd40be855b0bde0524286859b236a16ec49486b30a321c1c7c845199eea04ac44d90ca891f19e401382f502fa156c28c890d0b76166c6db868110021ebc145918903aa44ac24789d527522a42270c827269a138228cc4c702f913860ac8e3b187a21020bec59b02f912fe1fc803682fb05246e7817c88e30c740bd417d804e19e423885e305e205f42dd8fca82fb2ecc0be447182fa2ecc124c4bf121905f6013855b02921d042f1847102fa178c3a086811002196c8de87d10c4609220bec5e3004e19e43a0868110020bc432d817d0fa21354743417d8d02200432d87d11d62223c7438e93009a0f6c0be448f85164c3c53d85c5149111c643a827326261a645ae9481160109ce18b88050ca209ca16fc501174a0b7a203c4b726f5009e2cd802687eb151c45a43a587ea3cba013c48f0292373c01341e5838616e2013c67903ca1b1c01381490cc6123c3a384e083cb052418d848f004e3784446850d08c60e942f781e521460e4441388411e4e226c196800d1d4605620f2c48f02920c6c28683a503ca20043ea85ef080e0df48aa853d0baa108c0bd4407891e0e949208234874b123c1d281e506fa20043ea888115862e9a11ac5430cd208d21d2c48f2146009a11acc1908e10796340867d0cd207920a0c1411a8d009e0a4848f1b9e08d41d28149033e444401385dd080d009e0a4819f174e4ca4a408b27004e2bf2203c5430dba146420342358e12075424785ef0d3605242868679046a18f42a3885f06960cb43e38fd2846b123c2f785cf106608d22e7c7090cf20e94247814906360bcc43e85cf0b6624dc45ac8f31c75173e0ea912b0b9e292a43ed3bd065e02c22e7c31b04e6173c8dc852d2365217e3298d42900b0fec5e947418cf22b6ca4084b7097a2e0a2e7c5ef0a4e4c342e742738d3614341fd85630e82054c75782728e130e9433c8709100a2b6c7eb8b1710011c2632d868110021c24a4085e31dee2c02384c68110022d7458b8ae8874b052424783a509b302a4a0343a582920e942558ca6880f2e34a408b2a874b052426c868110021d4c3aa8407074a2c049f78986880f136434088010eaa1eec0a4848f0a1a0c6c33c94210a1e101c6d1467b85e63a4226cc1490d8e0c6c33c867b074a136233dce990cf620043dd8149091e143418d86790e12143c42f8da289c31b1c18d84d8880f101c59584e11661217e2038b8d09c22e42384d4210291123e2478939028d123e42f84ab028e070c0a485e31d3219f440087d50abe0df4247885f09560524653870890e700d48bc486789c6204242fc14703863aca402c4bd096e302a384cb4d0cd221f236ec85f172d0906120817a8c4f437c0ba4567832e219a2a1ca5516a507965f08dc909722ecc5df41498b3605220c8c46708ca394491d8190829305242ad88b903ca150c2b394811726070c2d3887311fd169e18a9295093231b404380a7104e21047ab88048acf19a433e88030cb62dbc2f1856715d2290c89e8b908acf19f440386df10021f542f7894d0c4e17dc27f83fb0ac622d4212454383ca05242ad88b916a6520457a85e314863db42b385a68603070c2a141e5829222e4467830103ca19a45af867d10021d9446f89710dba2b6438449718cd219f44008753242629a456c8bf091bf0524334867d10161df45c981c31172) (ReplayFast.packedGroup 6 0x150a0bcc7af0f7605e20cac315032901e603c8dc7081e23620c4c5e31f0d05a60e585410bc20a5c10c89871ad225243ab875100961bfc3f58ee1103208cc2e385c913c603940b4841304ca10fc0c492e289c7138c35d8ca086130cdc18447a79a0e261a3d2c5e30b3e0724944855e8afb168c2be473f8fc218ac38747238b2e462238dd07b0d0e4262385c7531e81187e9e6861e82870bdc5e340e781ce050a37cca8d029222fa37bc31900c91b2e0888a108d7b107c91246918a064f7a309c5e30cb63ae2308c8c7004d14569fb836a8a27045c54144ef9442282c1f389f889d32b4c5208a290396297a24ecd3b158e2cfc0e28b9e891720446a1445788ba44aa21bc6731dca1056261943c8823148c48943bf91e650ba1dbc4ef11f10e9e1898e5a86db2e9c4b392e682f3116c0bc4347868e178c5cf43478bc638b2188cbe90bf22faa170c0a3049509e6282921084af3dec102918a84931b2c7bd41ed8a2e122a0d6c65f03d9064e2f181c9190218bc42b417f839237f43ee875b055a18bc39c416b83920a042f18eb11779059e21a89d482c305ac0b38161021a178c57d416b9a76059e0b585bb02ce237c08681d505160bdc88a84bd096e04dc5258a031ec205941ec873e82d7237c0b0828b05ee46220b3c8df02c20a2c17b9189230e16ec1ed8f61026241aa0b2c5050a0e02ea0b0c967021b0a2c0ea8a8508ba0bdc88a40ff8e720922070ca3d159a29cc22e93ed149d032e856812b1e7d030635e86af0dba1bdc1ae409993ee26ec30489d2812f032c0cb810d006d011e26b93e480871044070401182c22b5c7a78043229a451c04b80110a2a45041ed8c9d2152450c46d9101226e3f9411789008087010c56b8f4f012e011c8a3409781824522023c0f1032623f424b91432282452c17083b70e1614b496787a90c36115c89b8613081e453c188914480872b5c7a790590266452447e914121c641640b284972296010c1d8914705c203c429681430e0e3f92021c07b0023026482c9147008e452c2968437077e037c021816b0286450400886f9012d004600891470192103420888f12289004626b801101333f9407a8ad8802300440b590588023004406280ff227e02640b0d0b3024a41620a1c4150df21c8a07fc0472296451c07f8db5068e44dc07c8ad881ff011c8a58185228e14b421b871b0f8a144a04cc10505ae048a023c0992286011c8a080f51fca451c20a870b01fe1e2204cc0472282451c8a18691092e45241c480991fc904060828c7a808f011c7a780c111fa4522060c13320b1026607a8f4f008f0db456d401180223d3c0238ada8023450c07a8fe500fe03e489b8047229200448a380df0182385404c914100a6095c2068411228a0dcc274938f28c221d426b90e302ce05fc0b0814301fa04040e9849d2165058621a80630a5e49740b086110e3609e40d64257a28e011c8a489db0f4e03fe37880f51fca257482c409981ea3f941c49146808f00448a183a71fca2b745729141228e03e489b8af500c6451c21a8415013244fc1df80df008e44b429487a508ad026607c913700fe451c12b86ef0c3602648a64047a28e10541df84d7008e438c276843b2289011e8a38415008e03fc82c4ae591fa2b7656e80108f4b1ea4967870a874f004407a8adc86db125c09590b28023451c8a5852d2296450c1b68fe500fe018c8a38437077e037c1d380110f4a2b5c22b8f4f081a104420a80f9228a450489b80530c3645341ec8ae4874f2b5c7a780f915f10db68a1914b074e452c8a2836d030a03dc89b8063228e10dc1df80df226642d469143a7830a03dc89b8063228e10dc1df80df15fa115c30d840d229a44cc6918b01259e0e9a580c0f51e9e0d9c09b91412292015c1ea8ae4874f0efc8a38437074d2bf60319147086e0efc3d487a5259e2bf48ac801095fb03dc57cd13704a644ca57ac617229d0efe1d89147077e450c1d9941722812b961b9839e8133026464e910095bb125c3484adb826e452256ccf4f15af04c482c4ac38cb637c255bcd991b2e1b02469c27d038e234a24dc27d038e167c24d435782a60d5a239c15108e6512a139c273033d291e4cd8111148d0d5e1ab8912950719746d440898632509c4b0832718da0c3422492090111183618c85f112c20c9c224860d241231c243bc5f1284e194c006455d856249f43ac855d0f6a2a0a120cd51048221dc0ec424184820752419c83311e521d62769444821b1944329810c8ccf196c43a458d8cce37742c6482386ee021c19f47838cfa200c32c87830d9e2c6a409c1d508ba381a3dcc12b1b3d1d0e54686079ae2117669d845c85370a5c14d8a4088bb2b145ce8b3c84c7051c55b40ef88ba0084561869b0d3e00cc01a80ef11ba1ee2077cad708ba00845618033006a03bc303807281df00845618ad70e861e64131806108ba1d2c56c8787087e362c41180ef036a170c92d87370446204a56cc021006600d43034ad788ba00845618033006a38e43dcc0750c0f20d45f7445d80422b0c35586a50d3e00d43dc8e3908ba33c430347b98d561a74352869b0d3e2b5c46e87711c42117403a87b90c0e09ac1af4ad78c96190c34d87990b0e31da561c69f11b601dc064926518812a462f393a086931ebc3a9834928d529fe2cb827d03c24cbc998470184fa071411987012649))) (q (ReplayFast.packedGroup 6 0x3fa20d6c13302623d2209fd34708b21282096c313247204fc18640ab815602b417386d4820311bc73e40ff825a4052077d06320ca0f1482e40bd839217a41c3855c804b00940ee80ff01de02f43308ecf063619bc36293e10a1a3cd4313943d24a211b40d68c7b094e118c275823505121ea205ec6c50cde03bc10a8ecf24a20c6c16193e10a1a3cd433080bd277a4e64080812313a111662318c7a835b14340ba4101806200740198921279621940ba83751eb103be33780ef287a03bc08086c527c23b3c0d6834f194e11640cf89d111b6215a22cc6c527c203bc18d831113a106b636293e101de18344e840ef8d8a19bc34493e1192a0e6c2c4831b1d9e49443308375035a11f430680bd04ea03bc9aa828908b2072463a447d8c4e49fc354812681df3b3c9288375035a1b14337810127c219841a780ef024e048c3b8858688b3116409981371a1911661cd8f49225e01bc4c441ad8d8a19bc34493e1192a0e6c2c48ecf24a2194429e86530ae631ec6538171268e1c1c1448c75039239a43ee87330eb6261c0d68275069e085c90f8131026e306c5ff871a835b32c4099886a824f041488641018d8a4f843378ca70202274452a807a820319bc2a381ad0d36494433081270202195a0d6c6c50cde494433086f70a0211b40d6840305631804a1741ad8be22f5a07fc02503ba03fc67192510d8a19bc3448a2b0b12178c0e481ad179e2f1408a838715ae18d43d241ad945632dc362866f0d12162408a82950392178c3d29219070e1d5c3ec8559193618ac158891d035a2c72158c7a5070e323451e885081ff077407f82c484671c1c0bd40ff8bea1b1433786890b1249443308a2b179603fc4538be319be32bc61185db276d03fe3a38c230392178c07f41dd8d8a19bc34492510cc208cc52482b1173211642fa8747174e2d6c24d8ae3005e480445c88e701523ccc0ee4459846628ac5c38b9916fa116425884de88b30e1c362866f0d1208cc5248589128e1fc422c879108fa137e6538b9688fb22847db4459857a329c6fa8453172d08ce36293e1063608cc63a806f08b2143479a847d194e3e7422a8b9688fb12d425d8b851f622e5a22cc66f0d124f8463a8c9516f60e6c5c28451096a0e046fa42338d8a08cc23e8ca727c232541cd8b7316ea116437091d088fb1b149f08233192a0e6c5b8847d070a329c28c8b968467329c36293e10636143479a85f5174e19845cb908116e615bc01781d516ee01bc22a8f490466210223ecc9516f111669f0840d070632541cd91d086233cd435d81ec804b00942b082c58d8a0ac63378de6824f11bc362925102464ef42bc40258a8a20c4012925114560c442c486c50cc2049c59f4119852a19ac3ae86d3058a116408c84a4824f14fc0e48e69024e1f74577875b022a261c1588aeb0e8e2bb2188d251038a29fc2f38311267a0acc319862f0b12494408a8f5d17990c463ab87d90b2229fc5f342c1a0c6000482f890120b90096767883114561a0c2c48545004a049c160821506210b060f082950cd60c7c160875f0ec21ebc3f1880f19ce15d448e8501198a335c4b58cb486231b1433083110a0232d437b81150fbe339a188cc9906223312161d34f05850c4634b8cb508b60c44287853519ae25ac3d987ad0fc61b7c369880f103e14f4a4e8ce68623116c26f8ce7123a3dc466b42158d8a4944330802f0bea480445c8f3300e900969288be70ac2494429f8e690fa61f9410a85350a36373c48e8beb17b22f241888024842b49445f0853f1cd21f6c3da8bd5022a12c423e863510a1049e0f082950cd614fc0e48e690fa61f743ae87330eb60b1410a81272431234e3838bf9049d213e018801d248a213a3c8cecf069e32c49a3927f13a115be3548f350f210e2e1c5824e8a8b234c2a28ba70bea158452486c50cde1a242c4925116a62e040f0856f172e114c8af48d38a8a2e9c362866f0d1216249288b530ade2e5c2588a2b171915be48e8b9f11a62ba22a2c5f90ac216f43028a4924a215142b791648a8b494465385448adf07845a94545972e12ec25885f90a8a2ddc5a98b8d0ade2ecc5c04a49a4a209b48ba8a488fe7412482883c5209d13a627487f295af0e1c8e78480943f287c08b8cb694f329e4a34493b927633b2542d1bd174d29ce99d8c1a948f37645054a418b3633b2435ce9f1e32082c102903e819f033c4359378947b12c46424a29a72628d24eed08113ba370250ec2bd1b8127de3518a1d0eb652924f1c11515050d061c3922a85630ac431a834093b72e9c4b3909093ab19b465f49d3863a01924ddc65908a6378c3118e5292fb259c33e495d838a18224a4c0670e1e31d2489c4bb096a32b247eca47022604544c848f1a7be1ac440448df896622a22fdcbfd203d122e2fd848a85c30c7417041098212414a322d16912f90e3618e838c85c7191417148958d3e4a6a003c601000d10a6214933503b121d62f88d1c8adf165c2b748578636332a171c63d05c520662f38d948b97151c2e547e1870e2a0a3e2c2970d32489430481e5148d0f862f383e08f531d1c63a46ff8d8a4b1a367c45b112a5012306c4e5017903be34d869d01de50022f0d3df0d6225d22e3c3e50fd910fe01f8e6114d1104e2f38608881f197c36781c5234500962a28024846717742d28f0e811302243064219866e) (q (ReplayFast.packedGroup 6 0x1a242c492511536045404787e114bd023e4d492130eae1d643ec87b5158e10cc318848080cf00940338ca7157d022650b8ab080cf0124362866f0d12162401292510cc214a40338a2b011217d44538ab5083e39dc9ce8aa7155629ac9d887c514610226515808909622aba044c08908a62a82044c6c5153649449f080bd022a02245308ac1153a0a541c38f98811304543379251011e143c044850110b2128a044c11501122e3c53140898112295a05eca2b155d019e0128067017a2a4c25d86c50cde1a2464a839b0d262a542278df4817b019c18d8025152612ec2b7852900921b1492886610bea1434453802f27a239dc35e93df10da2aac553887114d605a451840678636009454984bb0ade14a402486c524a2198408a80670bea229c01793d11cee1af2033c067022a11d454984bb24a2295c14a86931f3102267b88a9680cf045454984bb089e4262024c02514a101164948b96804b1b149288661004a011433686890b5e11b4024806701121394a0b88db00f6498428b8a1d018a032400f801d02463d6405e8b9716e6038c07f824501dd03fe9e5897b045903be933865702123f8444389aa81c711ac47c8b77110e17144de40bd8d8a1a2450e88db239a24a435d86bf03da128453780008113022447b84a1017a01bc04488f71e2612d45c640bd8d8a19b434485af16ed02569288661024e34642994089972e19b436286890b5e2ddc03784bb08aa3e72033d2510d8a19b434485af011231d4037809500ce3c4a04ac4bb096a2e5c47b8b84811331d4272941700f6498428b8a1d018e007c45f8b850fe607d425a80ef03fe41ca024c0450d8a19b434485af004a49440248c7500ce0224272941700f6498428b80c7003e1fcc0fa80ef03fe41cc83683c520e102264e880670d8a19b43448089012a24a492886c50cda1a240338089012a16bc63a80bd1a3225c41dc40bd86ea31d474e80bd1f8e14ac297909a817b32b45ed8cbd122617ea04ac5af18ea0e6c1dc40898d8a19b434485af24a211b46dd85090d7e118c92883750d8a37042e789dd198e015c678808880cf1b1433686890b5e494403388be8113218c50d4049a4a2011433686c50d1216bc012806709424944022866d0d8a1a242d781c9009201ec9308517018a0074828812301fd012602280491a021c3a033c46321023704a2a8c7a809319b436286890b5e1624037806707ed01161628025009202245d984630d8a1b343378ecf24a219849ef8dc10d520f641cb943b03ba12949018c7b033610840159347027e0d3ca5788631e12000449180b7008a26c411188370862060c071809505861bbc030945c816f3bfc09b90508113012416286c50d9a0094928821506ea08d438382bd035a0b1436286cd046a0af43839251042a0dd404480250092162405e864d0d3a481c05b819d235502de17386c5051202dc1af41ad835a0002144c70706ea3c8405e42359d9e494410a8375004a012433786610e56513c14481d510d60d3c9de8f09024600c400e803301fa11bc08286570586154411a85bd036a0b041ac931710c50b0677e820120590a263308ecf24a219bc10a8049004a1caca27837501121b1416286cd0b120b9c1608275069e0a243b18f0905860c2c16a823505f640f409b8efc86170c2c14b832d196e338c42881c9026e1e9a196c29703c250c45f34289a4a21984337872b289e0a2416182d5061730940f08c05175d0b565978b5a85134944330866f0e56513c1ba866705120b0c5d182d503c22d4216ac699174607844db8ef10402105a161c2c31e010a2692886610cde1caca27933b05121a6438742c186be04fc93f428986ea0a247808ef1142a07844e642898eb21ed416183dd06fa0b0450a8289195d0b0e09b9064858307844e68bcd051304dca244215842a274211acf030402410210ac02500921b1416286cd0b1219bc9288707057a00040ee84a50c9a02f40d6c1d5046a0a2205ec00104460b9c32282c105aa02f40f089b7180a273209fc031268e07e44354089804a01241628215035a4944767813f0d8a1b34337866108da07741d38089069e0cbc83482c3252a21ac4278707057a49fc63d830b06f2129a044c3130cde49443308088817b01ac4ff8a15139e270c0e49083052a1cbc05e821713ea09d42f9838b0e050b5616a8c011202233a0d6d2511d9e04fc36286cd0cde07540d6834f10d61c1c15e8001065a077411a432d83aa0a264d88288861700042138f2913ea08d616a888718020e2446741ad9a86494433781ac842b4944189802500920b143378661042a08d4044c905011211b44278c7b0caa11ac18591ed1b7908d601282c50d8a1b340248ecf042a494409f866f0cc20d3c197832d20d208d4161d34724fe31ec25386550df643a211ac22310d64a5438382bd0c0a11b41609055109e07fc93f89b520e508569288ecf027e1b14366866f03aa08541a7886b0e0e0af40ee800103aa08d4144d051209e41241c4904a846b26c456981e11f9d085692883130cde06b418581dd86ea209425341ad8caa0aa463d413f9aca09b46a14049804a01246e084a08093009425092510cde0b1436286cd07b2009409f83b10cc2118c5d993df072e480c25286a908420dd4a1d81ad0266012465894af1fb207741008ef91f1a3e5c69f8f9c83bb457c8ab915b1a7e) (ReplayFast.packedGroup 6 0xa84084838d003623dc15282a30ca617c433b82e709fa14e46188e510f0a1c9c97a800f049e20dc364410980da0a9415186530be2042441a85d482d319dc23184c5263623c2096c8db1f6a01da084c06d05460a9417385f1025a283c01b815b08ce23dc33b8463091a11a4a3986b1098a02ec08489cb09520b5c164835c821302ec084849724c20f220adc38f1839050e62f91b2825b01b415181d8817b007402c92f528e6056a036c0bd025a1314261806d0d3622747938cf300a20bdc2db8565175904fe3648064817b04b4262806d1e4e17c433b82e708c6198c507813f017a074a09fc12d098a01b447b8463247604fca398100827f17c402b8b94825b01b447b869b113a15342a78f270be20b9c23188c91b8233646dd86b1025a047c7188a0f017600dc1cb847f139504b634d8f59113901b634d889d0a9e04fc6e08e31027e370423188c90be219dc1738663141e04b4036839703a504b609f8c73025904fe3e78f27098604fc00e811f0b6e15949308910827f130c3e7869b113a153c7938463025a070c0ec851700b248ec97a85650b6e231c29e8c19005a31d44598f5c825b1f3c47b8f270d3622742f8867705ce118c3318a0f03a648ec2a785f103ee16dc2b2814719da046412788db00ae08347288a93199e2a7c2c78ac48233051c2728c5f1f3e04c484e410998de06944f640ef9a962592071c11f0cee105408f867701c61314a1e40e3803a038c9308935268e0bdc15b80ef020302ec4e540ef85ce1b2468140e385ce038a070c0ab003a047c93085e101c1038e01894550be62cea05bc0ab023e007406480b710d201dc070c957122102de0648c73113602ac44f8677016e198426286fc816f00740558077023e0bdc49c8967219902ae63984c7142601b633b846f023e12a40718c7307aa0f5c9a3837d05fa03bc44d815709da139c26584ab016e047c152801d006219dc063833105d207cc13380ab0856275c56485d90bde25b40368b42816f226c276852309ce132c26384ab032e047c41080b71592244205bc89b02ae04e408f8101016e151c68a40b7a222038421585d912da2a3422e8ddf016d038607b89112036259c54680e108ba257a080c2e70be6028412640ef8cee11bc08f84a91136065c463929281c7130c63940bd823e0a940188677028638a205bcb8b181e104c594409580b201441ee408f9afe3604360408994ce02fa033d175048d01267f192a4804b009402480670112420447e808f012a266c4d080bd016e2a4a05ec4b5070a422205bd251012a264c14a89a1011242044cd88fd0bc62f2c05e899e812b022492886c50cde1a2484088fd0b12025405b80e315522964553901f0eae1d443ec80ef146217ac14c40efa102494452c8295154e2aa429f887110da1034362866f0d1222e455186970da604640f185b50762117c0e6832a81c702dc04a808924a2420447e80e3117203bc52f8ab30bf63dc425a8abb17962a4a077c0891172494484088fd070a2a4c2f18bcb01de0a5405e8abe81df296c34b845b14ba12c41a140e3a4a22b1c07184e914c1038e14a8acb039e28fa05ec4b11b26489205bc09501124944362908111fa4f8454980b7096a0e146c98a5f0bf62acc45c8f83276d02de36293e11526023c0449251210223f432f8a59154e407c2f1875b016e22e47ef8aa2816f2a9c0ea8a3103961fca04ac08f01121b143378689210223f42c490891b0e02549f08a93096a244c55385051e1a1c0c5184095a4a21b1433786890112420447e808f1b0e42242c48095096202dc7c18a82816f0b9c45c85f301c609e422d8fb914b902568408100811f3b3c04492510d8a19bc344908111fa1624330837d057a1cac0478095016e03bc05e810195522964553901f01ff382c3ab40bd817a038a077c37508d6512c74e8d19248a0402071cab314b63c3414a8a331b660b9c2f984b104f22ac205ec37508b6253c7dc812d14a502de32f8993133626844d182950cd614fc786898f1172267434b86ce812b1b143378689057a2742047c6c50cde1a2415e89d124a20224362866f0d1242049f081dd11fa11b41d0805700022a4c15e808f1e62221c1e0902e811f494404486c50cde1a2484093e112e2048c06b80d918f6194423683a1003e07d4902860b0bee23f415e92db016e11ac32a801b15261cac1be899b134226744d8894f109a02545178c1a8113022404784bb15262a6c36293e1096219bc34492510cc202f4071845314ae2a546ec80ee81c7494433786c50d12022404784bb15264f842588aaf0cc219bc25d8a93017a37041ec81371e2102f625d8a9311fa044409a84631b7637044d0899913461aa41be83d908a650ec1188f550ada3e2a047c0890d8a19bc344808f27c22a4c22a80bd143a3e740989098811f022492880e3011d03be7228a9681c72a6c229899914ae04446c99386811f494433786611db202f476b84632876457c54d808f1b8242641be811123b226842b68230817b23f484c408f93461f245304089811e1b1433786890b12494405e8cad133e2f8454c8abb0222407c2f48757248e1f640448a9307061652044c66f0d8a1a244cf8111203e1d5c3ec92470bd2197c2c493e1157a41fc1be8ded011102f605e8889155d02f6928869111fa296454a8aa707361a4c2f48d85270d023e55086c50cde))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c0ba846328e6025c2338021006600b447b801f06ea198c03b867318ba065c92b88ad02a6149c06d88ed019d01de016809705ce142c010807727be007c1ba85b10aca244203bc07701ea05ea04bcdcf08c651cc016838d073d01ce4e5814913c901b6477824680a70bcc8d9402d983a2ecc00f802d1b96127c44484c31bb248dc6a48ee5086e4b3435893e106ea4d1c05d82f311222892016d2cd09fa007c036807300a6009c60e8bb3199e33b41be8f650059014e26184631192130c6ec8c1d00e6025c72b806d072e0e3c5d9809900a602ea04cccd5034a286204bc06d19d2007c75b897312ce2ecc43c407391ee01b400f82e70cc601cc04b81490ab6142c09f409780e601b460e837d19da24ec5d4862f0d2e30741be84c308c6025c07f82ae812f04444648a4680e701b42618bb3003e118c0398c4b03563352039c0730132025c75b8bdb19a20a542c987790222232450640979d6e0bd404b409999262f0c5af8111119227ca04bc5e5097a27ba039c87d172d01b6261801f004a2c1c35892cc80d300d402fc5f10a9e060a029c5f103b206ec0c1402d95923d6c674401f88c6003c034801f005a2ecc2618c1d071e014c34e840900ea19dc25280590cee047c0d682cd00bd014e00f8663005a307433b8463114500b633184630cee003c034801f005a026402985650b6e145c0ae405390e60ca2016c46300d2198c0168e25003e014c2848efb00da014e01686630cee007c231922325e60762016c01f0132003c23186a9005a01cc246402d803e118c3548517056e00b41659475091900b600f84630d52003c0348099005a00cc28b869d0c961a9c33b82e70b0e1b4412588f7091a0f2c3b781a118b900b623186a925e6192c331805300e64f2c9f3802d09823e9c0cd40738d3a192c33b80c90dce0adc03982cb05a20d6a039c5bb0b05014e3549096805b1a7433b93cb27ce443c8c18c5d0a2e068200fc02d09862ecc034800f0cee0b9c2318663259a056c60e8c0311921aec35483970156283c45b801e805b0264034800f08c6198c47b819d00a600b4a3990a3091a394435d86a90176050c33b870901760b9c0f6807312ae317c08c91df041a098a039c2d112ae317c0b4402d80a6067447b8099282e01cc016814712ae317c0b482d1236500b6016807303e20674029941705ce026423186630a1217cc91d8467141e00dc08f80b5012e02a407040b58be6142403482e70cc60adc6e18d03069a2d3a039c02d033a014ca0b856101320b9c034923311ee19dc23186630a9201cc28485f32476283c05a82b70e821fda05ac2e70be6283c33b8f43069631fc3fb4097849e3d0c1aa4073828e0e7c02b895718be046476f91612262465c05a901080a70674016809900d223dc231866300e6176435386bb0be62274712848d091214f41cf837d00a612ac17b89572366317c34088010faa2f742ab8c7480e7026447b846300e651cc851810080e723dc04c80730a12142c080407385ce283c0168069013219dc231866300e6093c46d8057012e1a9471287f7073e38dc0714097a5761b02039c2e7141e198c5ca88db0796025c36082b700e60b2c03a4097805a152c02b80f711b6067403488f7013219dc23186630d4a227471287f7073e047c05480ef016e03ec04b87350b0103ee03486a517562272077c57b01dd00b604c85b711ee0264034800f05ce118c331802d0a1217cc91d8467025a073444e8d030aa206fc12385b901de0d541a980fa81df0bdc07741cd813215940e6402d91ee0264034800f0cee118c3318565039a22740168f7d18ee51cc30291e10176317a0e6c2e708c61a9c354815d091a014c096402d80d2003c33b8663113a3df4034889d001e19dc17384630cc651cc246802d0d7604b4010801e835b1a740d083732441068615b927f00e9067604c85ba83370adc92f807681334f7c04c84c500d2003c33b82e708c6198c35d86b10d521424285889d043e007c9f089eb0b9d007e2a88329003e325a04cc4c51b8101a60348463091a01a4036cdc1001e1342034c2a50546003c0d68069010e00dc1c8838f11b623dc04c87cf10e6051c2dd806d18be255c16481699f3e04ac86d409982d206b415182a500d2021c01b838f11b6003c17b806d8b762f740d0819c80d323dc33b806d08c606b415182a5013200dc25282c905b20e3c034887324c2250c6248a9280d319dc0368463035a0a8c1528099006e129416482d9071e0b9c43984e5049a31243578a93101201a204cc2a300da42040d682e71512066c966406d85460a940d688350542194c007867705ce118c26184c5090a05ec29c86d9039a01b42338f37105901b615182a5035a20d415086530cee0b9c242817b0a7212ac26184c5001e118c36c81cd03860df41508c17246601b462f88cf039e0262036c29300d9073e60b81ce839b305c1be824d0be602ec91981d2835b0df415282a10ca6003c33b82e708c623dc0e68059072e015c4f581ad0d7613140bd92330fd202ec29c86d9184e074e62f88cf13f2073e50884ef0fd90736231923a83430a7c9e781a10c9106b61738dbb0d7627ac6e0419d8aca16c47a2414392ae050a0cdc6bb03b2283a084c08b097d01b64b380bb26a21a040e190131371003e2f8806d0ca6042401084632476003c0c1c5d113c21752007c06d02d2) (ReplayFast.packedGroup 6 0x376c54941a18d962e5a0cec1d508ad061e32c8186833702ec0e187530cb21f444dc89871195061e9ab80ce8307087c21641719efe20da0b7c67912a1047e0678f4680fb01f4067411d8cb244f208dc297286104662f3895c820f39a481c811881fb489431a87a2816b178c05a40ed819e200432c80e18fa21a5c06c40cf81da23dc076801f01c2033a076c9670d0212dc5c68cb512fa188c3878aae81bb2abc3878b8c819f335c0678b3880bf017c221408580be51c2021c05f25ad00ae02f8748800b001408281070086125c261802a808739942b8808520f900ae0828107023e040c8d5802b06f6443435c86b71afe05d437c402b820e483400283b1023e040c019801d005646cc87a91a9235a46e402184db1ffe10ec383840d10b500ae02f83b1020e041407e801d00620f6c3748571002239cc73f8d1b1cf207646f780ed04350016083811f023a00ac018816f04d6001447980dd0892112c906849f135e16249ed84ab12ce321c298811d005603742c4801d242e4e6465983df05fa4d1c709811b19fa2a3c4d3400582de16249ed811f023a19cc081802b0062032407c80f7000a0f8c1ef8cef112205c42c184ab092e130c1be854706f613e44b38a211416272c39d8a1906c220dc22e416f823e00c40b7800512ce060c83d861b20d5060e2c493db03060f8c5b584c329122ab20c1c58902060074018870719c205c44d381d928dd05be082810702de2ec4726861b1cfd05be2c493db12ce007490b8b6b15a105a69d18b11050228fa0adc01f09a9054683a81311ed5046638781c926fd019e8b4806681ff1a1c8e686bf03d9039e06380c91055037e0e4834081b333145c88ab90e1e18ac31783c6817308ac11382292229026604c82050422458a04ccb0f233100e603d80f9231246cc06f88db1ffe46a4031843524c2145ca0b8039225641f48d08e0f1dda08bc5828a9301ce09dc05c4085826646d2041c7070632139428b86dd049d020628685ef07f611cc0c38bd1031d01fe5bf89c701262b9a02fc05f12ee22141d488d480fb200432c8eb880bf03fc48581a310ba262c07f92d900be242c03e886100fe020c45888d50cbe046203ec07d00be067c202890b12d222c4042807f010620643a287a102d101f602f88b1120e020404188d5238a221202fc05f01b202040428c950131017e02f807d0cc2004c453413f995a04545cb407d80fa0366280805f08e1026648389531282354c3e1876d0e2a235203ec081010a01f44b4405f80be25a4054809908a624b204cc081010643aa02fc13f0d5e017c06c896902a202640a980a902b50266051809882d3369449641438b96066206cc96901520204042807d80fe24b464a8953128236946b68d5280bf02a4688814300be04fc68886a50d5e028c054807d174a0b7c1fe85cb0372205203ec13f1a2202a403e86a51a222424330866f1cda12a447280d921c901f60548069014601f40a5814f233a00da02fc13f0d5e01f40b4805f029b027405180a906ae052c0a79295077e01a42e5885e80bf04fc0b4805f00660ffc19e9373169d017e09f81691a221abc05180a9169e017c16f89970805017e04e80a900be353c0a683fd106648220b4cd110152050e4b4892d0286052c0a9919d0811056e4968143930a021403f8da50f361f9477085e50102020c2e48303120d04fe0b7831d0cc204fc11b86c0827f226470280850106369c7218d8319ca391a08cc8190bce47c207fc0ff1316044e2648024820317c443340ff81fe04044c58119022600942628940825b132c0124113804a12ac04080851aa636c43df87eb025a044c417813f117a17d45d38dd7119904fe01284ab010a02048c78381099622ea096c08501024fac6a94119804a12ac3628661118a1314265892f121e08dc08a811911ea04b40d2891f11d6211a096c08500fe04b208cc7670e29040607f8963128a009425584c5172e32b408a8db081ff262c07f825d004a12ac3628661020208dc44a895909fe046426581a5010a01fc4178839107a0454096c44f0702120c9c184188233020403f8b9711c610744254101804a046401286c50cc2131411b81a512b2210a07fc9070d8a1984080823712b203fc5cb81a5105d03fe040807f01061c543b4876b0f3e1c5c6c7884b1b9a35cc2f380fe820300940808119898a32b2080c02502021c543b4879f1b9a131438a8ee10d320204041891b1ae62b0c45c85e71149040601284c5118103fe41e88b9105103be33c802701c601cc07f85e9019e009c077817d02022c245788b150cd2168433e88070dbe23fc31082811451040608080ff819e009c0be80ff160606ac58c40ff81c6009c33c807281c703bc0be80ff195a310c0718c5b0312168446f40ff81de243408c84af0b420e1407f411981de05f40808c59178212e48f5880117822de43858a94820304042d08852820303bc48640ff8bc622a207dd1e928560c843fe40ef81de03ec071c0e317c23d9c5ea40e3900a03fc2f480cf01c632b4595859b13761e345c98275130631e2071c5e9070e038a07fcb971ece2e3207dcdcb029103be2f1817d0aa9038e2cd888e81c3259c25e868081b719e40b040cf819e088c24e40cf92ce17ac57d40b786620cca05ac5e715c102ae5398b968133172c2ea409780d20762039c8f700ee007c03940778a16)) (q (ReplayFast.packedGroup 6 0x70c02e8ced158a24cc3ee875b00be0ad4609803d156d017e3308a4f000a399c70c8345130e102a02ec6610b662b2472480410c0a16f43fe821d2506038a021c041000a399c35c86610d6a381c12381d108ba10fc0b082b5004d005600286b90cc21ad40ef80150b662b2469e8e671dba010402e8e07048e082c22e8a39146e185c2c64041844607540028e671c0e08947244015811203a402080e9010a0054044805f0085021633083b10b7652aa02fc1d50ac2017c2bb8edd1d86381c105937c80bf19840b0834503aa158402f86171c12082c01f8e3d1d8d017e7718ebb1bfe0964105803f010a1b9437592a70e9e516c0728ecb1de6358a021c661002a075404480e90ac202fc2bb85bb00860ec402f8eba817f52ac1ef821a8087010c2b0863d0c7219842bf85bb0762185c7638eb51c12090c2b58084802b02240748015008334f42bb8d410c2e34c200ac08901d2005475d8ec30aee185c7634015811203a42b080050d721ad402085771dba52ac10d83df002a093c7038ef3007e02140788ed08083088c04485610c7a18e4330857f0b760ec407c805f02423ad402082430f121dd437886ed017e02146b3929d1c11048630b808880bf001407586611dc63ab412c805f1cfe0bcc16582d11d4206346dc40f9800a1ae435a8015049e3bcc07c8dff1d9600fc75f808481f3185c7048ed3007e0214078c56b274d022607480050d721ad47338e5f1cb20224123800501d2399c72c8e5f011212746f44089800a198400a929d03aa39546aa8223011103a600280e91a2e397c1e8821b0b12158472c83df07a2001400a8de9041e10d456f40e98b121584074861b1d760f0c10d83df002a084400280eb0d72198435a8dff007e34dc7658ef31ac6093c1178bb708b903a630d8d3081ab162c520408f88f247f2042c20b2865010e0218d25009a342a030c0050412081c68b405d800a1ae435a81b716760752021c041007e37da011c38708ed006e3308d9a800b03542b0866102460ad4011801b00c216ec1d880e9000a07a40b34005825601840028123004603c4330863d01aa023c90285bb07aa0ec413584970036017409085610d6e1ae40428b9b03aa231c07c817b044610c438690f9028a010c0b3c1311ae905167508e971d3624046ad404381d201741308043259e0eb40988d88810b37947018dfb1be637dc6ff844104c202141d5412b80c2006c0028123004618e4078808f02420ad406a863d0cc218fc90693790b760ec407c81371c563a9470080e904c206c207ccf37106e0752030c0230c72035431e85828037008c31c80d50c7a160c0308123004618e4047812101aa18f431f9205241a09ac9bc812b01f2485c00d8f88825734d40998cfe80c3008c078808f01aa15843308497215234e46878d291a42110403082610b760ec41d68d31010b1dd404240f18046001406a863d0c720d3c0788d1b1cca42a42c140f1800a0d3c01180d50c7a18e409580f10b0504ae09b8e8481e3023c24b8f25000a0d3c04784971d1639cc07480230022048c19882b501aa15841d883d503d239bc73f8def0a5a2e6c0b38d58811f008c091800501aa18e432082e5069e521a011c00501aa18fc0118577011e40648548145069e03c4098812b1ad503c606a863f203242a42b086611a0a35046948d21030209942dd83b107aa349469880f100bd05161158daa811f048c16d86b9000a1ab4168835c8047048c04782d1004636fc35b86b90d5a1ad40928ab680471984091808f12ce0b4406a863d0cc618fc7098cb321b2406408a90bb0956112c01181d5028a11743dc8d0a8047198c330812312ce32cc7098023000a190435c883718623fbc60f829723fa252c7cc85531985023e35b86b90d5a198433186b51d22259c7098cb3022a023a091c0d50c7a1984091822d05e6390473283db271108b633082f31a361adc35c86ad0d6a04c404741238cc216ec4ab867a821b2f9c24e80e397262e7a002c0e3021a08dc35a86b926e6198417780d50c7a18e431d863f04d20dac11e9205045a249c25480050245038e330810d05de39ac11b86b70c821ab4331942723223534071939b045908de33082ef03aa12746f7410d8c721904330810d04d2099c9fe410d81aa19840b0836b044604342b0866107620bdc77a8e7f1ce610d41d687890de22074766422d8cc204362dd895705ee3a4206ac6610b661984564810d01aa08d4142863d0d6a003411642358cc2204a086c66115920354086863d289a508c116c6610c0a043c774422b8256346a06ac63d01aa1ad49fb800c836306c41008d2b087108a62fc8ce6841b3d4c66f40d592ce18147748cf904ea39241068ceb1ea616fc3318f7712ce20140678801100e1f5436f94ad193e0354114861e81ab16fc4b385c1100a033c40087d50ab2070c2dc8239168203545d0422986924f4a106c5f919ce259c67c820c844f52ac10d421fa7ee1c4a10dca9312922dda10aca79099d01e62a0807881470274051854305420cdc1878d5d029e0562106c1cf10090406158810083ff054c28083a719422082072c0e5045e0a0a0fbc28b222907ce06788010ea602d44c387288117022c68a41f1854e48e20f1cb971836062443741dd81c61b6a0e9c6a11402179c59241cf8bc6061a0e6c34726a106fe5ac87d08373196488287d0835b) (q (ReplayFast.packedGroup 6 0x1a7434d874b10764b143c584490c2e1e62119c6a906361c741a786270e6e02743a5861510461a6c34f864d1b8a2372102cc0f23fa2e2a0b8c69d274a3ef2061cca7098e044c283831b1e6a05c406182051206189c4ab822f8b762442102c1710a0e0c6c79a823f1e86077a061c50701860adc11f818482e301dc08984d90636141c3638205028e0e6c0bb85671e6a255c2dd83251a4e46841ba82d30c4e0b4446382bb120614740b8422d829e050c0cc85d305c2151ca26422b82a614041ab887b09c60c144084227863a0582112c669095e32d401687828443259c2ed86951ed1087618a92f707d108662f98505030908466af80d8841f197c3fa420b8be630ba0c1c1e5130d00ae20d881f1f6e111412c802a80871a540214005800a060a104c0050e21049e002812680db00140364207800a274a102c0050481080e002826e840300141ca4065800a01920f8c00518c907a600292f083cf00141a541df800a1b8a0e8c0050e8d04a60028128837f00143cb41b5800a229a0d8c0050e3d06be002834c8007001400141a9800a4aca017c005005d0646002843c831b00141aa4185800a222a0c0c0051c4905be002922282d700143604167800a195a0a2c5f10672150c10c8377088d04d67d68a0082571ec45014123819e200432c81be8243001433b931b0cad03be08a86292329020627f80d88073020401e817d073600e409080ef043616840a4855b0cb229ec34088011016200c3be812317aa2e346449481294e17a489e8b2b038603642f8831d06ae521460841238ea6251c5e484871701048601e80ef11ee086c01e8039187612cc07c85a102fa199461b40f98cd22eea040c03d11ee03ba01ec03d0072036a01ec03d002b00545f3403d80ee02045cf4039807200f4013808197ce35dc65a403d91ee086c013803d010248fc446802707c22cfa040c027007224fc91f82bf004e24fc91f8c3f100213f401e8039010203e418d817502a63d34078c86f1841020649f8027118600f401c808104e60644777896712e639d2040c039007a009c728837d127e48fc078808127a225b207cc46509fa02ec664848c81d72f9c24e8b92807b03ac013803d007248fc078cbe70442286a075c03d004e19e491f89570b7605bc03b84d48057106c0d48185005500f601e8027043603ac26c8c9881d700140138be70cd21f044b38ce70bb611447298275018619e4179403d8072009c4b38be7007a286a01cc027149a19e42dd821b0b5a19e41798039073903a6474821a81cb0c74188403f8bc6167c01f8281109102fe0518498815f178c39040898d0e0572042c59f02d501c618b82a10611018618b920e80bf114410d405d870a086a021c5db01f901061a380ec807f0724725403d82222d7a018c1c704f5006e2a78031054e07c40c7926c802b259c00a82b50cd2052433e88010ea6409450d4015856a05245cf4005802a1ad435c8005138a0752002c041007a005400286b70d72198435a803f07ae0f6c383824f085e08d422e8c39003500fe01f8133007a005400286b90cc21ad4700845d0e0e093a01fc6b5000a1ae401f824f007a19843034041807a005400286b70d72198433186b50a2e236c79a824f0e8500f6331803d0082128201ec03d002a1adc35c86b50a2e3cd461780ba807b198c35b86ad007a364429d8406807b00541ed80050d5a1ad435b86b90079010600a86b70d7208ca01fc707002900f66bd8d8d0c362ada00ac015000a19840208561008600fc68b8e331c2203ac69992af0dca00f41d890f30b76399a01ec00500e200f46bd403f8cc2010c0208561002a001435c86b5007e07541118b3b035e017407580611c4e09540f39315255e1d343728283068a017c1d890f30b763b72030c00501d61ad435c81d5167606bc111856100c202141a2808900e200f46ba881b1b11022637286eb255e1d3c0f3828304a63832042c0610cc21ad400286b903aa2cec0d7856100be1b9495781e705ee0042030c661076216ec78d405f80e200f4766405d8d6a001435c803f03aa2cec0d7824b0cc2010c0208561002a34c4687861b03ce34f439685bb0eea0ec404240438082005400286b90cc21ad402f81d50496010c02e8d311a1e346c68980611a7a16ec1d885610cc20bcc15a88e10e5a1dd4042405d840a059a021c005002a01043308e5f1a2e38cc7088e4d00c2399c2dd805d1caa0f540218e6280bb158400286611cb2090c3c7928505e60ad44704043800a04d46bd403f8cc2005402f80410ac2001435c86b500ba00fc6988d0f0c36526469e872d0b76010c3ba83b1049e0216694945b048634b201fc0410cc2005402f805d0ac2001435c86b501d600fc713861b1c5e16ec02183b1049e387c21c86e5254e4e9c1218e231de6386a01fc0410cc2005402f805d007e1584a4c92af0dca17fc879808480bb158400a8d0b1bca01746ff405f80be022468582051bc9022610580ae80bf001468b8de904023842021c0410ac219842dd83b10086162400a80051f06017c68b8de91c2203ac0f4843908ba19a43728725255e245202fc561093a342c6f2805d903637ea021c015000a34c47138e5f1bfe03ac10282032931010600a86610b662b2469e8e2f044e0ec43308ac90b663b740028e67040a185c774861901d61adc35c86ad0d6a392402081b50086) (ReplayFast.packedGroup 6 0x5e4747813b1435012e3dd87af095e10342de80170a1e1dec06c851102f2431c5458a1b009604ec1b4406980c217c4020831900d207c40a38017002600f47a885470d3619cc23581670c9e162403a850f17ce326466b84530cd208943e640758a8e19cc34d846b02ce0aac254406980c2005c00980410a8e01a404c93890b1201d2020c01300c2010403e8069011602662a381f50c06508a045c0170026353403085470116481203ec01300c21a6c33c807d005e1b2418e80a901ae0f342f880e7051e092a020c0610a8e063c00980171a9a0104045c5f701c2005c626896713b204ba020d42f00c1004e04580f3008201840458293019e20043a98547002603b44dc82ad0386051c05d831d0099004e04c804100c20f3404582a50526195406788010ea613ec09482ad038602ec103851f10ea004a045c061008202642a3808b027a048c077821a824717bc17f8123105903be02082a101de052400b8cb48293259c2598134827b005c03080410542026407785ef0526033c40087530a8e1a6c33c8d1502c20fec0ef80ed016a07cc1578a03022e26c2077c0990a0a374a04cc0410526033c400875301c204740778041027a007c00b867918c626fc33c85bb00c21a6c017850d0d9201842f789670d36038433c815b185e46d47d082c7031a026209ec2a112ce005c5d98ca9026b005c7a881cc823b005c59f933d173d03be079804105460a8432a80cf10021d4c00b81e31ea2066c08e81470386076402c94730252261c60684af01dd04a600b8b9e823b01041508017019e20047a8819b00c217c434d86790cb21b243e89483068d03ee34d81671aba06649e083150352066206bc5470116031c06b88b4808301842a381910d36245c02040f9917e0aca079c679099a0582078c1e9076a191c0f382f681d72ecc01c406180c2033c40080171e76339a030c06100fb005c00a406181f2005c67380eb0186335c03080fb002e01f2075c017173e339c07c896701e603ac4638c2080c3005c67385db173e03e403080cf294203c440040618a52140400b8b9f01f2259c0708be701d63fcc4008753025202a40c18c2102a6018408e8e9c8253005c07c896700eb051c0e18074823b10440ff40fb802e088207cc67902c203e42ad801701c203ec03ec0d919ce176c03e40fb8ab6033c405877d10021d4c00b8c4d173e4d0c0c1831f0b0a308207cc55b019e200400b8973037100ae0d5802a81c3005c563404d8be2091c28a824c804f1a6c0c08200802f005c0708077029204a400bc59b009a15a400b814901c220142f884dd004e047407d80f9026a08ac5b0867f01b104d62b4811d002e009c07d8bb9027a29da07dc5e30ad2005c0a480e1100a17c426e831d0b7a04741118bc90cd219f440087ff10161f543b2875d0efa04d460480fb1106521209acbc90cd208ac77580d8809b15a4026401792ce005c248813502ca05f400b80cf10161df44008967023a178c60481b3054251ac070830107e504d600b811d026a3eac08e9105030d04d606788010faa259c21986250c5604d20b2c01712ce124408e8147023a259c06788010faa05940e19091194505960be8017019e20044b3811d0c22302430880e10be21a6c3ea86d702e2306c0e18165030906ce00b8967023a124461b417d8d32073a09ac0cf10020e1c7dd836c802f005c026c11d1911005e08e813502fa06cc150801701b229c40c84017826a05f40d982a105f2033c40087e70f761f544b380e10446089c49e8cb911020f9c026837f002e0c3c2309338844f04d40be81b3019e20043ea8967212232e20d9c2a101c20ce42f180cf10021eec3ea89670be2184418780bf045604e411681c301b20f943ce855882fb178c06788010cb231e43e84135823a0dba073c0c501cd00662849415003104a600f80e0823b04740be80cf100204a40e181c9026a03842f98611043904a60be80cf1002259c1f98a00824714141fc8af6823b05f4067880301c219e411981b30246178c08e80d905ce1b2409441238bc608cc0be82271b6e048a0bcc4af02f106ce0be8611019e06cc400423382fa033c5d386951459089e067880101c2290c30980d883672fd45ae40e181b6009c06788010faa259c0708d3b212103862f180e103662a1451d41b38bc6036c0138967019e20043ea81b30abe0df4266822724820362113c0db004e178c03e41b381b6009c2f180e1019e200432c88c71dee2b520bbc4f101b103860bb85f701b6009c4b380cf10021d542f587d50cb2133469d89db0ab214f42b180e082ef036c01380cf100e1b7c4b38a9110021d5452840718bde0c5c1d19255074a01c20b8c5e91fa904f615a8027029219e411382b5100a16f401386690b4619e40b0867d044620043ff880b0faa1d943ae877d027a15f40b881c3126603ec5b74171856a2014013857d0cd2168c33e880b0efa17c4a428b6e827b04f42cd88d0827b19a433e880114ea2d743858c2081e72e7c59f8701158d038e1c0821a80eb038c5f3406380ea1a9c18d824700ea0c6c78f828500ea030c05487071b161c1c34d81710e7a190c32683f10f2a06cc34e80d90d361a7c50487ef258a03cc9e284090f0210c43c584010ee61e641b280630a5a013412f813d183501d603a86a90e0e1c7203ac2b7046601d411a86a9063608ec2148176846b)))) (q (q (ReplayFast.packedGroup 6 0x17a400a83170be20c3c1868293063e04040cc803901c2070c958844c813b043c00a814b02a6048c2a385f103ba35742ea809d1cba21cc24c412382a604e40878187009a01dc088c0db016a05e40eb410f862e385a00ac14102a6005448c80da802b05040fc815302fa061c206811102460134087815f04620f9400a81788283065c0268123830e050406d85e90be205f429f80bf02461a7c0888ac902da1fc43ea9155126605e40e19483124a1b220b6c16d0be218747db85f704ea080617087aa828317c434f80a90a1a06d441d86c9035e05020cbc17d017e061c18b819701b617cc29b80390f6601dc4b580b4832f0f9c0afc5bd030e05f429f8111021e2b242ef415184020814410411188a602fa060d45f02be03145b6848b02c102de47b80b7018103d61af8319135a09f40a840c18226051a044c14711fa009415b8221011102dea108ca70992501c05b80f5194e125c50384c7046608ba05bc507063605d4653940702221bfc2638fed0636141c36388db032e03041798521016d065e34d8ce504a2362c3c385c30099044665384c901861b1c18d835f051a141c0ba8267194e0a74a2b8497032e0bcc24a81ff05d20a9410f40f7821a044407c40c186c605ac07b823f018108ce1198237214d049609290c884871e0411b878a800300044ef807e8483196c4fb423d830e072401c4015802a086211dc5891592134c338823b14c2167c5f1423b8b2e162c52f41d788b6075a10dc3d3043508e61d9821a846f0ef410d42358776086a119c3d1043501be037821a8457169410d4229896a086a113c455043508961e7821a844712b410d42218b56086a10fc4d70679057e26b815e81b313cc06c421989ee036210bc3fb01b1084e1fe80d882ab055406c420d87fe0362102c52301b1080629280d883ff146c06c415782ae03620a9c15301b107e628080d883eb13f406c41f389f603620f8c46b01b104061e681008173023405c41e98d5615ba068c65b01a1028e2f8821e810f021c05141e38bc64f620eec3cd077d05b618b816c83a719bc34541cf8cb6105a0e6c5e32211070618a89fa828324140a041bf8bc6061a0dcc59d0435039e5408b69188e2fdc47d8c4e8093012407341b38706086a0d4ca4b1302069c4d841a1821a072c08e419da5163c5200cc3150036029c21180188337113c10d41998c6e00e20b6c2a92699022e84f831f054248e4351877702721c64045813502d9064663e821a81ab00e406d80d500fa05e405a85e91125002e005948e831f002c1024187801633a20c2c00b0339060e00581a080ff002c03f41818016272a0bec00b19d905ee005845c82f3002c27041718016323a0b2c00b1ec9058e0058c5282b7002c12d4149801617b20a3c00b1519043e005810e827b002c8c8413580162c8a097c00b0a6104a600588aa8247002c4c6411f80162fea08ec00b164104360058b7e81f3002c4fc40f3801626ca077c00b15a103b60058b3681d7002c45740e780162f7a070c00b18ad036e0058ca4819f002c61540bf8016337205dc00b17d902d60058cba814b002c603409980162bfa04bc00b181d022e00589e880fb002c512407580162a7a036c00b15cd01a600589c680c3002c556404d80162e9c02685310e1e33a2026c00b1599012e005823919d101060058c868077002c5a3403980162ea200bc2290419005623280d880271a7c1508166801f0a045dd400b8016005c7a8800f002a004c07086590b52047c4008dcf13b21f4200ac00b001e018434d80e1002e19e400a8f51007216a42f3816101e617bc07581df03b900e600b8b3e802b03cc03085ef0016005c7a88015019e20044b3800f0d3619e432c816103be1f4405a87291666225c0e940158cf2058406788010ea600e2005c00f0026005401d804100960a2c9cc920903aa003c18b8061028e07040df850d13820d4c005817a8097004c0078015008219e42d9803b01c20754179946e808307e41369476807701842f8800f02c6004c0708679159216cc26e822b023e201c3988041124a00ec41d82e1012d00ee0e182230b7a09d4142823b0426085c43b834f007645c2020c6790026005c2d980610be20054007831700ce03841778ce30b322f9a00ac061002a17c42f780f2802b0184009800f002a0c5c1d182a1118e0d5c05f80a3061e4bdc6a3814f001a51344cb85cb014a3de200ac8c701b5003e00b8015008204a40308017019e003c4008753009602ec0e180f880970184020800f12ce004c00b8679117e16cc83e804b05ee12ac46381348097005c45f804100c21a6c33c90a120fa32a410c82f68083036c07085a90026047c4008753008200e601c80f2808303842d48013023e20043a98017173e22fc24e82b28073038400b8bb30072231c08e8b9f052e308201ec27d05022c32009c017002600f407085a9021900f603080410a8e06646ae83150be2005c009803d0d3619cc016804b01f63d2c154806d00d2013443982911fce0ae44df404d80c2051c02640698ce6131c63d404b80c2151c0208199062a0f3400b8013007a1a6c1fc804b05fe086441389fa8097018402083cd0d3619e4025802f015220ec36483530281012e00b8013007a00b44df4041802e004c01e83b100c21a6c070804100d22ecc10c8c2117ce335c65a8ff310021eec025860f01b2) (q (ReplayFast.packedGroup 6 0x1a7c00e82cf051e265c80583b702de004c2a39347018201b410b80d4803b010400d8d47062a006497b90fb00722fcc020801b0932070c00c82a1061e0c5493785430be2061c001810305ba517c0108059002a059407d85470b662b2474987388037010400c82a1061e0c5497b926f0a8617c426e81870006023400d8039004e007402780a700ae026ca2f8165066e06740a28f9518e2084c328827502ee0fbc023808b00523a347388e8107da39ea013c0030082006400d82a1061e0c5497b85f109ba00840858103004e0b8c006402185420c3c18a92f724de17c426e8159028600341db80268037010400c82a1061e0c5497b85f109ba000c00d801d0066055c01080ad0192021a010c0410be2137400c801b05420c3c0858543059a02840a28dc48037000c18a8021003631b479540218542150c16785f101f6056402a821c8033014c0108b35000601042f884dd030e0c5400c929518e2070c02a801b18da209c01b830f0382055c0be8697039d00660298003008200640c387630072169c03e80b5017621fc06d405380422cd40208cf71a8d00860018041062a0c9c4b0830d0b9a00846a380a321f60bc2010d427054e0aa44b0832708920c5418685f109ba014c03481550042029c0844021815a008472e4069a84e0aa44b0832708920c5418685f103ba517c904821718e1014ea1382a9062a0c340398326803317c426e831500a6194c15485d500d20c34038801900e7031404d945f041a209a038c653054e195418a84991a8e028c147806d818a02f40ec406980a6194ca118d5d0be2175459a8c3d03ba00649b98d46803317c400c819c80a717c418a8195284e2db40638e3504e231c46a380190ba50106020812f009a061c32d87fb0fb2150401c8e6901dd001e0028006809307c40ff815301b1007e10b8218802b020410b8424800f001c01c80ef0e7e061a003c1470003007c003895700023fec00f8015000e089c05f4001803e01cc00f8053002a061c003800111ee089c024405386fa0054003801f00a6001400082f5047204f419d919a80a7007c49a818080932e5c02480ec802b005400f80070b7500b60d991d2802b007c0008052800f130c6dd81f50d7e1aa42318dc1005a2ecc00f8001002a10dc3398ee5093e0dd41048127020a10842a382f302f6013491c912507ce001a015c22700be322a00fc4c5004a000417688f08003007c231802b0d621aa4281850b03ea142400084c5004a20244ba858900da3d340d486970cee3d7429e806902cd01b6015850300021314012850b13c901a63298120800300ac284801f0292061c285806d03864ab4285801f03ea1a5c284850300d200040d2818280db00ac285850308c601b40c088c714fa1c346e2406d8056142400f81492466061c28580710166007c281806900da0694076406d80d2142c0fa86970ff2491c284850300ee01b403a4077821a03dc94b40758a0601d461940698a16007c284806880e300ac284801f0292142c0c3807100d301a403b80f280e3007c0bd807080db1a5c0e58093172e01b4422848f033501de07c81cb00eb07d434b807480e300ac284801f0a1607d428186bf00e101d6036824080e301c467d81a5183501c60a4813b1f92182403f402ba7be00aa036c37d183a06ca015c8f7003e058c0c3867708c64b3424681b914da0df4038806d01d604a4076822700ea01dc04c86990e0a175c04e87930f961fc410d802b0012068491d8467105a059c29e88d8813b1f5442a8da1110206840be804d08ce1f5a03ac1a501e501c601c8463091a0df40c392cd0372072c76d87dd0eb60ab4317921c808f011c656800b02e22a0a025c23d0c11011e0fc80050a1a033c06d8039030e0344923900901dd001e08e8075021a1c040524005800a000c4638007002b2b242d982f30309001e0238003118e01c4286818b26b60dd40a58015033e01dc34f80d7000e0fd404f81d502f60bcc0258fdd035e02e2038c00300ee011c0c380bf01de036c0e3859f08a609f403881cd1b9605e2025c0b11f1207540bd80ca808f00e40c380770396011c02585eb013a1a5c39c824103720df46bc8178808f1a7c023409d862e054c28381748097000c2f7804a810f39748054077800600ea038c5bb02f60754898404783be001200ac69f1a12077c26e819e800b0584001c3170d3e005406185071a1201dc0a5814f01c20c1c002804d0be208b404e8047066a021c6a881590f56003419f8675004e14cc07d80710212000c07840478be2342471a81730401001603b8015018603840a9814b0272061c0028e35107601cc08840058b7a01dc0708307002a054c34f86770202141c06185f3015220ec002921b132e011a080c015018601cc0c3807702a604e408840e1802a030c039942700ee054c070845b0169038600a807702a604e4061818701c21ef4080804d0be208b41f28d530169040632d85dd2279038601c80770526054c09c81870cb6491c070804d055a24ac0e185b901b50386923801500720a4c03b80c324f202762f88d09029a126203bc0150a0e0faa00ac10f01b602fc0c3865b013a00540fc80e10d92081c09781f100ee08640bc85c681c300540fc809d074e32840f8815101b1005608780bf0d2e005402680db07ce061c34b80db0cb61fb403b8178802b02740c3810f01b6) (ReplayFast.packedGroup 6 0x1ec272907b233e449c0639185026604941b891af1446125c37982b50ce246948d88493259e4c541b38441075e29a42b08203002100a601a8827284d009e003816903ed009600381d5093a05a41458dea8043001c0ea849d02d20a2c890401f800e007c55f81ab150d007e563801f1542008434b81f31f5a294402480248043000c010801f15422b1c2f486c314a200942838207093a009c0d98240804f000c3618021158e007c5508a51004a141c103849d1ac2073c56540218006007c5508ac700423584565802707322aba013c007000600846b08acb158e007c55085e9159e196c10a8589004d0086563801f0042294200fcac7003e2942012c0251351009e1918078804b00942f483870a25007e0008aaf003e14140408abf0d2e02ba00fc007150e007c0d189a8803f178c00f80030d86074453a80010dea2aba00fcabf00022abc39086971f5a0d440f88153003d00865508021004b00045574021836617a44f1401d80de021200dc001195a2e5c66b805d037206f49154005844217940024015800601bc0148f070d0e3c4a005ccb5001632b400a869701b90056108800280270b9c032400b800e069c61d4007800600540098007000204b400d800b14060c6401c85f3117e008200dc003002604b401381c90017000c0098221000e000401d8cad044e002c01286872262000c0098007000200ec6568227001600943438517006500560018013000e000401d8cad001600943438027002a320c0e4859f025a089c019851722610056001812d0006004c00a859f000e000401d8cad08a600940058687073600b200ac007009d004e0018007000200ec5538013025a006a009c0030002005447e8007154e178c01d80270d8a06d401c8a6b0026182200ac003025a000c0038001007632b455385e3004e47f453586c5003606d40d2899a8027009c000812a800f009c0038115000618bc316802723ae0092003c027022a000c00582eb0056179c2f1803b002a2bcc00185d9004a002c3438007004e12ac36285fb003a3d340408df91f26004a00ac0030016009434380070bb248d425580270bb617942f180410bf6020401d80030bc62a6c09680148083000c00582eb004e009425580410102252c4aa87b70eb60abc159829303862f945d7895b284d0106001800b05d62f0a015c003004a12ac07e80268043000c00580250d0e07b4014401b8006002c012868700020e6c0d686930372474a00ac02b0006002c012868704424272005c00300161b140e9400b800620fc000801b0086002c0108aae8017000c00a80270036011c41f8041008617f42c4907b00be013402e804b1e1a263c4cf800b13310136001883f0036010400a800120f6017c0218a95009a002c656404d8002009c0ea87b12089012e0018027004a12ac02e81fd14e9011e0018043003620fc00a8027004a12ac000825d13522abc532805d1da9010e001801b0086024455d4043802a006c0d289a08037011c001801b000620fc02680270392012c0278055044e02440018f51004e009425580fd0086306c525818919a6252c040857480ab000c2fe802509561c6a027c0011969012e01381c9002a012a026c015004e01340e4804b004e01340e4804e80a70244001404f800600041898027004a12ac362836306ba0cbc24e8cb512f20a1c02183bf19cd01360018047003720fc82285170035011e0008015004e22fc023862b020d012e00088be808f000400a80270e1e22fa020c0b7002a009c0008aa4803701bc7834015802a006c000839b002a03a402080150105010600186c506360d741b1826924b2005400d80010321006e00186c5063600e41ae836304d2006c146403b8226000a01cc0030d8a018c017400b8a0a002a01bc22b03b500862f1805d08f60082005c0030e06082c005402780060094264812d172e089c5288003004a04b40378027000212ac5cf8b8d00ba178c10d8dd50f25009e001812d004d00ce03782211f3d009e0dc82211499004e001800700021b140f3818d002a009c009822101e9004e0018007031a48d40098026805301bc1108f16804f000c0008025000e225491a801510d212ac47e8027053600a44cd89911f3201744d040298d3200044d281a5146a07ac0554027983606944ca4015825a000a009c1d5148a25ba003c003025a000c355869f10d2001c00186c509ca305403d400b80020224395400784860572002c05f20c1000e00080390006001c0674003800606fc0a391fc800700140098003001600540df804a802b001408a8060800b001400980c3000606fc8fe8c1b031e056c25880fc8027001c01d80ef0232033a005c115012d00160058039000a04d40df91fd004d002e0b0800500fa00e40df801302b602d400581170cbe205c3da86a30eb6235ca0d8635014a12040c3400b8072197c0df801302b61a8c3ad80b5022e205c3da80290be2235c07e9273001618d4255837d00b60052005c75b002600140d3800a8043088c02e8020805306fc00280b5000e00e432e804d0d2a1a8c3ad807d2836033a002c1bf016a00a401d8005019e00e408c80ee8053004c06786f50071009e003811e8017002c055402183721f1a00ec31b03f205aa00dc31b126d006659d81b7169d004e020801b1a8e0c5400c92f70932070c2a182a1061e49bc2f881870006))) (q (ReplayFast.packedGroup 5 0xde01580270036017c0d38044805b0004016805d171900b600085e3171a00ac013801b0b1201bc114803701ca07a40168f84806f00045c684a11b261f1a018c22b006e45cc018403580b600aa005c001001500ae000803b005604540318035035604fa01dc035007500ae015805f005606ac01a8b9680772e5c0d5805e805700ac01a801f0e7e00ce0d58cd68057007c39f8046805303f4316862f1f35001e79e8707057a3f6c88f91190712446a001c003000d009e03880068037015400340198076001a008c27f0502289a006d105040e3d32003c053000d002e0058a04800f001c039800c801f00f451c827f00ad001e00f800f0132001c000807b0b1200445d18cb719c6072439f8479245500460298001013e12c45c681931969001e0078007013201fc743801f00f21abc01980d317461c3c671400f80a60032003c00700ce01d402d804b00da003604b801a800f022c2c480071746010c00f8ce30502178c727877e800f022c006801f003200440f0800f1d12461c4f893b901a6001c02881d904e201a494f816e801f009c00f80190022078400680c7005201ac007806900961abc35988d2805316d400f8019002200344a1809d04e200ac013801f03c2033404a81d9005201240448b5317ce046c5da4049803e14bc04f401980ee1acc3578019004d0036006809b1d4e023424e9114801b007c00881e1001a013403480070e45003600f801103c2003403585b50056003c0448001013e012402f82810a5e461a024c589003e012402385e302fd01261ec806b003e0a04042918722fe32d423c906a801f2d4c5f380850091003600f894327720284302802b001e02540ec8027037617c400640a1813a007a04fcb970326335a04ec01104ae09242b68930804f075424e8026813707ec7538069169e012a04cc05b00e900ce359802100663aa400c4097844e00aa007c225046a3dba003c007001d024e00380e6807b001c01e400381fe000a048c9d5000502360038168811720340014089929a000a043c00713c9020e6d7800280ff001ca26407d923a000a03dd3db000501e61c9800280ef3b14001407592fe000a039c4cb000501c6342800280db1b0c00140698ce2000a033c66d0005019600389e680c7001c61d4061800e30d202fc00716dd016e2d7800280b3001c1454057800e2a0202ac68700050136347800280971a340014049800e2eea023c0071899010e0038c508083001c5fb403b800e0bb2009c1f9002500e600589fc806b50740014033800e07bc033402d805e0e6a015c02b1ee604c483d402b805646bc099907a8057000c26580030e0e3ff474194170a2e) (q (ReplayFast.packedGroup 4 0x341408017003200b42f988bf010e000c00a402d805601640ea89b101050066000800f045200e200bc1a30019003e013800f0056006c494400f80561624008800d003e07240078001195a089c01f400b801600440e4802b0b12003e02e922a801b007c00080270056162402385e3001a018c00380110392005c02e805b003214340e880410126081c02c81d5001e023c0414019800200ac0238063002e017402d80070022019408b873e802f000402385e30056162400881c90abe1f743ad939700c50036000804700561624031800d00ba0044a4f801e801b0004015858900c6001c008805b003e037c03040078062011c01880330032068c008801f000e00c450d8027056a1584283807d12e600ac016823b0c0a005c01b800d041d00de013802f11ce1e62003c031167e023402c802b003e00440e281d5010604dc0034027804e00aa018c0110326007a008c011003d00b62da802a80232e7c015802d0022016c012849d039e2e8a008c03700ba017c01680110056006c2c48021093a2ba40e68225006100de0008b8c805b00dc015802d00b6017c5d18da10fba1f543be87f103c617dc2fc8ba726860c7c4b084f516b900de000802b004e2e341c38b81007600b402d8ba30a7e178c2c480371eba07944e4403b8d2e1a6404081b116b9) (ReplayFast.packedGroup 3 0x18035000e00440068ce30016001400085e300510016008800d19c6002c00280090056006c2f1801f004207240078023193d003609b8005800a01cc0014005801a000c00f80150022001c0428ce28007000c008801f000a1a5c31580250026041c4b94005800a005c08a8010800b006400f80030022003432f8005081e2cfc6e78c9880330044387801e802f0044006801f003a013a009c0270025005601380908003000450f400f804e00ba005c001196d000e001800b003d000e0008003002200e445f801713e6038c2f28a8280070004015800f003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37853 : (runProg 6 (evenMask 217) (s37853,get4 s37853 0) p37853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h74 h76 h80 h84 h85 h90 h99 h104 h107 h114 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37853 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,Z7003,(R u1 Z4 1)⟩,⟨Z973,Z5017,Z973,Z973⟩,⟨Z1918,Z5528,Z1918,Z1918⟩,⟨Z2863,Z6386,Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4184 u84 84),(R Z7141 u74 74),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1200 56),(R Z5122 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2161 u46 46),Z5710,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6551 u28 28) u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4408,(R Z7491 u28 28),(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),(R (R Z5234 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2384 126),(R Z5959 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,(R Z6735 u74 74),Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4708 u63 63) u127 127),(R (R Z7690 u28 28) u99 99),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1723,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1723,Z1723⟩,⟨(R Z2662 u99 99),(R (R Z6132 u28 28) u74 74),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3632,(R Z6856 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3914,(R Z7045 u74 74),(R u65 Z23 65)⟩,⟨Z1049,Z5052,Z1049,Z1049⟩,⟨Z1955,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1955,Z1955⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6424 u99 99),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z289,Z4228,(R Z7168 u74 74),Z289⟩,⟨(R u121 Z1274 121),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z5748,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u62 Z3181 62),(R Z6582 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4524,Z7518,(R u107 Z538 107)⟩,⟨Z1554,Z5266,Z1554,Z1554⟩,⟨(R u107 Z2432 107),Z5994,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3495,Z6753,Z3495,Z3495⟩⟩,⟨⟨(R u16 (R u12 Z765 12) 16),(R (R Z4915 u84 84) u114 114),(R Z7746 u28 28),(R u16 (R u12 Z765 12) 16)⟩,⟨(R Z1762 u114 114),(R Z5408 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2680,Z6180,Z2680,Z2680⟩,⟨Z3677,Z6879,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R (R Z7083 u74 74) u85 85),(R u1 Z39 1)⟩,⟨Z1119,(R (R Z5073 u84 84) u90 90),Z1119,Z1119⟩,⟨(R u7 Z1995 7),(R Z5632 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R Z6471 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4275 u90 90),Z7242,(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R (R Z5178 u84 84) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2269 107),(R (R Z5822 u63 63) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3210 126),(R Z6644 u99 99),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z620,(R (R Z4587 u63 63) u127 127),(R Z7589 u28 28),Z620⟩,⟨(R Z1604 u127 127),(R (R Z5306 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2512 57),Z6026,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3530,Z6797,Z3530,Z3530⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z4946 u90 90) u114 114),(R Z7782 u104 104),(R Z859 u85 85)⟩,⟨Z1827,Z5454,Z1827,Z1827⟩,⟨Z2732,Z6232,Z2732,Z2732⟩,⟨Z3739,(R Z6900 u74 74),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4123 u84 84),(R Z7101 u74 74),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5097 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),(R (R Z5662 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6516 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4340,Z7314,(R u7 Z335 7)⟩,⟨Z1389,(R (R Z5202 u90 90) u114 114),Z1389,Z1389⟩,⟨(R Z2318 u46 46),(R Z5855 u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3337,(R Z6684 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z651,Z4666,(R Z7625 u104 104),Z651⟩,⟨(R Z1657 u80 80),(R Z5341 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2613,Z6080,Z2613,Z2613⟩,⟨Z3577,(R Z6829 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z926,Z4981,(R Z7848 u104 104),Z926⟩,⟨(R Z1868 u99 99),(R (R Z5493 u63 63) u127 127),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u62 Z2781 62),Z6288,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3787,Z6955,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3863,(R Z7022 u104 104),(R u1 Z11 1)⟩,⟨Z980,Z5032,Z980,Z980⟩,⟨Z1922,(R (R Z5541 u63 63) u127 127),Z1922,Z1922⟩,⟨(R Z2874 u120 120),Z6398,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4190 u90 90),(R Z7148 u74 74),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5127 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2185 u74 74),(R (R Z5716 u63 63) u127 127),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3118,(R Z6556 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4420 u63 63) u127 127),Z7499,(R u65 Z430 65)⟩,⟨(R Z1495 u85 85),Z5240,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u126 Z2391 126),Z5968,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R Z6739 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4730 u63 63) u127 127),(R Z7695 u28 28),(R u7 Z719 7)⟩,⟨Z1734,(R Z5378 u90 90),Z1734,Z1734⟩,⟨Z2666,(R (R Z6142 u74 74) u99 99),Z2666,Z2666⟩,⟨Z3644,(R Z6863 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4055,(R Z7049 u74 74),(R u65 Z27 65)⟩,⟨Z1082,(R Z5058 u84 84),Z1082,Z1082⟩,⟨(R Z1973 u104 104),(R (R Z5583 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2941 57),(R Z6432 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z293,Z4240,Z7182,Z293⟩,⟨(R u121 Z1280 121),(R Z5152 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5768 u114 114),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3198 126),Z6600,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z550 12),Z4540,(R Z7527 u28 28),(R u12 Z550 12)⟩,⟨(R Z1579 u63 63),Z5275,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2454,(R Z6002 u99 99),Z2454,Z2454⟩,⟨Z3503,Z6758,Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z7752 u28 28) u99 99),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1788,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1788,Z1788⟩,⟨(R u56 Z2684 56),Z6192,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3691,(R Z6888 u74 74),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R Z7087 u74 74),(R u1 Z43 1)⟩,⟨(R Z1125 u85 85),(R (R Z5080 u84 84) u90 90),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u71 Z2019 71),(R Z5639 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z6486 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4288 u90 90),(R (R Z7252 u28 28) u104 104),(R u71 Z322 71)⟩,⟨Z1370,(R Z5185 u84 84),Z1370,Z1370⟩,⟨(R u107 Z2274 107),(R (R Z5831 u63 63) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6652 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z626,(R Z4627 u114 114),(R Z7593 u28 28),Z626⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5313 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6036,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,Z6802,Z3545,Z3545⟩⟩,⟨⟨Z879,(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R Z7798 u99 99) u104 104),Z879⟩,⟨Z1831,(R (R Z5463 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2744,(R Z6247 u85 85),Z2744,Z2744⟩,⟨Z3756,Z6918,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4142 u84 84),(R (R Z7112 u74 74) u85 85),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5104 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5685,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),Z6532,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4352,(R Z7337 u85 85),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1393,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1393,Z1393⟩,⟨Z2332,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2332,Z2332⟩,⟨Z3353,Z6710,Z3353,Z3353⟩⟩,⟨⟨Z657,(R (R Z4671 u63 63) u127 127),(R Z7637 u85 85),Z657⟩,⟨(R u1 Z1666 1),(R Z5347 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,Z6100,Z2625,Z2625⟩,⟨Z3594,Z6835,Z3594,Z3594⟩⟩,⟨⟨Z941,Z4989,Z941,Z941⟩,⟨Z1885,(R (R Z5502 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u62 Z2789 62),Z6358,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3805,Z6967,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R Z7029 u104 104),(R u1 Z15 1)⟩,⟨Z989,Z5040,Z989,Z989⟩,⟨Z1928,(R (R Z5550 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u56 Z2881 56),Z6406,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z264,Z4208,(R Z7159 u74 74),Z264⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5136 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2216 107),(R (R Z5737 u63 63) u127 127),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3123,(R Z6562 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u12 Z452 12),(R Z4490 u114 114),(R Z7508 u85 85),(R u12 Z452 12)⟩,⟨(R Z1499 u85 85),(R (R Z5246 u63 63) u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2403,Z5980,Z2403,Z2403⟩,⟨Z3446,(R (R Z6743 u74 74) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4905 u84 84) u90 90),(R Z7712 u99 99),(R u7 Z725 7)⟩,⟨Z1743,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1743,Z1743⟩,⟨Z2670,(R Z6154 u74 74),Z2670,Z2670⟩,⟨Z3651,(R Z6867 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4060 u90 90),(R (R Z7056 u74 74) u85 85),(R u65 Z31 65)⟩,⟨Z1095,(R Z5063 u84 84),Z1095,Z1095⟩,⟨Z1977,Z5601,Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z6448,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z297,(R (R Z4251 u63 63) u127 127),Z7216,Z297⟩,⟨(R Z1312 u28 28),(R Z5165 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u12 Z2255 12),(R Z5775 u114 114),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3202 126),(R Z6612 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z4560,(R Z7559 u104 104),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1584,(R (R Z5291 u63 63) u127 127),Z1584,Z1584⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6010 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3512,Z6762,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z814 1),(R Z4931 u114 114),(R (R Z7760 u28 28) u104 104),(R u1 Z814 1)⟩,⟨Z1818,Z5426,Z1818,Z1818⟩,⟨(R (R Z2713 u114 114) u120 120),Z6200,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3710,(R Z6892 u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4100 u114 114),(R Z7091 u74 74),(R u65 Z64 65)⟩,⟨Z1129,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1129,Z1129⟩,⟨(R u56 Z2042 56),(R (R Z5646 u63 63) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2961 121),(R Z6496 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4306 u90 90),(R Z7265 u99 99),(R u71 Z327 71)⟩,⟨Z1375,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1375,Z1375⟩,⟨Z2282,(R Z5838 u114 114),Z2282,Z2282⟩,⟨Z3320,Z6666,Z3320,Z3320⟩⟩,⟨⟨Z632,Z4644,Z7599,Z632⟩,⟨Z1639,(R (R Z5321 u90 90) u114 114),Z1639,Z1639⟩,⟨(R Z2556 u114 114),Z6052,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3563,(R Z6811 u99 99),Z3563,Z3563⟩⟩,⟨⟨Z887,(R (R Z4965 u63 63) u127 127),(R Z7808 u104 104),Z887⟩,⟨Z1837,Z5469,Z1837,Z1837⟩,⟨(R Z2767 u85 85),(R Z6256 u28 28),(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨Z3763,Z6924,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,(R Z4151 u84 84),(R (R Z7123 u74 74) u104 104),Z164⟩,⟨(R u71 Z1175 71),(R Z5111 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R (R Z5692 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),(R Z6539 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4376,(R (R Z7357 u28 28) u104 104),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5215,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2342,Z5890,Z2342,Z2342⟩,⟨Z3373,Z6715,Z3373,Z3373⟩⟩,⟨⟨(R (R Z699 u74 74) u80 80),(R Z4679 u114 114),(R (R Z7650 u28 28) u85 85),(R (R Z699 u74 74) u80 80)⟩,⟨(R u1 Z1675 1),(R Z5352 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2640,(R Z6114 u74 74),Z2640,Z2640⟩,⟨Z3609,(R Z6842 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z958,Z5005,Z958,Z958⟩,⟨Z1895,Z5511,Z1895,Z1895⟩,⟨(R u126 Z2807 126),(R Z6364 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3827,(R Z6980 u85 85),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R (R Z7041 u74 74) u85 85),(R u65 Z19 65)⟩,⟨Z1032,(R Z5045 u114 114),Z1032,Z1032⟩,⟨(R Z1946 u46 46),(R (R Z5565 u63 63) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 Z2894 56),Z6416,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z270,Z4221,(R (R Z7163 u74 74) u104 104),Z270⟩,⟨(R u57 Z1245 57),(R Z5141 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2225 107),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6572,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4510 u63 63) u127 127),Z7514,Z493⟩,⟨(R u126 Z1541 126),Z5261,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2427 u43 43) u63 63),Z5988,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3458,(R Z6747 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),(R Z4910 u84 84),Z7728,(R u71 Z748 71)⟩,⟨Z1756,(R (R Z5403 u90 90) u114 114),Z1756,Z1756⟩,⟨Z2675,(R Z6164 u74 74),Z2675,Z2675⟩,⟨Z3666,Z6871,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,Z4075,(R Z7062 u74 74),Z35⟩,⟨(R Z1102 u30 30),(R Z5068 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1987 7),Z5615,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R (R Z6456 u28 28) u85 85),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4266 u90 90),(R Z7232 u85 85),(R u7 Z314 7)⟩,⟨Z1355,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1355,Z1355⟩,⟨Z2259,(R (R Z5785 u63 63) u127 127),Z2259,Z2259⟩,⟨(R u126 Z3206 126),(R Z6632 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,Z4582,Z7582,Z599⟩,⟨Z1600,(R (R Z5297 u63 63) u127 127),Z1600,Z1600⟩,⟨(R (R Z2505 u80 80) u104 104),Z6018,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3521,Z6793,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),(R Z4939 u90 90),(R Z7766 u28 28),(R u65 Z845 65)⟩,⟨Z1822,Z5432,Z1822,Z1822⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6214 u104 104),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3733,(R (R Z6896 u74 74) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R (R Z7097 u28 28) u74 74),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z5092 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z5653,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6506 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4316,(R Z7276 u99 99),(R u71 Z331 71)⟩,⟨Z1381,(R Z5197 u90 90),Z1381,Z1381⟩,⟨Z2308,(R (R Z5846 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3326,(R Z6676 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z646,(R Z4652 u114 114),(R Z7618 u104 104),Z646⟩,⟨(R Z1653 u80 80),(R Z5332 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2582,(R Z6062 u28 28),Z2582,Z2582⟩,⟨Z3569,Z6816,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4972,(R (R Z7823 u99 99) u104 104),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1860,(R (R Z5487 u63 63) u127 127),Z1860,Z1860⟩,⟨Z2772,Z6272,Z2772,Z2772⟩,⟨Z3780,Z6928,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4170 u84 84),(R (R Z7131 u28 28) u74 74),(R (R Z191 u76 76) u84 84)⟩,⟨(R u56 Z1191 56),(R Z5117 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2151,(R (R Z5701 u63 63) u127 127),Z2151,Z2151⟩,⟨Z3071,(R Z6546 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),Z4393,Z7367,(R u71 Z366 71)⟩,⟨Z1447,Z5227,Z1447,Z1447⟩,⟨Z2347,Z5947,Z2347,Z2347⟩,⟨Z3380,Z6727,Z3380,Z3380⟩⟩,⟨⟨(R Z703 u74 74),(R (R (R Z4692 u63 63) u114 114) u127 127),(R (R Z7673 u85 85) u104 104),(R Z703 u74 74)⟩,⟨(R u65 Z1703 65),(R Z5363 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,(R (R Z6124 u74 74) u85 85),Z2648,Z2648⟩,⟨Z3616,(R Z6846 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z967 u84 84),Z5010,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1903,Z5517,Z1903,Z1903⟩,⟨(R u56 Z2826 56),Z6372,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3833,(R Z6993 u28 28),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,Z7010,(R u1 Z5 1)⟩,⟨Z974,Z5019,Z974,Z974⟩,⟨Z1919,(R (R Z5531 u63 63) u127 127),Z1919,Z1919⟩,⟨Z2864,Z6390,Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7145 u74 74) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R Z5123 u84 84),Z1203,Z1203⟩,⟨(R Z2162 u46 46),(R Z5711 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3106,(R (R Z6552 u28 28) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z424 65),Z4414,Z7495,(R u65 Z424 65)⟩,⟨(R Z1472 u30 30),Z5236,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2386 126),(R Z5960 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,(R (R Z6736 u74 74) u85 85),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4716,(R Z7691 u28 28),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1724,(R Z5375 u90 90),Z1724,Z1724⟩,⟨(R Z2663 u99 99),(R Z6136 u74 74),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3633,(R Z6858 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3947,(R (R Z7046 u74 74) u99 99),(R u65 Z24 65)⟩,⟨Z1076,(R (R Z5053 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1957,Z5577,Z1957,Z1957⟩,⟨(R u57 Z2938 57),Z6426,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z290,(R Z4230 u114 114),Z7174,Z290⟩,⟨(R u121 Z1276 121),(R Z5149 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2238 107),(R (R Z5749 u63 63) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6584 u104 104),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4528,Z7520,(R Z540 u76 76)⟩,⟨Z1574,Z5270,Z1574,Z1574⟩,⟨(R u107 Z2438 107),Z5996,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3498,(R Z6754 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z4916 u84 84),(R (R Z7748 u28 28) u99 99),(R u16 (R u12 Z770 12) 16)⟩,⟨(R Z1763 u114 114),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2681,Z6182,Z2681,Z2681⟩,⟨Z3679,(R Z6884 u74 74),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,(R Z7084 u74 74),(R u1 Z40 1)⟩,⟨Z1121,(R (R Z5075 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z5634,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),(R Z6472 u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4276 u90 90),(R Z7243 u104 104),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R (R Z5179 u84 84) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2270 107),(R Z5826 u114 114),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3302 126),(R Z6646 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z621,(R (R Z4588 u63 63) u127 127),(R (R Z7590 u28 28) u99 99),Z621⟩,⟨(R Z1605 u127 127),Z5308,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2515 57),Z6028,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3531,(R Z6799 u99 99),Z3531,Z3531⟩⟩,⟨⟨Z864,(R Z4947 u90 90),Z7783,Z864⟩,⟨Z1828,(R Z5458 u114 114),Z1828,Z1828⟩,⟨Z2735,Z6240,Z2735,Z2735⟩,⟨Z3741,Z6901,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4124 u84 84),(R (R Z7102 u74 74) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5098 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5666 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6518,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4343,(R Z7322 u28 28),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1390,(R Z5203 u90 90),Z1390,Z1390⟩,⟨(R Z2320 u46 46),(R (R (R Z5856 u63 63) u114 114) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3341,(R Z6686 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z652,Z4667,Z7628,Z652⟩,⟨(R Z1658 u80 80),(R Z5342 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2619,(R Z6082 u104 104),Z2619,Z2619⟩,⟨Z3589,Z6830,Z3589,Z3589⟩⟩,⟨⟨Z932,Z4983,Z932,Z932⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5494 u114 114),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6292,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3789,Z6957,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,Z7023,(R u1 Z12 1)⟩,⟨Z982,Z5034,Z982,Z982⟩,⟨Z1923,Z5544,Z1923,Z1923⟩,⟨(R (R Z2875 u120 120) u127 127),Z6400,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4192 u90 90),(R (R Z7152 u74 74) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5128 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2186 u74 74),(R Z5732 u114 114),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3119,(R Z6558 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4467 u63 63) u127 127),(R Z7501 u85 85),(R u65 Z431 65)⟩,⟨Z1496,(R Z5241 u114 114),Z1496,Z1496⟩,⟨(R u126 Z2393 126),Z5974,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R Z6740 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4731 u63 63) u127 127),(R Z7696 u28 28),(R u7 Z720 7)⟩,⟨Z1735,(R Z5380 u90 90),Z1735,Z1735⟩,⟨(R u56 Z2667 56),(R Z6148 u74 74),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3645,(R (R Z6864 u99 99) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4056,(R Z7051 u74 74),(R u65 Z28 65)⟩,⟨Z1083,(R Z5059 u84 84),Z1083,Z1083⟩,⟨(R Z1974 u104 104),(R (R Z5586 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2942 57),Z6434,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z294,Z4245,Z7204,Z294⟩,⟨(R Z1282 u90 90),(R Z5153 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2242,Z5772,Z2242,Z2242⟩,⟨(R u126 Z3199 126),(R Z6604 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4548,(R Z7529 u28 28),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1580,(R (R Z5276 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u16 Z2461 16),(R Z6004 u99 99),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3505,(R Z6759 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z4921 u90 90),(R (R Z7754 u28 28) u104 104),(R u16 (R u12 Z777 12) 16)⟩,⟨(R Z1789 u43 43),Z5420,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2685 56),(R Z6194 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3696,(R (R Z6889 u74 74) u85 85),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,(R (R Z7088 u74 74) u99 99),(R u1 Z44 1)⟩,⟨(R Z1126 u85 85),(R (R Z5081 u84 84) u90 90),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u71 Z2023 71),(R Z5641 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),(R Z6492 u85 85),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4290 u90 90) u114 114),(R Z7253 u28 28),(R u71 Z324 71)⟩,⟨Z1372,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1372,Z1372⟩,⟨(R u107 Z2276 107),Z5833,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3317,(R Z6654 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z628,(R Z4628 u114 114),(R Z7594 u28 28),Z628⟩,⟨Z1633,(R Z5316 u90 90),Z1633,Z1633⟩,⟨(R u121 Z2548 121),Z6040,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,Z6804,Z3546,Z3546⟩⟩,⟨⟨Z882,Z4955,(R Z7799 u99 99),Z882⟩,⟨Z1833,Z5466,Z1833,Z1833⟩,⟨Z2746,(R Z6248 u85 85),Z2746,Z2746⟩,⟨Z3759,Z6919,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R Z4147 u84 84),(R (R Z7118 u28 28) u74 74),Z141⟩,⟨(R u71 Z1165 71),(R Z5105 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5686 u63 63) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3033 57),(R Z6534 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4356,(R (R Z7338 u85 85) u104 104),(R u7 Z340 7)⟩,⟨Z1427,Z5208,Z1427,Z1427⟩,⟨Z2334,(R (R Z5865 u63 63) u127 127),Z2334,Z2334⟩,⟨Z3357,Z6712,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4672 u63 63) u127 127),(R Z7639 u85 85),(R u16 Z663 16)⟩,⟨(R u1 Z1668 1),(R Z5348 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2630,(R Z6102 u74 74),Z2630,Z2630⟩,⟨Z3595,Z6837,Z3595,Z3595⟩⟩,⟨⟨Z942,(R (R Z4990 u63 63) u127 127),Z942,Z942⟩,⟨Z1888,(R (R Z5505 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u62 Z2790 62),Z6359,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3806,(R (R Z6972 u28 28) u85 85),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R Z7037 u74 74),(R u1 Z16 1)⟩,⟨(R Z992 u28 28),(R (R Z5041 u63 63) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1931,Z5559,Z1931,Z1931⟩,⟨(R u56 Z2884 56),Z6408,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z267,Z4211,(R Z7160 u74 74),Z267⟩,⟨Z1235,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1235,Z1235⟩,⟨(R u107 Z2219 107),(R Z5738 u114 114),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3124,(R Z6563 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u12 Z453 12),(R Z4491 u114 114),(R Z7510 u85 85),(R u12 Z453 12)⟩,⟨(R u126 Z1530 126),Z5248,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2423 u43 43),(R Z5982 u85 85),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3447,(R Z6744 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R Z4906 u84 84),(R Z7718 u104 104),(R u71 Z742 71)⟩,⟨Z1749,(R (R Z5397 u90 90) u114 114),Z1749,Z1749⟩,⟨(R u56 Z2671 56),(R Z6155 u74 74),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3653,(R Z6868 u99 99),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4064,(R (R Z7058 u28 28) u74 74),(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),(R Z5065 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5602 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R Z6450 u85 85),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z298,(R Z4256 u90 90),(R Z7217 u28 28),Z298⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5166 u84 84) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2256,(R Z5777 u114 114),Z2256,Z2256⟩,⟨(R u126 Z3203 126),Z6620,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),Z4563,(R (R Z7568 u28 28) u85 85),(R u16 (R u12 Z559 12) 16)⟩,⟨Z1585,(R Z5292 u114 114),Z1585,Z1585⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6012 u104 104),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3515,Z6765,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z817 1),Z4935,(R (R Z7761 u28 28) u104 104),(R u1 Z817 1)⟩,⟨Z1819,Z5427,Z1819,Z1819⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6204,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3712,(R Z6893 u74 74),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4105,(R Z7093 u74 74),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R Z5088 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),Z5648,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2962 121),Z6500,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7267 u104 104),(R u71 Z328 71)⟩,⟨Z1377,(R Z5193 u90 90),Z1377,Z1377⟩,⟨Z2285,(R Z5839 u114 114),Z2285,Z2285⟩,⟨Z3321,Z6670,Z3321,Z3321⟩⟩,⟨⟨Z635,(R (R Z4647 u63 63) u127 127),Z7606,Z635⟩,⟨Z1641,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1641,Z1641⟩,⟨Z2572,(R Z6056 u85 85),Z2572,Z2572⟩,⟨Z3564,Z6812,Z3564,Z3564⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4968,(R Z7810 u104 104),(R (R Z911 u84 84) u90 90)⟩,⟨Z1844,Z5471,Z1844,Z1844⟩,⟨(R Z2769 u85 85),Z6260,(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z3775,(R Z6925 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4162 u84 84),(R Z7124 u74 74),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1177 u85 85),(R Z5113 u84 84),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u121 Z2128 121),(R Z5696 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6542 u28 28) u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4382,(R Z7358 u28 28),(R u7 Z344 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5216 u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2344,Z5918,Z2344,Z2344⟩,⟨Z3375,Z6722,Z3375,Z3375⟩⟩,⟨⟨(R (R Z700 u74 74) u80 80),(R Z4686 u114 114),(R Z7654 u85 85),(R (R Z700 u74 74) u80 80)⟩,⟨(R u65 Z1692 65),(R Z5353 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,(R Z6116 u74 74),Z2643,Z2643⟩,⟨Z3610,(R (R Z6843 u28 28) u104 104),Z3610,Z3610⟩⟩,⟨⟨Z961,(R Z5006 u114 114),Z961,Z961⟩,⟨Z1897,Z5513,Z1897,Z1897⟩,⟨(R u126 Z2818 126),Z6366,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3828,Z6986,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R Z7042 u74 74),(R u65 Z20 65)⟩,⟨Z1044,(R (R (R Z5046 u63 63) u114 114) u127 127),Z1044,Z1044⟩,⟨(R Z1948 u46 46),(R (R Z5571 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2897 56),Z6418,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z285,Z4223,(R (R Z7164 u74 74) u104 104),Z285⟩,⟨(R u57 Z1248 57),(R (R Z5142 u84 84) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2228 107),Z5743,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6574 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4515,(R Z7515 u99 99),(R Z519 u43 43)⟩,⟨(R u126 Z1542 126),(R Z5262 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2428 107),(R Z5990 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3469,Z6748,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),(R Z4911 u84 84),(R (R Z7734 u28 28) u99 99),(R u71 Z749 71)⟩,⟨(R Z1759 u114 114),(R (R Z5404 u90 90) u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u56 Z2677 56),(R Z6168 u74 74),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3671,Z6873,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4076,(R (R Z7063 u74 74) u104 104),(R u1 Z36 1)⟩,⟨Z1114,(R Z5069 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R (R Z5616 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),(R Z6460 u85 85),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4267 u90 90),(R Z7238 u28 28),(R u7 Z315 7)⟩,⟨Z1358,(R (R Z5172 u84 84) u114 114),Z1358,Z1358⟩,⟨(R u12 Z2260 12),(R (R Z5788 u63 63) u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3207 126),(R (R Z6634 u99 99) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,Z4584,Z7584,Z609⟩,⟨(R Z1601 u127 127),(R Z5299 u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2506 u80 80) u104 104),Z6020,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3522,(R Z6794 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z847 65),(R Z4941 u90 90),(R Z7768 u28 28),(R u65 Z847 65)⟩,⟨Z1823,(R (R Z5442 u63 63) u127 127),Z1823,Z1823⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6216 u104 104),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3735,(R Z6897 u74 74),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,Z4116,(R Z7098 u74 74),Z88⟩,⟨(R u7 Z1141 7),(R Z5094 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z5656,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6508 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4328,(R Z7285 u104 104),(R u71 Z332 71)⟩,⟨Z1384,(R Z5198 u90 90),Z1384,Z1384⟩,⟨Z2310,(R (R Z5849 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3328,(R Z6680 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z647,Z4654,Z7619,Z647⟩,⟨Z1654,(R Z5335 u90 90),Z1654,Z1654⟩,⟨Z2584,Z6066,Z2584,Z2584⟩,⟨Z3570,(R Z6820 u85 85),Z3570,Z3570⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4975,(R (R Z7825 u99 99) u104 104),(R (R Z915 u90 90) u114 114)⟩,⟨Z1864,(R Z5488 u114 114),Z1864,Z1864⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6276 u104 104),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3782,Z6948,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4172 u84 84),(R (R (R Z7132 u28 28) u74 74) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1193,(R Z5119 u84 84),Z1193,Z1193⟩,⟨(R Z2157 u46 46),Z5703,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3092 u64 64),(R Z6547 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4396,(R Z7377 u99 99),(R (R Z386 u80 80) u104 104)⟩,⟨Z1461,(R Z5229 u114 114),Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z5956,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,(R Z6731 u74 74),Z3382,Z3382⟩⟩,⟨⟨(R (R Z704 u74 74) u80 80),Z4696,(R Z7674 u85 85),(R (R Z704 u74 74) u80 80)⟩,⟨(R u65 Z1704 65),(R (R Z5367 u90 90) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z6126 u74 74),Z2652,Z2652⟩,⟨Z3617,(R Z6847 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5011 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1905,Z5519,Z1905,Z1905⟩,⟨(R u56 Z2828 56),(R Z6374 u99 99),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3840,(R Z6995 u28 28),Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,Z7012,(R u1 Z6 1)⟩,⟨Z976,(R (R Z5020 u63 63) u127 127),Z976,Z976⟩,⟨Z1920,(R Z5536 u114 114),Z1920,Z1920⟩,⟨(R (R Z2872 u120 120) u127 127),Z6392,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7146 u74 74),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,(R Z5125 u84 84),Z1210,Z1210⟩,⟨Z2173,Z5712,Z2173,Z2173⟩,⟨Z3115,(R Z6554 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z427 65),Z4416,(R Z7496 u104 104),(R u65 Z427 65)⟩,⟨Z1479,Z5237,Z1479,Z1479⟩,⟨(R u126 Z2388 126),Z5962,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,(R Z6737 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4719 u63 63) u127 127),(R (R Z7692 u28 28) u104 104),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1726,(R (R Z5376 u90 90) u114 114),Z1726,Z1726⟩,⟨(R Z2664 u99 99),(R Z6139 u74 74),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3635,Z6859,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4052 u84 84),(R Z7047 u74 74),(R u65 Z25 65)⟩,⟨Z1077,(R (R Z5056 u63 63) u127 127),Z1077,Z1077⟩,⟨(R Z1971 u104 104),(R (R Z5580 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2939 57),Z6428,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z291,(R Z4231 u114 114),(R Z7176 u85 85),Z291⟩,⟨(R u121 Z1277 121),(R Z5150 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R (R Z5752 u63 63) u127 127),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3195 126),Z6586,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z4532 u114 114),(R Z7525 u28 28),(R u16 (R u12 Z547 12) 16)⟩,⟨(R Z1577 u63 63),(R Z5271 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u107 Z2440 107),Z5998,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3500,Z6756,Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z4917 u84 84),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u16 (R u12 Z771 12) 16)⟩,⟨(R Z1764 u114 114),(R Z5413 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2682,Z6184,Z2682,Z2682⟩,⟨Z3689,(R Z6885 u74 74),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,(R (R Z7085 u28 28) u74 74),(R u1 Z41 1)⟩,⟨(R Z1123 u85 85),(R (R Z5077 u84 84) u90 90),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u7 Z1997 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R (R Z6476 u85 85) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4283 u90 90),Z7244,(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),(R (R Z5181 u84 84) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2271 107),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3303 126),(R Z6648 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z623,Z4623,(R Z7591 u28 28),Z623⟩,⟨Z1606,(R (R Z5309 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z6030 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3533,Z6800,Z3533,Z3533⟩⟩,⟨⟨Z875,(R Z4948 u90 90),Z7784,Z875⟩,⟨Z1829,Z5459,Z1829,Z1829⟩,⟨Z2740,Z6244,Z2740,Z2740⟩,⟨Z3750,Z6906,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4126 u84 84) u90 90),(R Z7103 u74 74),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z5670,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6524,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),Z4344,Z7326,(R u7 Z337 7)⟩,⟨Z1391,(R Z5204 u90 90),Z1391,Z1391⟩,⟨Z2323,(R Z5858 u114 114),Z2323,Z2323⟩,⟨Z3351,(R Z6688 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z653 16),Z4668,Z7629,(R u16 Z653 16)⟩,⟨Z1659,(R Z5345 u90 90),Z1659,Z1659⟩,⟨Z2620,Z6092,Z2620,Z2620⟩,⟨Z3591,(R Z6832 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z938,(R Z4985 u114 114),Z938,Z938⟩,⟨Z1871,(R Z5495 u114 114),Z1871,Z1871⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6350,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3801,(R Z6961 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,Z7024,(R u1 Z13 1)⟩,⟨Z983,(R Z5036 u114 114),Z983,Z983⟩,⟨Z1924,(R Z5545 u114 114),Z1924,Z1924⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6402 u85 85),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z247,Z4196,(R (R (R Z7153 u74 74) u99 99) u104 104),Z247⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5132 u84 84) u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2187 u74 74),Z5733,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3120,(R Z6559 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R Z436 u74 74),Z4474,(R (R Z7502 u28 28) u85 85),(R Z436 u74 74)⟩,⟨(R Z1497 u85 85),Z5242,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u126 Z2394 126),Z5976,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,(R (R Z6741 u74 74) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4732 u63 63) u127 127),Z7699,(R u7 Z722 7)⟩,⟨Z1739,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1739,Z1739⟩,⟨Z2668,(R (R Z6150 u74 74) u104 104),Z2668,Z2668⟩,⟨Z3647,(R Z6865 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4058 u90 90),(R Z7054 u74 74),(R u65 Z29 65)⟩,⟨Z1086,(R Z5060 u84 84),Z1086,Z1086⟩,⟨Z1975,Z5596,Z1975,Z1975⟩,⟨(R u57 Z2943 57),Z6440,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z295,Z4246,(R Z7205 u28 28),Z295⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5155 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2253,(R (R Z5773 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3200 126),(R Z6610 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R (R Z4551 u63 63) u127 127),Z7533,(R u16 (R u12 Z553 12) 16)⟩,⟨Z1581,Z5288,Z1581,Z1581⟩,⟨(R u16 Z2463 16),Z6006,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3506,Z6760,Z3506,Z3506⟩⟩,⟨⟨(R u16 Z782 16),Z4927,(R Z7757 u28 28),(R u16 Z782 16)⟩,⟨(R Z1790 u43 43),Z5423,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2686,(R Z6195 u28 28),Z2686,Z2686⟩,⟨Z3707,(R Z6890 u74 74),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R Z7089 u74 74),(R u1 Z45 1)⟩,⟨(R Z1127 u85 85),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R (R Z5642 u63 63) u114 114) u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2959 121),(R Z6494 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4291 u90 90) u114 114),(R Z7255 u28 28),(R u71 Z325 71)⟩,⟨Z1373,(R Z5188 u84 84),Z1373,Z1373⟩,⟨Z2279,(R (R Z5834 u63 63) u127 127),Z2279,Z2279⟩,⟨Z3318,(R Z6656 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z629,Z4636,(R Z7595 u28 28),Z629⟩,⟨Z1634,(R Z5317 u90 90),Z1634,Z1634⟩,⟨(R u121 Z2550 121),Z6046,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,Z6807,Z3547,Z3547⟩⟩,⟨⟨Z884,(R Z4960 u114 114),(R Z7801 u99 99),Z884⟩,⟨Z1834,(R Z5467 u114 114),Z1834,Z1834⟩,⟨Z2757,Z6252,Z2757,Z2757⟩,⟨Z3760,(R Z6920 u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4149 u84 84),(R Z7120 u74 74),(R u12 Z158 12)⟩,⟨(R u71 Z1172 71),(R Z5107 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5687 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3046 121),(R Z6536 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4364,Z7347,(R u7 Z341 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5211,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2336,(R (R Z5868 u63 63) u127 127),Z2336,Z2336⟩,⟨Z3359,(R Z6713 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4674 u114 114),(R Z7641 u85 85),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5350 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6104 u74 74),Z2632,Z2632⟩,⟨Z3596,(R Z6840 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z943,Z5000,Z943,Z943⟩,⟨Z1893,(R (R Z5508 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u62 Z2792 62),Z6360,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3823,(R Z6976 u85 85),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R Z7039 u74 74),(R u1 Z17 1)⟩,⟨(R Z994 u28 28),(R Z5042 u114 114),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1937,Z5561,Z1937,Z1937⟩,⟨(R u56 Z2885 56),(R Z6410 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z268,Z4212,(R Z7161 u74 74),Z268⟩,⟨(R u57 Z1239 57),(R Z5138 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2221 107),(R Z5739 u114 114),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6568 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u12 Z456 12),Z4496,(R Z7512 u28 28),(R u12 Z456 12)⟩,⟨(R u126 Z1535 126),Z5251,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2425 u63 63),(R Z5984 u85 85),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3454,(R Z6745 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z745 71),(R Z4907 u84 84),Z7719,(R u71 Z745 71)⟩,⟨Z1751,(R Z5399 u90 90),Z1751,Z1751⟩,⟨(R u56 Z2672 56),(R Z6160 u74 74),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3663,(R Z6869 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4066,(R Z7060 u74 74),(R u65 Z33 65)⟩,⟨(R Z1100 u30 30),(R Z5066 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1984 7),Z5603,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z6452 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4258 u90 90),Z7221,(R u7 Z304 7)⟩,⟨Z1341,(R Z5168 u84 84),Z1341,Z1341⟩,⟨(R u12 Z2257 12),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z3204 126),Z6626,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z561 12),Z4564,(R Z7572 u85 85),(R u12 Z561 12)⟩,⟨Z1590,Z5294,Z1590,Z1590⟩,⟨(R Z2503 u80 80),Z6014,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3517,(R Z6772 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4936 u63 63) u127 127),(R Z7764 u28 28),(R u1 Z823 1)⟩,⟨Z1820,(R (R Z5430 u63 63) u127 127),Z1820,Z1820⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6208 u99 99),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3713,(R (R Z6894 u74 74) u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4106,(R Z7094 u74 74),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z5089 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),(R (R Z5649 u63 63) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2963 121),Z6502,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7270,(R u71 Z329 71)⟩,⟨Z1378,(R Z5194 u90 90),Z1378,Z1378⟩,⟨(R Z2294 u76 76),(R Z5841 u114 114),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3322,Z6672,Z3322,Z3322⟩⟩,⟨⟨Z641,(R (R Z4648 u63 63) u127 127),(R Z7612 u99 99),Z641⟩,⟨Z1643,(R Z5327 u90 90),Z1643,Z1643⟩,⟨Z2579,Z6058,Z2579,Z2579⟩,⟨Z3566,(R Z6813 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4969,(R (R Z7818 u99 99) u104 104),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1858,(R (R Z5472 u63 63) u127 127),Z1858,Z1858⟩,⟨(R Z2770 u85 85),Z6264,(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z3776,Z6926,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4166 u84 84) u114 114),(R Z7126 u74 74),(R Z189 u76 76)⟩,⟨Z1182,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1182,Z1182⟩,⟨Z2136,(R (R (R Z5697 u63 63) u114 114) u127 127),Z2136,Z2136⟩,⟨(R u121 Z3059 121),(R (R Z6543 u28 28) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4391,(R Z7360 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5221 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2345,(R Z5926 u99 99),Z2345,Z2345⟩,⟨Z3376,(R Z6724 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R (R Z701 u74 74) u80 80),(R Z4688 u114 114),(R Z7661 u85 85),(R (R Z701 u74 74) u80 80)⟩,⟨(R u65 Z1694 65),(R Z5356 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,(R Z6118 u74 74),Z2644,Z2644⟩,⟨Z3613,(R Z6844 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z964 u84 84),Z5007,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1900,(R Z5515 u114 114),Z1900,Z1900⟩,⟨(R (R Z2821 u114 114) u120 120),Z6368,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,⟨Z3829,Z6988,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R (R Z7043 u28 28) u74 74),(R u65 Z21 65)⟩,⟨Z1046,Z5047,Z1046,Z1046⟩,⟨(R Z1949 u46 46),(R Z5573 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6420,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z287,Z4224,(R (R Z7165 u74 74) u104 104),Z287⟩,⟨(R u57 Z1253 57),(R Z5143 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2234 107),Z5745,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6576 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4516,Z7516,(R u107 Z532 107)⟩,⟨(R u126 Z1546 126),Z5263,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2429,(R Z5991 u28 28),Z2429,Z2429⟩,⟨Z3472,Z6750,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R Z4913 u84 84),(R (R Z7741 u28 28) u99 99),(R u71 Z751 71)⟩,⟨Z1760,(R (R Z5406 u90 90) u114 114),Z1760,Z1760⟩,⟨(R u56 Z2678 56),Z6172,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3674,(R Z6874 u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4079,(R Z7064 u74 74),(R u1 Z37 1)⟩,⟨Z1115,(R Z5071 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1992 7),Z5625,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),(R Z6464 u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4271 u90 90),Z7240,(R u7 Z316 7)⟩,⟨Z1359,(R Z5173 u84 84),Z1359,Z1359⟩,⟨(R u12 Z2261 12),(R Z5817 u114 114),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3208 126),(R (R Z6636 u99 99) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z615,(R (R Z4585 u63 63) u127 127),Z7586,Z615⟩,⟨(R Z1602 u127 127),(R Z5301 u114 114),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2507,Z6022,Z2507,Z2507⟩,⟨Z3524,Z6795,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R Z4942 u90 90),Z7770,(R u65 Z851 65)⟩,⟨Z1824,Z5450,Z1824,Z1824⟩,⟨Z2719,Z6224,Z2719,Z2719⟩,⟨Z3737,(R Z6898 u74 74),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4119 u63 63) u127 127),(R Z7099 u74 74),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5095 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),(R Z5657 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6512,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4330,Z7309,(R u71 Z333 71)⟩,⟨Z1386,(R Z5200 u90 90),Z1386,Z1386⟩,⟨Z2313,(R (R Z5852 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3333,(R Z6682 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z649,Z4659,Z7620,Z649⟩,⟨(R Z1655 u80 80),(R (R (R Z5339 u63 63) u90 90) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2585,Z6068,Z2585,Z2585⟩,⟨Z3572,(R (R Z6822 u85 85) u99 99),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4977,(R Z7834 u104 104),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5490,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u62 Z2777 62),Z6280,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3783,(R Z6949 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z194,(R Z4175 u84 84),(R (R Z7135 u28 28) u74 74),Z194⟩,⟨(R u56 Z1195 56),(R Z5120 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2159 u46 46),(R (R Z5704 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6548 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z387,(R Z4400 u114 114),(R Z7383 u104 104),Z387⟩,⟨Z1464,Z5231,Z1464,Z1464⟩,⟨(R u126 Z2380 126),(R Z5957 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,(R Z6732 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z705,Z4704,(R Z7688 u28 28),Z705⟩,⟨Z1712,(R Z5368 u90 90),Z1712,Z1712⟩,⟨Z2657,(R Z6128 u74 74),Z2657,Z2657⟩,⟨Z3619,(R Z6849 u99 99),Z3619,Z3619⟩⟩,⟨⟨Z969,(R Z5015 u114 114),Z969,Z969⟩,⟨Z1911,(R (R Z5520 u63 63) u127 127),Z1911,Z1911⟩,⟨(R u56 Z2829 56),Z6380,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3854,(R (R Z6996 u28 28) u104 104),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R Z7016 u99 99),(R u1 Z7 1)⟩,⟨Z977,Z5031,Z977,Z977⟩,⟨Z1921,Z5540,Z1921,Z1921⟩,⟨(R (R Z2873 u120 120) u127 127),Z6394,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z7147 u74 74) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1222,Z1222⟩,⟨Z2183,Z5715,Z2183,Z2183⟩,⟨Z3117,(R Z6555 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4419 u63 63) u127 127),Z7497,(R u65 Z428 65)⟩,⟨Z1485,Z5239,Z1485,Z1485⟩,⟨(R u126 Z2390 126),Z5964,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R (R Z6738 u28 28) u74 74),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4720 u63 63) u127 127),(R Z7693 u28 28),(R u7 Z716 7)⟩,⟨Z1729,(R Z5377 u90 90),Z1729,Z1729⟩,⟨(R Z2665 u99 99),(R Z6140 u74 74),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3642,Z6861,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4054,(R (R Z7048 u74 74) u104 104),(R u65 Z26 65)⟩,⟨Z1079,(R (R Z5057 u84 84) u90 90),Z1079,Z1079⟩,⟨(R Z1972 u104 104),Z5582,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2940 57),(R Z6430 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z292,Z4239,(R Z7178 u28 28),Z292⟩,⟨(R u121 Z1279 121),(R (R Z5151 u84 84) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R (R Z5767 u63 63) u127 127),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 Z3197 126),Z6592,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4539,(R (R Z7526 u28 28) u104 104),(R u12 Z548 12)⟩,⟨(R Z1578 u63 63),Z5273,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2451 u127 127),Z6000,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3501,(R Z6757 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u16 Z774 16),(R Z4919 u84 84),(R (R Z7750 u28 28) u99 99),(R u16 Z774 16)⟩,⟨(R Z1787 u43 43),(R (R (R Z5414 u63 63) u90 90) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2683 56),(R Z6188 u85 85),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3690,(R Z6887 u74 74),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4091,(R Z7086 u74 74),(R u1 Z42 1)⟩,⟨(R Z1124 u85 85),(R (R Z5078 u84 84) u90 90),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u71 Z2018 71),(R Z5638 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z6484 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4284 u90 90),(R Z7249 u28 28),(R u71 Z321 71)⟩,⟨Z1369,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z1369,Z1369⟩,⟨(R u107 Z2273 107),Z5828,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3306 126),(R Z6650 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z625,Z4624,(R (R Z7592 u28 28) u104 104),Z625⟩,⟨(R u16 Z1614 16),(R (R Z5312 u63 63) u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2544 121),(R Z6032 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,(R Z6801 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z877,(R Z4950 u90 90),Z7785,Z877⟩,⟨Z1830,Z5460,Z1830,Z1830⟩,⟨Z2741,(R Z6245 u85 85),Z2741,Z2741⟩,⟨Z3754,Z6911,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4136 u84 84),(R (R (R Z7108 u28 28) u74 74) u85 85),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5102 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R (R Z5671 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z6526,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4348 u114 114),(R (R Z7333 u28 28) u85 85),(R u7 Z338 7)⟩,⟨Z1392,(R Z5206 u90 90),Z1392,Z1392⟩,⟨Z2325,(R (R (R Z5859 u63 63) u114 114) u127 127),Z2325,Z2325⟩,⟨Z3352,Z6708,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4670 u63 63) u127 127),(R (R Z7633 u28 28) u85 85),(R u16 Z654 16)⟩,⟨(R u1 Z1663 1),(R (R Z5346 u90 90) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6098,Z2623,Z2623⟩,⟨Z3593,Z6833,Z3593,Z3593⟩⟩,⟨⟨Z940,Z4986,Z940,Z940⟩,⟨Z1879,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1879,Z1879⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6356 u85 85),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3803,Z6965,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,Z7025,(R u1 Z14 1)⟩,⟨Z986,Z5038,Z986,Z986⟩,⟨Z1925,Z5549,Z1925,Z1925⟩,⟨(R Z2877 u127 127),(R Z6404 u85 85),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z261,Z4200,(R (R Z7158 u74 74) u104 104),Z261⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5133 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2188 u74 74),Z5736,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3121,(R Z6560 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z446,Z4483,(R Z7506 u85 85),Z446⟩,⟨(R Z1498 u85 85),Z5245,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2401,Z5978,Z2401,Z2401⟩,⟨Z3443,(R Z6742 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R Z4904 u84 84),Z7706,(R u7 Z723 7)⟩,⟨Z1740,(R Z5395 u90 90),Z1740,Z1740⟩,⟨Z2669,(R (R Z6152 u74 74) u104 104),Z2669,Z2669⟩,⟨Z3649,(R Z6866 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4059 u90 90),(R Z7055 u74 74),(R u65 Z30 65)⟩,⟨Z1088,(R Z5062 u84 84),Z1088,Z1088⟩,⟨(R Z1976 u104 104),(R (R Z5597 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2944 57),Z6442,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z296,Z4248,Z7211,Z296⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2254,(R Z5774 u114 114),Z2254,Z2254⟩,⟨(R u126 Z3201 126),(R Z6611 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4559,Z7542,(R u12 Z555 12)⟩,⟨Z1582,Z5290,Z1582,Z1582⟩,⟨(R u16 Z2472 16),Z6008,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3509,Z6761,Z3509,Z3509⟩⟩,⟨⟨Z811,Z4929,(R (R Z7759 u28 28) u104 104),Z811⟩,⟨(R Z1791 u43 43),(R Z5425 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2700,(R Z6196 u28 28),Z2700,Z2700⟩,⟨Z3708,(R (R Z6891 u28 28) u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4098 u114 114),(R (R Z7090 u74 74) u104 104),(R u65 Z62 65)⟩,⟨Z1128,(R (R Z5086 u84 84) u90 90),Z1128,Z1128⟩,⟨Z2041,Z5643,Z2041,Z2041⟩,⟨(R u121 Z2960 121),(R Z6495 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4294 u90 90),Z7259,(R u71 Z326 71)⟩,⟨Z1374,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1374,Z1374⟩,⟨Z2280,(R (R Z5837 u63 63) u127 127),Z2280,Z2280⟩,⟨Z3319,Z6664,Z3319,Z3319⟩⟩,⟨⟨Z631,Z4642,(R Z7596 u28 28),Z631⟩,⟨Z1637,(R Z5320 u90 90),Z1637,Z1637⟩,⟨(R u121 Z2551 121),Z6048,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,(R Z6808 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z885,Z4961,Z7804,Z885⟩,⟨Z1836,Z5468,Z1836,Z1836⟩,⟨Z2766,(R Z6255 u28 28),Z2766,Z2766⟩,⟨Z3762,(R Z6922 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4150 u84 84),(R Z7122 u74 74),(R u12 Z161 12)⟩,⟨(R u71 Z1174 71),(R (R Z5109 u84 84) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5691,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6538 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4366 u63 63) u127 127),(R Z7356 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5212,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2339,(R (R Z5871 u63 63) u127 127),Z2339,Z2339⟩,⟨Z3372,Z6714,Z3372,Z3372⟩⟩,⟨⟨Z687,(R Z4676 u114 114),(R (R Z7646 u28 28) u85 85),Z687⟩,⟨(R u1 Z1674 1),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2635,(R Z6108 u74 74),Z2635,Z2635⟩,⟨Z3608,(R (R Z6841 u28 28) u99 99),Z3608,Z3608⟩⟩,⟨⟨Z954,(R (R Z5001 u63 63) u127 127),Z954,Z954⟩,⟨Z1894,Z5509,Z1894,Z1894⟩,⟨(R u126 Z2806 126),(R Z6362 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3824,(R Z6978 u85 85),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R Z7040 u74 74),(R u1 Z18 1)⟩,⟨(R Z996 u28 28),(R Z5043 u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1945 u46 46),Z5562,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2888 56),(R Z6412 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z269,Z4216,(R Z7162 u74 74),Z269⟩,⟨(R u57 Z1242 57),(R Z5140 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2222 107),(R Z5741 u114 114),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6570,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z459,Z4508,Z7513,Z459⟩,⟨(R u126 Z1536 126),(R (R Z5257 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2426 u43 43) u63 63),Z5986,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3456,(R Z6746 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),(R Z4908 u84 84),(R Z7725 u104 104),(R u71 Z746 71)⟩,⟨Z1753,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1753,Z1753⟩,⟨(R u56 Z2673 56),(R Z6162 u74 74),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3665,Z6870,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4068,(R (R Z7061 u74 74) u99 99),(R u65 Z34 65)⟩,⟨(R Z1101 u30 30),(R (R Z5067 u84 84) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5607 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2948 57),(R (R Z6455 u28 28) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4260 u90 90),Z7223,(R u7 Z311 7)⟩,⟨Z1352,(R Z5170 u84 84),Z1352,Z1352⟩,⟨(R u12 Z2258 12),(R (R Z5782 u63 63) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3205 126),Z6628,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),Z4570,(R Z7578 u28 28),(R u16 (R u12 Z564 12) 16)⟩,⟨Z1591,Z5296,Z1591,Z1591⟩,⟨(R (R Z2504 u80 80) u104 104),Z6016,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3519,Z6773,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R Z4937 u90 90),(R Z7765 u28 28),(R u65 Z840 65)⟩,⟨Z1821,Z5431,Z1821,Z1821⟩,⟨(R (R Z2716 u84 84) u114 114),Z6212,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3715,(R Z6895 u74 74),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R Z7096 u74 74),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z5091 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R (R Z5652 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u121 Z2964 121),Z6504,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R (R Z7273 u99 99) u104 104),(R u71 Z330 71)⟩,⟨Z1379,(R Z5195 u90 90),Z1379,Z1379⟩,⟨Z2295,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2295,Z2295⟩,⟨Z3324,(R Z6675 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z644,(R Z4651 u114 114),(R Z7614 u99 99),Z644⟩,⟨Z1650,(R Z5329 u90 90),Z1650,Z1650⟩,⟨Z2581,Z6060,Z2581,Z2581⟩,⟨Z3568,Z6814,Z3568,Z3568⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z4971,(R Z7820 u99 99),(R (R Z913 u84 84) u114 114)⟩,⟨Z1859,Z5484,Z1859,Z1859⟩,⟨(R Z2771 u85 85),(R Z6268 u99 99),(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z3778,(R Z6927 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4168 u84 84) u114 114),(R (R (R Z7130 u28 28) u74 74) u99 99),(R Z190 u84 84)⟩,⟨(R u56 Z1189 56),(R Z5116 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2145,Z5700,Z2145,Z2145⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6544 u28 28) u99 99),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4392,Z7364,(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5222,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2346,Z5930,Z2346,Z2346⟩,⟨Z3378,Z6725,Z3378,Z3378⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z4691 u63 63) u114 114) u127 127),(R (R Z7667 u85 85) u99 99),(R Z702 u80 80)⟩,⟨(R u65 Z1695 65),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,(R Z6120 u74 74),Z2646,Z2646⟩,⟨Z3615,(R Z6845 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z966 u84 84),Z5008,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1902,Z5516,Z1902,Z1902⟩,⟨Z2825,Z6370,Z2825,Z2825⟩,⟨Z3830,Z6990,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7044 u74 74),(R u65 Z22 65)⟩,⟨Z1047,(R (R Z5050 u63 63) u127 127),Z1047,Z1047⟩,⟨(R Z1950 u46 46),(R Z5575 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6422 u99 99),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z288,Z4227,(R Z7167 u74 74),Z288⟩,⟨(R u57 Z1254 57),(R Z5146 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R (R Z5746 u63 63) u127 127),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6580,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4523,(R Z7517 u104 104),(R u107 Z535 107)⟩,⟨Z1553,Z5264,Z1553,Z1553⟩,⟨Z2431,(R Z5992 u28 28),Z2431,Z2431⟩,⟨Z3489,Z6751,Z3489,Z3489⟩⟩,⟨⟨(R Z754 u80 80),(R Z4914 u84 84),(R (R Z7743 u28 28) u104 104),(R Z754 u80 80)⟩,⟨(R Z1761 u114 114),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2679 56),Z6178,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3675,(R Z6876 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4080,(R Z7082 u74 74),(R u1 Z38 1)⟩,⟨Z1118,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R (R Z5631 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R (R Z6468 u85 85) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4274 u90 90),(R Z7241 u99 99),(R u7 Z317 7)⟩,⟨Z1361,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1361,Z1361⟩,⟨(R u12 Z2262 12),Z5819,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3209 126),(R Z6640 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z618,(R (R Z4586 u63 63) u127 127),(R Z7588 u28 28),Z618⟩,⟨(R Z1603 u127 127),(R (R (R Z5302 u63 63) u114 114) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2509 57),Z6024,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,(R Z6796 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z853 65),(R Z4944 u90 90),(R Z7776 u99 99),(R u65 Z853 65)⟩,⟨Z1825,(R (R Z5453 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2723,Z6226,Z2723,Z2723⟩,⟨Z3738,(R Z6899 u74 74),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4120 u63 63) u127 127),(R (R Z7100 u74 74) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5096 u84 84) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),Z5661,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6514 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z334,Z4332,(R Z7310 u28 28),Z334⟩,⟨Z1388,(R Z5201 u90 90),Z1388,Z1388⟩,⟨(R Z2316 u46 46),(R Z5853 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3335,(R Z6683 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z650,Z4660,(R Z7623 u104 104),Z650⟩,⟨(R Z1656 u80 80),(R Z5340 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2586,(R Z6076 u99 99),Z2586,Z2586⟩,⟨Z3574,(R Z6823 u85 85),Z3574,Z3574⟩⟩,⟨⟨Z917,(R (R Z4978 u63 63) u127 127),(R Z7835 u104 104),Z917⟩,⟨(R (R Z1867 u99 99) u104 104),Z5492,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u62 Z2780 62),Z6284,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3784,Z6953,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4176 u84 84),(R Z7139 u74 74),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1197 56),(R (R Z5121 u84 84) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2160,(R (R Z5707 u63 63) u127 127),Z2160,Z2160⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6550 u28 28) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4404,Z7490,(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),Z5233,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2382 126),(R Z5958 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,(R Z6734 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4707 u63 63) u127 127),(R Z7689 u28 28),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1718,(R Z5371 u90 90),Z1718,Z1718⟩,⟨(R Z2660 u99 99),(R (R Z6130 u28 28) u74 74),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3620,Z6850,Z3620,Z3620⟩⟩,⟨⟨Z971,Z5016,Z971,Z971⟩,⟨Z1914,Z5521,Z1914,Z1914⟩,⟨(R Z2851 u63 63),(R Z6382 u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3858,(R Z6999 u28 28),Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37853 ok37853)
