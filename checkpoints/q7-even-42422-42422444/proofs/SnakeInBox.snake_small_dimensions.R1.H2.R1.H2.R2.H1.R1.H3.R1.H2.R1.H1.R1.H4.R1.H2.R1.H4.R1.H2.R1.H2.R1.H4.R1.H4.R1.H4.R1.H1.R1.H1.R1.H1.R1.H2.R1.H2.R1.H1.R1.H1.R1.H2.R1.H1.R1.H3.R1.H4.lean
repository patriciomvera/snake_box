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
private def s17330 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053947873035321408) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 7453340374375221149722) (lf 1433647) (lf 1433647)) (lf 15772442819) (lf 1138728)) (node (node (lf 221195) (lf 7010429355525432049672) (lf 221195) (lf 221195)) (lf 16644513974) (lf 7449927759) (lf 136348770959460)) (node (node (lf 117108525670547) (lf 8781559980984648679432) (lf 117108525670547) (lf 117108525670547)) (lf 57729259970569) (lf 3293453) (lf 100059182432296)) (node (node (lf 794689) (lf 6494001592850987663380) (lf 794689) (lf 794689)) (lf 119311307530389) (lf 3391829) (lf 11543543852))) (node (node (node (lf 1204359) (lf 136353133035596) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 7453277329477995986980) (lf 1450033) (lf 1450033)) (lf 128108608643239) (lf 116557561364532)) (node (node (lf 253969) (lf 8191029983444245594120) (lf 253969) (lf 253969)) (lf 11732417495893935505438) (lf 811059) (lf 7822194192156302082076)) (node (node (lf 729111) (lf 5682272791614206427148) (lf 729111) (lf 729111)) (lf 129207314784459) (lf 3490077) (lf 1116998268757737512)) (node (node (lf 88255274378863047984037892) (lf 7969849205141493235732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 135254830104726) (lf 3441009) (lf 13690830900))) (node (node (node (lf 4630618117) (lf 16643981412) (lf 4630618117) (lf 4630618117)) (node (lf 3959873587) (lf 7453340380972290916390) (lf 3959873587) (lf 3959873587)) (lf 7047258185) (lf 981886982677020730)) (node (node (lf 1695919) (lf 747672307753074696) (lf 1695919) (lf 1695919)) (lf 13624713411) (lf 16712130791) (lf 864776897073512476)) (node (node (lf 8043492070650799079562) (lf 7453277316283856453644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 6375989319) (lf 3522861) (lf 1035947767908483112)) (node (node (lf 1035927981061849222) (lf 6494001593950499291158) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 136904298930389) (lf 3441021) (lf 116560447045686))) (node (node (node (lf 319495) (lf 5682227753418909384712) (lf 319495) (lf 319495)) (node (lf 105015777091735) (lf 1044936280431722544) (lf 105015777091735) (lf 105015777091735)) (lf 131407411962059) (lf 1117004867103031372)) (node (node (lf 1812111379) (lf 8560081958509419560968) (lf 1812111379) (lf 1812111379)) (lf 954873085387358340) (lf 1007707) (lf 10469802012)) (node (node (lf 4228112411) (lf 675621312663830548) (lf 4228112411) (lf 4228112411)) (lf 6107603027) (lf 3211583) (lf 1008900880973856812)) (node (node (lf 90068884478223274941366282) (lf 8191264178321450680342) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1576312102422429726) (lf 85771235917852) (lf 123157785346106)))) (node (node (node (node (lf 155659) (lf 116561655005256) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 8191264180520473935898) (lf 3154468903) (lf 3154468903)) (lf 57731139018789) (lf 837764098019508268)) (node (node (lf 1269899) (lf 7969660047360073564168) (lf 1269899) (lf 1269899)) (lf 11585104751532957909018) (lf 7315726385) (lf 1117021359777448042)) (node (node (lf 116558702747794) (lf 6124985642184786214924) (lf 116558702747794) (lf 116558702747794)) (lf 13490495625) (lf 3260687) (lf 6711312424)) (node (node (lf 2885984291) (lf 101165002211348) (lf 2885984291) (lf 2885984291)) (lf 972894631594852500) (lf 3178841) (lf 864793387331960884))) (node (node (node (lf 1335435) (lf 14227898452) (lf 1335435) (lf 1335435)) (node (lf 4362477609) (lf 101166076182564) (lf 4362477609) (lf 4362477609)) (lf 131407143526567) (lf 126452897726516)) (node (node (lf 1187975) (lf 693629114103578632) (lf 1187975) (lf 1187975)) (lf 864796144299327662) (lf 2023635) (lf 864776894657495068)) (node (node (lf 5972860937) (lf 6125012663782550487052) (lf 5972860937) (lf 5972860937)) (lf 1679437) (lf 3162407) (lf 109957874253864)) (node (node (lf 11074289796) (lf 972858889278636052) (lf 11074289796) (lf 11074289796)) (lf 6510288981) (lf 3252619) (lf 14227767348))) (node (node (node (lf 10000343173) (lf 666609718516678668) (lf 10000343173) (lf 10000343173)) (node (lf 12550824099) (lf 101166881308714) (lf 12550824099) (lf 12550824099)) (lf 8121032777) (lf 1116994971498381370)) (node (node (lf 139277) (lf 7453232278088559411208) (lf 139277) (lf 139277)) (lf 1613893) (lf 16577781943) (lf 109961632350236)) (node (node (lf 1946378253) (lf 7453367388276404027404) (lf 1946378253) (lf 1946378253)) (lf 1827023) (lf 3375413) (lf 15033172008)) (node (node (lf 22542605918217) (lf 828759098526138390) (lf 22542605918217) (lf 22542605918217)) (lf 52232909840411) (lf 3383707) (lf 7379562422871689527354))) (node (node (node (lf 1368199) (lf 828739306377019400) (lf 1368199) (lf 1368199)) (node (lf 105015642742935) (lf 8191264192615101841456) (lf 105015642742935) (lf 105015642742935)) (lf 15772434634) (lf 1117009265149542484)) (node (node (lf 10403111059) (lf 909828288926007304) (lf 10403111059) (lf 10403111059)) (lf 12027628456416746422278) (lf 3187075) (lf 94561490010152)) (node (node (lf 6375858207) (lf 6125012668180596998164) (lf 6375858207) (lf 6375858207)) (lf 14295916691) (lf 3408193) (lf 864785693166534700)) (node (node (lf 26941055131685) (lf 828752501724708890) (lf 26941055131685) (lf 26941055131685)) (lf 14967070927) (lf 94567060045864) (lf 136351925076026)))) (node (node (node (node (lf 548899) (lf 126457259802696) (lf 548899) (lf 548899)) (node (lf 7449468967) (lf 7453232293481722200100) (lf 7449468967) (lf 7449468967)) (lf 107598678076771388835266596) (lf 1008900883859898412)) (node (node (lf 80999653353768227677749252) (lf 6051207670890045292552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1532077) (lf 1007735) (lf 837755296490520604)) (node (node (lf 1237015) (lf 7010429357724455305228) (lf 1237015) (lf 1237015)) (lf 14564270217) (lf 3227927) (lf 100062269456424)) (node (node (lf 15235063971) (lf 7969786154746709934100) (lf 15235063971) (lf 15235063971)) (lf 14967054487) (lf 3318163) (lf 900825483422728244))) (node (node (node (lf 1597603) (lf 136354072559706) (lf 1597603) (lf 1597603)) (node (lf 105564995961004) (lf 909818389160345638) (lf 105564995961004) (lf 105564995961004)) (lf 1108013067185963174) (lf 918834388870463542)) (node (node (lf 1302667) (lf 738665108498317320) (lf 1302667) (lf 1302667)) (lf 860289795624386718) (lf 1728691) (lf 10469408796)) (node (node (lf 32437539397651) (lf 6493992581253686394892) (lf 32437539397651) (lf 32437539397651)) (lf 13758980293) (lf 3309863) (lf 1008918473160097832)) (node (node (lf 88858040197222780681601030) (lf 8781559987581718446100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8120967257) (lf 3449251) (lf 136347495727156))) (node (node (node (lf 11074117765) (lf 101165137092630) (lf 11074117765) (lf 11074117765)) (node (lf 11363716796102272647188) (lf 909834881834975274) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 136904835915977) (lf 1008916276754251848)) (node (node (lf 401425) (lf 855758700152176648) (lf 401425) (lf 401425)) (lf 55531042086981) (lf 1693419988264583256) (lf 954848889621086236)) (node (node (lf 10537361549) (lf 8560199054298754662412) (lf 10537361549) (lf 10537361549)) (lf 16040845519) (lf 3506485) (lf 1117019159478976552)) (node (node (lf 57727112241161) (lf 855785094336987158) (lf 57727112241161) (lf 57727112241161)) (lf 122610245066907) (lf 774704907143184412) (lf 8486367067296275890234))) (node (node (node (lf 79791760605864921497911300) (lf 7969624018563054534664) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076653869361651925142) (lf 999910180299456586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 893029) (lf 1053962168901124186)) (node (node (lf 14161240211) (lf 855758700689211400) (lf 14161240211) (lf 14161240211)) (lf 12027736546106338197510) (lf 3293443) (lf 954857684640038952)) (node (node (lf 12819095703) (lf 7969687075554907602964) (lf 12819095703) (lf 12819095703)) (lf 14698569923) (lf 3227975) (lf 109962706092076)) (node (node (lf 59926403964941) (lf 7453232287984164061210) (lf 59926403964941) (lf 59926403964941)) (lf 15101321433) (lf 105562176487464) (lf 7822338327135587500096)))) (node (node (node (node (lf 1204357) (lf 1008918473428697164) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 909817289648717860) (lf 16040468655) (lf 16040468655)) (lf 61029942616103) (lf 100064886702132)) (node (node (lf 112711552868493) (lf 7231799291609604079624) (lf 112711552868493) (lf 112711552868493)) (lf 1417373) (lf 1007715) (lf 85768618180636)) (node (node (lf 188437) (lf 7969660049559096819724) (lf 188437) (lf 188437)) (lf 99739700883462732043010058) (lf 3195163) (lf 918839882200645672)) (node (node (lf 29140078370853) (lf 101165002440724) (lf 29140078370853) (lf 29140078370853)) (lf 122060287918230) (lf 3457381) (lf 105559827677236))) (node (node (node (lf 2483101701) (lf 1117019159478976612) (lf 2483101701) (lf 2483101701)) (node (lf 105564995944592) (lf 7969786164642314584102) (lf 105564995944592) (lf 105564995944592)) (lf 7047274597) (lf 1008906381418037302)) (node (node (lf 1433735) (lf 738665110377365512) (lf 1433735) (lf 1433735)) (lf 106115691389105) (lf 958549) (lf 8264979100320919928860)) (node (node (lf 85232590957989897410068490) (lf 7453232280287582666764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1695823) (lf 3195179) (lf 1035944469373550632)) (node (node (lf 127005875298467) (lf 7969687076654419230742) (lf 127005875298467) (lf 127005875298467)) (lf 14564368585) (lf 3219847) (lf 16643981364))) (node (node (node (lf 13221798021) (lf 1044925281758674980) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578662) (lf 1044946171204288554) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 136355080093896) (lf 954875280517398604)) (node (node (lf 11879456905) (lf 7010555456314998652936) (lf 11879456905) (lf 11879456905)) (lf 117111747289221) (lf 136905708339384) (lf 119857237147676)) (node (node (lf 253975) (lf 675621310784782356) (lf 253975) (lf 253975)) (lf 113263389507728) (lf 3359035) (lf 819749693805723692)) (node (node (lf 57727649128457) (lf 7453340372176197894166) (lf 57727649128457) (lf 57727649128457)) (lf 122060489179290) (lf 837755301926486044) (lf 109963645616186))) (node (node (node (lf 109960357789828) (lf 6124985639985762959368) (lf 109960357789828) (lf 109960357789828)) (node (lf 136902151184567) (lf 8191264200311683235902) (lf 136902151184567) (lf 136902151184567)) (lf 7315693613) (lf 1117015861950873696)) (node (node (lf 3557007381) (lf 909801896486158344) (lf 3557007381) (lf 3557007381)) (lf 40136939708425) (lf 3178761) (lf 1035922479140667432)) (node (node (lf 532509) (lf 7010501419716539875348) (lf 532509) (lf 532509)) (lf 12544308436063486623764) (lf 3408201) (lf 1008900881242652716)) (node (node (lf 97318390243469) (lf 7453277323980437848090) (lf 97318390243469) (lf 97318390243469)) (lf 7181475939) (lf 126452897726504) (lf 116561118134336))))) (node (node (node (node (node (lf 155653) (lf 12885721152) (lf 155653) (lf 155653)) (node (lf 3288719403) (lf 909811792090808346) (lf 3288719403) (lf 3288719403)) (lf 15772442787) (lf 94567060111404)) (node (node (lf 352267) (lf 7231790284410349322248) (lf 352267) (lf 352267)) (lf 16644571321) (lf 131407344681134) (lf 1138788)) (node (node (lf 117108525670533) (lf 5534689831825006821388) (lf 117108525670533) (lf 117108525670533)) (lf 12101532535098123517960) (lf 3162383) (lf 105557411659816)) (node (node (lf 10625756967207314882576) (lf 7010510426915794632724) (lf 10625756967207314882576) (lf 10625756967207314882576)) (lf 119311307415701) (lf 3424597) (lf 136350985551916))) (node (node (node (lf 1335431) (lf 119860995244116) (lf 1335431) (lf 1335431)) (node (lf 35737416605737) (lf 7969786163542802956324) (lf 35737416605737) (lf 35737416605737)) (lf 135805726957799) (lf 119856096297012)) (node (node (lf 647215) (lf 8559964864919107715080) (lf 647215) (lf 647215)) (lf 11732417495893667069982) (lf 679987) (lf 774704904525938716)) (node (node (lf 5972877321) (lf 7453160222693544607756) (lf 5972877321) (lf 5972877321)) (lf 8043708269824413548682) (lf 3522845) (lf 12885426216)) (node (node (lf 94569074278532) (lf 7969876226739257507860) (lf 94569074278532) (lf 94569074278532)) (lf 1777753) (lf 3457393) (lf 981901273039798324))) (node (node (node (lf 2483200005) (lf 136354877866086) (lf 2483200005) (lf 2483200005)) (node (lf 12550856883) (lf 909818389160575014) (lf 12550856883) (lf 12550856883)) (lf 7047258153) (lf 1008908580441292858)) (node (node (lf 7600842271574581133446) (lf 6494001586253917896712) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 14161584323) (lf 2040055) (lf 8486367050803601473564)) (node (node (lf 8043618172539944263818) (lf 909828289194442764) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 7449731143) (lf 3178801) (lf 14630469672)) (node (node (lf 1035927981531652230) (lf 7453232285785140805654) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 136903762026697) (lf 3473789) (lf 123157516910646))) (node (node (node (lf 581639) (lf 6051162634893771505672) (lf 581639) (lf 581639)) (node (lf 101717107859607) (lf 7453340386469849055280) (lf 101717107859607) (lf 101717107859607)) (lf 130857656139978) (lf 981901276328181844)) (node (node (lf 1812127763) (lf 855785093397463048) (lf 1812127763) (lf 1812127763)) (lf 954875284410613892) (lf 1007675) (lf 126454307012636)) (node (node (lf 6375596059) (lf 7453160227091591118868) (lf 6375596059) (lf 6375596059)) (lf 1745107) (lf 3277119) (lf 11543150636)) (node (node (lf 90068884532267570048622602) (lf 8560199059796312801302) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 15101321435) (lf 1053928084040663068) (lf 1053944574500438074)))) (node (node (node (node (lf 286731) (lf 119860189937736) (lf 286731) (lf 286731)) (node (lf 4228243499) (lf 6494001601647080685604) (lf 4228243499) (lf 4228243499)) (lf 107598678076773038304280644) (lf 900814492802809900)) (node (node (lf 1663115) (lf 8191020976244990836744) (lf 1663115) (lf 1663115)) (lf 11585104749883086422042) (lf 202317522370664) (lf 16644137080)) (node (node (lf 116558232961156) (lf 666609713483513868) (lf 116558232961156) (lf 116558232961156)) (lf 119310502109321) (lf 3293455) (lf 426024)) (node (node (lf 2886000675) (lf 909808493555695636) (lf 2886000675) (lf 2886000675)) (lf 117112082825364) (lf 3359067) (lf 954865381221548084))) (node (node (node (lf 1597579) (lf 126458065109076) (lf 1597579) (lf 1597579)) (node (lf 91880723694654925561987088) (lf 909828290805055524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 135805726941351) (lf 136348502523956)) (node (node (lf 1302673) (lf 7453178234893030866952) (lf 1302673) (lf 1302673)) (lf 864796144299327646) (lf 2023603) (lf 981870486713958428)) (node (node (lf 729097) (lf 828747003226963980) (lf 729097) (lf 729097)) (lf 42336231399437) (lf 3211559) (lf 1117002666804314152)) (node (node (lf 94569074278532) (lf 1044916484390305812) (lf 94569074278532) (lf 94569074278532)) (lf 5973385289) (lf 3375481) (lf 14630469684))) (node (node (node (lf 11074084997) (lf 666609718919331852) (lf 11074084997) (lf 11074084997)) (node (lf 12550824083) (lf 909823886718533674) (lf 12550824083) (lf 12550824083)) (lf 8121032745) (lf 12483387450)) (node (node (lf 3288473613) (lf 7969741112153366380552) (lf 3288473613) (lf 3288473613)) (lf 46734412161093) (lf 2023607) (lf 918820092602056732)) (node (node (lf 15944730714125) (lf 909804095509413900) (lf 15944730714125) (lf 15944730714125)) (lf 1958095) (lf 3391797) (lf 126450683117608)) (node (node (lf 57727112241189) (lf 792716002487304214) (lf 57727112241189) (lf 57727112241189)) (lf 50033349713947) (lf 94567060045835) (lf 7527136375461634375738))) (node (node (node (lf 1122313) (lf 7010393326728413020168) (lf 1122313) (lf 1122313)) (node (lf 135802505322647) (lf 909834889216999492) (lf 135802505322647) (lf 135802505322647)) (lf 893035) (lf 14228217940)) (node (node (lf 12013723795) (lf 972878683709308936) (lf 12013723795) (lf 12013723795)) (lf 98531217785703672605851654) (lf 3195139) (lf 819749693805658152)) (node (node (lf 10671579287) (lf 828747003763834900) (lf 10671579287) (lf 10671579287)) (lf 1794259) (lf 3547567) (lf 8486367059599694495788)) (node (node (lf 26941055131661) (lf 7453223280784909303834) (lf 26941055131661) (lf 26941055131661)) (lf 14967070879) (lf 94567328481320) (lf 7822320312737077985344)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128656283091016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449600047) (lf 8560036937906308562980) (lf 7449600047) (lf 7449600047)) (lf 107598678076773038304034852) (lf 94567060504620)) (node (node (lf 81000833945388945089052676) (lf 6124994647185017716744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1532061) (lf 974947) (lf 864776894657396764)) (node (node (lf 10256632915856606773254) (lf 7231790286609372577804) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 15638012041) (lf 3277079) (lf 1035927976698888232)) (node (node (lf 12013854883) (lf 8560081965106489327636) (lf 12013854883) (lf 12013854883)) (lf 16577667223) (lf 3514795) (lf 918839882200645684))) (node (node (node (lf 7158066364012550996100) (lf 1053965465221365856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318457409680) (lf 828759099599880230) (lf 97318457409680) (lf 97318457409680)) (lf 1108016365787996326) (lf 954863185621057590)) (node (node (lf 1433739) (lf 6493992579054663139336) (lf 1433739) (lf 1433739)) (lf 1581121) (lf 135255098540210) (lf 100066027552796)) (node (node (lf 50031738724379) (lf 828752500785184780) (lf 50031738724379) (lf 50031738724379)) (lf 13758980237) (lf 3326247) (lf 112156897542184)) (node (node (lf 88859811084653856798556166) (lf 8781623037976501747732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8120901705) (lf 3473785) (lf 819252))) (node (node (node (lf 13221601413) (lf 84670247419930) (lf 13221601413) (lf 13221601413)) (node (lf 1387172460461588500) (lf 111055641034794) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 136355080093896) (lf 1117002668079775816)) (node (node (lf 9731940489) (lf 74771488653320) (lf 9731940489) (lf 9731940489)) (lf 117111478853827) (lf 1693419988130267224) (lf 9150539909450900865052)) (node (node (lf 10537312397) (lf 5682272796012252938260) (lf 10537312397) (lf 10537312397)) (lf 15101173961) (lf 3522869) (lf 15435874344)) (node (node (lf 26940786647049) (lf 101165136658454) (lf 26940786647049) (lf 26940786647049)) (lf 122610245001371) (lf 85770967089180) (lf 8633941019886220738618))) (node (node (node (lf 79174032212100) (lf 5534689829625983565832) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076626847213796245654) (lf 7453367415764194721854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 893005) (lf 1117012563684425818)) (node (node (lf 7748434236364146507923) (lf 7453340364479616499720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1646665) (lf 3318163) (lf 981879282806915112)) (node (node (lf 14966579351) (lf 6125057704176870785044) (lf 14966579351) (lf 14966579351)) (lf 1744981) (lf 3260743) (lf 918828888695078956)) (node (node (lf 26941055082509) (lf 101165404864538) (lf 26941055082509) (lf 26941055082509)) (lf 15101313240) (lf 116557292929064) (lf 918839883811356736)))) (node (node (node (node (lf 1335429) (lf 123158993305676) (lf 1335429) (lf 1335429)) (node (lf 12819226791) (lf 828759099465662500) (lf 12819226791) (lf 12819226791)) (lf 57731273252903) (lf 102263909990452)) (node (node (lf 6346382602072256233604) (lf 675614715594063880) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1564735) (lf 1007699) (lf 1035913683047612444)) (node (node (lf 1543675913) (lf 8191020978444014092300) (lf 1543675913) (lf 1543675913)) (lf 99740291233317385788735498) (lf 3244315) (lf 1008911876090232872)) (node (node (lf 55528357437477) (lf 909828289731313684) (lf 55528357437477) (lf 55528357437477)) (lf 1108007568621060246) (lf 3539301) (lf 1035933474257109044))) (node (node (node (lf 4630585349) (lf 15435874404) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 8560081975002093977638) (lf 1466419) (lf 1466419)) (lf 8121032807) (lf 100064887078966)) (node (node (lf 1695879) (lf 7453223270889304653832) (lf 1695879) (lf 1695879)) (lf 12953526449) (lf 958517) (lf 9150422815860589019164)) (node (node (lf 120409073885339) (lf 101164465340428) (lf 120409073885339) (lf 120409073885339)) (lf 5302214727) (lf 3244331) (lf 14227767336)) (node (node (lf 127005875364007) (lf 6493992586751244533782) (lf 127005875364007) (lf 127005875364007)) (lf 16711885013) (lf 3375485) (lf 7084387493895012302902))) (node (node (node (lf 1105927) (lf 12349038634) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578646) (lf 855785096081817648) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16644907208) (lf 981896878281670732)) (node (node (lf 1187977) (lf 792708305905909768) (lf 1187977) (lf 1187977)) (lf 954875284611965122) (lf 136905708208312) (lf 1008892085149630492)) (node (node (lf 516127) (lf 828744804740546580) (lf 516127) (lf 516127)) (lf 123159128408208) (lf 3391803) (lf 837764092583641132)) (node (node (lf 10920940892388331913224) (lf 909809593067552790) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 120410617757850) (lf 954848891969896476) (lf 918836585276473402))) (node (node (node (lf 109960827576454) (lf 666607514460258312) (lf 109960827576454) (lf 109960827576454)) (node (lf 12886417590) (lf 8560199081786545356862) (lf 12886417590) (lf 12886417590)) (lf 7315497005) (lf 126452897726564)) (node (node (lf 5704491029) (lf 1071931485487415304) (lf 5704491029) (lf 5704491029)) (lf 57730333745223) (lf 3211529) (lf 1053936877918584872)) (node (node (lf 794653) (lf 7453223277486374420500) (lf 794653) (lf 794653)) (lf 12544308434414017740820) (lf 3195211) (lf 9150593961442522431532)) (node (node (lf 11879686285) (lf 7969786158045244817434) (lf 11879686285) (lf 11879686285)) (lf 15772475619) (lf 126453166161960) (lf 119859653066816))))) (node (node (node (node (node (lf 286725) (lf 136352327729216) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 972862187813519386) (lf 3288719399) (lf 3288719399)) (lf 1053968771877191842) (lf 94567328546860)) (node (node (lf 614411) (lf 666607516339306504) (lf 614411) (lf 614411)) (lf 1531963) (lf 131407076245678) (lf 15435874315)) (node (node (lf 85771907383428) (lf 5682263784414951669772) (lf 85771907383428) (lf 85771907383428)) (lf 14564270277) (lf 3211535) (lf 116553870114856)) (node (node (lf 1335331) (lf 7453232284685629177876) (lf 1335331) (lf 1335331)) (lf 118761551708356) (lf 3490133) (lf 100062269456436))) (node (node (node (lf 1597575) (lf 123159530176596) (lf 1597575) (lf 1597575)) (node (lf 3288703017) (lf 8560081973902582349860) (lf 3288703017) (lf 3288703017)) (lf 131407277777063) (lf 123154631229492)) (node (node (lf 81605370723245044590002182) (lf 6051225685288554807304) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 11732412989545260630046) (lf 111830139851395718072385586) (lf 9150359765465805717532)) (node (node (lf 172041) (lf 7969669056758351577100) (lf 172041) (lf 172041)) (lf 8634004080183119200394) (lf 3178785) (lf 918844280247222312)) (node (node (lf 11544076450) (lf 8191237155624174780436) (lf 11544076450) (lf 11544076450)) (lf 53332287332425) (lf 3482023) (lf 116554944118836))) (node (node (node (lf 4630814725) (lf 136355146301546) (lf 4630814725) (lf 4630814725)) (node (lf 12282388643) (lf 7969903258232626429990) (lf 12282388643) (lf 12282388643)) (lf 66527500738633) (lf 102263910334522)) (node (node (lf 1187857) (lf 828753600028393480) (lf 1187857) (lf 1187857)) (lf 15235326147) (lf 16712130743) (lf 9150449837458353291292)) (node (node (lf 1286173) (lf 972878683977744396) (lf 1286173) (lf 1286173)) (lf 7449862223) (lf 3211569) (lf 123152013983784)) (node (node (lf 8486322024707295297670) (lf 7969741119849947774998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 136904298930377) (lf 3506557) (lf 12214632502))) (node (node (node (lf 1122439) (lf 6124949611188743929864) (lf 1122439) (lf 1122439)) (node (lf 135802102669463) (lf 909823886718713904) (lf 135802102669463) (lf 135802102669463)) (lf 15973834978) (lf 1008922874092453972)) (node (node (lf 10134659219) (lf 882806691161735176) (lf 10134659219) (lf 10134659219)) (lf 954875284611965060) (lf 1007725) (lf 128653330300956)) (node (node (lf 4228112407) (lf 7969669061156398088212) (lf 4228112407) (lf 4228112407)) (lf 14698586323) (lf 3309887) (lf 819749696892747820)) (node (node (lf 90068884532267569981440010) (lf 8781559988681230073878) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15101321423) (lf 1116978478555529244) (lf 12483067962)))) (node (node (node (node (lf 548875) (lf 1117002666804543560) (lf 548875) (lf 548875)) (node (lf 7449468971) (lf 828753601907441700) (lf 7449468971) (lf 7449468971)) (lf 107598678076773038304280612) (lf 954857688331354156)) (node (node (lf 1155085) (lf 8559955857719852957704) (lf 1155085) (lf 1155085)) (lf 104466155454618) (lf 1657385143260479536) (lf 774704900767809564)) (node (node (lf 954848892909928580) (lf 6493920523659648335884) (lf 954848892909928580) (lf 954848892909928580)) (lf 128106595131529) (lf 3326223) (lf 837769590141796392)) (node (node (lf 11208532131) (lf 972858889278406676) (lf 11208532131) (lf 11208532131)) (lf 14564352151) (lf 3490139) (lf 1053944574500094004))) (node (node (node (lf 1335443) (lf 136353669906516) (lf 1335443) (lf 1335443)) (node (lf 106114751783085) (lf 1044936279626416164) (lf 106114751783085) (lf 106114751783085)) (lf 1108016365787996386) (lf 1138740)) (node (node (lf 1433745) (lf 7969687068957837836296) (lf 1433745) (lf 1433745)) (lf 864796144299262110) (lf 1859795) (lf 85768618278940)) (node (node (lf 1269787) (lf 7453178237092054122508) (lf 1269787) (lf 1269787)) (lf 59928551710733) (lf 3227943) (lf 13422362664)) (node (node (lf 11544076420) (lf 7969903248337021779988) (lf 11544076420) (lf 11544076420)) (lf 8120901717) (lf 3408249) (lf 123152013983796))) (node (node (node (lf 13221568645) (lf 882786899080019988) (lf 13221568645) (lf 13221568645)) (node (lf 1387172460461703204) (lf 111063023042602) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 7047028777) (lf 900825487650652224)) (node (node (lf 139273) (lf 8560036922513145774088) (lf 139273) (lf 139273)) (lf 55530505183301) (lf 2039929) (lf 112160655638556)) (node (node (lf 1946329101) (lf 7969903243938975268876) (lf 1946329101) (lf 1946329101)) (lf 14966972619) (lf 3424565) (lf 136347495727144)) (node (node (lf 26940786663433) (lf 7453277321781414592534) (lf 26940786663433) (lf 26940786663433)) (lf 12765696389844703002650) (lf 85771235426332) (lf 7822284280641524072506))) (node (node (node (lf 2751602697) (lf 630578719320277000) (lf 2751602697) (lf 2751602697)) (node (lf 7010591510958326464662) (lf 111063023042630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315742821) (lf 1008926172627337306)) (node (node (lf 14161207443) (lf 1044936277747367944) (lf 14161207443) (lf 14161207443)) (lf 12027736542807803314182) (lf 3227907) (lf 837764092583575592)) (node (node (lf 12819095707) (lf 693635711173345300) (lf 12819095707) (lf 12819095707)) (lf 1728707) (lf 3162439) (lf 9150449846254446313516)) (node (node (lf 24741897609229) (lf 7969732114849716273178) (lf 24741897609229) (lf 24741897609229)) (lf 1008928926708908190) (lf 9060122664) (lf 900825485301841984)))) (node (node (node (node (lf 1106053) (lf 136352864600136) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 792723697592254500) (lf 11879702695) (lf 11879702695)) (lf 1892455) (lf 1053936880133685292)) (node (node (lf 81000834017446539126980612) (lf 6493929528659879837704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1581229) (lf 974931) (lf 954848888546983964)) (node (node (lf 12282159251) (lf 666609715362562060) (lf 12282159251) (lf 12282159251)) (lf 128107668906121) (lf 3293463) (lf 12482723880)) (node (node (lf 15235080355) (lf 855785094202769428) (lf 15235080355) (lf 15235080355)) (lf 14967005335) (lf 3391845) (lf 954868679756480564))) (node (node (node (lf 1089541) (lf 15033204832) (lf 1089541) (lf 1089541)) (node (lf 864788446912544912) (lf 792724798580326438) (lf 864788446912544912) (lf 864788446912544912)) (lf 1108016365720846502) (lf 954863185889493046)) (node (node (lf 1695883) (lf 828752500516749320) (lf 1695883) (lf 1695883)) (lf 4362592305) (lf 991349) (lf 7822257242551085383708)) (node (node (lf 85231410240267290920763402) (lf 7453223273088327909388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 13758931085) (lf 3408169) (lf 13690830888)) (node (node (lf 88859811120685952419553286) (lf 828747003898052630) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 12691900407449987481672) (lf 3539321) (lf 15435874356))) (node (node (node (lf 11074183301) (lf 101165405528090) (lf 11074183301) (lf 11074183301)) (node (lf 1499191) (lf 972888576092618794) (lf 1499191) (lf 1499191)) (lf 16644907238) (lf 13422878792)) (node (node (lf 11879456909) (lf 909801896485928968) (lf 11879456909) (lf 11879456909)) (lf 117111747289283) (lf 136904835801273) (lf 116558702215196)) (node (node (lf 1302559) (lf 6051207677487115059220) (lf 1302559) (lf 1302559)) (lf 123159128408264) (lf 3359031) (lf 15704342568)) (node (node (lf 57727649128485) (lf 909828289865531414) (lf 57727649128485) (lf 57727649128485)) (lf 122060489244874) (lf 85771235524636) (lf 9150449853951027707962))) (node (node (node (lf 900799099506311300) (lf 5682263782215928414216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651826838) (lf 909831583300108350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 892973) (lf 14630871130)) (node (node (lf 1220629) (lf 7453367386077380771848) (lf 1220629) (lf 1220629)) (lf 48933166964805) (lf 3350935) (lf 1008900880973791272)) (node (node (lf 14966841503) (lf 738671705568083988) (lf 14966841503) (lf 14966841503)) (lf 48933972254741) (lf 3293511) (lf 9150503889449974857772)) (node (node (lf 59926403915789) (lf 909811792090578970) (lf 59926403915789) (lf 59926403915789)) (lf 1859683) (lf 9060515880) (lf 112163071557696)))) (node (node (node (node (lf 1597573) (lf 1117004865827799116) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 7010555471708161441828) (lf 16040452263) (lf 16040452263)) (lf 61029808136231) (lf 105562444922932)) (node (node (lf 7526974222789667537028) (lf 7453160220494521352200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 35738356244535) (lf 1007667) (lf 10469310492)) (node (node (lf 5972877333) (lf 8559955859918876213260) (lf 5972877333) (lf 5972877333)) (lf 120410416455883) (lf 3277083) (lf 105559827677224)) (node (node (lf 55528894308389) (lf 1044936278552674324) (lf 55528894308389) (lf 55528894308389)) (lf 135254427451542) (lf 3285391) (lf 12885426228))) (node (node (node (lf 1409392645) (lf 1117021358502264932) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 909828290939273254) (lf 3691421747) (lf 3691421747)) (lf 7047274537) (lf 1053942377691824182)) (node (node (lf 1433759) (lf 7969732104954111623176) (lf 1433759) (lf 1433759)) (lf 4765294659) (lf 2023543) (lf 102265050841116)) (node (node (lf 120409073868947) (lf 909804095509184524) (lf 120409073868947) (lf 120409073868947)) (lf 6375989323) (lf 3260715) (lf 1008926169741606952)) (node (node (lf 819750800901554310) (lf 828752501456273430) (lf 819750800901554310) (lf 819750800901554310)) (lf 16711950553) (lf 3391869) (lf 837769592960401462))) (node (node (node (lf 73735) (lf 5460866824533992112136) (lf 73735) (lf 73735)) (node (lf 101717107957911) (lf 909828291610361904) (lf 101717107957911) (lf 101717107957911)) (lf 1925227) (lf 112159514984524)) (node (node (lf 1450129) (lf 7453277314084833198088) (lf 1450129) (lf 1450129)) (lf 7822338331541218279556) (lf 1121531562716496056) (lf 123155772080156)) (node (node (lf 778271) (lf 7010438369321756573716) (lf 778271) (lf 778271)) (lf 123159128375440) (lf 3506491) (lf 864785690750517292)) (node (node (lf 58827831877675) (lf 972859988790263830) (lf 58827831877675) (lf 58827831877675)) (lf 999919527894007962) (lf 954848892238331932) (lf 116560715481146))) (node (node (node (lf 1138699) (lf 6493920521460625080328) (lf 1138699) (lf 1138699)) (node (lf 136352328261814) (lf 972888576092618822) (lf 136352328261814) (lf 136352328261814)) (lf 1957999) (lf 128652189450340)) (node (node (lf 5704687637) (lf 7969903241739952013320) (lf 5704687637) (lf 5704687637)) (lf 48933166964745) (lf 3178765) (lf 1116987273641295912)) (node (node (lf 6510092317) (lf 7969732111551181389844) (lf 6510092317) (lf 6510092317)) (lf 12544308436063486509076) (lf 3260747) (lf 123156845821996)) (node (node (lf 11611185293) (lf 909828290133966874) (lf 11611185293) (lf 11611185293)) (lf 15504007363) (lf 136348770959400) (lf 1008911876358930496))))) (node (node (node (node (node (lf 548869) (lf 112163608428616) (lf 548869) (lf 548869)) (node (lf 4228259887) (lf 7969903251635556663322) (lf 4228259887) (lf 4228259887)) (lf 59930430972003) (lf 819749699509993516)) (node (node (lf 1155211) (lf 7453151213295266594824) (lf 1155211) (lf 1155211)) (lf 34638576050203) (lf 7449944113) (lf 15436177510)) (node (node (lf 954848892909928580) (lf 6051198665889813790732) (lf 954848892909928580) (lf 954848892909928580)) (lf 15638012101) (lf 3244303) (lf 123151745187880)) (node (node (lf 2617548835) (lf 7969741118750436147220) (lf 2617548835) (lf 2617548835)) (lf 118761551708308) (lf 3539285) (lf 12214255668))) (node (node (node (lf 1204363) (lf 1053958868151599188) (lf 1204363) (lf 1204363)) (node (lf 4362477613) (lf 882806693040783396) (lf 4362477613) (lf 4362477613)) (lf 135805324288167) (lf 9060515892)) (node (node (lf 1187979) (lf 828747002958528520) (lf 1187979) (lf 1187979)) (lf 7084410014100092207262) (lf 2023651) (lf 94568469331996)) (node (node (lf 729109) (lf 6051225687487578062860) (lf 729109) (lf 729109)) (lf 8634058124478159274122) (lf 3195173) (lf 954873077803057192)) (node (node (lf 94569074278532) (lf 909808493555925012) (lf 94569074278532) (lf 94569074278532)) (lf 66526963769429) (lf 3359091) (lf 1117009263874179124))) (node (node (node (lf 9463472261) (lf 666607519896076296) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 8191264187117543702566) (lf 12282388627) (lf 12282388627)) (lf 66527500738601) (lf 1035930178205564986)) (node (node (lf 1140957193) (lf 747672309632122888) (lf 1140957193) (lf 1140957193)) (lf 14161633475) (lf 2023655) (lf 105563585773596)) (node (node (lf 1946378261) (lf 7453340366678639755276) (lf 1946378261) (lf 1946378261)) (lf 1695947) (lf 3309873) (lf 1035951066443415592)) (node (node (lf 26940786663461) (lf 909809593067323414) (lf 26940786663461) (lf 26940786663461)) (lf 1794139) (lf 3539325) (lf 128655075131446))) (node (node (node (lf 1237127) (lf 630578717441228808) (lf 1237127) (lf 1237127)) (node (lf 100617327796375) (lf 7969903263730184568880) (lf 100617327796375) (lf 100617327796375)) (lf 15973834954) (lf 1035944471588290644)) (node (node (lf 10403094675) (lf 101164197134344) (lf 10403094675) (lf 10403094675)) (lf 56630151028807) (lf 208915397509228) (lf 136349911810076)) (node (node (lf 6375596055) (lf 6051225691885624573972) (lf 6375596055) (lf 6375596055)) (lf 14295916739) (lf 3350935) (lf 837764095402262572)) (node (node (lf 1417261) (lf 6493992588950267789338) (lf 1417261) (lf 1417261)) (lf 15101321375) (lf 1116978478823964700) (lf 128655343566906)))) (node (node (node (node (lf 286739) (lf 13422592072) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 747687702794911780) (lf 4228243495) (lf 4228243495)) (lf 107598678058756990325784612) (lf 981879286095626284)) (node (node (lf 42334217805837) (lf 5682272789415183171592) (lf 42334217805837) (lf 42334217805837)) (lf 1581243) (lf 202317388120112) (lf 85765396955164)) (node (node (lf 116558702747780) (lf 828743704692031500) (lf 116558702747780) (lf 116558702747780)) (lf 15638143177) (lf 3211543) (lf 954863182198259752)) (node (node (lf 12013838499) (lf 7453277320681902964756) (lf 12013838499) (lf 12013838499)) (lf 16577716441) (lf 3277151) (lf 12482723892))) (node (node (node (lf 1597587) (lf 14630551642) (lf 1597587) (lf 1597587)) (node (lf 864788446912544912) (lf 7453340379872779288612) (lf 864788446912544912) (lf 864788446912544912)) (lf 1071984270166999206) (lf 837769595577647158)) (node (node (lf 1695889) (lf 6125057697579801018376) (lf 1695889) (lf 1695889)) (lf 864796144030826654) (lf 1859763) (lf 1116978477548339228)) (node (node (lf 32437673631771) (lf 7969687071156861091852) (lf 32437673631771) (lf 32437673631771)) (lf 1495254455082844172) (lf 3260711) (lf 954875276826345512)) (node (node (lf 56628540153895) (lf 8191264177221939052564) (lf 56628540153895) (lf 56628540153895)) (lf 6510288969) (lf 3424633) (lf 15033172020))) (node (node (node (lf 10000375941) (lf 972858891627593748) (lf 10000375941) (lf 10000375941)) (node (lf 1387172460461703188) (lf 909831583300042794) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 66527500509225) (lf 12886040640)) (node (node (lf 3288473609) (lf 101164196904968) (lf 3288473609) (lf 3288473609)) (lf 55531042054213) (lf 1693419988264583272) (lf 8043735265026314502172)) (node (node (lf 1279038238836817932) (lf 8191264172823892541452) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 16040714443) (lf 3473717) (lf 819240)) (node (node (lf 57727649128487) (lf 7969786155846221561878) (lf 57727649128487) (lf 57727649128487)) (lf 12765696389844702937114) (lf 774704906874748956) (lf 864793389747929146))) (node (node (node (lf 4899282953) (lf 7453115184498247565320) (lf 4899282953) (lf 4899282953)) (node (lf 9076653869361651925158) (lf 972888582535184458) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315742765) (lf 119856096378970)) (node (node (lf 12013756563) (lf 1071957875511640072) (lf 12013756563) (lf 12013756563)) (lf 12027736546106405347334) (lf 3252619) (lf 864785690750451752)) (node (node (lf 14966579355) (lf 7453178241490100633620) (lf 14966579355) (lf 14966579355)) (lf 1728659) (lf 3211591) (lf 105564659515436)) (node (node (lf 59926403964965) (lf 828753601236353050) (lf 59926403964965) (lf 59926403964965)) (lf 1843297) (lf 102263909990440) (lf 109964048269376)))) (node (node (node (node (lf 1138821) (lf 116561923440716) (lf 1138821) (lf 1138821)) (node (lf 12819243183) (lf 101166075953188) (lf 12819243183) (lf 12819243183)) (lf 61029942616135) (lf 1116987274648551468)) (node (node (lf 81000834017453136398098442) (lf 828744803935240200) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 1581213) (lf 974899) (lf 1008892084880736284)) (node (node (lf 819742003734659206) (lf 7453151215494289850380) (lf 819742003734659206) (lf 819742003734659206)) (lf 1044953874296242312) (lf 3162395) (lf 900825483422728232)) (node (node (lf 1351717) (lf 882806691967041556) (lf 1351717) (lf 1351717)) (lf 135254830153938) (lf 3424613) (lf 1008911876090232884))) (node (node (node (lf 872488965) (lf 128657893703776) (lf 872488965) (lf 872488965)) (node (lf 105564995960976) (lf 7453277330577507614758) (lf 105564995960976) (lf 105564995960976)) (lf 1908841) (lf 981884783653765174)) (node (node (lf 1302663) (lf 7010501413119470108680) (lf 1302663) (lf 1302663)) (lf 175926223028272) (lf 958565) (lf 8043618171436002656284)) (node (node (lf 85232590831888008332066826) (lf 747674506776330252) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 112713499443340) (lf 3162411) (lf 116554944118824)) (node (node (lf 88859811120685952352403462) (lf 7453178242589612261398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15101272277) (lf 3187075) (lf 15704342580))) (node (node (node (lf 13221666949) (lf 792723702625468452) (lf 13221666949) (lf 13221666949)) (node (lf 34638307581975) (lf 999910174259494954) (lf 34638307581975) (lf 34638307581975)) (lf 15638249672) (lf 13422911560)) (node (node (lf 1187981) (lf 828759097586614280) (lf 1187981) (lf 1187981)) (lf 117111747322053) (lf 136905708339416) (lf 9150566931048665137180)) (node (node (lf 253979) (lf 6124994653782087483412) (lf 253979) (lf 253979)) (lf 1008919579920498832) (lf 3408183) (lf 16643981352)) (node (node (lf 57727112224777) (lf 972878684648833046) (lf 57727112224777) (lf 57727112224777)) (lf 122060489244826) (lf 819740903416971292) (lf 105565599039546))) (node (node (node (lf 900799099506311300) (lf 6051198663690790535176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653868811560468630) (lf 7969903271426765963326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315693645) (lf 123154631262304)) (node (node (lf 1946329107) (lf 7969876220142187741192) (lf 1946329107) (lf 1946329107)) (lf 57729259987013) (lf 3482023) (lf 94564711235624)) (node (node (lf 253981) (lf 6493992585651732906004) (lf 253981) (lf 253981)) (lf 12544308436063486623812) (lf 3342663) (lf 954857685714108460)) (node (node (lf 11068532859376786243596) (lf 972862187813290010) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 6913040483) (lf 9328951336) (lf 9150539929242110165056)))) (node (node (node (node (lf 1138823) (lf 13691027532) (lf 1138823) (lf 1138823)) (node (lf 16040583343) (lf 792723699068698660) (lf 16040583343) (lf 16040583343)) (lf 131407277777123) (lf 116557292929076)) (node (node (lf 7527046280383705464964) (lf 7969669054559328321544) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 96111964126363120197550110) (lf 811091) (lf 774704901304713244)) (node (node (lf 188425) (lf 8781316788803793485836) (lf 188425) (lf 188425)) (lf 120410282221763) (lf 3293467) (lf 1035933474257109032)) (node (node (lf 55528894341157) (lf 7453340371076686266388) (lf 55528894341157) (lf 55528894341157)) (lf 135254830153878) (lf 3408241) (lf 13422362676))) (node (node (node (lf 2483134469) (lf 15704342628) (lf 2483134469) (lf 2483134469)) (node (lf 3959857203) (lf 1044936279760633894) (lf 3959857203) (lf 3959857203)) (lf 8121032805) (lf 12214919222)) (node (node (lf 1695903) (lf 8560027915313891016712) (lf 1695903) (lf 1695903)) (lf 5033746499) (lf 8121147447) (lf 7822284264148849655836)) (node (node (lf 6862900449933387776138) (lf 828759097855049740) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 7449731147) (lf 3309867) (lf 119853479051304)) (node (node (lf 1035923583015338118) (lf 7969732112650693017622) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16711885001) (lf 3416479) (lf 8633913996089433210934))) (node (node (node (lf 188423) (lf 5534653800828964536328) (lf 188423) (lf 188423)) (node (lf 105015777091751) (lf 972878686393663536) (lf 105015777091751) (lf 105015777091751)) (lf 61030076604459) (lf 1053954472319729740)) (node (node (lf 1204243) (lf 7969786148149640167432) (lf 1204243) (lf 1204243)) (lf 918844288368394372) (lf 1007723) (lf 1053928081826021404)) (node (node (lf 2080595991) (lf 7231799298206673846292) (lf 2080595991) (lf 2080595991)) (lf 123158994157712) (lf 3522875) (lf 954857684640104492)) (node (node (lf 90067113590792198824411146) (lf 7969903249436533407766) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1826911) (lf 85770967482396) (lf 119859250413626))) (node (node (node (lf 106507) (lf 828743704423596040) (lf 106507) (lf 106507)) (node (lf 136352328261814) (lf 8781623067663315697738) (lf 136352328261814) (lf 136352328261814)) (lf 7449960551) (lf 136348502524004)) (node (node (lf 46732801187861) (lf 8191264170624869285896) (lf 46732801187861) (lf 46732801187861)) (lf 57729259986953) (lf 3195149) (lf 11543085096)) (node (node (lf 532497) (lf 8560027921910960783380) (lf 532497) (lf 532497)) (lf 119311307530437) (lf 3457357) (lf 1116987273641754668)) (node (node (lf 96768634421388) (lf 972878684917268506) (lf 96768634421388) (lf 96768634421388)) (lf 15504007331) (lf 1105960) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p17330 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x62c0f2853f0b22147c55e89411636052458f80e1151a263a58dc08101be039409a814b131d01ce2968207163601cc4fa808101a20ad455e893d02922b565748035009628640e381f309fd2a3656a81168a8b0efc5464073840e019c041818b157a2cb449681eb03c214e42dc8545166a071c4f5804b00e52d7e06581eb0292000a5adc0df01ca2c7c5acc149028e245a596c20716592d4629c85b90a8a2cd2001c083050e079429f85910a022c7c0018090966b081c0688b34963f020c0b0828716a204d258dc207146227c40418161050e034455e893903d605240f1853f0b22140428f8b5a957b011c0338abc95af2b5c29c4b05960a078a296c52d163629045318a01149e0814040818b01a22d344a381eb0292078429f85910a02024401a804100eb01d45394b1b963627e451b8a4b139a2b360408161050e038c030820f0316095c5664b1b840e2d345ac8b1b13ea271c0b080e304ae2c7c50c8b5d80962ba258fc061030e071c58f4b1b840e020c0c58b1b136e248c0b08287019607ac0f2853f0b22140428f814916b7024400181349637062c041820702ca095c58d892d03d60ad40f085390b7215841514b1b84ae05940c58083040e0a1c0f285390b72158415a8b1a96b3081c51889f1138624e40418161050e038c0f581e30a7e164428f8149026914b629688f316af047c4ec4b5381022d4a296c52d11922d5608f89c295c7020c04381e503c606240f38ae3142114b6107852d04ae26dc4e689c7165b02040b082870316079429c85b90ac22cb2558c04f020914b629688ab0a63047c4db452d841e0184040816116aa0a1c0c581e50a7614e42d485b90a5a15845588b1b0a620acc13d4acd83ca2b3429d4b55938e047c46a4b5382722d4628e81e4969f0fb4586c36b07b51476586851c8acb16442b2453194ba073447445178b6e145a278c01309e214c2576caed03c92a7e0258a9e8a1314240524b4d808e019455e4b4b828a04d25a4c0dd168f0d240614b4581062b3a5a1c56d09f12d06561856e964f0afc59345718ae2029259fc20915612cf62b7857b8b7215ea59dc05d014a140c2db84f900e200140d6432781160c9a59cc069042a030a599c16101022cca59bc0af018208ca59ac2b504552cce0718b3184ae2b3a597c25505492c6658c82a0965b0ad4150450d8a1a0292595c1e704652ca605580bd04652c9e22f831a89df01742774b2589e60bba591c225044e1c8a590c503014906b60d681b2963f06c429885910a2a044a58ec05502092c6e143829e96330acc11b45718ae206d22b1c59d0ac52afe2ce8563054513ae00980a5157e13aa58bc5910a7d2c56060835c8aef039455a45678ace15da589c2b9046d2c4628280a495830a1c0528ac102692b260c68ac883bf0a1c0ef4aad80d22ab2587c08303bd156e2df855a961b167429e4b0b80aa06a2584c065009201ca54cc06515312c1e26a8282960b0244581c53f0b221402580c215046d2bfe04380d503f22b8a278c59109e12bf62678afb89ce16b42df85bc95ab02ac05b8ad4955b08545564af9805a00640d44af7897e133c12c81cf056d16be2d885ae8a17142c05245818b7e160257ac4bb047e093a54cc0d915a914de29b8a9904552bce11f824c95e30d2c06144f586a20fb2069c0d309e92ad6033817115692bbe0f08aed814a2afc29c4aeb8b6e14da574c06500e7036c0394a9d80962a72573c3f107392b962d4852c959f017c56745598b921562540c4a509ce2a042d34ae380a2026a56ec08300c2062c56e81e115a314ac565c5b90a7115c6568852c8a53018456e409382ae052405280930a0616dc27e44f5810e011c04d44f38aee029427a850c89d314a429884e909e613e42ba8aca8a0f141c05244ef814a140c28384e909de13e42b88acb959601c2570c5a90ae12b7e29885910ae92b760c581b295b70afc1784ad980962a2227fc091045613fc56bc5b90a892b56024807295a7022c1a380c28a2316a42884ad18b52141a567c0a50a0e2b3627785110225151e27985469597001c1754ac9843601a412f81bc958f167428e4abb957614a2562c5b70a512b0e2dc85188adb16dc2b64ac18a322afe2dc85048afb14742ce857c828702240a14abd81a601ca289c5130b3a14ba55dc5b709f12ae62798530956f011c0394ab584c2045a0d6c531014a13cc28541a5834a006c0d64ab3861601e2558c18b03612abe11580a50a8616dc2814aad831a06f203cc06500f1168e1c1810a89ef13dc2d14aab803a00c40d145bb809a01d2155c5bb09cd0aa615580bd05512aa616b8384954f0eec26d4193832606542594aa58b5a152e2df854a9547131413c84da8aab17242aa4a8f849e15362738a8f0a99134625a84d08b0716c42c1458d80aa069a2aec58d0b2615722c5c5c90b152a862d8854c86bf00b4017840486ab0d54057835e953f019406c8072953b019418a8078953703940824a998b6e150a54bc573152b16742894a9388e212dc2098a9189ce165c547c5b10b81063e0c7819109652a3626184d69517019403947d58eda0a443ea4a8980ca0c4c03b4a8786920d721cfc39f09520e62542c08b05822a1203ac06501b60c2403a4a8586620d1c1914a83897e0ec42684a818b9216ea2cac4b5099e10342d683698b7e16520a0c0f102810d9e1b383690065) (q (ReplayFast.packedGroup 6 0x2d3449c81eb02920e045ae8a108b73232451e8125130a15dc5aa4503809e041401681aa89ff2c5c0f04381807e0624161c09116060782103c08303d2062410341e3858a0b0c25940cb8aaa1522039c07304aa078c0658a6313f2292c152c20b050e05840c581e50a7a158c15242a383ce0692132c049151506160a58274819706140f180730546293c526893d056a27d40a485031432032c10285b911aa073401b811f024a13fc4e3898b0256079c13280e500aa29540858381156116e649e82b513ea05240658081040a2b52281c205038e032c01f81f309fd0a8e0f18205030a01cc12a818b0a0614f42b185b9054628022dcc1e300e609540c58205030a140c29d8ae50362073c0e681c7162e140429e85630b722a3447945b98b82032c0f585b9145e29ec0a4804b012201e4020830d14e517062dc89468a07078428181eb125916fe2978a95022515860728b1c8a0707940f0828703d6251a0c2c1e300e609545a6818514c627e452588dd04160a1c0c581e50a7614f45728ac70362072451080510a06263c08f89cd01ca054c0824185969a078c039856113ea293c46a808102c204944c58255023e271c52782b5019e07341028061025629541c88a570b7e06c40c281871432294c1a08aaf03ce16322dfc2b5157e14ba2b0c1e3040a2d34030807304aa020c2b088f314020734067811f02ae14dc4ec8ab90a1604ac53b83910b7b060c53c45618316081412a85bd039a22ac15a82870a72079456585608b7b081412a85370a5e158c151c2b502b60a8a13ac0e10b6109b613684ab04e90a7e56f82ea83c701cc12a89f1148228c451b828704160a7c49c81eb03c614f42b185b9856a14e22dbc0e302250a7e4f88a4102c228c41058287146e01cc12a8087169a232408f89c300ce0ad414f81250ac22614565804f01ca07940f181850312079c0198aab1421081e10182068007082c00144ff80fe13fa0d6c061035915c603085708127032404944e980c613a22d8c20b163d077e04181de8b53021459343e1868a0f822d2c20f16650cf619e8ada8b3b036455b459784122b72038c05d00e10f3e27083ce881f12dc2074411896e104209ac081026906c603081b0812b01fc04a41e18106078209bc081026d04e6040813885db018c17642eb80c60baa048c07f01210ba603182e885e3018c17842ef80c60bba0dbc061036d06ce03081b2836b01840da411380be044a18cc0850631025e03f809684a312ec128424f8976093a129c4bb04a50df625c837c86f712e41bd437989720de2126c4bb0499079604181e48637021418d44cf896a133a1e6c4e107990a2e271828a8513138c14444d3896a134a1bbc4b906ed078e04181e2882712dc209440b896e102a206c4b70819164e2d885968b2316fc2c840138b52004a2b5c5b71641157e2b5855e8aa715ac2a945418ad61502291c56b0a4516162c985848a43164c290457f8b4a15fa2ccc5a50b3112962e484a48b1f16742c745278b72149a273c5c709cd169e2e284e68b2316f4273453f8b86139a276c5c109cd12962d384a4802713b40094539850e0584105829e8a6f018459f450382ae140a296c4bb15e514162618aa68647022c191409f810e027a0dec06903790c960458324838b01a40e241c180d207020dfc069037d070e03481c2822f019c08b407b80ca01ea04ec0870139026e043809a80ef019403b41418112050209fc089027d029606d8ad880eb087c57840738a5a01cc5208a631402293c102808103160344052894703d605240f0853f0b2214040488035006e010403a88f2814b298c5008157149e020455e88f3024a02944cf42078a6e0782052c0e501a2019c08b817314f202940f381e9145e04ac5718a76814b062c102806103c214e42dc8505014a060e1a08a7480e714b40398183040e27e446e8a37149625040408161041e0a1c0c580c703ca14fc2c8851f0292140c001898f03ce07b45108ae314a1081e1038a6713e222ac49689f5039a01fc0f5818b16a20782533c2070102299c53488d5127a033c0e68037056a052409284ff1316079c0f98a1902562954571c055071a0e4c558c18f035529a603081610102081c033828703162d6c0f281170a7205cc2dc8505151a033c0528ae314d22ac2571c1491563253c1a0894a951b081c5af886e94d307ac0014a678102081c51888c912720a1c0678149006e07ac5824a6583ce068a0c1c0730a5a060c4fc88dd146e292c0408161050e0174107818b03ca14e429f85b90b22141428f80cd014a140c4c780e500ce045c0b98a6906822992528c12b14cd140e04080e1028e04d20c1c0730a5a060c4fa8a3111aa02040b08061039a0494281898a88031004019450381ca013c15a820700ce045c055812b14aa140c01d85258b46294228cc33506b1140e06780870722294c52b8341014a2abc28181e70b6e027c27c807105f20cd4528418380e614b4033851900c22cb4455812512de039408b8173141202fc05580e5009e0ad40ad80cf0106081c558814502162a3405285030b6e14940c1812b07de281c1dc835c951b0d0450145198106081c03388c913e2033c0b08287024a26140728117015605cc5238a8d0b72146429c81e515c6003c5a54a8d80ba14140528a438682290a039c52d00ce01cc4fc8a37149602040b08287041e) (ReplayFast.packedGroup 6 0x79429e856301ba2c62116c1570412062c0308083045a039408b8255099604ac152894d0a1629dc55c8b17071a14dc0f081c903ce28bc1c7c18f0b190a9615285bc845b055c0c5806116ae253408f89e10682276a020c1570026158400180dd031601841a4822d017a05cc5ab894d0256047c4ef83f1071e276c1a189e506ba1214241830f00810c162018400845b055c104818b00c20c141c8812b14ee29f44a6822d068629fc10c88ba860b04ac08f89df07e20d245a742758aee0e440958a6e830b142c58b84f0806b08240c58185060a09d446e818b00c204940c2812b135a0e4401a4275860a0ae413a4305824a266a13ac2b302ae09d4150c28703ca14f42b182a084eb04944cf422d8566019c143894d03ca0ce429e85630a72095408b80270032037c5ad85b101aa0514061822d0135061608f812512c500d64cf89af134e05841a0894c80071584104818b002600d4455813511d222ac06e800305ba23ca001c0dd0412055c0c58061050e253456681e5113a14f40728563030a09d443781491656000a13ac20901ca0614033833901ba021c1824185817a2cbc08b413582ae221c47a8119026a09d201ac5610412004c0c28a990069061606c8265153e08240c581851285081e4cd812714dd061654f80d900ca1674545807b16b2005c1888185119214ec161839e806b2a7c4b789eb006a24b40a6820692872d345ac8943040e28aa464c947040e28ba0c2c5b1030a038410389168ac3004c4f8894b1192017406681250256047c51e8985148a270c2bb83911482291c5218157129a003c0c4894f1422051457f8560929f020c1058ac09297004c54c894a929b020c105828715d9252e0098a9f1422062406c89f1130a038408c8147147a270c2d8853b1481252655d81b29283085c49ac2b91175248e4558035019224b2480c363070923fe064894291fb23f407085b10192251a47ec0c9122d09d64798275110d23d60a3888691bb085c0b88261055d22ee06e82368b8f0a14158456196b215840a489228ac305142b081491269061649a818512f507e60fc81a48b7305cc08b4135913a23a42bb851d110e0a1407081348a772ad4298c019151514760b882170572098415344f196560782240c29305590e060f381e0860b030c0b988ff068a0a8c48042dd8572085c11b42c3842e05d45a442a3890a120c04bc3fb08d101d61dc8363155100d6032859c8027004c01a8a5c80e705c40338074806b004c01a8a4c80a3078c170404187f610c201ac01313fa14c40c5820500a207ac00981490b8e00d402088e90b7629aa028c01313fa004c4a1815701a2020c298820500c2004c0398b4d11d20734092812b023e29bc4cd89d502e2039408b839104aa29c429b851d14d9004e0288013146e27e452589410412062c0a480c9040e2884151809711b90a8e4a08a37041227e40a480c9040e2d74510420783da0e0204bc2a3006b00dc06382c2802701440398531040a004c4fa892d031600d44b78577136e025c08f88aa812f08144fa892d031600d4584896e806b03440a6803d0b71004e0098481040a062c01a80370b8d00d609289170aee047c49140138026235401a89c7156a0064574403582322c244c54013802600d404b8ae91175025e00980350316034410281190242081c437888711fa07ac0a4804103c223d458b83830a02042c04b802f06520c1416e4207806a2ba2009c18b02ae0204068820500c2171c4378207124615dc55a89170032037c093894d0722253c4a583410a0e004c15e8ab31291081e102818b0b8e04640908917129a012410381cf00f20c544a84207840a062c2e38119122e0124090894d01c602040308207126a2a7403c895106162524278894a840f062c0ab80d1040a07a410381e1056605e429d813515162b9414280ad015614dc12a82a69363036c544498f861a01e245dc86f113a00f42bb88868b8f03440a485b983d60b0a2cbc38305c114c64f885b9146101460398b4d00a22374092811f131e15dc4e6450389aa116a028cb4d00e6014446a8481824a262c2bb811f138d01465a680730b8e01840c58481038e073445d850301a222ac0ab88bb00a2080c0418887024e046447e889d156a00b41c888ff11f20d0452881a689032d34039853101ae171c03984811362013c2bb812b023e277c53389e3061e13544ec8a630b2d299e2bb804f01ae27642cb841b13b526c60ab80d101ae062c1018083010e0494095811f135a258c0338171072226bc4d38341035a107403a89b094c7105422c42ab8ab20aaa298c8ab024a25bc2bb853094a3079c57749398a66159c17645c78b7227c2240c0d700e616e42e38939009e03440ab818b00c2080c04184810a162c5c0f089d983ce054e0a9809a8903120445d850382a6140a240c33903d2165c20a84811202087c2424939809e2a2a2e3c0d70316080c2e381e103ca079c0f48285169a221c45d811900a2227404d8261052e0aa22e3c08701a2055c030820301062b2c58b8b11169a221c08c8127113a23f403381710722171c47f83451201172601181a28b830a14153451d9572170209ac1350a3a0792281c1fd0a05171e10f80c306720d44285816311fd13c620d82bd09e214a22e2c41b057a0baa0c8c1a3032211a22e1ca91082117061a0850a8b7301cc2dc80d10406))) (q (q (ReplayFast.packedGroup 6 0x175416b84b509c6139c2a9852d0bc1000e2e88037052e173400181dd08de09040438027002e0a2c49d814b020e2622001c5d103de12d427180030cee11e427385530a5a1892001c66b09c6000c25f84b50c2a16442d683ad09a1000e2e88037052e17340fa808b011211a425683db000507d604580870056005c4c540038482138c04380890006197c2f18604800712fc25a80b30116021c014808908d20fd41fd81c5000607d423d808f09da2a0449585930796198c337843f05a2102a0fac6350cb22a041b0865a83df17440bd860d03ea07ba296c19f0a590b5e23c85e083eb0fbc25a84e30c0e02d4053808b010e11ec31a82d7066d07be14b80370c1a12fc25a84e3010e17741d385d509a216b42a585910a5a07d40f7893a8c1b0a5c2eb46078b2216b45414605811e24aa2e8c6070ba21812305c96b0292243a2e8c037127a096c3078089052e174409989b506c618341db838513fe0ecc091860b0612229a306c5d102f61842302c605048212d430683ad01fa093c2a885530b0a16d41bc8a8306c2251a4c5c33706a60b8216bc2d706b925be127895d8aa616d4268494f810e253c0ff4959881a254e2cc854e8c8319042f74675847a093a338c4790c8919b62ec825b01f2188a332c149120d15362a6852c8b9b17342ea84bf033214b42a985b50c8100de01b82808c8712d4321465d87f21032321cafb0c83112c26745e38ce2178a152c5a709da1614152463588f2197201bc297006d1886221840c8c330d841bc4037927a00dc1dd836309860e7212dc08b011225ba01bc027002e041449e80870112176412d862f0bae186431a823f049e15442c289530cea022c1b08637006e05ec31c461b806e18da2ecc5d901f603e431045d98baa03f42ee425b84b6009c00b8105127a177405380171516021c04489530242047c0bd8889077a199212dc027002e04140598029037a029c545893d0162022430d85d90baa090412785490aa215542c2825b10f221cc12b82b11101096e120811f0256256412d849506f1186e0138017020a24f4336861b047a093c2a885850c86022c043808912a600dc32083610ceb04841bc464382f6190a336c027002e04140538a8b127a021c04489430cea254c3368133023e21d2336c17b0cd9254e4a98149120519d60598029037a029c00b8a8b077a24f405980b101120ac433a895912b919d6044899b04ae262c33a499b9102048c4d0498b826625a24acc959050e254a4c2c37912f7093c2c3c5530b0d25be1b283da90a708dc0ff441f883e12ca155c53f09ee122a145c4e301120a2c42982aa92c714fc4a8c599081507e619d81f8929f005c01481a88ce304cc338494b89c616424a3c08b0c1e00dc308461588d611d430a467d88e211ac33e463b88f218ea4a2c23f151d250e04580891619032e25f8241049e032c12d493d804e02c408b49378986136a16ec2dd09d924d62708590925b05244a2492386d2164424c840c91fb085447e47278e6e1cbc166872691ff020c101850a91fb06340df409f813e0a6404e431b86760afc1788b3d063523d619f82bf083a0bc2177c41d05dd23ce1eb8a848ac711c42b148dd80ce0e7a46ac3f90821232627b85b2910f130c1de827b09b5060e0c182ee8b7b080c102893680ab015408545af831207b4587459d840608ac56b8b0e8473080c0c481e903c108c611c80ad0461158e1fb840c821f039c09f4109821e0064084456186ca0e12172c45709ad0b6e16d801d05c914f629f84f7091d027e06b809e8a7716142d3453787c60fca292c365070d13c6250840a86ef16041b4840b093e0dda200c363076e0e1a1e8c4cb04e10e261b18388871f0d8c1c3438186420f5216ec58306f10a962d78379092a1342150c13b04eb0dac1eb426595f61342116c0610aea2b8455c8507001606ca103c053013907e615f82ff030b0bac0c1cb4300e1050602f833d152e044a048c14d012104d61f4836b07a9024e0b580e9027d01de1e88140808f0fec241404182d6045a01bc36b07c60f52009c13f028603c41ea40038026000c518804111aa0494095811f149a262c52a89c7006e074452c84d505760a0a01bc39114ae15dc527820f019a27d40ab808100c2011c49e8037029203745298341012615ac19484fd09f2024403881e705e608cc0608358808f03941c88a570aee293c10780cd13ea055c040806114a60d042b584f9008e01c401c81f91431011e02782f90a49010606c8a99131601ec093831114a9000e00180cd0006004c49180030ac2004c020804711d2000c0628264808f0284104818b153205fc023889d0aee0a84479404795322b344a088f2808308240c581350082011c1888206808f031403b804711fd010603280c50b3a2d6416e88fc806b0c4403d40038ac208240c580610106004c0018035024a04ac08f89fd12de281c4db857707222804504815b008202f45018341080101061c88a090412062c030808314060d042858ab9162e0e04072811704aa132c1c6853703920e3c4f5403580061584104818b00c2020c009803501ba010410b822d030615dc538815d14da0d040c2422d84ea060e10b811f126a2752020c0130ac2000c01a8209031601840418157008208b405e82a514f2060c200c50b162e07840f380dd04650a9601a822d017a055c143818b0412) (ReplayFast.packedGroup 6 0x16a0a8c0b70152008400a81510456026a180c0150b91054e15d822e80b7019401280670232226a012c2f3017602a41ae85cb0602168c012806502ba114c43f88e711ca0d0415e850100b6054c434405b80ca016c03f80c90a1a0824467450180ca239c1a080bb0172159c1788415083a121447744538602114c03285e90b7a22120a9c50102a517a622983b708a6168c18082f300ca189444182f7111a0ef422d45bd8b7a17f431245cb8602114c03480650cfe21e2180c5cb060217a422986630be2019c08f89d28be3008400a85f11356189408285fd878219aa2f8c0670cf2135401080150cd917be26383a08bd30be42e5c5a300ce172c08f895e8b97215422945a388a6008400a85a310a2198a2c6c55304a5114e01283df11b908d62678aa5049d00962fe8025017202a401080150a0219dc11a41f3831606b2012c5fd10b6009422982fd00d2019c011858d139e271458581cd137e14040a9892503e617a2280c021002a14022d7c2090b5d163608f80248a8f11e40cf825312a6104a294c2090a51114e012885b00ce114c08f89dc88a717f401280231616151c229858d0b960a642f482270be1172e2fe85bd80420054082458d8442073432645478042005433b80670c2a048c4e5402590b618e417980bb015200941ac422b852204fa012c5fd10b600941154153815200540a942a7854e23c2115c6050456019445e8069119602e401080150566237c0e384530be2089c2f4850185320412229c021002a19da115c06700ca08ac090889a85670aec45d422b80ce019417a8121113100fe0e385ee804b114c2fe885b06520cc419a82f3007e00943208282807f08ac01f8023052a1632115c0650576238446d82fb11bd00fe15982950cbe019406880670b9616f4430803f012b224409088bc807f01a40338065007e025428085470456071c4658121112521860348065040a080c46045bd80ca0344034806700b621b4431886f10ca217c2de8159038e0cec557465f80ca197c43181e910cd114e179885b08a5197e0f581f31161114e012865f0c82114a42dc5fd10ab19fc331468b92ba2bd233fc3b70c4917f62fe8065110a019c33cc11f12c117f617985fd05e619e417c82fd080219fc01289a48cff10041f88025134519e603286790c4e0ef444482f510a2220a33cc065111619fc032868b05ea220c42883b30cf12146179840100491a2e032888907e2198a33fc3ef0cc519de14b810487f30fe4236840c8ce312b4253839c8c3f187c466466f87a60fb2336c1050cd70a5c141466787ee102a32fc4c70c7910ce32f82f0885f10cc253842e8cc70bcc2fe44638642118a32fcb3d063118ae30b862b033e19fa32dc54b049918d631a885d0cb3052443a4635829a051c4304185833e11e42094005802200140c2463380ce019431a45f38c6617ca012c025002a0b82328c4c504f21362326c06900ca231c50781d31469191e2b1864592a60932320c4c30c7904a6034806700ca232c08f89c4823b01a40338065023a224c0948956823b01a40328123023a21e231ec0670c770d8c1ce46338cce06bc31940478862011c21946278c4e237405d80b700ce0fb4261836b073918e603380650c6f23ac09088968c6b18bc43f806700ca18c608c88968c5f047c092895a8c4f0efc2fe45bf8b7e06da312c021002a042a311c4c309b1187e0e388e08c3719440c0864c8c2b02e405482368c2325dc4bf81d910ed183e2c38af48c1b07340e48a1a8c1306b4303c01105e1181600a8023035117f605d80a906b917d6545801b037917be10281ac89d313a40d945ed842206ca2f1c3850215052e070814b026d17860c981bc8bbb0f2409c45b782be16da2edc01b02090c7610481b6826b0c7409a45d78bae03e407e86d08baf1ab407d87a48bab17542e980fd0bb5175607d80f90c3d17462e885f50332189a2e8c19f033617b22e6c069037e00a406145ab86c6168626584b28093012403c457f898a0b922aac4a104a1153624a8497130914b61b583a08a47167c24744f186420cda197c53f0afe0cba26dcaa10b2613c412740978116025a237c4bb0a990f2e26c84db077e115a001c29500050a6e2c985a084b310fc22585f6834f17f422186808323130426c40038006064432480370c5e12fc49e81a70536190425f84b50c1219c404485ad0b5615542c884e1093a137c42d885110aa0964104818b02be038c5a941a7800600dc3178609127a02cc0538029034e17ba16bc94900e1069e11281bd04662724519825714b50646001862f006e07bc0c884c309b20b5c32386450c1202cc0538017005217bc11981a7044a066c0d78a0a85af02d4053845106b9064601b8106800700dc0c8810700061a2a0c8c00303221a2a145c1f31275064601b84c3126e064426c425b816a02cc04582a283eb0efc49b41f1857e13aa0f7c0b303bb00a40de4191861e02d4053835c820f0ef449b4003806e24f404585d103de0a5c00185d70c72041c30d863b096a138c04380890266139c29181f50c62023c4908119029d041e12d86370266022c0438017011227cc49581dd03da18f40c889e8800724f401b85d1052e000c08381f108ea096c31184b509c6139c2a9866d15e907c625a80b3010e00a404481330482138c4f9892b136a07c4273855f0512095c0de89ee820f)) (q (ReplayFast.packedGroup 6 0x674376417f850e0cfc22f85dd02fe1f4a495c363071e0e1402b8a9a925310041db805707091d460a68750919305340a389288b470d0c2d148398782135a17ac2f512111ec648c814912e11e160a4896c85eb05244b4429f9226242448a8343030e0af417a829e8ea3051c495443b887620e43a684390ea11d960cc819b0f611d2e464848e8877112c21f843b0e951d663ac878503321d923acc19d03361d6241cc443087a20e20eec1dd018518de4c58636912b2254095811f139d22564cd8894812b025409589609337048446f498b8256047c4eb418f831e2c2a33bc40101ca015c33b4989884212ca4bfc01912fd0a26120828882df05bc09f459d831207a42ce497f805e0b7a47fc119121d00d606d80348fff25fc0e180ed017a045a36ec22d05d6003600680110359197632e87ff02f61b1a32ec18102f21b7232dc32107b506ae0d584930cb906ae32d84ce80b301640d544dd898613721b3c367070923761b7839c8abb15741e6406b80d6237447f497f832607024bdc08703fe17aa4b5c0db00ca05d45a342e986760afc174433382ce044a04ec0d7068e0ccc04e801d0645258608f89be819f033c038493b853a24ea4adc0ff0ce924ee11f828891932324267427780d2019c264893b095e09da163c4c312b502ee16380ba92bf12d457b495d883a23d456f81b4853f107414f803c8a7712e429d4923896e248a4adc3bd09ad255e0268078929b022404583da92930454338494789620f42255c4a9095603ca4a2c42b096524f61ef83f292771324218463187c609d2317c62f0c6221fa3f3c4e309be1f9a497c4e109c61f7a323c4c70c8d0a2e524828b142d249605380b3045d1e1e14e87868b430dac2d04921913e2316444811f12c9227e08c8125113d078622f81e08c4312ec310460d918a22d43068a0c84bb09741ce48eb848a248205bc069017202da1c9c393071a12ca462c8c511d524861238032918b074c0e388c491ff29840e68a3e91e7132c1b78247096523be1b3803302020e1a475ca330c1a235a472c0570215237646e8a3303a2235a136c4b301d60e7205bc067016e0ab413648dd839e0764462485b833e216a46ac39d0b720e5a467c0ad01560aba466c4c1078a219e22884d68cbb219c206414b87fa052a2c9c479096e067c27685931542094c12680f5094219741c548c187720e3a455c4af0121146610185188b0f161c1bd489191221522453c5930ac5198e0cf86629147254c27e489b87760e3a3c6c4510a89198e3c687628b930eec43185c9071d160e27688830b06198a26ec3bf09b9197616484108a8315042cd46458c8a197214dc29b091d225e07e824a891b089424648918b160f32445c0fd1105221607e8252869b0d34192424b847a220a124c249049600ca441c4bb151d21be06b835c90d30664126486386c6218a3e3c4bf0f8d09961328491093a25ba32dc5950b5a128432d4867892e1912432c19f033a1bd2431c3bb0709035606a809a84cb12d41324717888a1c5a312c365070a1494160805705bd099613284ed092e18922e4c2c901ea1722430c1990e89172639285c890b72564129485584860a32377c19f033a1bba428c1bd0861203602c82e08f7f03f42a647bd83321cda1bec97b06f91e360ce86fe8e4b254c129458d8b1a139a1d3c3a70b0303fc2a6c54d0b011ab62a885530b0a139c24d837a84cb12ec132453b8a760df2351ca91081919fe57a824f047a1ef233cc23d0f7d19be0bd86c082db05b4156466d898e0e5a335c4e30bdb12ec4a2458189a216b42a585810bd9198e25183788cbf14ec1bd464d9542094a323c36f09650e8625683a08c830dbc079463988d614f2312caa1049d188625a84b90f4d17f62a98af48be32bd43ea45ed86f2128c12745e989c6137c3c645e38872191a2eec161129905060b3814089fb11c427e45cb82c61772177c34305dd077e10581de8b530cec2d443e182d20f8219ec063067903860b780e08b9311b446a45638872158a020c0e9008116f61dd864080ef05bc03b45a3883a00122bec3b91201145e09d815289fb067431044e9842a070a229c0e5003200bc1c782e087ff06340e043d788e2102a1bfc2bd05d9001600284e8863b062c18e422b888208aa18cc22b101a112c394422b889a11243a641e385a20b3c392415386ca0f5a087c16f021d054625981e302970ffc019413785620a3c15740e1869a19ba064c0c901c21a7c0ce86a281c306640cd86ac81931a3434c819f0d1d02ee00e82c10bc5027e072825d022d0246263842c80ff08540df405b88ee102a01ec41d0bd9009601e8453004a04940338065024e227a01ec663004a04941f8806700ca114c02d802505e622840ae809100fe00f442f40918682019c03280a9002a02ec04f815111320ca4199888f057a2274070814707920c642be8136807b019c032845300b608ac1f888a102ba009417980b7004200f4064850311460bdc44c815303ce0a6414880910baa04fc27e837f111e145c479814b079222720a9c06508a6019c034889300b6106c1a0822b017202a41808891007e054c44a448b88e2122a01fc187007d01fe03f808300ca219c04080850152019400a8151013e0ccc4554519961e2c5c47f4501829a051c497445382320092115c02501ea18ca05dc0bb0152146202dc025024a) (ReplayFast.packedGroup 6 0x15ac2a180bd121a073459a8475055502f605e82b2836b03340da81b7121207440aa891508360bfc36e820f085710ac488435986620d620dac433123605d61a089148147028c0db890908360d040da891b02e605d44818257122110ce0b98480885705c424041b7836e10ac42e82fb086510ae0db80bd00020ed448f890f04c6070c215875a8953097c48841b7920606dc2044481823e240a21ec90b120e24340ff81e90dd910ce05580bd0be9108e2c7857280030ed4000891d017a047c481890f0846242413181c3037a109c1c681928847107c08f8903122a03340aa805d02e22444109816b120a02042838ae515c2065417782f100de1b4a0cac41d12290006487841f086e11f405e80011212047c4818263037a070c0ca8090883f0d0c48a400183a208440aa80cd00020bfc48a441984aa06f2192c0031216080c106890d123e03741a58b38836f06dc48142698656242a0dbc03502422462007c5330ace0dfa005c16500be095c0048507159e2b9400781b68013002400585be84731054179891500c62c920fcc201042a085c48489110316095c0db85130b6d06860ac815b032f240c134891080e301c406d885c80e306240cb8915084a247420a80c5015e00e417f81d700e207e427c84fb122e2bac06e8527121a07a411c81a108ba011c16083310649102608f885c87db047c1ecc11712050ed609589188743243c5648906872b019406c80c2867b0bf41f889188657020c10585068413082448543298722246218bc90b120e24340ff81e903aa1bda045c3410116246a17dc263121d097e12f890e83e7020c0f940a5814a121c48e42e9839e071c0e6891d120e029442e42d7883a0d0c5708ae505d6004401e408b8676245c045896a82630cc44894001883204c4000800b05ad0b8e0b881170722006448c82fd05f62174153c9b112390a8e0ab8041120909ee12c891d04b7072c54f890684b30364121c31300f507c620e82bd06860bc20f7c423083d07763a8860a83531f14401829d0fc9069e47583d08293052435080fd0d3d052607c80fb0ebd043602b810c826308440e88b3a81df03f407d86b0818f031c0c0817b0d25031e38d81790d2d025e077813e8113187c04b81310112187c04b8131116502d63e087dd053a1fe2059c7030dde1c72053c4c30776135a04bc61f03aa075c0e588c28113073c457407d89c61f62018c0d900f5006e00d803105c101ae07f8882805714043d8402981f2099200fc0970cf9000e12c8002802f047c4e84003805602cc05381a70006005c11b894e802f180400f8003014e02cc11781d703b20174045808700fa005c0148089034601ac50d8a2113ce287c4988a15037e098c12f833b057e0bfc063841513762874175815f041613ca058c66512cd007e001827b003d01ae05980a7002e00a411781a30261007e00f80b1016a029c05981dd000610dc05980a7046e01ac3004003886e19441478002826307440ec81d7141504be19d81f0822304bc09884ea808f241c2048912805700ac0538017151500ae015843d0d0d00ae05980b1035200ac2648136805705240158047022210dc12d83a1085905260458089086e0f6c25484ad04b610b2023c047128600ae01580b5016210dc1f681ef098e00dc1f886810546090a01bc363076e0e72015c1a9006e02d405980b1010e00ac00b8089086e0e541c8894d07da07bc1f786810546090c1b98385071e0b7c2bb82f3054e21c44568677029212042f342a781160ed42c4856d05d223a2151c44106a6194a121c6690d0200dc0158017086e0b8c330831705a2194c17d88f6808f090c21b81a90162009c08b80b50166132413480468487105401b808b0112223c450889d07920d0415f84331142022c44e8089111e0f2415182430ce50a8e045889d010e217c05a80a70056005c194832b11320b7c466835a835306a40d341ef816a02c416383ec835310dc0d484c1016a02cc0f780468353022442a84370ca20a9c00b802903520224341864b0c0218b40ce82a2854f005c01481a9010e21ac46888b703da0a9c45b80b3014e075411b88d8854f02cc053823712f50a8e452828711610a1619e8b410b95090e045808907b100de21b85f7006e239c151894d0ce6022445488d3098e090c32482a7050e23c2121c0b300520a14257824310a10a1625983fb050a1a22151c0b3016212a425684b10862150404488a911a623c414682a28a83097c09b42a7816602c432482ad02660a5c2f342a3850e1922142c8d3011623e422f88fb016a02cc1514037886e130426c80870166029c00b8029086e00dc32881a91172214c043886d11a607b449285eb03aa236a01bc415050a0a3c01b4285816600a40de88c7002e150446981cb050a2b44294428591a6062c04488a9010e21b405980b103da16bc0ef8285054d17de2fd843d887210f42fb45fb8bf602cc00b8029037e231c0e58541835222e21b8c02f06e205be1ed816f07a9104622387d283ef11e40fb854108211d86370819d0d391c1e38387ad03361d823bcc86510c21de2250c4a1049906ae23c81aa8da700440d94207866a081a357c6d301fa1aba087c3db021e0f520d5c19f03551f4e0ce81aa8ecf1384276429b8536104a30fc7670c3e22fa3b3c767039a072451247679426074c51d475b871a17822eec7670eb6)))) (q (q (q (ReplayFast.packedGroup 6 0x240c0af808100be00c4285850d1572159c03f890d05d202ba03fc011120600f44848073121e095c4888071000206ca039c1e5122901c648a8343007a242420e80111206057c040803101be09545678061922a004448180df0042009c00080c501860d241a3891b0282245a01ec02d00e200f4068807f121900f60968071007a00b403081e0807b2454008802d0686247c10e803d038901c601680710436097c0de407180e2247403980d1121a09641074073882a2444038891d084210940398915123e07961a181e18022240c040815f036f037c0188ace80e7245448f83430022240c0af808100be00c406f802f005a0954039890d01a206f4588850d0182242c5618567050e04e41e38465064e245c15f82f080e304b400889030042009c0008437036e087403881df8672076610480c280e300440968437036e08740d6890302be020402f80310a122a5403885b6836f12ac455842d095a03ca0d9c2b9055d06c610b890d121603440e681f282c700444818021004e000416180dd12222ce412b8908826f004424040ed8a260c72074c395081101ce10a8071805a1062036c03101be00b4567806184aa070201ec2470c8100ee28f8565162e146c572818b04ae077c0d882230a71004648a8011007a247c10e89091216062c00c80ad0432243403880e9120a087c488828701d60a3403980df005a10f401d81390a3e2c5c076403b80320044056803d123e08744848219121a01c4485806d031600c40d98a8b10ba0184068807301d2241404083c7026e13ec588833b05ce245c0678a85007504de008803d123e086410f80eb01d20a34482891112160a1c00c80ad121a08744848071087a062c0168acb01db29940ef4071839a2a2c42e406d802200f448f821d121201840748905043e244448582870316086448680d100e60304040803101be00bc2958ae515962b0c28381e502720cec22e80ec807b04dc295801100e2243410a890900c203a4482890b031601cc0408031083e2c4448a803d04f601b442e413781d224140088071121a085c488890b050e0854484818b00e6030401880df005e2b2c56181e50272117422f80ed878e0c9c48b4071922a01c448480d1026e217401680eb01da058c48780e9120a03ac0768031005a098c0f081c082c7076448e890f04c607042138988826f0044056853080e30ba4068807112360d1409b403f81a2107401f80a5120d04de039806101d2241404080310a0e2b842858ab9122a1074057c607007901c620f80d1003201c442e8487054d01c6039806101d2241404080310a0e245403882d680e703a40ab890480e30bf41944011922a004448f8137004e0084000807301860314038890901d224140408031083a0d0c0ab822d0c1100460398485000203ac0768011122206dc0578917082a058c48a40af88c202bc25941b780e6120a0b1c137004e0084000807301860314008891100e2242407489050062037c19d81631236055c04085710dba0954171416380c202040b185710a12095456381b6826f009c010800100e6030c008891100e22424174890d121e098415c88ce815f09ac09b4073802224440388909015e01cc174890d121e147415c8291045d01ce0f7890b067202bc008891100e2242407489050062009c0398349122a247c48d841d02c607ca0f7c011122201c448480e901da06b41a4834707ba07bc105820f819a2172105c905068e245c1a4891b0792247c068890d04160964217420b9212245420e874083df0ba448681619282243a008c0e9120a037c008820b158e05841a8834f1236245c2e58287121505861058ac7002206b4074890500e2242407680eb004e083c20a81ef122a2474109890b02c200c406f802f03160a1c0f9852902720cec29583c7122e2b2c193845d03c9084e00081cf03a224341ca885c841f1214008420b802203a44828161010200c4038890900c206b428480270042000419c80c302ea246c2978b4901b6243442e81cd090a1054294890a835b00840138001018a2bc2008c0e9120a01c44848021004e000448f8011018a030c1a48347122a246c48b83c911ea108c1f04011923e03a4482816100e2242403080810062107c2838ae1122a10740f882ef05e2244c1798011035a255c037885c80e30bec03841e183c2247c1a184150102131c2598421123a0bfc15184ee8413036c2044071805a06f2018c031040200b40de803100e2247c10984a880e30d2c01882010042009c01680010186242c1058911037e01c41d041e1885225120dbc5c70b95061e0ad8910819f073406740d9843e0364589417184322bc20b5c20d03c1055606d807a817b2ae418e403b8076244a051c2f3062a0c2c48e85c5122500c61048908800306dc484800110ba05ac48e80a3121a096c0188919017a048448140bd81462434000885d017a05ac48e81b7121205c454f8911120e083c0c381b5036500c6051890d000221741888030817b14cc2b380bd02d62474000885d036e24241798309122a244c20d837e814705ac48e800110ba06dc4848155039e081406880bd05e60c2448a891308360af436e8939014506d620d8914817b000405e885c82d7000442e8313017b02ac03d40018856047c48180cd02d624140408173123606dc484820f036a01840aa88491096000448789150682) (ReplayFast.packedGroup 6 0x32000c00900020bec08b4005922a001c0048001000a09541ec815900750016007885d001603440188909040a073401c80470022247c00282f9122624744ae8917068e020a01cc41d007100ee01d800786760d0448b8007123500ee005803112120814007885d039a0344006803d0073106c008891e800f0d24007885d000e0bcc17c833d02620d5a003c00b00622424102800f10ba073406885a3123e004420d890b0a5214cc562856709f20bb400380ce8063003c42e8009000200ec1f6400b921a00fc038800b123a018448a800f10ba01fc48b808312260be448a800b123a018403f89170106244c15e8011123e0d0c01c800f10ba01741758ae102c22444066803081070c1c1ac407f801e217406680850016004448f8211122a0d0c007885d00ba058411881e7030e242c285845f031613fa038cb01121101860608237007f0aec4874039801600e44848011032a247a01cc415007d002e007885d0016105401c807e807f003c01f885c807306d4005c00f10ba002c034890903a217e4487800b007202e45894039801e217421b8009000209dc1f6400b801e217400581d103ae2424483803b1559002e005843700e210bc001800f10ba000459c8339122a0d1c1a48325122e246c0308aad120e033401c4061801e217404282ff00c203342774071801e2174038807f807e2422039c193037d00e6007885d05fe00e419c818280e3002c48f800f10ba084410789150686011e17f80048017000c005400f922a01b448e80711212106c023890d039e16ec48982f71216003c2944047808e247c036891d00060194005c001001501c6023891f00da247400180650002087406d8af0808f01b448e8047082e2452023c06d123a16ec01a8919008e2424038890703960a7a038c915068601b448e85bb12260bdc15e82eb0aea2ae40238909014a2434485827b0a51011e0388685122a0d0c036891d0b76244c17b82bd05d6159c031890b041a01cc0d0850d01a2243447e804680e7242c036891d09d20ffc48681ff120e07540f486f880e301b448e847d00060194004842f00e2012c0c6803307fa0242038c47d00da10bc023c06d123a16ec0238907122a0d0c48982f7057a0bac2b78acb01b6000c000890b062e062459c8215068e245c11981e702d501b61898154809b01344c7406182ce05a40cb403f89d200ee4878263090100c6485815b0655004648e890f00222464013c30f0a05004600880db007500461a5891d000200c4008890d040a2474013890f01a20d2c01f8919061e13541ae845907e2105448d891502ea0574006403f923a090c01dc12b10b9009e1a58001004e0ba448440319212009e10e84250b99004610c82b3121d002e06e8170801300bc0088903122a00ec482800906720d0419d891b122e0f4c19180e106a605542044009804e00fc48489150022240c0188061001201b448f841d0016244410b890d12160ba429485330ace23d40f88917150a244a004c0c1007e2424004891b122a004448180df0142034448681630432044c48f890b0a2a107405e406d807e242400889030062037c10f89111216059412b8b4480c300fc4848009123600ec4828011120600c406f83d3122e0214030806d123e087c4888165166101b601d89050012246c1e98917078e00fc4848915083a0c6c22f890a80c30304004891b0022240c06f80a101a224340b182190226247c485850f0af6018201fc027007e242c0418031042a243406880111206086c48881650032047c42e823900f1018601d8905122a0f1c1e985a9122d00fe0138215121a03440088903043624440b2890b010601b2013c009123600444818021004e00041a481d8801300b4004890900e2086c20c8009121201c410d80111206059c01880df00c200fc5674061805a0182038c009121200b4038807301a2243410a806180c210540df40739222037c008890300e20ccc288816700be09a2038c0091212095400883df00762414078802d0bde0702004c0111206002412b808b12210026038890d122a01cc48f841d00fe004448181670062037c0308009159d022e038890d122a01cc48f841d00fe000412a81b3121d01fe008890301be085c485891104ae03b41994073807e01c44868219035a004448181670062037c567811f11fe095c42e80d9122101c6008890302ce245402f80310032034409b885d007e143409085671232028c03c403f8106242a01ec41d05d20036116800d05e100ee01e8911007e243401d8011122a240c038808b081101c601e8911004e00fc486803b00420004008812d005e0064038825505620924320407181020044481815f007e243406881b6807b00fc01e890c807f00fc48f80111206009c000821901d200fc1a5891e807b00ec068803d1212004448185a50022240c01080270002077a01dc0d1007e247c01e8909002204b4255890302be245401880df0002087c488890b04ae0a1c01d81e102720d041e3891b09ea0dbc573403f807a2424008890302be020448a8031083a0d0c038807f121a034401f807310ba095c0d8891080ff01c448a803d12121074008890303f2242a038c915007a242420e80111206037c0108027000201c403f80c501a20184061890d04ae0d241a38911121e246c48b82b90b820a1203fc915068600f4484841d0022)) (q (ReplayFast.packedGroup 6 0x25944d9897d135a263402f818902fd020e04180f3828e02de08c89b8810725c44d0897d131a26444c381c70105029e08480650baa231204bc0f901f61e2a023c2990d62005c14c8291008d022e01883f2808f1b6435e823f008e1b540af840101ea041412780e50aa616d401b84bd09861344373404781de025a018c08b02f20a6435883bd05320edc00b82910daa029c36b86b7008e00c434540a7814e043c35d40a7812e1efc06640978c1e1862045c3b7077a0a6414a808b0d7e1b143df86a881170edc3ce81670b021fe200bc08b014e0a6400b8073809203ec07c87a88093025c358401780e6022c05b83a300920a440538621002e029c132878f0f52138c152407385320124148808b014e005c03940cd8d5e03ec07c87a6816f14dc04540a7876e14da04cc7870f1d022e14c817280e71b9c3dc87e9105a138c09c404985320a4402484c306d618c41f183bd016d012614a82910532005c02480730fae04b4039c09901161ac427180730f261e5c3ca84b90a7e166405387910f1a15143cc879b086e0332053c4b905960e9429d814d065d022e045809986d60eec0b5408b89c602642f6405189c603ca024c4c3002e0a6414882950092022c05384d7058e0e8c02887e7026a052c07986b102f61eba0a5c7a90bda03e436a41358fba04d40968788826b12e4048858281e708fc445409981f2025e07e86d481170a541488299002e022c1dd810909aa059401a862e80a30ef41dd813509860dac14c82910702196c1f58097027e006402884f101320d72045c04909860dac0b7865b01e6022c0a5879c811710dc25d87e702d2056c3a7883f0452022a0adc1610dca1af43b0823f02b505863f3816102fa20dc3a48825033a17220b4c7230142200a0b0c4bb01fe169c4418585094608fc1bc87d9074a1f8209cc0ff0bd9024e25c84bb0e09012626183bf0a8a03cc0498545086e1e34024814b02c21d5409c875282c31f9c0b0816901421f920b4c23f02d21b843b0815a82d305f4050883482c31b940be883682971ac4039c17d0f5d01263ce80750fce151421b84bb09ce154c39180a10bae2bd43e7401785320a4414a84730092132c0b080170a8a01cc049814a80e71fd423881790d95005e0b483e30532005c2398073104205b43d04171824a23b20b1c4710e65024e1b5865b01260c3c1ce4073852a0a4414c8017009205a41f183eb02e20dac039865b02c501ce265807282e305c40b140738126025c141807282df024c1ce416182de05a41f483e3002e0dac0b0814a82e30dac1fd865b012e16820b7c16907c611cc14a8471103206043f9416185320a440b0832102de0064170886f09e105b640d86cd074e205a0b4c47306d60f540a5832108e2207a0b1c47108d6058a0b3c3bd100904b60c081790d71043e048854c81e70f8c0b34049802e11cc14c8291052a012205bc09307350126238846b103e200c1b588290dc21f943d987c5107e03fc32d867f025a15242ac893a802f0dac14c829102e2005c44d8183021d005e14a80170522012405b829902e205840ba84cb06d625340b48187071e01840b2803311d6069c13980f3037605b20c3c29105320dac087817103070c840a54169802e0a44024829902e2132c1b5816902ca14b403983eb012e196c0a5c46b08e220fa024c2950505005e14a827d05220a54154817100ea0dac14c81870642063402483850a4a052c4ab8453002d01260b280170092060a0c6c1a908da1edc409884507661f1c0c680f90dc906364b7868b0cf1061e1b5810f07b60e2c04985bb0c5d060e4ca811913a105d6265836b048a064c139816502d105c614c8171077214dc0b9c2950cb905c614c8291052a05c431283b70cb905c61b5810f02de25fc1c5416b898624ac1ce41698a4a0dac265839d01ca052a0b3c36b04ea024c1cc41658722024c13a41638dbe1edc419883d074e209a0b0c31f06e1057e1b1892882bb035c103415b88da19120acc4b90d59052e082810900ae15820a0c1030202052a09cc74f096e11fc23584df086e0aaa09bc3bb013e1412098c451032101de03b839c825f11d42764113833e178a078c83102661b9a00bc01711c503b602b859681d30e7407288d481c31c942b140d9833a1c9427e407384e209cc10d8072819f03e412540cd87ee016a062c4b905b9027e1b1838f070a015c16f802f058a0e5c1ce8173022e027c2d540bd896a2bf2057c19d08e212e429f84ed1526166455083750aaa13f2050c19d014102961b58380814312ec29f84e70b32154c05040a388f2067c1b4854b01431284206409b80ea1f2a048c0f901fa1ad200ec01d080a0d7c2ed408b89be18e2042c08501161cca046c08d03d60a2a045c727010a0b2c394408583c61c9a041c0d1056a0a1c2ce407f810a04ba038c4ed0932102a014c0290f3d00f60ce803d04a5012e025807880b70b4402d406185b20e2a02ec4990b29011e24b8493105e1eac01fc743033a228c126403d92a6103a01dc47108210076017801d020900e601886cf01f21e8a018c0fb01fa1aaa008c0dd150d003e2a9847509cd003627882d50066100c005c32108d1002606b809a800f12bc253826e800b04243174001801e2174240800501ba2454007885d121a0004484800712360e441da4007840a003c42e81cd0682057400280c50072) (ReplayFast.packedGroup 6 0x2024270880b00fa126440382d105420a3c14886c90fde1dc43cf8227011e067c0fb4021860a00562ff80250caa02240348015012a008c01085bd021600ec0838279077a18140338065119a17cc314867b01fa067443b8955024625f2044c069004600ec04a810704f206bc31f4069802a008c01085bd021600ec1de806700ca027408e889e8077189c011c5ff012a00ec0588023052e1792011c06900ca008c00a81a3017202a41198089086e02d42e785d30356177a05ac297012900ee01d80b1852a025201dc301028a00ec05c80a90466019c0328021002a185c31580b0807702e4054823300761744033806500420054058c225137622cc082811b016100ee301803b0c2502c6034806512e621dc0e68976815f260443e81c912ed0276034811d130d025604e80b1160e181404a85ff00ca02d445e80af0c2a237a05ac0b70bfe073430a80b4816f04a404ac06700ca008c04a8b0b008d025630a85ff00d2019c03288950256048404a81c7112502d62ff8069016a048c51181c9147102d60348067137607244e040b18bfe01a403280b9015208dc3028088815f01a403281d3038e232a053c3690a96128427e40a188e210e41fb8950813b0274033806501420ee431b40a180ce01940108015021618ba04ec6330042005408580250c36019c03283b70c6d026e1c188e48133286c26a8a22812f0564127849d0946197a048c7790e0d022e058814d028e249a040c08104560c64221872a810f07a449940838dfa089c390407f91760304021406b89c61fa2031c0ab017e0d72024c6630e1601160cd819d0ec5010e06e835c807300e440e847b0efd00e623c84770ee900de22180a0806717f42cd40318772042200ec8eb0066100c2d54017853205cc00b8299006200740318083006e00e407a840100d6012407a840100860a74120804501fe155c2b485ad12be1cea021c29d07461ac43d587a9127a010a035c0f50802033201cc083003a00dc14e824100c6005c14c80390f72093c2a4855901e20a2201cc083003a00dc00b8291006224bc14c84b5007201ac14e86b10f5604cc144855f0ab6139c2b4808680d712fc14e84cf0b5a156c14486b102661eaa01cc29d0242032a01bc083002e0a44497806300721fa425f80370f1e08f411a888300d611243ec406b80ea01fa01bc01d01060a4414c8063052a00dc01c87e9002e18840358109011501ae25f892f013202d43ef86bd047a0d8433a823500d6152425284070351022e031829100720a5401b82a904fa265201cc291053203d420080388107007401b82990105021e24482b6810705e435940458482152c2ad824f051203d409984010089018e01b8295110d011e0958127024221ca022c82301fe1eaa01bc01d00620a64022803702f21b541d686e6806f057c200810501ca132c01b404580620e8c14c80630522005c14c803107460fcc1f38143008a007402381790d61011e08482c7086e138c02381790d3a02bc370404790461b540998046808b005c148829900620e8c022892f058e018c21b878f0e2a1f7405787e4810310fc18c407f88e211cc3ed404580620e8c14c804502be1004082894901050116018801d05220a640bc86b5075a1aea00ec2950522011403f801d010e0a6400b80310746018c20080f501021f5c402824f0a92162c36387fb02660fcc1ef83cd092a08d2043c23b047a08fc0454081803a01fc0228291052a0204043823b047a022e2d587ba810f0a541488299002e00c41d1804500c6079c04087d5080203d403f892f11061f3c222847701361f22040c295053200c41d1804500c60204402408391e60412040c045080203d414a8291002e01fc11f892f1106020403a8083088e11dc38c408388e61fca040c081088e113c3f640818e2e1c7200ec2950c9e0074201804500620e8c253863d12020b14200815f00660394338401d8102011414c801d080102060228031074624041fa807f052a0a4414c801700c60b2420081e707f624bc07a80810f9e200411f846b1105020625d80f508e214fc27385990aa6102c21f85f080ff0a543ce406386c605aa02fc4710141011601883a307e600c400b829905220a541ef83e702861fec084892f008a1f343ca86bf026608fc07c80470fee0ecc12788830fd615242a883530b1614843f883cf065a053a023c0f9058e04ac0368874808b1b1c1b080ef0fae1e74099889115e9010e09983610aba0a2201cc0910f1d00c614c80310072057c2008901020a03940738043137216ec08f88ac808700e414c8031008e0a54480815d0802057c08280e506c605ac01b84cb04fe24b201cc0470062005c14c829103ce042404583e707ca050c02f8067007225c44d4808100c600ac04e81fd03f605740ab89ad131a25f44c889a306760afc1018189008a0344088851880730a4414c8143012e00e40998a0500c60a4414c8097007204cc2ec8143021200ac04e81fd03f6035c0618201140e27ec4fb89ed01a2010c0c4817701ee01fa02fc291002e0a6404583e7028604240238031052a017c15482ad042e0954100821f005602740418097016e04cc01c408392e225944c889b3135a02040ab80e301a20cfc567405f81160f9c1f2804700620a4400b82990286042414a802b010e02740fe81fb01ae029c0618083043a119c07989711342))) (q (q (ReplayFast.packedGroup 6 0xe3c07d843705920004015802d0082011c025c7390e1e1cdc33a80a10a9d011e023804a808301041b5865b04ea16e41af815a80971cfc2a380170de5011e1b0806701ee0a3c386402d8d32151c14a868c8057130c26b804d1546006402340019546130c26b8019071e1e3403b80fb012a0b8402980010e5a0134016865900560bf43c2402d9546130c26b8019071e1e3404a80fb009a203406982950191006626181588023130c55181590986135c008801907521cec1d7872d060e0e2200cc01107de05442618aa302b2006401680fb05b602144d140199546130c26b801102b20fbc25d8437060e03c40478389038603ec4c3884f1352006420e82aa805b05641c740198d36033c38940118032130c26b8437154600b441286970f861cc43a280f90cea11dc2a78aa10b32004439682cd00e1004626184d70d2e03e433a854f0b322a8423b84bb086e1e343a3866705921584008402d954600b4061873a805b2a8c05a810901f61c3c397873705b6021423b884d0495006639a84c309ae10dc55180f101fa006409c871080331a744ad854f0aa216642c2874f00b6127c05e401181121cf2005c70b00130a5c01684c109ae11440048155001600442008073003201bc0058011080222241d587a88033130426b84510f3d004600584c109ae11443d7879f00de0ebc444838f00e5002e55184c102b1002601684c109ae114414b800b02aa1304004863b0012042402340098096130426b8451101e2a8c020892b0212004414a81a507e616e400c815700121084045806f019221da008caa30982135c025892b08a2042402f85b915f2055c2108011015d017e336836f00c6045a025c0f5071e175a005caa3005a130414b813500e60a5c551802d0982135c228813502120674005807b00f2012c055801912fa045c090400b852e00b455184c1001604d408488470019002e26084d708a210dc037800b00bd00b655184c3005a03a444d40d390ee04ac4be402d829e151418989371546058402082970212057426187ff002e069405782b91652034c08b802d003200bc06f836f01d612cc0b2840502c611740c581670b620354045416790ea07244b3416590f204ac4c34161852e04240b0804682c721ec0e4897482c3053c189854480ef010403b839e82bb0a5c07a815d071201ca0aec14f060e15120adc36f04d90486090895482b303a4084415781d6191a0a8c78d06a9053e26182e4826b0d8c074838680ab2be402a40e1826a03820a6c6e301fe20aa081c4b70205052e20887b6819b2bd43f040af815e03340e981cd12e503a61b180e8828f1edc03483f8828b1304433414380d2133a058c199016104ce005800d101d03ee09980fb01fa1a3a0a0c4db0ecd04f621f848a82730b4404b412f897604bc0cc864c826f036424c800c826b1d6438086eb033e1c4208cc0490e9e1e040cc87b2819704a4516403788e2067401b849d0bc502fe0ce822908e2248c0654083823202fc09a808308e2017208cc049017f04dc22d80bf021e020c0d282310506286c1d6812b0232235c186857c826f043c09a82310506298205fc10f026a08c41418a61017e297a09ac069010708c40d2808302520a0c50d411f937a047c45a41338d2a03e438240978972025a094c049025104b611f82410e0104a63a687650efd049e23a848c821f043c38e82250ed1048e0638443015102ee0488181016702ec059879903321da208ec0c902f6024208dc3bf00f601e40558019022d04663bb87bd0f49039e23880e6822312ec2c64047808e2482052c0190149043e11482270ded042e0c08798820712ec384403b8ef605ec3524029899223041dc810300c210c40dc80290075038e148878e817b0b441bd4045852a042c02280dd00d206ac20886fe80bb017407180bc808b042c034870b008a017406e84b51522017420684930c85042e06e87810f661d3c03482250e96123c24b859f0a9621a207bc0ff0b0e256a079c4e30e29034e4c18881039225e2041c0f30105013e069804e81e708a4112876c81e311cc0b140ef88ea11c437b40e7914e13b2072c4b70b85038e24980e2809f0cdc03180db009d038e25b86a281bb11d423984710ee5035e59b80428117022c31a40d1898e03a2066c877038e21e2052c02f05c1022e04581c90149032e29a81da81870f141b188c1098603a205fc30f08b502ee37780b303361d72054c0a902f219bc3fe40b9877a14da02ec49100b901c625b8070816f00bc05d40b5898604da02ec4e500b90236110808c8163138c23740a98d82060436d40a591920bd204ec4c707720d8c07488c0812b00bc1b688d4811f02b4060835a80530b4c014407d89c601f2034c43f00d10226239876680fb137c3f1406988961d3a033c3610b0e2bd2032c3b71201007625b8962802b005400e4061802a0502027c01515a500ee00a8366805300544774025802a23aa011c01502a10036221805e80171384405802306ca137c409865700fa009432d813d001a002c010804f00c1003600a800d05b213c2012c35509c2202c1f184e11016008c1b2807d09ca0f5428b86250d920e8c1e080291029008e4048023101e0d5403e84df10261384405829305221dc4364849d09ca126400583fb102210e43cf80ff033e2564128402389c2202c1f184e11016137c409880f014a) (ReplayFast.packedGroup 6 0x1bc00e88ec805b00040d2811900ce08c442b402b8002069408c80670462288a014c3bd0029008e3a7870b00021c8c01181790d39008e23882930e2a000c028873a804301bc0454011802a01bc011887f09aa2222007c829001e209400884e100e1004604a8014801f00040be87f88003008400a80010022135414b8035001d004600a80af002a04c414780108037000c4144013820e0052008c015020e0d54008833500c60a540098043052e000c052813f0035004e14b835500220a54198833500c60d2400980d700370a5c00180a50036043402c81dd00b61a9a008c355052e004406d835d01820a540274011852e000c0848073002100965148a27017a22d2010c0470029007e03d83770af1003e00182bb0042003c00f80b500b9007e15d800302120a5400f800e804701bc05a888c801f00540018001051e0a540108651074603ec011812d001e1a54347837d01121a62007c4e30006024c0bd86f5001e00aa011c7e102f61a42010c0410029007e0d2811d0c21007600a843709ba02d200cc0530ff1005600180ab008a005401780c5009a00b403b8082802b0a4402680510059004605f89968007004400a8081002e004400a800308b601e200ac8c10772000c1b180d10022005c03a80390146007422a843b07ee004400e84b70142069420688591521004644d84c3077603a4001c0030d0600ec1dd801f00760eec00a8863020e132c41c80c300220d8c011808e802b000c01d83bb00020064001803b0776000400b8021002a08c408780bb034a289200ac363002e030c01d8863002200841498015000601f41dd800101ea1414047806108ae01d406e80bb02210086061803b10c6004426588390042008e030830708ad008601d83bb020e0d8c047401f899610dc26b4003800600ec1dd836307ea023c2824003803e005c061803b0776000443182c9034a000c0088023052600542f484710232039200ac10100ae0eec00a8021016e11a2011c0c30076218c1b1801707760004164801f034a000c00880f5007a03642388023016200cc21b80a7087200a407980248067151c20580330dd900f61b18017018600ec1dd800110c60b2402b801f034a000c07a8011020203640118097007e0b0419880648047138443182c9002e0d8c2388023086e029c21c8029004b164c37c4023896e0502001c23101ea000c01184710049008e30e81810f5d007e01d88630776132c41c8107003e0c1c04f401f802e00ec1dd81a50186017c0808863099620e421b80570592000407a836300ea15fc11880230c5a007c012c03d10b625ea011c2d5004a008a01dc03b0091019600a834c80770a5c00b80c3018a0044032801d06c601ac01d85930059030e44d80c3005a0d8c1c582c9003a2304053819f030a166c2a9824d093a164a062c28f009101e614080788187005c01740bf90fe02f44cc405d81ea0a540a4822500b901ee181807a817b0be403d406f80de01ea05cc3ab00f502d6226807a807f0f6c01f40b1827600fa008c057002102be26183ca815b12dc073409d88e20a6a014c029013902ae238801c814f110403d401d803a210203cc01d00f1028e00e884281430074094403b803a00ea035c01d00d500e600e8038810700743ab404d803a1fa2022c01d105900be00e8782805b1ee400ec017005e00742d6854b008a00b4147804d0f6608fc3f24069844a08a43b5404d805a1e0443487b28093005c04140458e9e00b600b801d0b5a0da4034802d00920fe2016c471005a01140a586fa808b11c40178069003a16b41b480a1081a0fd402285b309ee013401f846308fa04f2026c471009902860178471005a00742d684b5051e252c2ee402d814211f40178069003a16b4051847906d212d40228049028e10341fa84630059028600e85b309ee01a409385ad01461c2a04bc153007d025605c803e811f132c12e84b2811b131426c408788e2110c04382290a45022e22180be81130b3c03d405f80be218a043c19d014d02161ba866a80f71cb4099879e80b70a2c02d8087127d01e60d280ca809b013400e407788ea02c2018c88309460312016c59109c200fa00ec077005a0194164840101ea005c0348143092e124c00e878107ae166c2a98017049e1d8a00ec077005a0194164840101ea050c24b8491092601a401887b308ea0072018c475110500b600b8031005901de03484d3075a1ea441481430922003439d40718e7600343d4402d906a00b43be406796461dbc11486fe80bf057c008405d93260494470403f905e1eac3a1800d0932127401f405b851602340f68a1a80a70604412404d8b5a12d449a404b904a03f43d74047877a0002020c3bf000100c603483b109a500be2668082805b00b40f38118805b01a423c805c805703343d7401982161eba008c105022a132c46e8031022a00bc26580ed11b9002e1c983d0801302b458a40018012002c14b8001154600641c780fb052a2a8c3a7801101c21c4a008c23d0ea6044c37f400180022a8c00c838f01f61e34396801107560b3c4278711052a03bc44b40119546130c26b8019071e03ec14a8737034a1bc40cf806d01a500060008aa30986135c00c838f01f610dc4d180110f1a1cb41d587370a8e0a543784011954600641c780fb0022005c077809680230e3c025400180222a8c26184d70032)) (q (ReplayFast.packedGroup 5 0x540038005001e20ec0088001000611c40044001801e002c00082990055003e095800f00ae0032007c013001a008c03a8005000e022c41d400d801a005c016400d801a006407e8004801b0034011800f000a04bc14c8780801b001400680228033001400980230042006a001c00302990046001882a801f000c00580190046003c2eb810900da0042007c003003202e40074019800a004c04380228027008c001800b007a11c40248007000a0674009808900860074149803b053201040d28019010a018200ec003001600f402480130112010c0038005009a03fc09b4013800600f4238800b086e00140ce84130b36154c4428048800f004c01e8179000e004c14c86e0800f004c3c080670082002c011800503320694030812b000d004e00280370045001601187b30016004c0028043005a046405687b4800b007404480450026001400584370232027200ec0030f51004e00f80130039007e27180e2803b11c40058437096e14f200ac0430015004e11480448017000c009800b01fa012401981810095004e01980128017002c022800b030200cc3d740138f5e0604022400b801600cc0118137030220d2005c023026e00f2004c031093612744c2400780da22ca000c0270001001611382290dd100060098005007e00a402c8001009e010c084805d007200740b84001800a01641d18007086e000c02e806b00de11c400f8000800f001401f802f00b900160048005005200d4012800704ce002c2108014801700140058058800f001402980070869009602d8009007e00140298271048e251c02c862f01360014029818f00aa009201ac47d007e00a400282990526005402081a5086e1094306810301e603bc155400980b2015c00480630526011a00fc089003d00a6032805900ae115a002c059006a00141c68057005201440018063001201c408b85e1014a2be4306802500ba015614c8076806b00140398058800b004c02a800500b200d414c81a50122047a02ac18100aa000c024405586e6001402c80350c5e0a6402a805f023d00160018004807f00d402c403980722672002c059006a001200cc0690df2089c01f400180020062034c00100d10056046801480ef000405d4075828a0052033c00100cd01ce08d801480e3000403f406b800202a2032c6230029018604c801480bf0004059405d8002031a02dc1f50029016649b801480af0efc00a4053898a0052028c4c30029013e1e18014809b0004361404980021fe2023c00105590116000879c8087114400a4041800208c201fc0010e3d00f60008802807700043e840398002048a007c00f0da100ce1638014805f) (ReplayFast.packedGroup 0 0x1a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17330 : (runProg 6 (evenMask 217) (s17330,get4 s17330 0) p17330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h85 h90 h94 h99 h104 h107 h114 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s17330 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5639 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,Z7364,Z1129,Z1129⟩,(R u121 Z2550 121),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z6739,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R u56 Z2831 56),(R Z4688 u114 114)⟩,⟨⟨Z473,Z6873,Z473,Z473⟩,Z1834,Z3378,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z7096,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,Z2166,Z3708,(R (R (R Z5302 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5752 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1182,Z7516,Z1182,Z1182⟩,Z2643,(R Z4276 u90 90)⟩,⟨⟨(R u7 Z304 7),Z6761,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1577 u63 63),(R u57 Z2946 57),Z4927⟩,⟨⟨(R u16 (R u12 Z553 12) 16),Z6901,(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,Z1905,Z3456,(R Z5125 u84 84)⟩,⟨⟨Z887,Z7141,Z887,Z887⟩,(R u107 (R Z2241 u99 99) 107),Z3828,(R (R (R Z5372 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1248 57),Z7599,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u56 Z2678 56),Z4392⟩,⟨⟨(R u71 Z332 71),(R Z6806 u85 85),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1692 65),(R u121 Z3046 121),(R Z4985 u114 114)⟩,⟨⟨Z647,Z6986,Z647,Z647⟩,(R u7 Z1995 7),Z3534,(R Z5167 u84 84)⟩,⟨⟨(R Z967 u84 84),Z7216,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2280,Z3876,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6715,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1373,(R Z7695 u28 28),Z1373,Z1373⟩,Z2757,Z4548⟩,⟨⟨(R u1 Z392 1),Z6837,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1762 u114 114),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5046 u63 63) u114 114) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z7046 u99 99),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u57 Z2089 57),Z3608,(R Z5201 u90 90)⟩,⟨⟨Z1046,Z7280,Z1046,Z1046⟩,(R (R Z2427 u43 43) u63 63),(R Z4100 u114 114),(R (R Z5571 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5671 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1141 7),Z7385,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2576,Z4200⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6744,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1470 u30 30),(R u56 Z2891 56),Z4716⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6888,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u104 Z1857 104),Z3386,(R (R (R Z5082 u84 84) u90 90) u114 114)⟩,⟨⟨(R u1 Z817 1),(R (R Z7108 u28 28) u85 85),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2186 u122 122),Z3725,(R Z5327 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u56 Z1200 56),(R (R Z7524 u28 28) u99 99),(R u56 Z1200 56),(R u56 Z1200 56)⟩,Z2652,(R Z4294 u90 90)⟩,⟨⟨(R u71 Z319 71),(R Z6772 u99 99),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1601 u127 127),(R u121 Z2956 121),(R Z4939 u90 90)⟩,⟨⟨(R u12 Z561 12),Z6919,(R u12 Z561 12),(R u12 Z561 12)⟩,Z1924,Z3498,(R (R Z5132 u84 84) u114 114)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z7154 u99 99),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u12 Z2255 12),Z3854,(R (R (R Z5381 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6029,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1279 121),(R (R Z7633 u28 28) u85 85),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u56 Z2683 56),Z4416⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z6812,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,Z1712,(R u121 Z3059 121),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u16 Z654 16),Z7010,(R u16 Z654 16),(R u16 Z654 16)⟩,(R u104 (R u71 Z2012 71) 104),Z3563,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨Z973,(R Z7238 u28 28),Z973,Z973⟩,Z2310,Z3881,Z5509⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6721 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1384,Z7720,Z1384,Z1384⟩,(R (R (R Z2770 u85 85) u118 118) u125 125),Z4584⟩,⟨⟨(R u65 Z424 65),(R Z6842 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1787 u43 43),Z3318,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u7 Z725 7),Z7055,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u121 Z2119 121),Z3615,(R Z5241 u114 114)⟩,⟨⟨Z1077,(R Z7310 u28 28),Z1077,Z1077⟩,(R u107 Z2438 107),(R Z4122 u84 84),(R (R Z5586 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5701 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1148 7),Z7495,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2585,Z4228⟩,⟨⟨Z268,Z6750,Z268,Z268⟩,(R u126 (R u94 Z1535 94) 126),(R u57 Z2938 57),(R Z4907 u84 84)⟩,⟨⟨Z493,Z6892,Z493,Z493⟩,(R u104 Z1862 104),Z3425,(R (R Z5096 u84 84) u114 114)⟩,⟨⟨(R u65 Z847 65),Z7124,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u107 Z2222 107),Z3756,(R Z5340 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5837 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7572 u85 85),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R Z2663 u99 99),Z4328⟩,⟨⟨(R u71 Z324 71),(R Z6794 u85 85),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1605 u127 127),(R u121 Z2963 121),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨Z605,Z6948,Z605,Z605⟩,(R u104 Z1951 104),Z3505,(R Z5141 u84 84)⟩,⟨⟨Z938,Z7162,Z938,Z938⟩,(R u12 Z2261 12),Z3861,(R (R Z5406 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6195 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1312 u28 28),(R Z7661 u85 85),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2700,Z4486⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z6820 u85 85),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,Z1729,(R (R Z3094 u28 28) u64 64),(R Z5015 u114 114)⟩,⟨⟨(R u94 Z686 94),Z7025,(R u94 Z686 94),(R u94 Z686 94)⟩,(R u71 Z2023 71),Z3569,(R Z5185 u84 84)⟩,⟨⟨Z980,(R Z7248 u28 28),Z980,Z980⟩,Z2334,Z4056,Z5516⟩⟩,⟨⟨⟨Z164,Z6727,Z164,Z164⟩,⟨Z1390,(R Z7756 u28 28),Z1390,Z1390⟩,(R u62 (R u56 Z2783 56) 62),Z4636⟩,⟨⟨(R u65 Z431 65),(R Z6849 u99 99),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1791 u43 43),Z3325,(R Z5063 u84 84)⟩,⟨⟨(R u71 Z748 71),Z7064,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u121 Z2126 121),Z3645,(R (R Z5257 u63 63) u127 127)⟩,⟨⟨Z1086,Z7326,Z1086,Z1086⟩,(R u104 Z2485 104),(R Z4138 u84 84),Z5598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5732 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1165 71),(R Z7506 u85 85),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2620,(R Z4256 u90 90)⟩,⟨⟨Z289,Z6756,Z289,Z289⟩,(R u126 (R u94 Z1546 94) 126),(R u57 Z2942 57),(R (R Z4915 u84 84) u114 114)⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z6897,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,Z1893,Z3443,(R Z5116 u84 84)⟩,⟨⟨Z875,(R (R Z7130 u28 28) u99 99),Z875,Z875⟩,(R u107 (R Z2237 u99 99) 107),Z3780,(R (R Z5346 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5855 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7584,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u56 Z2667 56),Z4344⟩,⟨⟨(R u71 Z328 71),(R Z6799 u99 99),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1637,(R u62 (R u57 Z2971 57) 62),Z4972⟩,⟨⟨Z625,Z6965,Z625,Z625⟩,Z1977,Z3519,(R Z5152 u84 84)⟩,⟨⟨Z958,Z7184,Z958,Z958⟩,(R u107 Z2270 107),Z3868,(R (R (R Z5417 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6395,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1363 u28 28),(R Z7676 u85 85),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2717 u84 84) u120 120),Z4516⟩,⟨⟨(R u71 Z366 71),Z6830,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1756,(R (R Z3119 u122 122) u128 128),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z7041 u85 85),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,(R (R u104 Z2079 104) u120 120),Z3589,(R Z5193 u90 90)⟩,⟨⟨Z989,Z7259,Z989,Z989⟩,(R (R Z2345 u110 110) u125 125),Z4068,(R (R Z5531 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z6735,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1427,Z7784,Z1427,Z1427⟩,(R u62 Z2790 62),Z4666⟩,⟨⟨(R u12 Z452 12),(R Z6863 u99 99),(R u12 Z452 12),(R u12 Z452 12)⟩,Z1822,Z3351,(R Z5068 u84 84)⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z7086,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,(R Z2159 u46 46),Z3653,(R Z5292 u114 114)⟩,⟨⟨Z1114,Z7347,Z1114,Z1114⟩,(R u57 Z2512 57),(R Z4170 u84 84),(R (R Z5616 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1132 7),(R Z7377 u99 99),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2551 121),(R Z4190 u90 90)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z6740,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z2875 u120 120) u127 127),(R (R (R Z4692 u63 63) u114 114) u127 127)⟩,⟨⟨Z484,Z6884,Z484,Z484⟩,(R Z1844 u40 40),Z3382,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u16 Z782 16),Z7098,(R u16 Z782 16),(R u16 Z782 16)⟩,Z2177,Z3710,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5767 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,Z7518,Z1193,Z1193⟩,Z2644,(R Z4284 u90 90)⟩,⟨⟨(R u7 Z316 7),Z6762,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1578 u63 63),(R u57 Z2947 57),(R Z4931 u114 114)⟩,⟨⟨(R u12 Z555 12),Z6911,(R u12 Z555 12),(R u12 Z555 12)⟩,Z1919,Z3458,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7148,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2242,Z3829,(R Z5374 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5868 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1274 121),(R Z7612 u99 99),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u56 Z2679 56),Z4396⟩,⟨⟨(R u71 Z333 71),Z6807,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1694 65),(R u121 (R u107 Z3047 107) 121),Z4986⟩,⟨⟨Z649,(R Z6995 u28 28),Z649,Z649⟩,(R u7 Z1996 7),Z3545,(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z968 u84 84),Z7221,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2282,Z3877,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6717,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1375,Z7699,Z1375,Z1375⟩,(R (R Z2766 u118 118) u125 125),Z4560⟩,⟨⟨(R u1 Z398 1),(R Z6839 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1763 u114 114),(R u62 (R u57 Z3131 57) 62),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),Z7047,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 (R u107 Z2112 107) 121),Z3610,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩,⟨⟨Z1047,Z7281,Z1047,Z1047⟩,(R u107 Z2428 107),Z4108,(R Z5573 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5686 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1143 7),Z7490,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2581,Z4208⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6745,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1472 u30 30),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z6889 u85 85),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1859,Z3388,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z7112 u85 85),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2187 u110 110) u122 122),Z3733,(R Z5330 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5782 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1203,(R Z7525 u28 28),Z1203,Z1203⟩,Z2657,(R Z4306 u90 90)⟩,⟨⟨(R u71 Z320 71),Z6773,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1602 u127 127),(R u121 Z2957 121),(R Z4944 u90 90)⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z6922 u28 28),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,Z1931,Z3500,(R Z5136 u84 84)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z7156 u99 99),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R u12 Z2257 12),Z3858,(R (R (R Z5396 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6031,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1280 121),(R Z7637 u85 85),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u56 Z2684 56),(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R u7 Z337 7),Z6814,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1723,(R u121 (R u107 Z3060 107) 121),(R Z5006 u114 114)⟩,⟨⟨Z657,(R Z7016 u99 99),Z657,Z657⟩,(R u104 (R u71 Z2013 71) 104),Z3564,(R (R Z5178 u84 84) u114 114)⟩,⟨⟨Z974,(R Z7241 u99 99),Z974,Z974⟩,Z2313,Z3907,Z5510⟩⟩,⟨⟨⟨Z141,Z6722,Z141,Z141⟩,⟨Z1386,(R Z7742 u28 28),Z1386,Z1386⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨(R u65 Z427 65),(R Z6844 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1788,Z3319,(R Z5058 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z7058 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u121 (R u107 Z2121 107) 121),Z3620,Z5242⟩,⟨⟨Z1079,Z7314,Z1079,Z1079⟩,(R u107 Z2440 107),(R Z4124 u84 84),Z5588⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5704 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1149 7),Z7499,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2586,(R Z4230 u114 114)⟩,⟨⟨Z269,Z6751,Z269,Z269⟩,(R u126 (R u94 Z1536 94) 126),(R u57 Z2939 57),(R Z4908 u84 84)⟩,⟨⟨(R Z519 u43 43),Z6893,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u104 Z1863 104),Z3427,(R Z5097 u84 84)⟩,⟨⟨(R u65 Z851 65),Z7126,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u107 Z2225 107),Z3763,(R Z5341 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5839 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7578 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2664 u99 99),Z4330⟩,⟨⟨(R u71 Z325 71),Z6795,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1606,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z609,(R Z6949 u28 28),Z609,Z609⟩,(R u104 Z1954 104),Z3506,(R (R Z5142 u84 84) u114 114)⟩,⟨⟨Z940,Z7169,Z940,Z940⟩,(R u12 Z2262 12),Z3862,(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6245 u85 85),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z7667 u85 85) u99 99),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2713 u114 114) u120 120),Z4508⟩,⟨⟨(R u71 Z361 71),(R (R Z6822 u85 85) u99 99),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1740,(R (R Z3097 u28 28) u64 64),Z5019⟩,⟨⟨(R u94 Z695 94),Z7037,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u104 Z2067 104),Z3570,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨Z982,(R (R Z7250 u28 28) u99 99),Z982,Z982⟩,Z2336,(R Z4058 u90 90),Z5517⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z6731,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1391,Z7770,Z1391,Z1391⟩,(R u62 (R u56 Z2786 56) 62),Z4644⟩,⟨⟨Z436,Z6850,Z436,Z436⟩,Z1818,Z3326,(R Z5065 u84 84)⟩,⟨⟨(R u71 Z749 71),Z7082,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2136,Z3647,(R Z5262 u114 114)⟩,⟨⟨Z1088,(R (R Z7333 u28 28) u85 85),Z1088,Z1088⟩,(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z4150 u84 84),(R Z5602 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5737 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1172 71),(R Z7512 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2623,(R Z4260 u90 90)⟩,⟨⟨Z294,(R Z6757 u99 99),Z294,Z294⟩,Z1553,(R u57 Z2943 57),(R Z4916 u84 84)⟩,⟨⟨(R u12 Z548 12),Z6898,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1897,Z3445,(R Z5120 u84 84)⟩,⟨⟨Z877,(R Z7131 u28 28),Z877,Z877⟩,(R u107 Z2238 107),Z3783,(R Z5347 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,Z7586,Z1235,Z1235⟩,(R u56 Z2671 56),(R Z4348 u114 114)⟩,⟨⟨(R u71 Z329 71),Z6800,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u94 Z1643 94),(R u62 (R u57 Z2972 57) 62),Z4977⟩,⟨⟨Z635,(R (R Z6972 u28 28) u85 85),Z635,Z635⟩,(R u7 Z1990 7),Z3521,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨Z961,Z7204,Z961,Z961⟩,(R u107 Z2271 107),Z3873,Z5418⟩⟩,⟨⟨⟨Z88,(R (R Z6455 u28 28) u85 85),Z88,Z88⟩,⟨(R Z1364 u28 28),(R Z7688 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z4524⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z6832 u99 99),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,(R Z1759 u114 114),(R (R Z3120 u122 122) u128 128),(R Z5036 u114 114)⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z7043 u28 28),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,(R (R u104 Z2080 104) u120 120),Z3591,(R Z5194 u90 90)⟩,⟨⟨(R Z996 u28 28),(R Z7272 u99 99),(R Z996 u28 28),(R Z996 u28 28)⟩,(R (R Z2346 u110 110) u125 125),Z4082,(R Z5536 u114 114)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z6736 u85 85),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7785,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u62 Z2792 62),(R Z4674 u114 114)⟩,⟨⟨(R u12 Z453 12),(R Z6868 u99 99),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1826,Z3352,(R Z5069 u84 84)⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z7089,(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,(R Z2161 u46 46),Z3663,Z5296⟩,⟨⟨(R u94 Z1116 94),Z7349,(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R u121 Z2544 121),(R Z4172 u84 84),(R (R Z5631 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5652 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1135 7),(R Z7379 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2556 u114 114),(R Z4192 u90 90)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6741 u99 99),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1447,(R (R Z2876 u120 120) u127 127),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6885,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u104 Z1855 104),Z3384,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨Z811,Z7101,Z811,Z811⟩,(R (R Z2183 u110 110) u122 122),Z3713,(R (R Z5321 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5773 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 Z1195 56),Z7520,(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2646,(R Z4288 u90 90)⟩,⟨⟨(R u7 Z317 7),Z6765,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1579 u63 63),(R u57 Z2948 57),Z4935⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z6913,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,Z1920,Z3469,(R Z5127 u84 84)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z7149,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,Z2253,Z3830,(R (R Z5376 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5871 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1276 121),Z7619,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2680,(R Z4400 u114 114)⟩,⟨⟨Z334,(R Z6808 u28 28),Z334,Z334⟩,(R u65 Z1695 65),(R u121 Z3048 121),Z4989⟩,⟨⟨Z652,(R Z6997 u28 28),Z652,Z652⟩,(R u7 Z1997 7),Z3546,(R (R Z5172 u84 84) u114 114)⟩,⟨⟨Z969,Z7223,Z969,Z969⟩,Z2285,Z3878,(R (R (R Z5498 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6718,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1377,(R Z7712 u99 99),Z1377,Z1377⟩,(R (R (R Z2767 u85 85) u118 118) u125 125),Z4564⟩,⟨⟨(R u65 Z415 65),(R Z6840 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1764 u114 114),(R u62 Z3181 62),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),Z7049,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2115 121),Z3611,(R Z5216 u114 114)⟩,⟨⟨Z1049,Z7282,Z1049,Z1049⟩,(R u107 Z2432 107),Z4114,(R (R (R Z5576 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5696 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1145 7),(R Z7491 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2582,Z4216⟩,⟨⟨Z247,Z6746,Z247,Z247⟩,(R (R Z1499 u85 85) u125 125),(R (R u56 Z2900 56) u64 64),(R Z4904 u84 84)⟩,⟨⟨(R Z491 u90 90),Z6890,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1860,Z3390,(R Z5088 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z7114 u85 85),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u107 Z2219 107),Z3739,(R Z5336 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5788 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1210,(R Z7529 u28 28),Z1210,Z1210⟩,(R Z2660 u99 99),(R (R (R Z4312 u63 63) u90 90) u127 127)⟩,⟨⟨(R u71 Z321 71),Z6775,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1603 u127 127),(R u121 Z2961 121),(R (R Z4946 u90 90) u114 114)⟩,⟨⟨Z599,Z6926,Z599,Z599⟩,Z1934,Z3501,(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z7159,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u12 Z2258 12),Z3859,(R (R Z5397 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6139,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z7646 u28 28) u85 85),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u56 Z2685 56),Z4422⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z6816,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,Z1724,Z3071,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u16 Z663 16),Z7023,(R u16 Z663 16),(R u16 Z663 16)⟩,(R u71 Z2018 71),Z3566,(R (R Z5181 u84 84) u114 114)⟩,⟨⟨Z976,Z7242,Z976,Z976⟩,(R Z2318 u46 46),(R Z4052 u84 84),Z5511⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z6724 u99 99),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1388,(R (R Z7748 u28 28) u99 99),Z1388,Z1388⟩,(R u62 Z2777 62),Z4624⟩,⟨⟨(R u65 Z428 65),(R Z6846 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1789 u43 43),Z3321,(R Z5059 u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z7061 u99 99),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u121 (R u107 Z2123 107) 121),Z3642,Z5245⟩,⟨⟨Z1082,Z7316,Z1082,Z1082⟩,(R Z2451 u127 127),(R (R Z4126 u84 84) u90 90),(R Z5592 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5707 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1161 71),(R Z7501 u85 85),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2613,Z4240⟩,⟨⟨Z270,Z6753,Z270,Z270⟩,(R u126 (R u94 Z1541 94) 126),(R u57 Z2940 57),(R Z4911 u84 84)⟩,⟨⟨(R u107 Z535 107),(R Z6894 u99 99),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1864,Z3428,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z7128 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u107 Z2228 107),Z3776,(R Z5342 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5842 u63 63) u114 114) u127 127),Z35,Z35⟩,⟨(R Z1232 u120 120),(R Z7581 u99 99),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R Z2665 u99 99),Z4332⟩,⟨⟨(R u71 Z326 71),(R Z6796 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u16 Z1614 16),(R u62 (R u57 Z2966 57) 62),Z4969⟩,⟨⟨Z620,Z6953,Z620,Z620⟩,(R u104 Z1963 104),Z3509,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨Z942,(R Z7178 u28 28),Z942,Z942⟩,(R Z2263 u43 43),Z3864,(R (R (R Z5411 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6255 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,(R Z7674 u85 85),Z1341,Z1341⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u71 Z363 71),(R Z6823 u85 85),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1743,Z3117,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z705,Z7039,Z705,Z705⟩,(R (R u104 Z2077 104) u120 120),Z3572,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩,⟨⟨Z983,(R Z7251 u28 28),Z983,Z983⟩,(R (R Z2342 u110 110) u125 125),(R Z4060 u90 90),Z5519⟩⟩,⟨⟨⟨(R Z189 u76 76),Z6732,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1392,(R Z7776 u99 99),Z1392,Z1392⟩,(R u62 (R u56 Z2787 56) 62),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨Z440,Z6857,Z440,Z440⟩,Z1820,Z3328,(R Z5066 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z7083 u85 85),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2151,Z3649,Z5266⟩,⟨⟨Z1095,(R Z7337 u85 85),Z1095,Z1095⟩,Z2507,(R (R Z4166 u84 84) u114 114),(R (R Z5607 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5741 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1174 71),Z7513,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2632,(R Z4264 u90 90)⟩,⟨⟨Z295,Z6758,Z295,Z295⟩,Z1554,(R u57 Z2944 57),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u12 Z550 12),Z6899,(R u12 Z550 12),(R u12 Z550 12)⟩,Z1899,Z3446,(R (R Z5121 u84 84) u114 114)⟩,⟨⟨Z879,(R Z7135 u28 28),Z879,Z879⟩,(R u107 (R Z2239 u99 99) 107),Z3823,(R (R (R Z5351 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5858 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1239 57),(R Z7591 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u56 Z2673 56),Z4356⟩,⟨⟨(R u71 Z330 71),Z6802,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u1 Z1663 1),Z3018,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z644,(R Z6976 u85 85),Z644,Z644⟩,(R u7 Z1992 7),Z3522,(R Z5165 u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z7205 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u107 Z2274 107),Z3874,(R Z5425 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6713,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1370,(R Z7691 u28 28),Z1370,Z1370⟩,Z2719,(R Z4532 u114 114)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z6833,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,Z1760,(R Z3121 u122 122),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z7044,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,(R (R u104 Z2081 104) u120 120),Z3595,(R Z5195 u90 90)⟩,⟨⟨Z1032,(R Z7274 u99 99),Z1032,Z1032⟩,(R Z2347 u125 125),Z4084,(R (R Z5550 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,Z6737,Z194,Z194⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7819 u99 99),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2825,(R Z4680 u114 114)⟩,⟨⟨(R u12 Z456 12),Z6870,(R u12 Z456 12),(R u12 Z456 12)⟩,Z1827,Z3372,(R Z5071 u84 84)⟩,⟨⟨(R u16 Z774 16),Z7091,(R u16 Z774 16),(R u16 Z774 16)⟩,(R Z2162 u46 46),Z3666,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R u94 Z1119 94),(R Z7356 u28 28),(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R u121 Z2547 121),(R Z4184 u84 84),(R Z5632 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5662 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1137 7),Z7384,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2561,Z4196⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z6742,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1461,(R u56 Z2885 56),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R Z488 u76 76),Z6887,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u104 Z1856 104),Z3385,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R u1 Z814 1),Z7103,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2185 u110 110) u122 122),Z3715,(R (R (R Z5326 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5775 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u56 Z1197 56),(R Z7523 u28 28),(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2648,(R (R Z4290 u90 90) u114 114)⟩,⟨⟨(R u71 Z318 71),(R Z6769 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1600,(R u121 Z2955 121),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u16 (R u12 Z559 12) 16),Z6918,(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,Z1923,Z3489,(R Z5128 u84 84)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z7152 u99 99),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,Z2254,Z3833,(R Z5380 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5959,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1277 121),Z7620,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2681,Z4404⟩,⟨⟨(R u7 Z335 7),(R Z6811 u99 99),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1703 65),(R u121 (R u107 Z3058 107) 121),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u16 Z653 16),Z7003,(R u16 Z653 16),(R u16 Z653 16)⟩,(R u104 (R u71 Z2007 71) 104),Z3550,(R Z5173 u84 84)⟩,⟨⟨Z971,(R Z7232 u85 85),Z971,Z971⟩,Z2295,Z3879,(R (R Z5505 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6719 u85 85),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1381,Z7719,Z1381,Z1381⟩,(R (R (R Z2769 u85 85) u118 118) u125 125),Z4570⟩,⟨⟨(R u65 Z418 65),(R (R Z6841 u28 28) u99 99),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1771,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),Z7054,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2117 121),Z3613,(R Z5229 u114 114)⟩,⟨⟨Z1076,Z7309,Z1076,Z1076⟩,(R u107 Z2434 107),Z4116,(R (R Z5583 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),(R Z7494 u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2584,Z4224⟩,⟨⟨Z267,Z6748,Z267,Z267⟩,(R u126 (R u94 Z1530 94) 126),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z6891 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u104 Z1861 104),Z3424,(R Z5092 u84 84)⟩,⟨⟨(R u65 Z845 65),Z7122,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u107 Z2221 107),Z3754,(R (R (R Z5339 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1229 u84 84),Z7533,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2662 u99 99),Z4316⟩,⟨⟨(R u71 Z322 71),Z6793,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1604 u127 127),(R u121 Z2962 121),(R Z4950 u90 90)⟩,⟨⟨Z602,Z6928,Z602,Z602⟩,(R (R Z1950 u40 40) u46 46),Z3503,(R Z5138 u84 84)⟩,⟨⟨Z926,Z7160,Z926,Z926⟩,(R u12 Z2260 12),Z3860,(R (R (R Z5402 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6155,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7654 u85 85),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2686,(R (R Z4468 u63 63) u127 127)⟩,⟨⟨(R u7 Z340 7),(R (R Z6819 u28 28) u85 85),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1726,(R (R Z3093 u28 28) u64 64),Z5013⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7024,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u71 Z2019 71),Z3568,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127)⟩,⟨⟨Z977,Z7244,Z977,Z977⟩,(R Z2319 u46 46),Z4054,(R Z5515 u114 114)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z6725,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1389,(R Z7755 u28 28),Z1389,Z1389⟩,(R u62 Z2781 62),(R Z4628 u114 114)⟩,⟨⟨(R u65 Z430 65),(R Z6847 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1790 u43 43),Z3322,(R Z5060 u84 84)⟩,⟨⟨(R u71 Z746 71),Z7062,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u121 (R u107 Z2125 107) 121),Z3644,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z1083,(R Z7322 u28 28),Z1083,Z1083⟩,Z2454,(R Z4136 u84 84),(R (R Z5597 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5716 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1163 71),(R (R Z7502 u28 28) u85 85),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2619,Z4246⟩,⟨⟨Z271,(R Z6754 u28 28),Z271,Z271⟩,(R u126 (R u94 Z1542 94) 126),(R u57 Z2941 57),(R Z4914 u84 84)⟩,⟨⟨(R Z540 u76 76),Z6895,(R Z540 u76 76),(R Z540 u76 76)⟩,(R Z1868 u99 99),Z3441,(R Z5115 u84 84)⟩,⟨⟨Z864,(R Z7129 u28 28),Z864,Z864⟩,(R u107 (R Z2236 u99 99) 107),Z3778,(R Z5345 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5849 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7582,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2666,Z4340⟩,⟨⟨(R u71 Z327 71),Z6797,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 (R u57 Z2970 57) 62),Z4971⟩,⟨⟨Z621,(R Z6959 u85 85),Z621,Z621⟩,(R (R Z1975 u110 110) u118 118),Z3517,(R (R Z5151 u84 84) u114 114)⟩,⟨⟨Z943,Z7182,Z943,Z943⟩,(R u107 Z2269 107),Z3866,(R (R (R Z5414 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6359,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1358,(R Z7675 u85 85),Z1358,Z1358⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z6829 u28 28),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,Z1749,(R (R Z3118 u122 122) u128 128),Z5034⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z7040,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,(R u104 Z2078 104),Z3574,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨Z986,(R Z7253 u28 28),Z986,Z986⟩,(R (R Z2344 u110 110) u125 125),Z4064,(R (R Z5520 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6734,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1393,Z7783,Z1393,Z1393⟩,(R u62 Z2789 62),(R Z4652 u114 114)⟩,⟨⟨(R u12 Z441 12),Z6859,(R u12 Z441 12),(R u12 Z441 12)⟩,Z1821,Z3335,(R (R Z5067 u84 84) u114 114)⟩,⟨⟨(R u16 (R u12 Z759 12) 16),Z7084,(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,(R Z2157 u46 46),Z3651,(R Z5271 u114 114)⟩,⟨⟨(R Z1102 u30 30),(R Z7339 u85 85),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u57 Z2509 57),(R (R Z4168 u84 84) u114 114),Z5615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1175 71),(R Z7515 u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2640,(R Z4274 u90 90)⟩,⟨⟨Z296,Z6760,Z296,Z296⟩,Z1574,(R u57 Z2945 57),(R Z4921 u90 90)⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z6900,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,Z1902,Z3447,(R Z5122 u84 84)⟩,⟨⟨Z882,Z7139,Z882,Z882⟩,(R u107 (R Z2240 u99 99) 107),Z3827,(R (R (R Z5362 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1242 57),(R Z7595 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u56 Z2677 56),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u71 Z331 71),Z6804,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u1 Z1672 1),(R u57 Z3022 57),Z4981⟩,⟨⟨Z646,(R Z6982 u28 28),Z646,Z646⟩,(R u7 Z1993 7),Z3524,(R (R Z5166 u84 84) u114 114)⟩,⟨⟨(R Z966 u84 84),Z7211,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u107 Z2276 107),Z3875,Z5427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6714,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1372,(R Z7693 u28 28),Z1372,Z1372⟩,Z2735,Z4540⟩,⟨⟨Z387,Z6835,Z387,Z387⟩,(R Z1761 u114 114),(R u62 (R u57 Z3129 57) 62),(R Z5043 u114 114)⟩,⟨⟨(R u7 Z716 7),Z7045,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R u104 Z2082 104) u120 120),Z3596,(R Z5198 u90 90)⟩,⟨⟨Z1044,Z7279,Z1044,Z1044⟩,Z2401,(R Z4098 u114 114),(R (R Z5565 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6738 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z7839,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u56 Z2826 56),(R Z4686 u114 114)⟩,⟨⟨Z459,Z6871,Z459,Z459⟩,Z1828,Z3373,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z7093,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,Z2164,Z3675,(R Z5301 u114 114)⟩,⟨⟨(R (R Z1125 u85 85) u118 118),(R Z7358 u28 28),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,(R u121 Z2548 121),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z5637 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17330 ok17330)
