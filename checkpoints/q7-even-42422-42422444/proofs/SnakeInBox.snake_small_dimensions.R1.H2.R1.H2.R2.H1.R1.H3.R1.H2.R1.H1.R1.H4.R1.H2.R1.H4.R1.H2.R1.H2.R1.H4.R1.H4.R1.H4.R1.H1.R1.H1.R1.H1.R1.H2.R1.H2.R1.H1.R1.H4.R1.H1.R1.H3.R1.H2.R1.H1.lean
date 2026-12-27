import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s33690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116978478555529244) (lf 8560226103384309628990) (lf 57349)) (node (lf 12819095703) (lf 136347495432244) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874309) (lf 134701986791446) (lf 57729796874309) (lf 57729796874309)) (node (lf 202317522337872) (lf 882806691430170636) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 221195) (lf 13691347008) (lf 221195) (lf 221195)) (node (lf 162734700544036) (lf 8265123229802647207990) (lf 162734700544036) (lf 162734700544036)) (node (lf 6510223433) (lf 138000521838634) (lf 6510223433) (lf 6510223433)) (node (lf 7449862207) (lf 792721505414021142) (lf 7449862207) (lf 7449862207))) (node (node (lf 14027071633) (lf 1116978477548339228) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1008922871206674496) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224209946) (lf 1130525566220091472) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162407) (lf 7674593220167616217120) (lf 3162407) (lf 3162407))) (node (node (lf 50029859676187) (lf 1008906383632629814) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015844192430) (lf 1035953273654001760) (lf 105015844192430) (lf 105015844192430)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603)) (node (lf 3211609) (lf 8191291208715307974694) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597573) (lf 100064886702132) (lf 1044946171204288582) (lf 1597573)) (node (lf 15100813471) (lf 1008926169741606964) (lf 15100813471) (lf 15100813471)) (node (lf 1044949476249731208) (lf 137999044624410) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056419) (lf 828747003763834900) (lf 2056419) (lf 2056419))) (node (node (lf 95118293049477) (lf 13422878792) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 1008908577555349562) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 16443113542) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 101165136805910) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 8264979100320919928860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 136354743648320) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 7010429355525432049672) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 936836688792567840) (lf 3359031) (lf 3359031))) (node (node (lf 6862900449933387776138) (lf 1117002670294368328) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 134701986676744) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1044909887320686600) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 127555698294888) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 100059853537291) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 7822257256844736544822) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 137999447277600) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798647) (lf 792724803814735892) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 125359359058016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8486457139288823463994) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 16845832262) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 738675007189975066) (lf 3162383) (lf 3162383))) (node (node (lf 14295408773) (lf 8486403079600620503068) (lf 14295408773) (lf 14295408773)) (node (lf 34638576050203) (lf 125358956970074) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 720650713075810312) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473729) (lf 101166076330020) (lf 3473729) (lf 3473729))) (node (node (lf 103914654638235) (lf 126459139424358) (lf 103914654638235) (lf 103914654638235)) (node (lf 125907840344261) (lf 1130534357481406472) (lf 125907840344261) (lf 125907840344261)) (node (lf 860263) (lf 666609716570521612) (lf 860263) (lf 860263)) (node (lf 3408249) (lf 1044949474571255888) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221798021) (lf 1116992772475125814) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 7822320307239519846454) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 1130534359360454692) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284712) (lf 8560145015501272629268) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1187857) (lf 16644137080) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 136351925076026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135254830104726) (lf 1130517868833275972) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326231) (lf 1044936278955327514) (lf 3326231) (lf 3326231))) (node (node (lf 12416376981) (lf 123155772080156) (lf 12416376981) (lf 12416376981)) (node (lf 12684992669) (lf 123159530176596) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 1071953477465128968) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162443) (lf 1044931881714122790) (lf 3162443) (lf 3162443))) (node (node (lf 2214846487) (lf 900822184887795764) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 1130525561656688652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 7231844329804901122060) (lf 1957999) (lf 1957999)) (node (lf 85771235328007) (lf 127555697705030) (lf 85771235328007) (lf 85771235328007))))) (node (node (node (node (lf 155655) (lf 11543248907) (lf 8560289153779092930622) (lf 155655)) (node (lf 1318945) (lf 1035937872303685684) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 1130514567211335702) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 855760899712466956) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 116557561364544) (lf 1269899) (lf 1269899)) (node (lf 10994520702000933650442) (lf 1026943872557383734) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709085573325) (lf 138000118366250) (lf 123709085573325) (lf 123709085573325)) (node (lf 210014103650366) (lf 747680006213517334) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1543675923) (lf 7822239228152575868956) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856916) (lf 1117009263874179136) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066907) (lf 138004682096728) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424553) (lf 936845490254381088) (lf 3424553) (lf 3424553))) (node (node (lf 50031738740763) (lf 12483657786) (lf 50031738740763) (lf 50031738740763)) (node (lf 860289795624386718) (lf 15436906598) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474425541) (lf 936823494653034504) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359067) (lf 8781695105466144456742) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597575) (lf 116557292929076) (lf 1071971067906097222) (lf 1597575)) (node (lf 15100813457) (lf 125359358738484) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 1130525562596212762) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 7674539170375017906196) (lf 1859763) (lf 1859763))) (node (node (lf 6346382602072256233604) (lf 1671179) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1116994970222854202) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 134704134488144) (lf 6107586627) (lf 6107586627)) (node (lf 3547567) (lf 8560145016600784257046) (lf 3547567) (lf 3547567))) (node (node (lf 46732801122323) (lf 900805692213428252) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 13691846728) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 8191020976244990836744) (lf 14832803997) (lf 14832803997)) (node (lf 3359035) (lf 8560226086891635212320) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539877081226) (lf 1008922876307046484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 1130507969201946632) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 5682263784414951669772) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424615) (lf 107763951255620) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483200005) (lf 112162400985142) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 8486340043499488362550) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 1103509462792863776) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023655) (lf 96766955929620) (lf 2023655) (lf 2023655))) (node (node (lf 1433745) (lf 15033524320) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1026940574290886714) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 16845832280) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293455) (lf 747682205236772890) (lf 3293455) (lf 3293455))) (node (node (lf 1252017190627065862) (lf 1035940074951065628) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1414162721943142426) (lf 125359359623264) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070879) (lf 792724803009429512) (lf 14967070879) (lf 14967070879)) (node (lf 3178821) (lf 936838888352776228) (lf 3178821) (lf 3178821))) (node (node (lf 88521223348365) (lf 837769590141796404) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 1130488178260787212) (lf 125907571875973) (lf 125907571875973)) (node (lf 991337) (lf 675616914617319436) (lf 991337) (lf 991337)) (node (lf 3506553) (lf 130853695766616) (lf 3506553) (lf 3506553)))) (node (node (node (lf 319495) (lf 112162669420602) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 9150485880549023481910) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731143) (lf 134702523793446) (lf 7449731143) (lf 7449731143)) (node (lf 2056411) (lf 81369766608916) (lf 2056411) (lf 2056411))) (node (node (lf 2214731785) (lf 11544002588) (lf 2214731785) (lf 2214731785)) (node (lf 97318457409680) (lf 1008916274136809536) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287332425) (lf 1103509465208782916) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 8191210137324945391642) (lf 3277083) (lf 3277083))) (node (node (lf 10805747849) (lf 126454307012636) (lf 10805747849) (lf 10805747849)) (node (lf 4362592315) (lf 1117018066141511764) (lf 4362592315) (lf 4362592315)) (node (lf 141302345375905) (lf 936849886690279432) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293515) (lf 101166210400294) (lf 3293515) (lf 3293515))) (node (node (lf 4228112411) (lf 1008908577555300404) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 1130491477332590612) (lf 1646665) (lf 1646665)) (node (lf 909359) (lf 792723703766220812) (lf 909359) (lf 909359)) (node (lf 85771235524636) (lf 1071971072872398928) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 286739) (lf 15302230027) (lf 1044942872669372484) (lf 286739)) (node (lf 53328528777233) (lf 123158993305652) (lf 53328528777233) (lf 53328528777233)) (node (lf 57730333745161) (lf 1130491477735243802) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056437) (lf 76971720097804) (lf 2056437) (lf 2056437))) (node (node (lf 9887580933094851559428) (lf 123154631229504) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218878664867) (lf 1035953270835429430) (lf 96218878664867) (lf 96218878664867)) (node (lf 123709085556881) (lf 1130525563669954602) (lf 123709085556881) (lf 123709085556881)) (node (lf 3187075) (lf 101166882144278) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 8486322014807327686684) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 14630469696) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 5460866824533992112136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244331) (lf 101165807894560) (lf 3244331) (lf 3244331))) (node (node (lf 87421711769747) (lf 15302230080) (lf 87421711769747) (lf 87421711769747)) (node (lf 21475368992) (lf 1130480481410842632) (lf 21475368992) (lf 21475368992)) (node (lf 1099005867797004484) (lf 1071931485487415304) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3539291) (lf 936842186887659562) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 126452897726516) (lf 8560226109981379395658) (lf 1335443)) (node (lf 2885984291) (lf 126459138850868) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 1130494776672829472) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007269) (lf 7010483405318030360596) (lf 2007269) (lf 2007269))) (node (node (lf 139271) (lf 1008922874092453972) (lf 139271) (lf 139271)) (node (lf 103915728511117) (lf 109963645616186) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 138003608895582) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 8560289131788860375062) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122309) (lf 1008892084880932892) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925158) (lf 9150539933640156676168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034767) (lf 7010456377123196321800) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522875) (lf 792727003911766052) (lf 3522875) (lf 3522875))) (node (node (lf 15944730714125) (lf 1117009267364134996) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868501719538221060) (lf 137997836664840) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266394278) (lf 6272559594774731063308) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408241) (lf 122057602613318) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000343173) (lf 981884783653765174) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 112162400370742) (lf 125905692565667) (lf 125905692565667)) (node (lf 990906280989769868) (lf 134701986906148) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1693419988264484952) (lf 855785094202769428) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695883) (lf 136354743771256) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 1026943872825819194) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653364884) (lf 1130511271360757822) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195157) (lf 8191102050933888303130) (lf 3195157) (lf 3195157))) (node (node (lf 12282159251) (lf 1026937273742688284) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 16644669560) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 8781397851398063046664) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342661) (lf 7453250308979743342630) (lf 3342661) (lf 3342661))) (node (node (lf 6936696433977169445004) (lf 954863182198259764) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182341) (lf 1130494775330652172) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608659657) (lf 828747003226963980) (lf 128108608659657) (lf 128108608659657)) (node (lf 3416479) (lf 104465953390654) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 981886982677020730) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 1035940076695896118) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 137999849930790) (lf 16040730831) (lf 16040730831)) (node (lf 2056381) (lf 8191291198819703324692) (lf 2056381) (lf 2056381))) (node (node (lf 9731940489) (lf 900805692213329948) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 1117002666804314176) (lf 3691421747) (lf 3691421747)) (node (lf 1549291054346960968) (lf 16845045830) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3440925) (lf 1044919782925189146) (lf 3440925) (lf 3440925))) (node (node (lf 828750302433935496) (lf 119858310889524) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638576148527) (lf 8486511200076538052698) (lf 34638576148527) (lf 34638576148527)) (node (lf 9445746397716005126304) (lf 7231979435594699227144) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260753) (lf 999900283486847014) (lf 3260753) (lf 3260753))) (node (node (lf 6375858207) (lf 109955995140148) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 1130517865612050452) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407076245678) (lf 7674593209172499939340) (lf 131407076245678) (lf 131407076245678)) (node (lf 85766202163211) (lf 7674728344649111994430) (lf 85766202163211) (lf 85766202163211))))) (node (node (node (node (lf 1106053) (lf 1409035) (lf 8191291225207982391364) (lf 1106053)) (node (lf 10625756950164884652048) (lf 981901273039798324) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128106595131529) (lf 138000521707546) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056439) (lf 792716007721582612) (lf 2056439) (lf 2056439))) (node (node (lf 1206980094170578948) (lf 1138752) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 783720904639398026) (lf 900822184887844922) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 941365585509941392) (lf 134702926528574) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260675) (lf 936845489583292438) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 7379535384781250838556) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 15033172032) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305051) (lf 630578720528236552) (lf 15101305051) (lf 15101305051)) (node (lf 3391797) (lf 855771896036704288) (lf 3391797) (lf 3391797))) (node (node (lf 120409073885339) (lf 1008916279237279816) (lf 120409073885339) (lf 120409073885339)) (node (lf 6644342851) (lf 1130488177992351752) (lf 6644342851) (lf 6644342851)) (node (lf 1892455) (lf 8191291192222633558024) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 12349472838) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 1138740) (lf 1071971067906162768) (lf 1089541)) (node (lf 11476967587) (lf 16643981364) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 134702523744288) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147495) (lf 720657310145576980) (lf 8121147495) (lf 8121147495))) (node (node (lf 385035) (lf 1008926172627337306) (lf 385035) (lf 385035)) (node (lf 846773498580123788) (lf 13691732026) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728659) (lf 138004682637422) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 720660607472500762) (lf 3195149) (lf 3195149))) (node (node (lf 14295408787) (lf 1116978477548437532) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 1117018065336205384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087631) (lf 8559982879317617229832) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 909823892758544420) (lf 3350935) (lf 3350935))) (node (node (lf 1279038238836817932) (lf 1117012565899018330) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 137997836812296) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 7231790286609372577804) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391859) (lf 111062486286410) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074117765) (lf 125356540485686) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 125356539904054) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 1130511269615927332) (lf 5436465227) (lf 5436465227)) (node (lf 141303956300009) (lf 7453340371076686266388) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1433759) (lf 1117019160485757030) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1035953271103864890) (lf 16040452267) (lf 16040452267)) (node (lf 14967005335) (lf 138001460691006) (lf 14967005335) (lf 14967005335)) (node (lf 3211543) (lf 96767358730266) (lf 3211543) (lf 3211543))) (node (node (lf 12282159251) (lf 8486484144393913319452) (lf 12282159251) (lf 12282159251)) (node (lf 9224218816401005428890) (lf 119860995244116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457315872) (lf 96766150623240) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 855780697364217894) (lf 3260743) (lf 3260743))) (node (node (lf 8117414155484147122316) (lf 1035927976698888244) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670170696942895236) (lf 134702523580428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136355080093924) (lf 7674539165976971395084) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441023) (lf 936856486981271620) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13490004101) (lf 1116994971229945914) (lf 13490004101) (lf 13490004101)) (node (lf 2617548809) (lf 1026937275487518774) (lf 2617548809) (lf 2617548809)) (node (lf 1071978771065200842) (lf 1130525563401519142) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007261) (lf 1044916484390453268) (lf 2007261) (lf 2007261))) (node (node (lf 10805715081) (lf 1008892084880834588) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 15302492224) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1130517869235929162) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 1071941381092212762) (lf 3211553) (lf 3211553))) (node (node (lf 101165808402568) (lf 100067101376566) (lf 101165808402568) (lf 101165808402568)) (node (lf 96111964126363120197550110) (lf 1117018066544164954) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913024067) (lf 855758701897170952) (lf 6913024067) (lf 6913024067)) (node (lf 3424597) (lf 8191210143922015158310) (lf 3424597) (lf 3424597))) (node (node (lf 14966595743) (lf 123151745286196) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745223) (lf 1103472078725873686) (lf 57730333745223) (lf 57730333745223)) (node (lf 909417) (lf 936845488912203788) (lf 909417) (lf 909417)) (node (lf 981870490002604060) (lf 999903577189695550) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 90117) (lf 1116978478823964700) (lf 999903577189843006) (lf 90117)) (node (lf 14966579351) (lf 954873077803057204) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 138000521674774) (lf 44535120437257) (lf 44535120437257)) (node (lf 974931) (lf 101164465717260) (lf 974931) (lf 974931))) (node (node (lf 352267) (lf 116553870213127) (lf 352267) (lf 352267)) (node (lf 162734700544008) (lf 1026940574022451254) (lf 162734700544008) (lf 162734700544008)) (node (lf 5436416017) (lf 138001058709546) (lf 5436416017) (lf 5436416017)) (node (lf 210014640652382) (lf 720658409657204758) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14027202705) (lf 6863008536317934354460) (lf 14027202705) (lf 14027202705)) (node (lf 837769598262853778) (lf 125358553333824) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1558295504352788506) (lf 1130531063778312272) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 765699903489130528) (lf 3227943) (lf 3227943))) (node (node (lf 32437539397651) (lf 125356540788790) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015844192414) (lf 15302656096) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504007363) (lf 882780299661443080) (lf 15504007363) (lf 15504007363)) (node (lf 3227993) (lf 8560226090190170095654) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1138823) (lf 102263909990452) (lf 114355115524166) (lf 1138823)) (node (lf 10805813393) (lf 125358956036148) (lf 10805813393) (lf 10805813393)) (node (lf 127556839309448) (lf 1130514567479771162) (lf 127556839309448) (lf 127556839309448)) (node (lf 2056403) (lf 7010456383720266088468) (lf 2056403) (lf 2056403))) (node (node (lf 112710479093893) (lf 1117002667811340360) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511147) (lf 125356808339514) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107603027) (lf 16845766726) (lf 6107603027) (lf 6107603027)) (node (lf 3449251) (lf 1044936278686892054) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 1026922980091314204) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 15435874368) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 666607516339306504) (lf 15101305037) (lf 15101305037)) (node (lf 3408183) (lf 87966836375584) (lf 3408183) (lf 3408183))) (node (node (lf 8043492070650799079562) (lf 119860459044954) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 138000521560072) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 8560289124092278980616) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 130854233178222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 100064886784054) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 8043618185729653817398) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082829) (lf 1130514567882424352) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 828753600833699860) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 125359358738443) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 138002266783818) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211535) (lf 6272640667264605274138) (lf 3211535) (lf 3211535))) (node (node (lf 954848892909928580) (lf 109961632350236) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629418) (lf 1035947774753685594) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321423) (lf 8560009900915381501960) (lf 15101321423) (lf 15101321423)) (node (lf 3506497) (lf 1044936279626416164) (lf 3506497) (lf 3506497))) (node (node (lf 86322065875085) (lf 1867948) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342661) (lf 1103463281961631756) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500755017) (lf 8191020978444014092300) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424633) (lf 1071971072335528016) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7231862348606289805445) (lf 102263641604154) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6912598055) (lf 8265042165009354391606) (lf 6912598055) (lf 6912598055)) (node (lf 6375989323) (lf 1130496976098770982) (lf 6375989323) (lf 6375989323)) (node (lf 9445854497302812360888) (lf 882786895523250196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1140957193) (lf 981879287236476956) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 112163608395840) (lf 97318457409680) (lf 97318457409680)) (node (lf 16510501014) (lf 134703328460868) (lf 16510501014) (lf 16510501014)) (node (lf 3162395) (lf 7453340374375221149722) (lf 3162395) (lf 3162395))) (node (node (lf 10805764233) (lf 1035953269090598940) (lf 10805764233) (lf 10805764233)) (node (lf 103916332482716) (lf 9150593983432754987092) (lf 103916332482716) (lf 103916332482716)) (node (lf 123710025113761) (lf 855785093397463048) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195211) (lf 1071953479478394918) (lf 3195211) (lf 3195211))) (node (node (lf 4228128799) (lf 112162668757044) (lf 4228128799) (lf 4228128799)) (node (lf 12027736542807803314182) (lf 1103509461450686476) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909415) (lf 720652910891106316) (lf 909415) (lf 909415)) (node (lf 9328656391) (lf 130854232637510) (lf 9328656391) (lf 9328656391))))) (node (node (node (node (lf 155659) (lf 119858311290970) (lf 8781650082664010203198) (lf 155659)) (node (lf 35736342749213) (lf 13422362676) (lf 35736342749213) (lf 35736342749213)) (node (lf 57730333810761) (lf 1130517865746268182) (lf 57730333810761) (lf 57730333810761)) (node (lf 679987) (lf 7453340366678639755276) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 119856096297024) (lf 1400971) (lf 1400971)) (node (lf 1342097980609806346) (lf 8486511180285328752694) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 123709085573321) (lf 1130514568553513002) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018081) (lf 7674593214670058078230) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812111379) (lf 8043600157037493141532) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 1008926169741606976) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 1130534363252768862) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 96767761383456) (lf 3457321) (lf 3457321))) (node (node (lf 85231410240267290920763402) (lf 109962706092096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 21475369022) (lf 1117019166726881382) (lf 21475369022) (lf 21475369022)) (node (lf 128108474425509) (lf 74772696842248) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391835) (lf 96768432472106) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204363) (lf 119856096297012) (lf 122052099637318) (lf 1204363)) (node (lf 1008894837821505680) (lf 1035951066443415604) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1486230763019452426) (lf 1130534358689366042) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1728691) (lf 693635712381304852) (lf 1728691) (lf 1728691))) (node (node (lf 7526974222789667537028) (lf 136353133158520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460059277) (lf 7822320309438543102010) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586579) (lf 138002669371472) (lf 6107586579) (lf 6107586579)) (node (lf 3383707) (lf 882787995034877974) (lf 3383707) (lf 3383707))) (node (node (lf 29139004465157) (lf 112160655540252) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505322663) (lf 8043735289215570313288) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832738461) (lf 675614716802023432) (lf 14832738461) (lf 14832738461)) (node (lf 3391803) (lf 792724804888477732) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 125358554054740) (lf 1286173) (lf 1286173)) (node (lf 46734143692867) (lf 1103489669972656136) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526567) (lf 5903624713299868942348) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 107763951403076) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630683653) (lf 954863185621057590) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 102266795671606) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 1130534359092019232) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781943) (lf 936845489449074708) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 1117015861950873696) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 8486484160886587736122) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 138003608961118) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326223) (lf 7453232287984164061210) (lf 3326223) (lf 3326223))) (node (node (lf 1252030384766599174) (lf 13691486236) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105016045559979) (lf 15034056800) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008928926708908190) (lf 828753600028393480) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195205) (lf 1044925280483475492) (lf 3195205) (lf 3195205))) (node (node (lf 103914654638221) (lf 100059853537332) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377247941) (lf 1130491476795719692) (lf 125908377247941) (lf 125908377247941)) (node (lf 860233) (lf 675616915825278988) (lf 860233) (lf 860233)) (node (lf 3539321) (lf 1071984266475061352) (lf 3539321) (lf 3539321)))) (node (node (node (lf 581639) (lf 954865384644313146) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 954875283403079734) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 138001058676774) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 999880487445512212) (lf 2056379) (lf 2056379))) (node (node (lf 5435957257) (lf 819740897712701468) (lf 5435957257) (lf 5435957257)) (node (lf 11879694480) (lf 125357747929152) (lf 11879694480) (lf 11879694480)) (node (lf 66526963769429) (lf 1130534361507938372) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326235) (lf 8560145018799807512602) (lf 3326235) (lf 3326235))) (node (node (lf 12416458901) (lf 136349911810076) (lf 12416458901) (lf 12416458901)) (node (lf 4362592311) (lf 126458065109076) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 101164197281800) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342667) (lf 909828290939273254) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 125356808290356) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 1130496974890811412) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927759) (lf 738667310608580620) (lf 7449927759) (lf 7449927759)) (node (lf 819740903148535836) (lf 130854232637528) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 548883) (lf 126455381057638) (lf 7674755369545411149892) (lf 548883)) (node (lf 53330676293661) (lf 15302492212) (lf 53330676293661) (lf 53330676293661)) (node (lf 99135754527527676485861384) (lf 1130493676758532122) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2007267) (lf 1044912086343794700) (lf 2007267) (lf 2007267))) (node (node (lf 9887580933094851559428) (lf 15301926976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816082665643) (lf 15302311990) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085524113) (lf 1130534359763107882) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195139) (lf 855780696290476054) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1117012562409111616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029609626) (lf 5682227753418909384712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260715) (lf 1044936279357980704) (lf 3260715) (lf 3260715))) (node (node (lf 102815008792731) (lf 1409088) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 1103463281693196296) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004452) (lf 7674755336560062316552) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211615) (lf 1044928579018358826) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597587) (lf 425991) (lf 8781587038866296668234) (lf 1597587)) (node (lf 2886000675) (lf 1867828) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 1130496975696117792) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007253) (lf 7231844334202947633172) (lf 2007253) (lf 2007253))) (node (node (lf 253969) (lf 14227767307) (lf 253969) (lf 253969)) (node (lf 103915460010125) (lf 9150485882748046737466) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 134705745100904) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 828750302701420570) (lf 3260681) (lf 3260681))) (node (node (lf 10182836931262867980292) (lf 125354795073564) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 8265123239698251857992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338139) (lf 7231817306008113594376) (lf 6510338139) (lf 6510338139)) (node (lf 3244351) (lf 101166882258980) (lf 3244351) (lf 3244351))) (node (node (lf 18143888187405) (lf 125358956707930) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459212463588810756) (lf 1130514566271811592) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1071984270166999206) (lf 792714907673067532) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3441009) (lf 127555160834118) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074084997) (lf 1008906381149601846) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 954863182198341686) (lf 125905692565637) (lf 125905692565637)) (node (lf 990904631520952460) (lf 138000521789476) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161192) (lf 101165002588180) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302663) (lf 136354743804024) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 8486511182484352008250) (lf 16040468655) (lf 16040468655)) (node (lf 1098995421161226388) (lf 138001460543550) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227925) (lf 7010528444612839030810) (lf 3227925) (lf 3227925))) (node (node (lf 1237139) (lf 8486457122796149047324) (lf 1237139) (lf 1237139)) (node (lf 9224227824150620029098) (lf 8265123246295321624660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332689952801) (lf 101166882029576) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 7674611237864660615206) (lf 3162439) (lf 3162439))) (node (node (lf 8117288054694580748428) (lf 981884780365135924) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412670172896167502018) (lf 1130496974353940492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915977) (lf 7010456379322219577356) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359103) (lf 1044939579503476798) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122313) (lf 12482723847) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 13691699254) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 1130514568285077542) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 8560226080294565445652) (lf 2105589) (lf 2105589))) (node (node (lf 10805715085) (lf 112160655441948) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 116561923440704) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248956297300) (lf 138003608223814) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3490077) (lf 936833390794637338) (lf 3490077) (lf 3490077))) (node (node (lf 87970997764232) (lf 123156845822004) (lf 87970997764232) (lf 87970997764232)) (node (lf 4228341815) (lf 123159932829786) (lf 4228341815) (lf 4228341815)) (node (lf 1153045214564843680) (lf 855758700689211400) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342673) (lf 1044936279760633894) (lf 3342673) (lf 3342673))) (node (node (lf 10805829787) (lf 13690732596) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 1130531059751780372) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040706222) (lf 747674509863337996) (lf 16040706222) (lf 16040706222)) (node (lf 85771235622940) (lf 882809986475393086) (lf 85771235622940) (lf 85771235622940))))) (node (node (node (node (lf 1138821) (lf 1409163) (lf 999906875724726340) (lf 1138821)) (node (lf 10625756967207516225564) (lf 1008922871206674484) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 128107132035209) (lf 134702523695130) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023651) (lf 7010438369321756573716) (lf 2023651) (lf 2023651))) (node (node (lf 95118293082253) (lf 136348502523968) (lf 95118293082253) (lf 95118293082253)) (node (lf 837765199746654346) (lf 112162668806202) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1008921229322190992) (lf 138001461411902) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293443) (lf 96767090294806) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 918836589034422300) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 1117015860944044096) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853205) (lf 5682263782215928414216) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 8191210140623480274976) (lf 3424565) (lf 3424565))) (node (node (lf 102815008776339) (lf 125357748748360) (lf 102815008776339) (lf 102815008776339)) (node (lf 5033746499) (lf 1130493675550572552) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 8560226073697495678984) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342687) (lf 114361558761552) (lf 3342687) (lf 3342687)))) (node (node (node (lf 872488965) (lf 136348502523956) (lf 8560289163674697580624) (lf 872488965)) (node (lf 12013838499) (lf 837769590544482358) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300426) (lf 138001058627616) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121147447) (lf 792723704303091732) (lf 8121147447) (lf 8121147447))) (node (node (lf 385031) (lf 14630469643) (lf 385031) (lf 385031)) (node (lf 846771849111306380) (lf 8043735281518988918842) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 134702926594110) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 7674566195271317061658) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670547) (lf 7822320292945868685340) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 126457259802696) (lf 16711622839) (lf 16711622839)) (node (lf 6376087583) (lf 792721504474497032) (lf 6376087583) (lf 6376087583)) (node (lf 3375425) (lf 936845490522816548) (lf 3375425) (lf 3375425))) (node (node (lf 1279039888305586188) (lf 125359359361120) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840311491) (lf 1130525561388253192) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 666609715362562060) (lf 1908841) (lf 1908841)) (node (lf 3424627) (lf 1044946176036372554) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221601413) (lf 1035927978913873974) (lf 13221601413) (lf 13221601413)) (node (lf 125355399856260) (lf 1035927976698970166) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 137999715713060) (lf 5436465223) (lf 5436465223)) (node (lf 141303956299961) (lf 7674701299961603538964) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1695903) (lf 1117019160754192486) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 15302344762) (lf 12819226791) (lf 12819226791)) (node (lf 16577716375) (lf 1130525565012131902) (lf 16577716375) (lf 16577716375)) (node (lf 3227927) (lf 855785094605422618) (lf 3227927) (lf 3227927))) (node (node (lf 12282224791) (lf 119857237147676) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 9150566961834990714964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457250336) (lf 936845488643768328) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293511) (lf 96768163889190) (lf 3293511) (lf 3293511))) (node (node (lf 8117414157133615890572) (lf 12214255668) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8412670172895966150788) (lf 1130507969470382092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541542600) (lf 693631314334793740) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473791) (lf 107764488273988) (lf 3473791) (lf 3473791)))) (node (node (node (lf 900799099506311300) (lf 1116994971498381370) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7046750245) (lf 8486457137089800208438) (lf 7046750245) (lf 7046750245)) (node (lf 1712209) (lf 1130531060959739942) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 7010456384819777716246) (lf 2007229) (lf 2007229))) (node (node (lf 11879456905) (lf 125354794975260) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 1671232) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 138002265997386) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 792723705108398112) (lf 3244321) (lf 3244321))) (node (node (lf 101165808386184) (lf 900819992575541302) (lf 101165808386184) (lf 101165808386184)) (node (lf 105015911309487) (lf 126458467762266) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913024035) (lf 8560145008904202862600) (lf 6913024035) (lf 6913024035)) (node (lf 3490133) (lf 936839987327451174) (lf 3490133) (lf 3490133))) (node (node (lf 10671579287) (lf 15301345332) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 1130493676490096662) (lf 48933166964745) (lf 48933166964745)) (node (lf 909393) (lf 96766419206156) (lf 909393) (lf 909393)) (node (lf 1008892087766876188) (lf 1044939574134489150) (lf 1008892087766876188) (lf 1008892087766876188)))))) (node (node (node (node (node (lf 155653) (lf 100067101294603) (lf 1044939574134636606) (lf 155653)) (node (lf 14966841503) (lf 981894675969933364) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745221) (lf 138001058545686) (lf 57730333745221) (lf 57730333745221)) (node (lf 974899) (lf 1044936278015803404) (lf 974899) (lf 974899))) (node (node (lf 614411) (lf 116557292929088) (lf 614411) (lf 614411)) (node (lf 162734700527624) (lf 119858981978166) (lf 162734700527624) (lf 162734700527624)) (node (lf 12396644407632502259728) (lf 1130507971483648042) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 210014640652350) (lf 792723704437309462) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7674638256168252833928) (lf 819740898383806492) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 29140480991253) (lf 1035944469373550656) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439131) (lf 1130534362313244752) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260711) (lf 101166882226208) (lf 3260711) (lf 3260711))) (node (node (lf 50029725442067) (lf 12215222326) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015844126878) (lf 126458870415456) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504007331) (lf 8191237149027105013768) (lf 15504007331) (lf 15504007331)) (node (lf 3277145) (lf 8781587019075087368230) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204359) (lf 4295393291) (lf 999913472794427462) (lf 1204359)) (node (lf 15100813469) (lf 14630469684) (lf 15100813469) (lf 15100813469)) (node (lf 127557309112456) (lf 1130517866014703642) (lf 127557309112456) (lf 127557309112456)) (node (lf 2056371) (lf 7231817312605183361044) (lf 2056371) (lf 2056371))) (node (node (lf 112711552835717) (lf 119860458774618) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 1035930175722225722) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 134703731834954) (lf 5704933443) (lf 5704933443)) (node (lf 3482023) (lf 855766398478565398) (lf 3482023) (lf 3482023))) (node (node (lf 29139004465171) (lf 102265050841116) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642841255) (lf 16643981376) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101304989) (lf 7674512142180183867400) (lf 15101304989) (lf 15101304989)) (node (lf 3424567) (lf 1044923081460072480) (lf 3424567) (lf 3424567))) (node (node (lf 8043618172539944263818) (lf 126457528811622) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235375299) (lf 134702523547656) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 8781650052977196253192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539297) (lf 104465416519742) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483134469) (lf 900819990092513334) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 8264979114614571089974) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 1130517866417356832) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 7674593213570546450452) (lf 2040055) (lf 2040055))) (node (node (lf 1187975) (lf 1035951068658057312) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 9150539925943575281722) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 134704134553680) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244303) (lf 828753601236353050) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 1008918477186793500) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 14631403610) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321375) (lf 792723703497785352) (lf 15101321375) (lf 15101321375)) (node (lf 3522881) (lf 936838887815823396) (lf 3522881) (lf 3522881))) (node (node (lf 103914386186389) (lf 15436447846) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377215173) (lf 1130484879725854732) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032807) (lf 8559955859918876213260) (lf 8121032807) (lf 8121032807)) (node (lf 3449251) (lf 122057602613336) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 102263910039610) (lf 73735) (lf 73735)) (node (lf 6912663591) (lf 8486403093894271664182) (lf 6912663591) (lf 6912663591)) (node (lf 7449731147) (lf 134701986922534) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315284664) (lf 7674728321559367811092) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214731789) (lf 1008900885000749084) (lf 2214731789) (lf 2214731789)) (node (lf 11879694508) (lf 954873077803057216) (lf 11879694508) (lf 11879694508)) (node (lf 16510599318) (lf 138001863344196) (lf 16510599318) (lf 16510599318)) (node (lf 3195163) (lf 7674701303260138422298) (lf 3195163) (lf 3195163))) (node (node (lf 12416458903) (lf 15302098972) (lf 12416458903) (lf 12416458903)) (node (lf 1564735) (lf 1035953272848695380) (lf 1564735) (lf 1564735)) (node (lf 141302345490593) (lf 882806691161735176) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244363) (lf 855785095410728998) (lf 3244363) (lf 3244363))) (node (node (lf 6375612447) (lf 954865381221548084) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106405347334) (lf 1130534357749841932) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7449927759) (lf 7674566187574735667212) (lf 7449927759) (lf 7449927759)) (node (lf 94568469200907) (lf 114361558040656) (lf 94568469200907) (lf 94568469200907))))) (node (node (node (node (lf 286731) (lf 123156845821963) (lf 936856480001867844) (lf 286731)) (node (lf 53330676293663) (lf 1117002666804314164) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852041) (lf 1130525562327777302) (lf 48933703852041) (lf 48933703852041)) (node (lf 1666396739890462770) (lf 855760900920426508) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1663115) (lf 123151745286151) (lf 1663115) (lf 1663115)) (node (lf 1342104577880973322) (lf 123157516910646) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 123709085556937) (lf 1130517867088445482) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249009888) (lf 792727002972241942) (lf 17249009888) (lf 17249009888))) (node (node (lf 1812127763) (lf 8264961085922410414108) (lf 1812127763) (lf 1812127763)) (node (lf 169328347742228) (lf 125358956036160) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410684874907) (lf 1103512766159634536) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 1044931881311469600) (lf 3162411) (lf 3162411))) (node (node (lf 85232590831888008332066826) (lf 116559775957056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 16644866168) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 999873890375745544) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440987) (lf 101166478983210) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335435) (lf 123154362794036) (lf 127550328864838) (lf 1335435)) (node (lf 1335331) (lf 15033172020) (lf 1335331) (lf 1335331)) (node (lf 1486237360290619402) (lf 1103472079396962336) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9224480056518695862450) (lf 8559982885914686996500) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046280383705464964) (lf 136353133191288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 8043681238323460374586) (lf 103915728511141) (lf 103915728511141)) (node (lf 1745107) (lf 16443113560) (lf 1745107) (lf 1745107)) (node (lf 3178761) (lf 936831191771381782) (lf 3178761) (lf 3178761))) (node (node (lf 46731190509573) (lf 954848888547180572) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968320663) (lf 8265096218100487585864) (lf 135801968320663) (lf 135801968320663)) (node (lf 8265136760400524181660) (lf 5903651732698609958920) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3440955) (lf 828753601907441700) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236565) (lf 1035944474071318612) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953868501719538221060) (lf 1130511267736879112) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726941351) (lf 6051198665889813790732) (lf 135805726941351) (lf 135805726941351)) (node (lf 3285391) (lf 114361021104198) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 954863185889493046) (lf 4630814725) (lf 4630814725)) (node (lf 3557072931) (lf 9150422830154240180278) (lf 3557072931) (lf 3557072931)) (node (lf 121509793800333) (lf 1130494776941264932) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023607) (lf 96766956077076) (lf 2023607) (lf 2023607))) (node (node (lf 1302667) (lf 1867787) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 134705745166440) (lf 121510330671253) (lf 121510330671253)) (node (lf 3457297) (lf 7674593216869081333786) (lf 3457297) (lf 3457297))) (node (node (lf 1252030385236402182) (lf 8043735265026314502172) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 105015911276699) (lf 1867980) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 747672309632122888) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 828755801064947750) (lf 3227973) (lf 3227973))) (node (node (lf 103914386137229) (lf 900819985864507444) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747289221) (lf 1103472078054785036) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032777) (lf 6125012663782550487052) (lf 8121032777) (lf 8121032777)) (node (lf 3187075) (lf 104465953243198) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 954865384912748602) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 981896881167351862) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448523) (lf 1130507971215212582) (lf 14027448523) (lf 14027448523)) (node (lf 2105595) (lf 1044916484390305812) (lf 2105595) (lf 2105595))) (node (node (lf 5436088337) (lf 837755296490618908) (lf 5436088337) (lf 5436088337)) (node (lf 11879678096) (lf 1035937872303685696) (lf 11879678096) (lf 11879678096)) (node (lf 66526426865737) (lf 138002265882694) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 7674728324857902694426) (lf 3375389) (lf 3375389))) (node (node (lf 12416360585) (lf 109962706092084) (lf 12416360585) (lf 12416360585)) (node (lf 4362592303) (lf 136353669906516) (lf 4362592303) (lf 4362592303)) (node (lf 1013431976714698912) (lf 1044936277747367944) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178833) (lf 936849888703545382) (lf 3178833) (lf 3178833))) (node (node (lf 4228112407) (lf 12482723892) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 134701986775060) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902862) (lf 792724803277864972) (lf 16040902862) (lf 16040902862)) (node (lf 819740903416971292) (lf 1071984267011932264) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 548899) (lf 1409031) (lf 8560199085085080240196) (lf 548899)) (node (lf 53330676293649) (lf 1671220) (lf 53330676293649) (lf 53330676293649)) (node (lf 128107132035269) (lf 1130494776270176282) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007251) (lf 936825694213242892) (lf 2007251) (lf 2007251))) (node (node (lf 1206973497100812292) (lf 126452897726528) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102815948431523) (lf 126456051843126) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322191048) (lf 16443179184) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3227907) (lf 882802294054748182) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 9150404801462079504412) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 125359358738496) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224362949183415074970) (lf 5903588682303826657288) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309867) (lf 855771894828744736) (lf 3309867) (lf 3309867))) (node (node (lf 102814874558611) (lf 136350985551936) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 1103464381204840456) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 8560199052099731406856) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244383) (lf 104465954111550) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1597603) (lf 1105972) (lf 999913472794493008) (lf 1597603)) (node (lf 6644129827) (lf 136354743648308) (lf 6644129827) (lf 6644129827)) (node (lf 120410282221763) (lf 134701986873376) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023543) (lf 720657308937617428) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 1117009264881107028) (lf 385041) (lf 385041)) (node (lf 846773498580123812) (lf 981896881435787322) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1794259) (lf 138004279984232) (lf 1794259) (lf 1794259)) (node (lf 3326217) (lf 7010483408616565243930) (lf 3326217) (lf 3326217))) (node (node (lf 10182981046450943836164) (lf 1035913683047809052) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 8486511190180933402696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034719) (lf 7674539163777948139528) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277119) (lf 855780697230000164) (lf 3277119) (lf 3277119))) (node (node (lf 1279039888305635348) (lf 1035947772606201946) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111478853827) (lf 1130517864806744072) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108013067185963174) (lf 828743704692031500) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3457393) (lf 130853695766598) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221568645) (lf 1008906378532012043) (lf 13221568645) (lf 13221568645)) (node (lf 94569074278532) (lf 981884780365217846) (lf 94569074278532) (lf 94569074278532)) (node (lf 990906280989720716) (lf 134702523777060) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 206716307161176) (lf 7231979442191768993812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433735) (lf 15435874315) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 1130514569895690302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277077) (lf 765696604954247194) (lf 3277077) (lf 3277077))) (node (node (lf 1302679) (lf 8265123215508996046876) (lf 1302679) (lf 1302679)) (node (lf 9224227824150620029082) (lf 1026940576035717204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287299617) (lf 855780695350951944) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 8191120071929467584550) (lf 3211591) (lf 3211591))) (node (node (lf 8117414157133615939732) (lf 1008906378532012084) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7822338331541218279556) (lf 134701986709516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835899593) (lf 7231817308207136849932) (lf 136904835899593) (lf 136904835899593)) (node (lf 3383707) (lf 1071961177267748926) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899086345) (lf 12482723851) (lf 4899086345) (lf 4899086345)) (node (lf 1035927981531652230) (lf 8043735279319965663286) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 1130517866820010022) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 8781587009179482718228) (lf 2105565) (lf 2105565))) (node (node (lf 11879456909) (lf 954848888547082268) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 119860458373184) (lf 3557187619) (lf 3557187619)) (node (lf 1549304248486494280) (lf 138004279394374) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3522845) (lf 8560226083593100328986) (lf 3522845) (lf 3522845))) (node (node (lf 101165808402580) (lf 1409076) (lf 101165808402580) (lf 101165808402580)) (node (lf 4228341807) (lf 9150593986731289870426) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214430625952) (lf 7453340364479616499720) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375445) (lf 1071957877524906022) (lf 3375445) (lf 3375445))) (node (node (lf 10805829783) (lf 116553870213172) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874311) (lf 1130488178931875862) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407076245678) (lf 765688908372852748) (lf 131407076245678) (lf 131407076245678)) (node (lf 954848891969896476) (lf 936853181466984510) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 1204357) (lf 136350985707640) (lf 1044942872669519940) (lf 1204357)) (node (lf 10805829789) (lf 14227767348) (lf 10805829789) (lf 10805829789)) (node (lf 127557309112516) (lf 138001058578458) (lf 127557309112516) (lf 127557309112516)) (node (lf 2023635) (lf 675621312663830548) (lf 2023635) (lf 2023635))) (node (node (lf 112710479126669) (lf 136348770959424) (lf 112710479126669) (lf 112710479126669)) (node (lf 837764100167843978) (lf 954865381221597242) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008921229322158224) (lf 134703329181764) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3318163) (lf 1044931880640380950) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 7822257242551085383708) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 126459138850880) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853197) (lf 5903624711100845686792) (lf 14832853197) (lf 14832853197)) (node (lf 3506485) (lf 8560145022098342395936) (lf 3506485) (lf 3506485))) (node (node (lf 120409073901723) (lf 1035937877001551944) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 1130494775062216712) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 8781587002582412951560) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408225) (lf 12349472856) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409359877) (lf 837769595309211702) (lf 8781695128555888640080) (lf 1409359877)) (node (lf 15235063971) (lf 7379535399074901999670) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 1130507970812559392) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974951) (lf 7010501419716539875348) (lf 974951) (lf 974951))) (node (node (lf 647199) (lf 14630871130) (lf 647199) (lf 647199)) (node (lf 846773498580074636) (lf 8265096210403906191418) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 134703329247300) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 720660608680460314) (lf 3260685) (lf 3260685))) (node (node (lf 10537312389) (lf 8043681221830785957916) (lf 10537312389) (lf 10537312389)) (node (lf 16644513974) (lf 136352864600136) (lf 16644513974) (lf 16644513974)) (node (lf 12913153249393756454942) (lf 720650711867850760) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408193) (lf 96768029818916) (lf 3408193) (lf 3408193))) (node (node (lf 88521223397525) (lf 15033794656) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 1103509461182251016) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121032807) (lf 7453151215494289850380) (lf 8121032807) (lf 8121032807)) (node (lf 3252619) (lf 114361021169744) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 12214951990) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 12214337590) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 1130514568150859812) (lf 6376005711) (lf 6376005711)) (node (lf 136905775456441) (lf 855765298966937620) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695919) (lf 16643981319) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1117018064396681274) (lf 16040452263) (lf 16040452263)) (node (lf 16510599378) (lf 1130534361105285182) (lf 16510599378) (lf 16510599378)) (node (lf 3277079) (lf 101165405093914) (lf 3277079) (lf 3277079))) (node (node (lf 10805764245) (lf 1026943870812553244) (lf 10805764245) (lf 10805764245)) (node (lf 12685107373) (lf 1026943874570649684) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401054597152) (lf 96766150770696) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342663) (lf 936845490657034278) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 1116992771199516724) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167501956) (lf 137998105100300) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136355080093896) (lf 828750301761896460) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506559) (lf 114361557975110) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1138699) (lf 109960223064128) (lf 1138699) (lf 1138699)) (node (lf 7046750217) (lf 116560447045686) (lf 7046750217) (lf 7046750217)) (node (lf 53331750412361) (lf 1130534359494672422) (lf 53331750412361) (lf 53331750412361)) (node (lf 1810621) (lf 693636811892932630) (lf 1810621) (lf 1810621))) (node (node (lf 14026940553) (lf 1035913683047710748) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 136353133035584) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 1130525565817438282) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 792724804620042272) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 954863188104085558) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 9150621008329054142554) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504023779) (lf 882780298453483528) (lf 15504023779) (lf 15504023779)) (node (lf 3539285) (lf 91265371258918) (lf 3539285) (lf 3539285))) (node (node (lf 12819095707) (lf 126450682822708) (lf 12819095707) (lf 12819095707)) (node (lf 57729259986953) (lf 1130494776001740822) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944145) (lf 1044931879969292300) (lf 7449944145) (lf 7449944145)) (node (lf 10469212171) (lf 936853182003937342) (lf 10469212171) (lf 10469212171)))))) (node (node (node (node (node (lf 548869) (lf 100067101990966) (lf 1071961172301512766) (lf 548869)) (node (lf 8191210140627843104918) (lf 1008916274136809524) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166948361) (lf 1130507970141470742) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 1071957875780075532) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 116553870213131) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 9150566945342316298294) (lf 1400875) (lf 1400875)) (node (lf 114912858317001) (lf 1130511270018580522) (lf 114912858317001) (lf 114912858317001)) (node (lf 210014640521278) (lf 828753600967917590) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1204243) (lf 7379517370382741323804) (lf 1204243) (lf 1204243)) (node (lf 169328347856932) (lf 14227767360) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066955) (lf 134705744511064) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 96767761236000) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 102266124632122) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015575691422) (lf 136354475212896) (lf 105015575691422) (lf 105015575691422)) (node (lf 1035953273856082082) (lf 8560172030501967134728) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342681) (lf 1044926379995103270) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335431) (lf 9328656436) (lf 1044949469739221062) (lf 1335431)) (node (lf 123705863938193) (lf 1117012562409111604) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 137999044771866) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 693635711173345300) (lf 1859795) (lf 1859795))) (node (node (lf 112711552966797) (lf 123158993305611) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059301) (lf 12482773050) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933395) (lf 138002266718282) (lf 5704933395) (lf 5704933395)) (node (lf 3514795) (lf 8191210135125922136086) (lf 3514795) (lf 3514795))) (node (node (lf 46731190509587) (lf 9150422815860589019164) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 1035940077903855688) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 666607517547266056) (lf 14832804045) (lf 14832804045)) (node (lf 3522871) (lf 909815091565248544) (lf 3522871) (lf 3522871))) (node (node (lf 8043618171440365453450) (lf 1671340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1017928978064244931) (lf 138001058430984) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 108203214782563847118569510) (lf 5534689831825006821388) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408231) (lf 1044939578966605886) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630618117) (lf 900819990360948790) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 1026922981836144694) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301381) (lf 1130525562998865952) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130743) (lf 7010528441314304147476) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 15033171979) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 8265123232001670463546) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 138002669437008) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260687) (lf 7010510430214329516058) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856606773254) (lf 125358017052700) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414164371814563866) (lf 1117012568046501978) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14967070927) (lf 828752500516749320) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 90165859631140) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 16644407416) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853765) (lf 1130485979237498892) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032777) (lf 8781316788803793485836) (lf 8121032777) (lf 8121032777)) (node (lf 3473785) (lf 127555160834136) (lf 3473785) (lf 3473785)))) (node (node (node (lf 188423) (lf 900822189384204346) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 109963377180726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 138000521805862) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521933496) (lf 936830091722801172) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5435957261) (lf 125355869569052) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 981894675969933376) (lf 97318457409680) (lf 97318457409680)) (node (lf 135254830104726) (lf 1130525565414785092) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244315) (lf 855768597501820954) (lf 3244315) (lf 3244315))) (node (node (lf 12416376969) (lf 1117018062383415324) (lf 12416376969) (lf 12416376969)) (node (lf 35738356244535) (lf 15302557780) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709890896033) (lf 101164197134344) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260747) (lf 882806693175001126) (lf 3260747) (lf 3260747))) (node (node (lf 2080595991) (lf 981886979388424244) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 1130488178797658132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927727) (lf 720652912099065868) (lf 7449927727) (lf 7449927727)) (node (lf 94568470110236) (lf 1044949475108126800) (lf 94568470110236) (lf 94568470110236))))) (node (node (node (node (lf 548875) (lf 123156846174304) (lf 107758045675588) (lf 548875)) (node (lf 35736342732817) (lf 119860458373172) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729796874249) (lf 1103509462121775126) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023669) (lf 8560145011103226118156) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 123151745286155) (lf 1155085) (lf 1155085)) (node (lf 10994520702000933650442) (lf 9150593966940080570422) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724066449) (lf 138000118513706) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162371) (lf 765694405930991638) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 1026920781068025884) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1035947767908483136) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1130534363923857512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195179) (lf 855785095008075808) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 119858310889536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 136354877866086) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474179749) (lf 1044909887320539144) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490139) (lf 1044928579018211370) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 15301926964) (lf 1044957166320730182) (lf 1597579)) (node (lf 2617548835) (lf 1117015860944044084) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500754599946) (lf 1130493677161185312) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040053) (lf 828750302298767380) (lf 2040053) (lf 2040053))) (node (node (lf 139275) (lf 1008922873824018516) (lf 139275) (lf 139275)) (node (lf 97318390243469) (lf 8265042167208377647162) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 16845766744) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 1071939182068957206) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 981870486714056732) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 8486457146985404858440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 828747002958528520) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 7674593222366639472676) (lf 3506491) (lf 3506491))) (node (node (lf 18143888236557) (lf 14228488276) (lf 18143888236557) (lf 18143888236557)) (node (lf 1459205866317692932) (lf 134699301781512) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1108016365787996386) (lf 6124985642184786214924) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3375473) (lf 11811881030) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9463472261) (lf 981884780365135879) (lf 9463472261) (lf 9463472261)) (node (lf 3557072901) (lf 900819985864589366) (lf 3557072901) (lf 3557072901)) (node (lf 990906280989769924) (lf 1130496975964553252) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2039929) (lf 1044931880506163220) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 1867915) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 9150566947541339553850) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364932) (lf 138004682702958) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178773) (lf 747682206444732442) (lf 3178773) (lf 3178773))) (node (node (lf 10256632915856606773254) (lf 8265096193911231774748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 15436709990) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 7674593206973476683784) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260741) (lf 7010528451209908797478) (lf 3260741) (lf 3260741))) (node (node (lf 121506572181645) (lf 112162400288820) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311429) (lf 1130493675819008012) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835916005) (lf 6272586616372495335436) (lf 136904835916005) (lf 136904835916005)) (node (lf 3219847) (lf 936853188446388286) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 981886982408585274) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 125358017265718) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 1130511269750145062) (lf 14966989007) (lf 14966989007)) (node (lf 2056413) (lf 936830092259754004) (lf 2056413) (lf 2056413))) (node (node (lf 10035389081661512712200) (lf 85766202359836) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1466419) (lf 13422362688) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 138002668585030) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391773) (lf 8560172040397571784730) (lf 3391773) (lf 3391773))) (node (node (lf 12416458889) (lf 116559775957044) (lf 12416458889) (lf 12416458889)) (node (lf 4362592287) (lf 1026943874973302874) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564941984) (lf 1071957875511640072) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244369) (lf 101166210547750) (lf 3244369) (lf 3244369))) (node (node (lf 6375596055) (lf 1116994970222805044) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 1130507970007253012) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040902830) (lf 828753600296828940) (lf 16040902830) (lf 16040902830)) (node (lf 837755296490422279) (lf 882809985267433534) (lf 837755296490422279) (lf 837755296490422279))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1409159) (lf 936856480538820676) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 136353133035572) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 114912455598217) (lf 1130496975293464602) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007219) (lf 1071933684510818316) (lf 2007219) (lf 2007219))) (node (node (lf 1206980094371930122) (lf 524299) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816082649251) (lf 136351656640566) (lf 102816082649251) (lf 102816082649251)) (node (lf 8265082710607389065360) (lf 16845832368) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3252619) (lf 96767090147350) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 837755296893321244) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1035951066443415616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956382669815962) (lf 792710509358055432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375413) (lf 7674701306558673305632) (lf 3375413) (lf 3375413))) (node (node (lf 120407060603027) (lf 954873083708735560) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 1103466580228128776) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867796758692) (lf 936823495189987336) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3277151) (lf 107764488994884) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7158066364012550996100) (lf 425995) (lf 1044949469739286608) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 15435874356) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 138000521756704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991351) (lf 7674566191972782178324) (lf 991351) (lf 991351))) (node (node (lf 647185) (lf 1008926169741606923) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 125358017298490) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728707) (lf 134706147754094) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 7231844337501482516506) (lf 3178765) (lf 3178765))) (node (node (lf 10537312403) (lf 10469507100) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 15302459464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338127) (lf 693629115311538184) (lf 6510338127) (lf 6510338127)) (node (lf 3309887) (lf 96768029671460) (lf 3309887) (lf 3309887))) (node (node (lf 1279039888305635340) (lf 14631141466) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907571876035) (lf 134699301928968) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365787996326) (lf 7010429357724455305228) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3482023) (lf 936859784979284042) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 1008906381418037302) (lf 10000375941) (lf 10000375941)) (node (lf 125355869642914) (lf 1008906378532094006) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 1130507971080994852) (lf 1695823) (lf 1695823)) (node (lf 206716307046488) (lf 855765297758978068) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695879) (lf 15436177510) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 9150593969139103825978) (lf 12819226795) (lf 12819226795)) (node (lf 1098999269653250196) (lf 1130517868430622782) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162391) (lf 8560054946807259938842) (lf 3162391) (lf 3162391))) (node (node (lf 1499287) (lf 1026940572277620764) (lf 1499287) (lf 1499287)) (node (lf 9224227824150619963546) (lf 8486484175180238897236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457315920) (lf 882802293115224072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 101166882275366) (lf 3227975) (lf 3227975))) (node (node (lf 8117414157133615939724) (lf 125356539822132) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412634141899923931268) (lf 138000521592844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129425608) (lf 693631313126834188) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408255) (lf 107764488126532) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740205138888510980100) (lf 12483387450) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 8265096208204882935862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 137999850078246) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 999880487445659668) (lf 2105533) (lf 2105533))) (node (node (lf 14026940557) (lf 981870486713958428) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 123158993305664) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248956297288) (lf 138004682096710) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3178785) (lf 1044919782925336602) (lf 3178785) (lf 3178785))) (node (node (lf 101165137297544) (lf 837769597792239670) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228309039) (lf 15302606938) (lf 4228309039) (lf 4228309039)) (node (lf 1859683) (lf 7674701293364533772296) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 7674701309857208188966) (lf 3391829) (lf 3391829))) (node (node (lf 12819112095) (lf 119852807749684) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 1130491477466808342) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407076245678) (lf 96766419058700) (lf 131407076245678) (lf 131407076245678)) (node (lf 954848892238331932) (lf 104459510792254) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1335429) (lf 100064618266676) (lf 8560289157077627813956) (lf 1335429)) (node (lf 123705863954589) (lf 1117009263874179124) (lf 123705863954589) (lf 123705863954589)) (node (lf 114362699776136) (lf 1130507970409906202) (lf 114362699776136) (lf 114362699776136)) (node (lf 2023603) (lf 675621313871790100) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 1008916276754251848) (lf 112711552868493) (lf 112711552868493)) (node (lf 837765199679471754) (lf 981886979388473402) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1008921229187940496) (lf 138001864065092) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3326211) (lf 1071953478404653078) (lf 3326211) (lf 3326211))) (node (node (lf 14161240211) (lf 8043618171436002656284) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 1867840) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853149) (lf 792714907404632072) (lf 14832853149) (lf 14832853149)) (node (lf 3522869) (lf 882793493800976416) (lf 3522869) (lf 3522869))) (node (node (lf 120409073868947) (lf 13423181896) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 1130496974085505032) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 999873890375893000) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440993) (lf 122058140155998) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 837769595577647158) (lf 1071984262045827160) (lf 2483101701)) (node (lf 11476983971) (lf 918836590779252790) (lf 11476983971) (lf 11476983971)) (node (lf 981897982089117834) (lf 1130511269347491872) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974903) (lf 7674584206371291693076) (lf 974903) (lf 974903))) (node (node (lf 647215) (lf 1117012563684425818) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 1026937275755954234) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 16443179078) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326221) (lf 792723704705744922) (lf 3326221) (lf 3326221))) (node (node (lf 14295474325) (lf 8265042150715703230492) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 14228750420) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 7674566185375712411656) (lf 15101321435) (lf 15101321435)) (node (lf 3440961) (lf 1044931881579905060) (lf 3440961) (lf 3440961))) (node (node (lf 88521223397517) (lf 1117015864433901664) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747322053) (lf 1130531058946473992) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274569) (lf 7674512144379207122956) (lf 7047274569) (lf 7047274569)) (node (lf 3375481) (lf 999913478297469008) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221666949) (lf 1116992772206690358) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642884) (lf 1116992771199598646) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 1130525563267301412) (lf 7449747535) (lf 7449747535)) (node (lf 141303956185273) (lf 8191210134026410508308) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7600842271574581133446) (lf 16643981323) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (node (lf 14899888278) (lf 138001863196740) (lf 14899888278) (lf 14899888278)) (node (lf 3293463) (lf 101165405241370) (lf 3293463) (lf 3293463))) (node (node (lf 10134659209) (lf 8486511165991677591580) (lf 10134659209) (lf 10134659209)) (node (lf 12685107357) (lf 8486511196778003169364) (lf 12685107357) (lf 12685107357)) (node (lf 123710025212113) (lf 1044931879700856840) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457353) (lf 96768164036646) (lf 3457353) (lf 3457353))) (node (node (lf 2214846491) (lf 102258876825652) (lf 2214846491) (lf 2214846491)) (node (lf 12027628456416746422278) (lf 1130517865075179532) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136355080077512) (lf 7010483400919983849484) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539327) (lf 12348751942) (lf 3539327) (lf 3539327)))) (node (node (node (lf 106507) (lf 109960491499584) (lf 106507) (lf 106507)) (node (lf 7046733833) (lf 9150539923744552026166) (lf 7046733833) (lf 7046733833)) (node (lf 6510223439) (lf 134701986955306) (lf 6510223439) (lf 6510223439)) (node (lf 1153058959936684220) (lf 8191048005539336503318) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 11879587985) (lf 10469408796) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 981901273039798336) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275482) (lf 1130534361910591562) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326241) (lf 828753601639006240) (lf 3326241) (lf 3326241))) (node (node (lf 32437673631771) (lf 981884785868357686) (lf 32437673631771) (lf 32437673631771)) (node (lf 860289795624386718) (lf 136354072559706) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789635) (lf 7453367386077380771848) (lf 15369789635) (lf 15369789635)) (node (lf 3178841) (lf 936839987864404006) (lf 3178841) (lf 3178841))) (node (node (lf 14966579355) (lf 524340) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 1130496975025029142) (lf 48933703852101) (lf 48933703852101)) (node (lf 860241) (lf 855785093665898508) (lf 860241) (lf 860241)) (node (lf 10470121500) (lf 8191291221909447508030) (lf 10470121500) (lf 10470121500)))))))
set_option maxRecDepth 524288 in
private def p33690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x468e06d85f2a3170bcc8c5517da2fa2fd40ef8bf6a343077461981df03c2305c8a88bfea33f051c086810917cd17ae03486c70e0a03042f58266a33b030488d870e8e1b1f34386519ba306466601d8092a32f08cc2d08266a32b1ef43815193821a452a8c8c6fb0d631ef435851558cd601f40408083182a318c0fe9154a31f019c0a4518d88d231c28a5c0672295461e083810d230d462e18390b706891f563ea8728a31316742d08cf4a30f440c60a518581b60e228c1c669011a10ec5ee844319dd46062f18b22a2ff4344329517d83c2079c608517b98e6168467646b98f9e1ae28bcc059015145de3e7870ea2eb077c0d780c1012645ce36087cd0d6d45c6043804f015145be3358adea2db19c4337816322d7057c0ea51698ce219bc027805103b142062369080a2cf11942348cec8d431d7406086a10d951a5e34b91658d8a03028b1c0c107c21b148b0c7bd0ead457e034806b18e14576116829ea2b716848ac5081810e19a4840515987360f9a8abc66b0102020c60c8c8122ab438c16b8031053d44d6335913484bf077c0f08c1904be300a8a9c46919454546044825ea0e3041c0869103182d238e02990708ecf1d9c4718c96a283023423680de91c744ac16d80710ce219bc3358669063a44341c4826f019a036c10281fd006a075c21f8c3718322f5c6588ca7035e13ec471476785b601c43b38237228145368a680c0a29f1ef436d514d8db61ef4362514b81821b1434b86db029d45260f381eb1819451e0408083182d451602c8254a2871f3436b47678ece0b6c038914184de0c7464b510980ce442287ac0c121ea1ab289fc2db00e20c7413747678ce20b6c043913d056a436c334801f006a450406380db03ba0814054843f035632040189103010644fc60c8cb1194e043423584fb085a1d9c0c646e98f5a1ba28a0c2db225d44fe16d866b227e0e2418e8329180944fe1008c0298b331645cd83f118b544f6335823f053d44ee3a986f6a27319ac18e8380a26f059c2715135861e0e02899c1e7028d44460df9110a263174412d46918d221b5c0a447018f9a1c02897c66b070944b63e786e4a25719c433582b9057a022c16b9126a1d7031c8755129857a449e11c829ea24b19a4222844319ee33ac682806b08b60e541f591231a1611cc2a5854d20c51d4e3e68752a247116c03581eb22430304362911f8d2e1d5c1ef511d8dca446e3e786c2a23307dc88bc66b222b0b441c247678dd21eb43b351138dee0862888c66b0cd2443e04481a4a21b19ac885c1f707094426086910781821b14882c6970db60522881c1fd21c5440636e87ad0e0943fe36b87cd0d5943f637c90f78f9e1b42840c44308751c1e04690808d3b1a74383425f8cd619a487b425784ae007c12f50fb8cd60c7c1c050f9811243de08b81a8a1eb1f3436050dd88ce33da86dd0dd21b619ac1c48205040215a63118568a1e719ac878c0c701920e22877c07105b643b611b826e8f6b01c416d823704e11a9635287b4a1d703241c250e98c42184402980550b29439e1689064a1cb008486fc03504a9416e02a905aa1b7436c86f50e38cd619a4870c0890351437e33586230c321384102838521bb0b4465c504b8c6e412a86dc31f199d427e311861909c50e0e3358381870603641c0472789de12042e3909e877f18cc1df8527099d1aa63548726a16f42dc39450d98c661992120c241048618b2353c6a70f91435e0ab83348fa7061c0da46ab8f7e1aac3e990d58c6e1a1a869c4810aad43463e090cf8fa21c62351c7c30d46433639f838aa197180c34350c98f421a9c3a1838ca18f421401b50c58d561cea861c63f0d0d4306355873b071942fe1c68315217b1cec390c7d50e4142ee31984ad0a5204fc268471b8e360e34351873ea1731f4c85bc7d50e2d42d6178826506251eee3dd860c8ef31f143bc47898f121f5437650b38f1e1e8c39750b18faa1e22857c6a30e4a0c52856c66b06aa0d5c17f8298a1571bc4854c7c50e35429e01880330b0d4296295809d044e075a851c2d50531428625184ab075a005c3a487cd0d1d427e328909d8aae127e3e187c50f3d125624a80cb093d426e3188590a13318fc1b58312a12f007401983d4a12b08ec11c9090a1270d54848808b04720b5c14c440b8816365c1fa8d8a8817102c6cd83f91b110d66335835d06b142463358358a11f031c065854aa11b1914333440b88160fcc6c74001800e0014000845b07e60f7c0a4908b8eb242263d686dca10f07e42a55085847608f43165083811a2eec840c473087d41fe3228660a0fb11dc06f507b8a46114283cc61b0c4e138283bc6430ccd41d62918454a0e70314069822a932b26541ae8aa8a0e301b420d807aa0df158c836c46f093941ae06c822aa0d301b407d807aa0cf01b420c807aa0cb03fc175506387be12143a990618f9a1db282fc2d30be915a630c84e089cb139430e84de8acf15a42b3867ea0bb15842af867ea0af02341ce9056a0b701b407e841700f541660fc856308de152a82bc44108da10da82ac52b06c219fa829c52b0cfd41463118615209f148c33f504d822a047c0ea44938916124c06f504b8ca61a14824c7bf208f1f543e95045823e068a821c6270c3a16d42d782dd04dd410631d8654896712c42598036a0170bdc1b383429ff3402c7fc85a11ef1) (ReplayFast.packedGroup 6 0x189430c84fb18f2081419c91bf18d9486e1618c9aa43345cc63352178be631f290ac2cb1925484e1f883e0a4231664138520f81b603642d485f6a41b11ac86e520b8cd219ac1b48a42a41301940a652078d02324a902cc33053a30ba8f2c0c701b203a40718c2f23ca2f2a901c17d02e147fe06380d905d547ee64d831118052f2607080e317920abc1765127821a079c04183410622062c130911ba29e1b9a629d1bf154d1e6600b80c122361a4a38ac7990e291cde3358c531902022c89346c984661b241bc83410d0244bc61546c98e661cdc3de87990e061b2413380c10b3211ac82f90dca3b34764615429d84720a728fbc0dd093947661a08c928e9b1ef43a651cf84720ae28e6c7390eb946de15f918d81ea0baa8b9c0870cd60a9414d513f88ae463463e912f85a617ca88ed1730181444602c82a921db08e412a50e38d860302862c341018244740c55061890a4184360504b99020d0464d47c38116479a395d1e907210a76335808b05420a72385c237227d164603280e3012201dc182c6b10d750986086814684bf0d0414441a980e243b20d2c083051105c63128619239e2f9c8a8872b236e1f0c0b8833903fa47640d2827d18cd05c68e7830517ce1cac8db91fb0f8605c4039825f0352096c30886210b224544044866b04c201c438585cd02e6044401b83b715622bbc8628a0a8e17455c140c28123c21f1a12fcbe7239e0c1439587c302e2454431286190b76455c3e387b70e1606940fe9111067106965f391b7239e01cc39587c302e2454404480650ce219bc33486250c3219ac0d290e323b204440ed82a9239a0ce41b2912f20960afc6338c37190208cc12f51cd8e56473c5f383050f8605c48ab87c70f6e1c2c888c26105011f0e8a880890ce2189430c81f3222247343e151b78e562f9c04491b703e6438c888803123ed46de5f391510e5602248e780730ce2189430c91ff0672479c15d91b702e547fe33881fd225e0b5c16882b48e570c145f391cf23fe1cac90181fd225e0b446295203a2a2189430c833918a60224338866f0cd219ac16782e3018e03d40d29201a1c604440ed472b97ce454418291ff0112473c33486250c3219ac0f981a50446480419c872b18a5480688c8c52a3ff2f9c8e781a904aa47ee8a886250c3200c411b9103067106a604486710cde19a4335801d00ba01640d381a903e6076a3e1c33923ce47b415c472b859e0b8a182c72b04fe19ac8ab87c30f8a1cfc8fd830513da27fc8fec369071547ee5f38089049607cc88890e3006247dc33591fb12e91cae1258be7011219ac0b8820903e6438c88880310e5647dc8fdc989218a264a8fbc6710cd60af415d8beb859a0a7a395cbe722a219ac4f691d513fe0e441b4873d0e8a1f443a3872b0fbe0d1438cc6050d0d05c65f391cf00e61c640b8833b14711c668e78be700e605c419d866b164a4314570430584fe092c8e78be722a2022433886250c3219ac8ab87190f860bcc18287c5154e262439f838b06ca0ce48f391f7057646dc5f5471984fe2f9c03991570f821f4438c915123f3469c18451e78cd6479a8fbc671050e0ad415d80f523d5469e091817282e34544312861902e2469c19951f58fae47ce3e8872aa3e3019407481e1042e051c8a786faa3870b6c1c2519d818e0baa5f3cbe7183144f63b98c278e721afa5f3cbe7184b1864335862305a20e14100919c97cf44f45f391cf0c4a186460f8c2523d60cc40b091c2984b309c337866d0cd6040c07f8c25182215d42aa8ad506d22c628f7cc13233f03d48f2513d983a44f40b2919f238630648f6c0ff23d70b3c175519fa232306289ecc1d239e304489e81e322fa0c7c60f513d983219c4337812303aa30748e791eb17d245e46098087061e47bc60f91f106420b3c5fa913d00ce467c60b91470dba0b0c11887ad23d947c660e8c15238609e40b38b98a3df3064338866f0246075460e91cf23d62fa48bc8c1301ea0c3c18e831f05a230545fa82e300d208bc8cf82a50dba305c8a387ad058247b6389828aa3d719ac47f8937124a43161798369218945e604380f5055e45e28f4d1d10e7d479e11f82d5053d1a6e38a80170f321a6a8f2c2af05cd478e10b9105a20a1bea8f0c7b70e15477e30c862309b9473e8e791bf238d477616991b08d4f1a9c3bd50ed859e43b28edc49f0ab1473e1c191cf028a427a8cec20509c1455e31b865284bf455c12f8c8122a62e8c14580e92339476604486690cd606a40d286710cde00c400e811104aa0abc0ed51d78fae1e2e3e8878aa3ab186431191d38a5e1382860c2f321891ca68608728a3a31f143e151cf983e454460351cda23244aa3bbc7d10eed472e1798308a3930bcc1a251c1853e32128dfc66b238246fa8e3c66b238b470455351c3982a307c31286190cd62fd419c8311149647061b9836914b943161a2838b218a1ca28dfc36b149546f61798306a37733542328cdca37307f41c4515183f645428dbc0890cd219ac08881c3034d46d617b8373068946ce16f91b188e217ca368c6d10f9e1aba8d7c4770be541c623880de829f019c648907103de053a8d1d1a3071146b62338c70a35719ac100831f071145c60789170a3530b7c2f951a78222440a5f4cbe9234e2f140d68bc8a34f06cc0d78be697d32fa460881b117954696335833b0701)) (q (ReplayFast.packedGroup 6 0x2fbc22f81af2305449e89c8c82a20b32149038c908d971b2c060428d86820a3286fcc0d09f6302286eccf70d0233ca66ccc87190a0b1466e4c59887e31641ce8cd0829301940a44cb5821e050a0eed1ff03b9321e161921498b31b143de8757072600d403283f124220f8260cc43f1915300e358876e83bb081c90181dd01b603640328c1918b2326c10082050ece300c65885f7241e04342cc8cb519460ff4233814921160f9262cc0db01b231648a985f31971317e0d7891898b3081c3e18c810586480c60c8341228e077403280c10d86313e3e7870f0519304e1618341182300541474bfd8d420f925fdc3df07e233aa5f7d16719ee118467f4bc98d820302364d08119a9081e06d80d90be6081a1bcc341158d081e1bc8201040e1a4634882c9059631b2348cc7d058e3372103c69106f2080410380d9019a19ac3648c7d19ba342c5e48c93053e08e413c8c609793480c615808103ba019486e80c10d861f3c38787b9868208cc14446c98d220de4100820724061b2463c8cdb18521ee46488341179211a46794bc98f7232441199203185202040ee80651083030436187cf0e1e0a3a3dcc0d9019a19ac14f86d7847209e462f46c986f208043dc86c90dae036439bc2790e6d1b263dc92030d9230623dcc17106f207d410087b90d0230f23dcc46b0d220774032808101821b2436087cd0d6e0de41008681010203646429173227e2f6a39ac68119091b26235869103ba019404080c10d861f3c387837904021b22399c08118de2f4402090de8e0b168490946c981021a046368bef051517ae334866b0bd630f2348c37903ea0804103920301b219a433580e901c603ac6088c3d188e30dc5e58c4522e6420461985eb98860d0427d8acc86f315a4103c2072406189430c866b040a080c19c8c0717ea2ff413c8c0317f60a745ff834106f209945254379840e080c5fe8c0318b2480c5fa8205180e09e45fd829d17fe0d0431086190cd616e456f42078d221c1410387b9028a189430c836506720c44163920303ba036c032827906f2336460c8c13053a2f2442086c9182d0de613c8311058e077406d80d900ca02046278c3723ca4814119834106f21ccc39a87bd0f5a1c0c2f58267224e312a627c31103f245546438c4f030e14cc482821f14ad321e334866b190e290a103c2070f731a4406380d90f72443488247b9818e03641758c9a8c1b1f443dc860c840f1c1434881450c4a18641b28339040e44d48aac0c701b20bac658513583f2031c06c910585d630da66ccc2903f23042103c31106ca0514901852f040e482c1b48c878cd614cc1108a448e0b036406d8705242d313e334866b14aa0dcc54f47058d2230c40fc8c7901b2443436bc68118d91a463489135189e1b5c3488705040a31e48d6918722aa480c60a80e903ba036c06c806504c247c436e81af0f5a2f4436391730182318c1629216989f1a446338705a26a1c12348cc4f0d221c12627c69124061b5c0ee80d900ca30546368261189e1b6c5e887bd0e66486463182c306820de2348c1450c4a186419c86d70d22471c6364c5981b603642f94c4fa406305404086d701d207740d782170dfa1eb435e91988d23480c07481dd00ca0c4460f810d0d2206ac8f146918622051434846d7828a19ac62c830f0702321c1888c4f0d231b5c348803b007e2f6c62b917923f51a469018c1f021a03a40ee806500ee1a443564bef81b20334335822d0466470236bc3e917de335c36b8cd1080e33625f7c40d19b11b5e9018c1f021a020407481dd01b6031c03281490dae1f3435b86f717de08642a68497089246645ed4bef818e03340d681af17de2f6c02b84490155313e901866b061e0e041888c1f021a03a40ee80650356313c8828218989f19c433782092406075c335830f07020c4460f810d03ba01940a486d70f9a1ab46278cd907d2153406d80c70aaa335c203849708923342627c6710cde082490181d7035619ac18783810622307c0a282070a5e03a40328077007e313c8fd4c878cd63164187838106d631b262cc0e9240607740328c590e0a305404082610dae1b743e687ad0d6e1b1c64380c1233e313401f8c67236e437c5e8519fa406305404080e918ce45e45e8913f8076437a643d13f18cd1c1690180c701b21c141758c188e0b077407480650102098436e87ad0d8e1c148ff8279190d449e2cc85f6a1bf06bc0484ce199260a746304c8783ba036c06c873704660b04060826722a616642fb8cb898b3082490186710cde075c8df8c87010219c433782092406075c03281dd190e098413c86db0f7a1b9c08681ab01b231640c6818b09f6313c39b8cb1050e08148254c4f81b245cc8cf8c5f189e08148938c56990f480c06c827919c131660ee806518b21eb436e814c98b3082407486b3190e3162670d1ef1831321e36386710cde082490181d701d2077406d80d9019a0194334866b0082437c21d9081088a029c66f8ce10536116c64382c10181437e01f80d921bd3166338866f2406075c0ea80d900ca01cc03b827918b2437e62e919f194d316602b80db019a19a421d843f088a316405390dea37f19c433782092406075c0d580e9028a077406d80cd00ca19a460a8081021a098436b86db0f9a1ef435686e7031a46fc639843b210211146388c7518de0fdc0208076a37f) (ReplayFast.packedGroup 6 0x1b043e686b7029e0204166917323de2f822f5c185002d053e00a81dd238e053c382873317f603a407180eb0bd60b6c622876697f7053c00a91c70e0a1ccc5fd8c618ece326a5fdc015241a02040f5814f238e1c143998697058a019406086c10f9a1db40ee82cf236e318466b9139198d1cce0f5808123e20b3c8fd4705a38e00543998bfb0e0a038c07585eb05a2454a382c015238e1ccc5fd8697011a19a406e843f073a0e4c15f920d03d6020403280c10d8a1ef43ab870505a2328c8b38cd18b42319a382c0150d2e01946698c6d0e0a33425fdc08d0cd2037421f839d07260afc90681eb010201945fd80c101c603ac340869a97f71a0436287bd0eae48340328bfb19ed1cce8e381dd24061ccc07480e301d617ac8a98c45a36e44646224733829e00549018697058a19a48e3808d241a07ac04081dd00ca030436086c50f9a1ef435b87032422328c8d692052102415c236843f00520e4c06f9123020216843998c30a35b483404081eb0d2e0b1403280c10d8a1ef43ab8c670b4246b2908c015241a02040f5814f24061a5c162806501821b143de87030d821f343b691c703ba46dc9088c6183ba19ac6309213870a334a908d20519dd483e0ee866b24170e146365207861e0e228dbc08d0cd246da902c2c503ba01943358c7519ae08cc2d08389061e099a901c015238e053c0f5808123e31a048f880e301d61a6a8f8c2c3241a019406086c10f9a1db465c866919ee023490681dd18c234148dbc46d020646ae8db843e98c30fdc2998484829f077430c866b0c4631840a787c3190a0b6c103c3890652139a0a7cc61029e081c16b82cd1935081e0a7801518c21a5c8e381dd0cd6081c8d591e5870a1a428d5c669011a19ac14f8035087a08e414d86190c4216e490681eb0102019406086c10f9a1adc8f791e5014e33762f1916f030e25a234bd0db19b9053e63091c7002a48340f5808100ca324c6318c85059246ac1038697029d46ae6308c8505a232020a7c6db03ba19ac1c4830f029e2ffc8d58c8298c331848f882cd2405454e8a990811955480e00a91fb8d0232e28f8c015240d31868e38015040e31843e19206840f02340ee866b01c2038c0758207053e009c06f846d195645cc5ef4c61802a0d9434891c7241a07ac040806501821b043e686b70d0231828f7c03b012947965e88279179d3186046808103ba19a43358c93053e00d411c843d18c2449401f809517c9471e27d91c723ca33541688ca6a3cb13ec00a86dca38f005427d91c719fd478e06582eaa38f0774335868123830e1466a46dd8d0233fa00ac0150dba47048cc46dd802a47048d880150dba47061698cb08dbb1b742f94ccb88b201941cd8ccaa1bf0194665c3f707c11b7600a8cfd1a02034467991c719b61b5c64886dd1996452236ec66b03ba0e241fb801519fa0e6c22c806523820c3c67e845901d6020403287570eb21ef43d686c50dba03041608c790652098486f51c7802a33cc1fb839b01a21164075808100ca07a436b8c910586030436287bd0eae47061f08c198b3217ba36bc66b23ce1b5a00acc19002a0b4c15f80dd019e13ec0f580810cd230bc21d9081088210fc1c991530bda1664651916780ca119c34b9122a2a7038c5eb512380ca1d5c1f083f1193d30be1698ca69833005416982bf01ba033c27d8669194e10fc1c98cab2246328a00ac5f3002a13ec30c862308ea459c2734015a362466461782c309f607ac60c808100ca33e4075845d01821b0c36287cf0f7a1c3c3ab91c119f2117406b8014985f13ec3348c2f22a6023423a8029087d47062fb859919da46b622e828980ca0fdc1f2401599da0fdc00a8288a33f004c1ef401580ca08b400a823307c24844639515389f630bc8c39153191130be3358c8b0116479c6174c19983246b416f919f19b546b60ee866b233e0e1466d4c19983246b416991bf85be326a8dbc02901bd46b68cc8c1909f607743358cd5228b0b7c1c24c1989f619a43358341228a009c011802901aa035c14f8c18999746ac665519f8cd60d04648808b23ce0b6436bc29f0dae31e28ccc4750be5459e66a82df2356330a8a2c4fb0cd60d048a28c890116479c16c829f0472459c8c3c66b01160b6414f80350cd211d421f516797ee31ca8a2c34109f6061c0c4808103ba01942339187228a11ec080847122ce322c103808d01c600ec06f8093057e44728a2c4fb03ba19bc3348c3f011a11d421d843f006a0e4c1ce8455228a03cc89180df05b232328c3c467010201948a9847b08e2459c619820701d200ec8ba82bf0be5459e238915585b217ca8a9c4fb03ba19bc334866b187e023423a843b087e00d41c9839d08aa023c8a29123040e0b6414f5123810203ac1fb9122a28b19ac15f80df053e03d46404c3f8cd6322c04591e705b230be14f8c7304722fde13c8c5c83bb05c40ee81f903ea15a2364cbe12102340234dcbe5210234122f5ccdb19ae2f6c27d86c8840f32445e98c8d09f6420464541dd83ba03a410385eb227230ea2f5c1dd01d2038c5e580eb188a420462182070f8630cc3358c3d0bd60d041cb8c3f08922ae22f5c1dd01d2038c5e580eb188a420410387c3186630dc05a9203228e30f42f58341188e080c5fb810d0d3630bc11b82af22891a6e032803f04621a6c147513f8682063a89accf71882))) (q (q (ReplayFast.packedGroup 6 0x16e4040806507360f7c3ab87bd0d8a17ac388c18901820afc164920e8123077406e866b0d36484c0ee80dd0cd61a6c00a846f01220e1466b45eb8bc645ba147c3f700ca3172048c69b002a11cc2f5809119aa44e4661409199a217ac34d801508ee1a5c04882c507ee115c06e80d7010201941cd8c4f04e208b4147911f0e21313e2cc8ccb189e1d52668c01508e6037434d81dd0cd6470422b80810d36005423b869701220b14032818901821b143de875707ee31761cd83de8bd717ac00a84770c3218842dc869b0d2e03740ee866b15be168490545eb8d36005423b869701220b14239845701ba02040ee80650cd6062406086c50f7a1d5c381920f046616846658267240e3352048c01508ee1a6c04885eb0f861d9c64245eb802a11dc048869b0d2e11cc22b86210c3216e42f58189182333448b745eb8bd62f2e1648c6681231a6c04887c3224e3212048c69b002a11dc34b847308de115c04080650c4218642dc8c1118ba45cc0488bfb190a318c88c82c91a12468435040918d362f6c048911903be2f2a8b9c66f011e11443358ab898231a6c22b80dd010207743358189030e3044399809117f60e1464240918d36005423b869708e6115c5e9809117a1304634d801508ee1a5c2398457191631cc048c2c901211cce01d839b01261aec3de87570e651a6e00a86690d3603a40758c1119de4164620511788de33ba608c0150d3603a407180eb222e021c6728c87068203840ee8c1119d6449603882cf01bd304600a84731821445e3348bdf20b22f2a675c6690c421864335912f0b721b5c82c8c4b188a30c236bc6d71a0933963348c3720b232aa643c66918be41646198bfb1795317e5ef8bfb19192f966498bfb17c9304634d80eb01c602dc00a806508de33e46558bdf07362fec6468bd70f9e1d5403ac07507bd2f5e3878763190d1b5e31086190cd6445c63a469b802a07743348c1108e6152c672869b235a005423986d7225e328a36bc66908e605f4338866f0c42186467b85b908be460c677808f20b2075c66e469b99ca005460886d706820b0c234845b0d3602343348473087e0e740ee854b08760d048978cab2102416424686710cde05f40eb866b193e2f5c61b83f118bd1a6e0468669002a11cc21f839d03ba152c21d808102fa19c4337866b19d6449434d8d0507e241642468c4b03ae317a672c669002a077460884730a96023421f839d07261b5c16181e90102019406086c50f7a1d5c672917318e246b68cc8ca2a337100c2425199811a19a421f839d005210ec16791b701be03d483a517398220234334801508e610fc1ce81dd0a960e4c36b82c3010207a403280c10d821f343b686c50f7a1d5c6728cdf00821b0c3e786930d6e15341198017030a466c8b3ccf1081a1212672c06507be30be1fd83f119c930466088c2f08ae328c8add12f17dd30be230845b17de33e461791b098231b5c16181e90102019406086c30f9e1c3c3b18c11190e33b267dc2cf0be5304636b82c3010207a403280c10d8a1ef43ab86c30f9e1d8c3878341190e338460883de99c30fec67d4c118e1e02046084c878102304c2154c5da2f645ba5e7c46f08ee3412399c065179d1b5e0f48015010219a433586d7011a11cc21f80350e6631748c3829f059a31be6518469197131766448469192646641698c808e6719a4239808d087e0e741c9803506ca0194335873323ce461c14f8691059a030436287bd0eae32e4651806507be0f9c1f885a118dd1cce3348473011a10fc1c98065191231743ab87bd0d8a030415f9199190d1b5e00a86d717de338416581e90102019406086c50f7a1d5c39987c319163224653c7c30736317603283df07f6323a5e7c3f707bd1cce67082cb03d2454c0488ca3059607a42f5cca70102019406086c50f7a1d5c1cd85eb07be0fec63b45eb8736019406086c50f7a1d5c39940918116020403280c10cd60b3414e8bfb053e08b404886c10f9a1adc04091ef17b90246040806501821b0c3e786930d821f3435b85eb007e09e46398bd1073602422f5c6c30f9e1a4c36087cd0d6e02040328c5d179e0e6c01d80918bd602428a9c2cb010207a403280c10d8a1ef43ab8c8b18c63224684c06522b5338600a86d719fe2fbc649808b23ce0d9434881e90102019406086c50f7a1d5c67b839b19c2339e1fd8d0899c301941ef4c479926022c8f38c7d04f233825f0c2dd0be51b5e23b814f22aa3202146c2c718cd053e23b912e802b00540a7828d0dae1b243dc8cda8d931b2404081e906822f82364c0e301d61b225f0ccb117c2342c6798469058a019406086c50f7a1d5c62380710d861f3c38781dd059e46dc6808ce721be1664138822d051d339e1628c10988f342c679846900ca31e42d083e48daf053c1468c910dae32c25f0c66919e60fc41fb8ce720ae340236bc08d059a1b5a146c015029e0a3407480e3188e32c45f0911919b62fec648834123da448e63c8d0b0c4218643358cf3222f16e4622c5a115bd2fee1669172851b053c67e828d19b6053c3dcccb10e0b077488b428d802a053c6858465010201940f482cb01821b0c3e7870f0e0a1f0c1468c908e0b00540a78d0b08ca02040f480650596030436187cf0e1e31e438287b919211c160a780151a16119404081e900ca0b2c060870519611cce2d083e68e0b) (ReplayFast.packedGroup 6 0x30bc009913e8d9300540408c910d9210bc67e437997ba0a3c16787c300e2005404080650cd2301466c80c10d861f3c3b18379085e33540468c5886f32f7414782cf0f8601c400a817d03ba19a4335837901fe037c438868123b10de6297868106f130165ee86db99f60a3a130c08100ca320c16280c10d8a1ef436d8261180910be1cd842e987f11dc2734c2f8d8a1ef43ab87c3194e322a60cc681188d2ff60f481eb19b52f7606591eb051f07743359115051d2f3e2f986968bd719a4613428f8bd60054147912f155b1b04669493d8cd222f2360c69721f631b2147c28f0bd6335c63680150cd2188430c847119a616e461386968bd70a3c2f584570d8244bc556843b8cd2115c0ee854b002a05f4338866f17de33bc046843b2102415c82c848d03ae337c89a8cf1080e24f2556c66908ae07742a5801502fa19ac2348bef1a0a023421d91b720ae12341668c2f23b22ab2360c6c1241a342c23490dc8d83115c89745eb83d20a3c04080650bd62f3c897869101821b143de875717fa1c4463885eb051e2f3c0f4808100ca0774897869101821b143de875717fa1c4436087cd0dee19a42a5854d19de4164620821904f206ac0d78c5b22f22f725fec06519ee339c5fe4bcf802a19a4310861908de11dc5e7911719e631d22f5c5eb225e30fc2f5912f1831454e0818c3c9833005433486210c3216e486e8c19184f16845bd45eb8bd61a4486e86210c3216e461f81e90102019406086c50f7a1c0c06e80d1002a19a43358c190b422b2c1a083730d0232448ae826698330054334866b188e2fde1a08acc8bd703740f4828f0102019423a847119f231d4677839b058e030436287bd0eae30641f3428f97ee0a3c63685eb002a309c897869719a643ee33486210c3233ce2d085b916f5309e00a808108ee11cc669869719aa16841cd8c27199533463aa8c798f9e1d8a147c28f17ef115c22d845f225e33da147c5eb051e44bc3488bf6987b022c16680de97ef19a40ee912f010207a403280c10d8a1ef43ab842d0d821f343b6854b0a9a459a387c08d087510b603283f717f90a3e0f485eb0102019423b84730d22030436287bd0eae10b4638828f18e510b604081e900ca030436187cf0ec611cc00a870f07ee10b4676470f810207a403280c10d861f3c3b1870f08ee11cc00a8bf719da30f42144bf7810207a403280c10d8a1ef43ab86c30f9e1b9400a8bf70682304e8cf818e97ef02040f4806501821b143de8757188e454c2d0829d19962fda2f5c5eb1826334a630c45d19e5304e60985eb225e4372609c5eb19a617ac03280151826437261fcc790d0231f2609c1e908ae020423a8ced18e20b1c06086c10d861f343e786b70e1e1d8c2148007182632245fd809517b930f60408c13191209e414e8c5a8bd70204032845b07ee17ac8978691187e336c0f58c3c987f17ac897869107ee116c040806503d230f606086c50f7a1d5c5fe4bd198c62fec5e8437988f619b43378571002a19a43358d0b1896311c2a9837897fb0f7c1f28393073634248bd8cfe8bd70fdc22d808100ca17ac66d8c6d03d630f434b86910b422ff261ec0dd08b60054040847519aa0e6c6138c191995309e3aa87cf0ec610a23aecbdb17f632122f5c45b010201940f485eb0d22030436287bd0eae1b043e686ad07ee116c34dc06519a117ae23a81e907ee116c04080650122030416182c7187e318c1cd8bfb07be2f443ae8c2723dd024603286c30d8a1f3c3de86e50eae0f7c0f480150102004c1cd818f068230fa00ac1dd0cd6005434d809101d203ac61e911519c9024604885eb0c32188c27190fb198130468d486968bd7024434d8cd28123024434d85eb18c2304288fc0c10d821b143e687bd0d5a1d5c668c077000e0f7a608cc110bd6024434d801501020194668869708d21c445e587570f7a1b1406081df19c941862d0916e987b19a461e4cd1812217ac34d8c42987b335c82c8c3c982317ac048869b182231865f08c6098230fdc22d85eb0cd200540ee80910a96153434d808100ca310c34b8bcb1822062466880c09823186431085b91821310e8df85f28bd719a400a81dd0122152c34d808100ca186433586230bd646641678c4317d633ec34b8bef20c60b148be80c1223e418466a517d82fa19ac0ef917d187a449e1948388a23f0e6c167807103ba0194337866d0d8a1ef43ab83e70b3209c40169125020615d2831c7c30c3219ac3118c8520c30e2419484e2988717ac16781dd0cd20054048854b23321f0c34d80810cd6116c2f9869720c23354645911907120b14621830f0652077c8c98c08a0c3019404880150cd207742a5854d07ee116c1cd906299d703d48924beb8cd2416488c8cd68bd71a6c048912f0d2e11a404081dd0bd62fac03280150e221d5c3de86c5018206240ef8cea8e2311a4032871107260e6c684917b19c20f92684c669087f023421f4beb8cd60afc8f2471188d201941ef83e707f6168463b45eb8d360244897869708d219a400a81dd0a961534040806507ee17ac66887110b422fac63682c5223203040ef8c308e23019404880150cd207742a5854d0d3644bc34b83f719a211a430c86210b720204388916e97d719a4335917b0b42023421f8c63006a2faa668c46920c1313e3b684848bd70fdc34d8091225e1a5c23486190c42)) (q (ReplayFast.packedGroup 6 0x1b2466a86dd19f91b263648cdb0682448a364c6190c4216e427d86c9155a1cce334866b06821a045658c7d0b3e343a388c41b0bb643a403d4705802a188430c866b173a2ea45e083410b7231145d846c5840e44ba147c015173e058c6458705192611946318069002a2e7c07d8261228e19c4337866918661c4414780c101ca03b45e98c8d010e013c36287351922152c246916b01551b1602780fb00de01ea147cc9308ca318c03486c50f7a1d5c644839b051e0f9a388cc331916324c2328c6300d2098438880c101da3234237873519211c46649846518c601a436287bd0eae1cd46488c8908de0e6c1478c8d07c20fcc6474705802a2e7c0b191dd191a0b4c00a8b9f01f6305c645806f0cde19a43368c33040e053c06f8571192213ec623426184c20b0c1608c6c84c30984642470385a60baa36ac7ad0da91b9623a8be08db7486c64041718736448200ac01502e110ee041914a885f032c1bcc0dd05d50a3e64985a118c50a3606086c50f7a1d5c1444261858e318a0eec7530d5902460f681f1181a4544614407580ca02143508cca802b005404880e900ea077461b837905be44320eec70500eb024407580e904c210ec0408015012202dc14780eb03ba1b6c1678cd301c60a348db8cd5085e1d943de87570736019403a428f851e0d040ee80150122038c075828d01c21b6c335866910e2449423791de8db700541308aad051e0054334866b17ed17ae3a3874507210a3e04880eb04c203a4147843b99ca10ea147c09101c603ac13080e9190e1d7414787c322090a3e04880e317a203a40758c8704c22f9400a82610c4218642dc85eb21b90a36334866b1956335c5fb8c5e84c30984238912f012203a40758ce523bd098604880eb01c6038400a81dd0cd219ac6558cd717be317c1698341010e21bc06f820788ee477a048c261051a31bc048828d04c2081c637428d84c20054146828f06f30de4651442d8c6e45fa1bcc76718ce43ec65c428f851a02461b2809104c232ac2f0847118210a361308ca304c2326c0f4808100ca081c65c82cb01821b143de875701220a3c3e1828c851f32e4655843b08de1c42103c09104c232ac23880150cd219ac8aa8206851b320414783fb195d0246130809108b6328a048c09104c2328a048c261002a19a43108619051a02443b390db0b721b6a048c261002a02443e1837881230984146809101020194348842d018207a464d442d8d8a1ef43ab842c8877326c65c868119610a3604891a904c202445f0828d03d2310a146c3f7051a0a3e040806504c2486c06086c50f7a1d5c36187cf0dca0a1c00a904b18250a361308c9b1902461c146409184c2005414787c301221d9c1bcc6690cd6081e8258acc81230a3c06e81dd0cd611dc0488bfd224e4522048c477051e03740ee86190cd6188c103847504c2020403283792436030436287bd0eae0fdc032809118ba33521bcc28f0f860de2147c261002a19a43108619051e16e421d81e90d2e1b6e6138c668877098414786db01ba02040ee80650cd6030421d86c50f7a1c0c399838921b60c3c8cb8c668e670984147843b050e005430c86210b7219a43358c67209632e42d08aca8db71a445e590da8877098421d428f84c211dc14781eb19610a3e0ee80dd0cd60e14147443b81ba1cdc633428f88ea098464d828d87ee09840408065051a0a3a1bcc26119010a3e04880c084c300540ee8669051e01c43e182cf04c2115c1bc87630be6483421d869708ca1ccc08188bd01bd10ee906801508761b6a3b1c37908ae0b3c23084670e6646dc8ad47338cd2340467c91990a950de622b866908b61164630854b233233b2130c28f059e0774130837903d245f488c8beb17f90de614782cf03ba19ac1c2837904c20a3c16787c300e200540ee86c9185e335c081893d01bd1b2688b86c919a61a0436d46c999ee11c46774379851e0b3c04081dd0cd60de41b28389061e1b2489790db0ec6043483182c522951b261bc828f03ba0b3c3358389065209843e180150102019436490db23aa1ee42378473191a33e416287328ec70de414781dd059e19ac1c4832904c21f0c00a808100ca302c5ff91b7058a3024399c0c1085e31e436146c98c32188c61f437984c20a3c16787c3002a02040ee80650cd20de42f98cd901821b0c3e78763179e1ccc60286c90a9646642178ce08e670a3c167826106f217cc038801503ba19a43358c19068221c434080df020634121bcc261051e1f0c040806506f21ccc66c80c117b6335c2378cda97b71b0c3e7876304c21ccc14787c3002a0204364846f08e610bc67c473388ee11c4680437984c20a3c16787c3002a02040ee806506f2336406086c30f9e1d8c3998bcf99ae46dc2178cd48e670054334866b17ee30621bcc6690cd611c466b8bf71919098614782cf00e2005404081dd0cd219ac5ee826103d245f488c80ff01be021c046887119a62f6c66a817f0e6509861bc828f03ba0b3c335838906520c3c89c836517ba1f0c1308bce988f154c45c4379851e0de46698c2f8f860054334866b17ee322236dc6690cd62fdc648437997ba0a3c3e1801501020774032866907ee0de436d8cd901821b0c3e78763180a336c217854b23323352602c6c50f7a1d5c36187cf0ec61b9414787c3002a02040ee80650cd21b242a5919907be) (q (ReplayFast.packedGroup 6 0x2b25ebc6bb17a7453c8c743a1874200da5e8c74507192f3e1d0839f0c592f2e16f838697931c8438b43378c9a0ce2197c32f0c3e0cda0a7c07f029d2f1e07291748fa312a4850407588c201d212fc08304bd1f3e075919a8f9b01ac8cb47c588c645622c8c07f0b211ef6317908c881716ec20547bb8cd6424a3aec1e10eb905260f081488f6f116c86f47ad80fe47ba3d5c05d04a91ea6334908280ef019403b418b8102062a04ac07f0129026603f80988517020c145418d810206320c7c081031d0f8e03583e287c301ac1f0442b810a10aa1efc06b07bd0f9e03583e687cb01ac1f2426780d2099a0a5c06702950536033814c828f019c0a34429810a10a2049c07f0125025e03f80968f4718bc83f47a18f8a1eea3cdc7c50f511c963e287248e131f1438446ef8fa21bba34ac7bd0d291e0e3de87828da71ef436947618f9a2f22347c7cd0d1d1d1e3e687608e8b1d1c3a247318e8e1cc238fc7470e3d1bd63a386f48f2f1e8c3d0478f8f461e3a3bdc7a30ef51bce3d186f281df1edc07747878f6e1eaa3afc7b70ebd1ce639c879a8f0b1ce43c347738e721dca3a8c7390ea11d2e3d687968dfb1eb43c246cd8f5a1bf2349c7cf0d251a7e3e7874a81df1b3407740178d3e005a34cc699002d1a5634a80168d271a4c00b468f8d1e005a5e0c10d00ce44ca437c1df10dd2efe32290d89777022c8514bb98c5e41da5dac10120dd10de0468436815b021c05645938c62164a137c07104dd10e60468438887b023421e427780e209da139c07104e509c6038827084eb01c413a429f81160a7a14cc08b05310d5633583548cc318bc33044d18c661342288c6690a21144e33485128a2b19a428a450f8cd2143a055c087015502a604380a88b2f18c42cb45958c62165226bc63309ad134e31984d2899f18cc26744d58c66135203dc06d00f5198e31786628ccf18bc33346658c5e19921adc66b06b50d5e335835686a719ac1a94bb3811241120d1c0890345068604481a0834f02240d345178cd2145a3b1c4270ec52ec6029906891c703f44714bad802a2f025d4c01517752e9e00a8bb8974700545da4b9f802a2eca5cec01517612e6e00a8bac973300545cf4b91802a2e7256fc01517352b2e00a8b90955b00545cc493d802a2ea2439c015177d21be040810b035a062a0e9c68d0cfd07460e9867d03a121062a584b50a291ee65f3866919ba178c5bd476b8e721daa3b1cc2501211b8e3e686e2812302448a8909e8ebb04240a34757a31a0aea39bc10305d51cd604481ff0d911cce00a8ba68e230b34175409181222f9a363c1f501bd0246363809119351c1611b825a8d830544090409181221b1c3e18c810c32188c27181570d811b1e3638091002a1b745d446c78d8e00545d986dd01211b5e10184e28d8f024436386d70dbb03ec8f546d78f8600545e08b9f08ca0d045eb87cf0eaa2ec4232839b0cd621cc2f183e68d8f477c04882cf235d1b0e07d82ea8d230b642fb429d80da014c03d40918122186431184e3002a2e8c0b38c968537022c338866b22520a6a060c6c7018109860b38338840f00545d14091a3fe02441038c2b182a307c31286210c3216e461085a104c20ce45fa83111529098604880151732059c60e409181220a1c130875d053a315c0228c6d00d2081c8dd869719aa0204335808b059a0a7c1168cd3073616843488c07021a005c34987cf0eaa4562348cc6d040e1a5c66985a10c3218842dc801517520244335808b059a0a7c0138bfb0ce219bc8ef86c908a2057c0b181d917d22522130c1e90102081c348866b0122022c166829f004e189430c86d706721b0c364866f17f61144045829d059a19ac14f8027010207a41308bef22be0a1c53986dd17a231d462680e7008a31ac8ba816f18611b761888bc706e645ca361c08103d2186431186d709cd09865f7915f04c21b2436146d78c32081c31085b917de457c335809101160b3414f802717f60a74338866f23be1b24228826101f6059c06f815f02c6150c0ec8be9199e1b5c63b8c75186215544a246d7998230ec6638cc90b4215544af46c982061b1623780de8d8700545e086811775081e0488207059a17ca130c015173a2ed45cd8b91058e0114073814fa23a0252048c6210c3219ac130809117ce07a463686970b72334c55685a103122b7a048c6c3183e053c04846c3829e2ff2360c3410cd6314a130c261213d15c6481836b122d0a3e1a0883f06d62192130c28f0d8a2f9c130870502c6186431085b90e0a19c4337866b0ae231b466986970d82168456f818722d625a22b8c6190c4216e41a0857118e633b48308cfe8ae30d0430c86210b7203ec037866f0cd219b433585710a9615d438886c315be4624638859b18f51b0e30c86210b7219ac63e8cf71a1e167c56f4571868215c434091228ae3186431085b901f619bc3368cf71a1613ec39987110ae21b7468242618d8a0a3c13081630e09098614786c50e0a09840b38cc284c318643628621228e01bc14787050d9216e423782610cd61b0c6368cd30d2e16845568adf030e45b44b446c386821b0c36b8cee8d870d0430c86210b72457c22b866b0e6a2f5c56f87cf0d8603040768c310b42310239ac45718fa312c11980ed10811b76334866b06821a04563855318951b2606586210c3216e423c847b0e22) (ReplayFast.packedGroup 6 0x3b6a18cc6a906e605143ff81870c760bdc046808700fa022c0448c77068a388c7698dd30e5a1cbc02181b30e4a1e3c85f8eb5063222243f181630582128c2768d3109fe038c03b84630a7643d2354c63b05ee051442487f306ce1aa2424c187109205948dc4f8da15e1f6276ed1d51d6921260438089109238aa354c3150caa1aa43e5484d830e0d14857872c90933af40d98dda90570334067838902464794411814510922144426882a90933b7441188470fda061c0af815d02c221244114edd82c2211c411814523da061c04483731db534be24e8450909302247c688491a5e0fec76e51ed824621343f451bb82ba058442388510ff246ec44551e78a6613fa8f2c08d01122f2625a8514909b0dcc4264849810e02247598dd11a5e0394182c03b00ee0c143d6484790460514043808923da47945e488470cea19dc4244bc9819a033c1bf484d8c760bdc1848bc9062921260eb815d03b1211e7c690bb108e21fc8f38849109a13ac42b51e7911213ac448487f810e0224292822503ad211e7c690bb0cfa211c424888909d613b4448887f044a15d42468880909318ec17b83672381211e33e90bb109a13ac2768857108e08942ba848d10913e3604580891dbe3e341a08fd0a17f18ec17b8367217d47968f691e50cee0d848f351ed810e02240b2816103a1479e8ec881ca3cb021c04491e702ba05948f281d8a3cf021c04481d103ae05848f2c6750a56476445651df8d4e13128ecc6450cc937660d981ad1bb146e604380892371208e4118864a3ab388c0d98dd2a38f06b40d78db6907f06c46f34823907e0514411836b05e218fc8e0cc3f062946ee04391bb06d646fe6ff81af1e1d46ee044836b1db546e67298edf0362380a8dbc2d5047e09c28d8c2cf233502b602d80aca35f055c8d6c4ad09c54686339866d048b0914123862ca33f1e2c3ce8558a33708dc13851998b420f928cbc0f5054a02b28c9c63d0d0907de07f81f701bd462607f918383f2037a8becf91059a3ef28bdc4a309fd45d603784e4a2e71a943e3516d873611841fd916b99020f7a8b3c4f70f0a1ad200bc76b002d457e27d8428a2bb1af4049515b881a16428acc0eb08b2441a5f4c04b17d1454604582d701bd4536075840d00ed452616d826ea28f153427846d1880e13043688076869b0d341c0513f85a20e1a368c6d1026944e608e90e0a20f019c883513584660692899c10903622f4e0f38bd30dce062a897c061006d44a611881a4a247160c325862ca24311a42cd83e0a23b07848a6814c85db03d405642e585da0324172511b86e641048248686a23314ac05381daa22f172451a511385a20e22886c47720bd441629084cea1f704440d050e98d161e8a86fc5d50f45437616b8386a1b312bc26743dd8e7a0e3a1e9c3d300420f72869c0f70159431602d844521470e741ea50a18cc2186c2c9509386d60e2a846c53321a5420e2998558a0ff146c25784d0868f0da41a3507d8c9a139a83bc64d066541be25684d2a0d317248ab506785e2418e1b58314a0c3189c2c9909b00c20e7c1ea504b895a1342822c3cb0b293ea63968ee3a152472a753c64d02ae0cca73fc36506a9382e3ce85569a1f19340ab84e09a170f1484d4d058b0200da680c5330a0133fe3bd87c90ca933f63c68779098933ee31b865499f30f0422a4cf785ae0e12679c7c10ca933c63ce879f0eee474426286030ca933be2c0857f006d33b627584c50986048c1d481db08aa082423d855c99cf0664672c4b50a2133861ae867e99bf47a41c64227844e087c06f4cdd827e134266dc12f037133661b2838c99af1f543764cd585e60d22669c2390531333e040807f042606da664c78d23a21952663c4a30a05330e16b834f2371330604284650ec132e604380f301bd32c600e8254995f147428a4ca780b602aa64bc70f087e0e7483a4c9380ba096a648cc9303ce3242649cc931cf607bc7744c9383da07a40f88e7e986704046194c9183d607a47534c8f8d721d52362c1f902021b123e2c0670f8a422c0a34c8d8086019c0728c8b0eba450c35b4c8b8366024a644c63104b5321e023814e990b14940ed4c8380820fc41f08c8183ba01da63ecc7b1f5e101c7d44c7b87e20fec7d54c779dc639640d88e0a98eb013c05545f188e217c2639c1fb022e0682638c509176515ce06580c90be515b62b986750ad9318e07d8c6180aa419a62fc4b50a3214fc2874c5d822207cc0de81a098b7039c02380948b0f161c3164c5981060b0c8624c5785a21cda629cbcf07a9072e0e5856705d60bb406e80a70935313625684ce98970d8415d4c47894613f2622c45d0ec1310e03b8c41860a024a61fd0bd071530a607d8c289877450c8894c2f870a0e1c1af8c2e8d8f01bc3634c338ac608aa618c5270cfd30be17c909098530b441754c2785a208143644c25840a30321dfc4ad077d307e2aa8484983b0e541ef4c198432304e04986b90df130465e783d8981b0b7c83e4c0b8da61aea604c6ad22862f82603c03504b530161838bffa19e2ff639e838a97f7155410c4bf7a31e44041334bf5a1121a625f7c2b30cfd112e07b81cf089602aa5f5c76122252fa6260813497cf463c88d818c97cb159c1154be183ce04348c74bdf8b1e0f625eec10d03be1aec35b914f0dc6051c0c5830f067e0dfa5edc0f70892))))) (q (q (q (ReplayFast.packedGroup 6 0x495c06b80c500e22f7c24e92671efd34a61f883f707d2035c062849d202d214e2db923111960fa406b80c500da214c69488af09da362c807840324c139e61f485de9a53214c0368d291b1635f4202882c9a53214c1f480d7018a34a480784032046125c735c527189934a6208882c90a716dc6918f451a52214c23d9231119601b401388af09da39ac73c4d299a46035c06283e9093a34a2429c3cb118120b62db9231119648f4416864d22ae214c919c7c11e8f433c45f4d2980e201b40138f7b1a5236227a2c3e901ae03140148019092e0f5473c923d0c9a19249194e6b9b1634a6694925f04f239aa73cc0711efa491c7bd4e6b9e8e10347a24d299a521034207902c9a53408c20890269a4734a40368d231cd6399c2068e689cef1f043bb84c89cd734a473592711d7134a669483fd07f639e469483e91cee484c1f883f71cca49cc6f18e3ea4e701c413c8e449cef34a41fd83f71cee39bc938c06d00de158c0b94d2980da34a493983e9242649c2939c06f00da05cc2b192719a4e0fcc6924d4f8eb2458484491650016463a2dbc54d0b6e12041f480d7018a01b46a7849d1b1149be24e8d969a9f16dc1f480d7018a12746a7526d8afa164a935c6270c36138a932c8010426226a6a7c4812462035c06a807100da353c6cb84ef24ca23642d085f51b3949a62ef85dd24bb15f42ca522f8a16152a5e3c081178d16de91783fb07e249742db848107d2035c0628071004e12747bf901724be499e13c8f48a4bf163c649522fa462499c92f84ef09d2236445a923d107618d4326885f117e48bc38b525f89020fa492f526789020fa4918925f24cb13bc27488b524c7192491e525f81ae0314930525d89020fa406b80c524ba497c2089261893a408a92fc3e901ae031424e9026a4bb0fec1fe848107d2035c0629257893a40da2dbc48107d2035c06292570b6e0ff424e8e72a4b7433c18645b789020fa406b80c524b516ce2db861b0b65495e24083e901ae031492b925b893a399a92cc5272095495e24083e907e2484c73292572462177a92bc0711c8a163c13c8e3ea13b427432b521580de01b40bc4eb987d2484a5efc02900322f7a6f1c58f2429302e0d98c0a9baf375c75c81b11bc5375e0d981ad1bad495631b8682a23b0c44163911ca4a7029c22a525186d24352884c39b085134b60f391089a3b1f0468ad0cf060d344e6898d1d1a2206bc68d4d139a2634540d88d2c9a2706cc0d68d129817024c6058134a44b0d7c912524f808201dc1d7869f0d5d4936356875307bd323e6478092980b0bc4602524ba19e492639e839099070e54641524780e201b41f9840d1a99491603784e2a48709e46ae523b81ae034c037923aa4830d9419c523f8c8a48f603791aca477138c91cc4b50a9548de39b8fc4a46b1a7c1d6523390a609944625231a2ea035c069806f0a96191425a84e2a45f411c916c5e30d0548ae1b590c324530e2c913c7450fbd44661b09118a44b147c0cc81d4a447433c184522181aa0314175521f84fa3bf290ece4f1a3e09f4720521b9046472a90cc2791e65485e0388e30a42b0064013825aa427035c062849c8d371acc3ac83f70d35484685e838ca41f189c3158248a41b0a7c14c920b85f2481e1ae8354a40b0e541f683dea24f0b6c8935203888a47ee1ce84368a13142487051f1848209ba8f7c35f20a5063e27d818e874b12dc1d2862ca3db0b0413351e583da051a5f3c1e7021a06b45f351d581e201ea8dfc56b22ea124a3c4c4ff036f1e240db51bb8c7219428dcc4ad0c9a18b2423c6030c0a211a857d0db05be17ba717c57d1c5d428e2c9909b00c2428a774c361014e0ae276ec3b7079200da769c36b07193ad62e088da9c6315f42da4e2f8ba2426a710c02d04dd377e24685749ba714ac2284c779c5e38840d78db498bf0c2438f87cb0ca92326043808b057122fe1788308917b192427148ad8a42412a445c0cf019a02341c4809090af17243294851894613123ffc08d0112146c3ff4847898a0c24411c71f0ef91ffe25785148fdb006c3f4c02d04a91f9e29784fe8633215c18c8847104603340a280cf0186021c045837f0fda0bdc3ff888b0fd218fc18a8723219e0c1c12587e710570bac15b47ff8ffe200c17b808d011220ac3988345030e22fc25a8caf115920ae04487df105622fc0c38eda9057023404484b50a2e14bc86147ff81a2033406191d90cea1a2c8f2854b045620ac3ff8187117920ae0448ee71dd23ad42a888c88fdb033406187ed10c2222c8ec86750d164794115882b10a1222e0b281610fc5215e42188228633208c18c884386e60da4421484d86e62142424c2b91043033c06182ea900f15f431646a9803600b412d43198632208c35488430cfa021c04588070576092c1c5873d219e46f441046a9908e208c0a282f70c761aa48e087f28d530334067837f108e208c061808d010e21243548c5f04561f8c0b091bf01123b6a3f1c08701121f8c76e46a9a3761aa2424c63b05ee0514426482b81121fb44218857030e084c75a4319a3ca20ac18c86a88ff339740d88e0c8fc7471c71881b11bbd1aa641188470ff2214431d82f7028a033c066808706fe222c1b390bf062a471c1a291f30e450c66066882b2096211c41180cf010e02241bf83190fda210c0c383691c46374c0d98eb502ca) (ReplayFast.packedGroup 6 0x35414f449f893e195a355c6ab0ca94b1e246856aa58b0f042ca52c387861152919d23320814b0666f9040a57f0f3c95ec2530b294aae31f836b25554aee2f19192a5730f3c22a52b789d213ac59e52b58c8a18b2959c21303694ac611f82d5053d4abe2dc85d8a55b04440a152ab84ca1822954c1f304554a9e262929f8c160c2294cc4e909d6283288dc63f2235498e0728c1898b307a462c521f81d2498a6abc0e51aad39de31e8e768d3703ac34d4f0da43e3c32606c0e904311f160f787c480eb03ac03a44cd810e3032205c40b0999063e0f5818ea37318cc8dc519988d24662938c0e7012507de16881f697a704345e9425f8586097a3e6c2c50f99494e01d8590a45f147c94f425980c209628d3c45924e1461e0ff922ea24f07fc69447ab915a1eaa673c043234d30ce2959252985708048934c2386d6430a610c2051795305e28f8ce6982b07e4619475d80ce1d723d6c0e30f591ea600a87a88f8702040428c231842020c60b87c3182a461c61586210c324a62952c6690cd6069c019910f01b610fc0fe80908a1307fc28452a38d1647628eac04f23a931c60ff8c708897015c225488b8cd6222a950c0dd08714a7e0cc8512a53b02040418cd4a53711dc16c80dea53316842dc88d4a52f020404284a1095e140c45b5295846e09ba949c2f906614a462b7815d09bd4a3e8e89156a51b0b3c13a511f8062007412d4003a23e000c007916aa51708dc13952898c560cd2943c4750d2147b611991ec915f01740a147f98ff23b9a41fc8af107e3af2942c52109a14a0e2f18b3aa503192c2be85aea4ff424415087baa4fb172c2e48b388a13047c2844c0d80da03c4606527b809e106c8ea4c7581e231d212cc2a10b1e08e412c5279895e144287dc1ff21f549de073845f029d49d63168bcf24e7161401b5271872e10a25ddc23f177549be08f850d21c1499e18f8cc2a4c7079c61d8bc0a45f11cc917523f8c9216ba2f7c201070d17b62f680dd0bdd18262f186850fb21c943cd83130c1216928b9c2cf04e1412629581daa03b035c06a85f29d73128c2614d878d06412432a4d57808640725ebc04302122f5a694c50b03450ba684583e68053355c01483fb07ee361c174812300de01b475c8172915f06cc0d68dda8f5701bc27280d701a648fa014cd5705d2048c0368d2907e60fb48b98d810f560fa406b80d300de00a400c84e5115e0f5491fd07f0a951eae6ab8d2907da0fcc03691731b020ba41f487ab247e498c345857500da03548328d5aa4c701b4091806f02e608944568801116a04bc41d523f9aae34a403682e907f2048c03784ed115a05cc8ab82090e5622128b9c2e91a52048c8b9923f07d2035c0628497115f496491888af09d213b44655261861e0e1a92fc3910aba1e5c3a14bd783c22f5c8d3521383c23d6e084918e9bc707bc8c74d579aae48849098faf08223ecc0388f5b04f2378c79b52578882415c83f83d4a46f07bc0a35213a426355c75c9236a48f14a426b4eb99d7248fe2b19174a46f48dc2068407201948de80784032045484e8b982e8a34f06cc07280929aaf01b46ab517380da01bc8d350d18a52412a457c8af09de22d284fc6d30dcd1eae01480190a421eaa80ec1b31831302e02180e51815406e31384d4a023149c26b4fb180e23eb632485b489cf19242734f7d8afa426a7a2d1730c011ce629e87390dc139de2f185a28d4f1a9c32b4d238bc60dac8c942e985d231f6297917498f7194c8688308905b0fe42028d7c8ac30fdc7f2455f881a3f72266c4cd201e104480844cd880e1024816440b87e20ff41fd901c85d30fa406a8d2308160ba42b0882d07ee0fc41fd84cd18f6157c83285748abf035439b44cd899a406c2af901698f70ba44168c7b05d220b41fd83fd1f8e348c174882d07f601c40138f5f24be09e479e482d9a46102c174856107d231f473b8407081a40344168fdc9cef0fa47ef9023080620b48074c7d85d201c473b8f7d18fa09f48164e7785d2104463e92211f65363e32691ae98fb0ba406a8d8f0e6e31f26c7cd2305d2009c92f807124422f7e7ad82791e6d158606a8bdf1b1e158439b8fb09b1f48847d6840d1f5d2f7e06a83f707f62f7c2b08d87a4423ef25efd23720690ba603682e917be355e9108d5897bf2f7c694c06d244235725efc06d07e648846ad48538d56455a416c4cd02d615d2266c029003213343d5c52307a90ba61f480d7018a0ba424c45d79b1e0fb46c342e98816348c8ba85d705d201b45db8baf07da2eaa174c2e900da035439b8d5c85d31eac2b0855f105a035403682e90e6e3562174c3e900da0fb41fc8d870cfe01b406a80c524d2214c1b082e91aad214e0128019247e050a3d5c82d004a006401387ab191241741b08143102f12b488245d78bae035406282eb00da205a416c06f213d205e6af8d5907f235722ebcd2307d220b420591750882214c82e88170796498c91f85d6902f009400c814306c2205a429c0d501a619ac1c28090905b00a400c86330c620f622e1c763173d16de0cc82f906a9102e20585b72462232c93188c50b8620b2205c8530b6e48c446583e901ae031403688af09da2f7c2058d8307d649ba205c5b72462232c45784ed00da2f7c1f483a92426102c73b865697bf16dc91888cb115e13b442983e901ae03141fb83fd1a52)) (q (ReplayFast.packedGroup 6 0x88c983535f9eae09f46a953478a56114a947c33b0661496e17982f1148942661329098a15b18b408c84e2a14b0da495d4c9780de034c1c2832e8f6312ec288448fa4b61ec2244c15709c510ce9479254852f1934345848e843f0be40e9835f0332087c852909126be0d542448027268d087e1af819921224d7c10f8297086510c683d8c9708621c1a10fc1d306be42b410f856ca77b03240638386a35711d48d553bb8c9616c29dcc5250d164ede1128574a713128c67e84fea45f489c342454186d62f44984443386be4e240e9819926be429401380df0866150491753b58922122406f4cdd8a523372939c6490c5a160e2c19272a767182c27f53b1894639fe3e087bf0f16411c73f84fea75f27cc1df89f08d5718dc35553ad86be066460b854921b94eae89e8484a75318a491f53a7a16245ea679c63b19e54e9641184c685330a6438b51ab811a46aa9ccc17d03a94e5e2e987a283a7074c4e15393984642e499e448f86761992243c487091d475e16e91f0a1ef426c0308254874f12dc1d350a388e61c3a830c4b70c593ffe236870e860343dc3aa4299a16213fa0e9c1d321760d7c9cc82990a3e066460b90ad24624e5c7ff90dd0c56145404683009fff06641af90a297973b7484d4299a73226f40e9829920c2269c0e98643242e15f41af852b272a4bcc9cb8593213634bc0c983bb1ffe4e4c11b8bcb0b6141860e98643242e15f485d835f05f24d3c9c491d7214606548305341863a0d4a8ebc35f05f24e2490b857d272a164c84d83bb1ffe08dc7d64299a746269c85d9395053205f44d789b70a66479c8eb93a485330d7c9a0939707760a6286ed09121ba0d529ccc9a703a60b942e785d5137a42ec9b9865f2732267c2748f9ca74b4e9431f8c2323021a0a9d2d22d15294e662f682e516d64a662f18fa2a1470be49cc4301a5320c04851429981a603541c38298a72f14ac1af934107820f3c69793968cc70cec33150618b9e15f47be859320c23b7411b85b4a747191c19d8666a74317b47d1539f88e610e2851d0a320c214529cec57d247d0c069cc934105fe0c0476e468f8d1e1d241d74cff8c7633fc75c433782ae0cda9cdc01f006a0f529ccd2990f76164a403c631100d074e0e989a6a3cf128c8f3539786be4a6484d8593077642547ff52b98a56028c95c53958a56008405183cf26414e4e876825505fe0d4a304c63f0c114e4654784e914d14a66314858126bd2b965728b0085330d7c1aa8357271a0bfc14c4a039406283451784e9143d280e9c8929909de280a9c8ca0709da286a572c4ef15c94e3e53b84ed14c542b606690ac9a5f021c04680c301a234ba9c6c08900464e129c5d38106a50a6614c8ffea7130224016935e8533035414c53878b8e282a9c2c35506ae022c9c053838112022c1ab4fff86be4e0401b819526bd3c6e9c18fff0aaa3c6a9c1c5510a9e3c5a801cf191ffa154c801538185fe0c0401b5159810a45629bfc58104914c869908452a6fb114c07b849ca6f704d487e8218a6f318c433582ff0b0218b294fd29f09fd4dde2e78666a6eb48a43425341a1364d042cb50ad81b2081485653738c6247ba9b8d30926df0dac91441d386be18c4335852b03a54db68428254871f08241c752758cd600dc17f9274a6d70f2c2675369873a10f29b3c3cb1cd54d9602b80a8a6c7084c2ac53618246412a9adc66b26b5436628d90d8a6bb189c30e935ca6bf42441aa82d705314d7613585b8a59f084c96751dba3b619529adc2f923714d6609188bea6af0a5415d53558c9249d29a9c2f906f60d4a9a8c2131da539fe86a817d1cfd4d3e317866b05f2191c316534d8d46194a602c36b18094c3698684dca3df19ac8f7534b841215b2679c2f10c1a33ca9a4c0f301514d1e1be9150a68b13b4974534384123362682c5970b260f3c68253418c521eea820c4b51a1d201e32688069a3b3474820533f84120e4299ec2f1060d4cee2759339825e4ba299bc02910894cd602c80aaa66713ac974c84725d14cc625d819f0a214cbe94f84c6a24719ac17c9122a65b107402a842497a32f443ef532b8dde1cf268ec2f11a394ca6324862ca64f149c220846d099e12c4257843e99c319ac670532588da1272991d1cb06120bc45235321887e11b422a531f81b60e1a98ec033087d317662e856e914700a4451487d805221f298dc21326330dac9605317a4d2165a98ac2cd053d4c4e0188033053e037421f52fb81b2036c97d4e0b8f16382a66ac17d19a94c461e08c32891f123c06f530f8c5e1a2c33f530d8c4e16ba395c72b0ca94c2e0ab84e4a61318fc1b58684a60f087406f5305824605f40ec4ced8a561f043e487770f2e33b2981c64909b94c0632485b8a5ff04bc216c42d23954bf623a82d925f5091e12382390b254bee14f8035087d4be62de922d251f4a3c3ec52f78c4e186c26e52f58b8e1942979c3c11c5d4bc60fd92ef822e068a976c36b13b54bae2dd8656a5d31954953c7c1219e1ddc95352e782021272972c3a5087d4b862e7857d25c13df62e78f7ca45b18f491652e38c8a1372970c6430b5d4b7e2f18b6aa5bb496c3e052db825e4b5296cc03706024b5e25c862ca5a34b445c352d584264b4e92588bea5a314cc5bf4ff98a663fe2967c39123d2194a664c63719914b36010825aa59713ac26452c9804e) (q (ReplayFast.packedGroup 6 0x17c2674eb388ee46a26e8d46f1d663742a37c1b31ba13f367e6859f1ec93b5e04180811dad2a96552837314b551b60f180ed0d95489e16c829e913f1904132889e9f433e84799827b1ead3ade9138ed29bc315ac080856e9bab37540d881ad1bc137566ea81b31d6d38d671a8dba9c67370471581af1c71389671281af1c6538d671a81af1c4d37466ee81ad1ba151ae1f684c112753ace0d88eb2971717245c5536d80a64db25c5c5c11715388671080dea8d300fc03b546784ea09c41918240a8cb4214649546389f2068aa30c31102992ab69528aaca8bf1acc37e84f0a8bb00ec03b545b85ee0d126e7c0830102373a9e4c03500664f22a2cc1af008a024a3a8c7510d7d515e029909b04b5515607e841b093a475424a846d08a5400e345857497f703b45fd4f1b9e36400aa29c90d04ca257aa28c57d0b9e164aa27c23f05aa09ba5b2cb8116ca13ac5c55229a4524aea8f1c2d323c6417a60fc3f3183d51261ce939e862f019c034831697eb0c5ca24806717e9513616e8274a897055c0bc425d80c20972a24c313062e07b48c7544788e610daa22c53d031a44b43c954438972138aa20c70709b950fe0308aaea87b1a2c33050b3a16613fa9afd35f1f4140ce231845d08d640caa1dc5a10b3a3f827c6c63f1f1a430a34cc6c509b901361cb804d0d3150e60e181a2a86f0904139540b807a042c0d680e9031a502c03b543583de3d6aa19c467240950c622d9204a85f022c16a80dea85b11841cd83dea75b042c0ef818ca4f3101c62152658aa2079460651df822e449a839c0ab004210e2368c03d0da13d1e1ca83ed284922d607b846d088602ac0108436910b477c39e48798a3649e2400d0d51e8e1f5a3f5c6450fd641cc326806f00da0cf40bc47eb84c61fac40084eb10f242ec442487984c61fac40084eb0c9a45d4297922b2176212a400c7eb0c3e098c06b80d300de01b463e883b100208242a8926502e645d4091854b0c9a4eb442f88791846228e85c91ca900320ec63e942d1002193442f92d3114604bc45a542d98fa187c06b80d322ea14bc2a5864d275a217c43c94299846489c9f347eb8fd631f491880d501a6193442f838706d60cf47e84c7d8c8a226a41ec36723911fae63e86350caa1efc82386490fd648b444a47eb8c9a034c13186350caa1f243cb87bf208e187c06b806f26c61aac61187eb09ca0da42a593ad1079477e8f991c8a3b704bc45f501d85ee0c4a451c64511460efc4554f638a4e133a6b0c4eb23b5232e038806f0c52186c19a48c59a9616846b348c1a3be194244fc2f706ce0c4a131d01d04c601c42d98029113e17444604263818a035417588c50b8250a47b182632462232c2ee863907d2215c3e387bf0d4a411c6b0542b86724f1e31584e29ac301bc036922d0bc64aec7da8e9f1ac218040f68467278d3d8e46280c501aa0bac03885e31ec550a60388fcb1f6616847b0520d85b2091490654278a464b1a34dc45b0d354d1e0539346899b081426654018a3250023d8c51f0f61440e335910297cb03dc5f2511d80d244720e5c0f70395353e0338d4ea84b13041d854238806010403b516b8d360fdc8448149002600148b54d2d810234b2a10c053218d507e92591caa83b04bc8e5541b80be0f52855d0ab2395337e66f86529d9f0b4c8c44d379a6e3b0413c8ece9b43021c046845294d3102c6c18a691b4150660ac84e2992f2f6c64b541782a20cd2a0ac1571a1e504e3159076a71b187430f8120985f0d7c044808b019a033c617938ca82315fc1de909aa81f1934271540d8c52186c199540ba25a1aba2d6c5ad0c59502625184c6a80f14bc2b74af1840a0e12530ca6115e110f621e8090a80b16041288592848f091c14f5403832e04dc0ec524185f2435a830d24126993e1e32690608d8304dc3604f4b9e96368413c8f86a80314fc6725355895a4d529ffc2f327e14ff629f856ea7f70ef425884d4a5af192496b53f98112022c84853f78cee076a557c08d155d4fd61028354a7e70dac1b48976a7e30da41a247b1832e1ec2900c67f2402075a9f7c061213549c60239270a1ef18a411d90f6a7db07f48704cb1806232c2557c39d006d2aae5558aaf09da2af2555c4eb15554fae21e857f073a16529c7d18f00161d8216bc2d7053d440e01a80310cd2438488180db1a1334240484a61a71e13bc530471b8e360c1a9f4c2db04e106460c881d503ea0482833c63f20cd4f9e1b4838ca7cb10d42274a6987de362a530ca6114c613ac53453c38c962f6c3164aa9a7862aa29f1c36914794f861b48a4aa7bf00f403b4aab89de2aaa9ecc20509c9325e32692d6932f2664275899697b70bec9ec49bf80e2035464b49b180b62f6a4d0c9a1137e13a44d853dd867a05ea9edc15102e54f6617e8036a7af11bc24b53d585ba09c27c9cf93200a0d0477b4d878c6e361a554caa906e6297a7a0cf6f1e8209e46b553d382ae05ca9e8cedd279f193425c82fd0c5904ee29484b3006e04ec26853cd83b6076410e90e0a1af193486b5391814e374a197c157065d2bc69c88a7e95cb2b945788b0909d22c6a572cae509da13ac57453cb844a15b290ccf572432354a9e4c303179d4f1e075800380d6000a9e2ca9d06e6294a9e1c36b06d229329e0cb130a662c6a3ecc7250fb14efe292930e8227044c08a862ca60f) (ReplayFast.packedGroup 6 0x886110856e90f737f468b827d1bd921c67868d3a90c343dc12b484d894633f427e483f86d20dac52245f79e7e20fc2fb8d4490830dac9f1483f9e7e09fc13d8d48904303ec409c05500f509761ec803504b91a8600f803507b1198e10987d28a2f12b499440238b92008a28ac83f1c650d5e29383cb1b410b8e75b8c22851f0f1462641718586452a011c357019e030c470828f00460bac46440238046030c06782e304fe0194046808700fa006c045802d011209540b88f331e723afc79b8de91e6209c4190831d08c20e6c1fe80e30b323a1479a83e103ce0b0c350428f8046191c2dd86770cc505c606780c3003600b414740238046033406880c3019e388400d802d070e05c46a6828f85c609542fb417182e216ec73c8645011a022414785150cea1982147c4b51cf105c604680890a2e008c06680d10186033c710827d10260e1c046808b011205c47618f511e9e13ec426887082e3008c06680d10186033c710827d10260c64044838719220194046808700fa0a3c7658ec91b9a3b1c23183fd01c60b0c0b8428f819e03341c3827d004603440618e21051e0bac7ac4813819e03341c3808b01123d547bc828f1da117de13e827f1e55060e8b0942c82ff05fc0c1879886af17dc1ab8eb50b764e8a407cd2f07823682405c08b01120be41ac45f786ae233c2dd8ccd25010d5e41083568a27375c71a435786ae033c066838686af238446783571016235c06780d10bee00b413b85131989202e06880cf0be64b82289c59f1aa10d5e43088990b760d5c3d1888b01a2033c066808d010e022c01680890cea19dc34582b9108217cc28992e104ee0da440788131ff2202a1abc5bb10ee022c04483571a9a19dc00d802d04aa4282430c89d10c218c42dd8fa110f60d9c46d4fa18046033406880c3019e3884445808b01120d6c6a6833d0c56187c9b68fa091b7008c06680d10186033c71085bb245e236c19e8fcca45f030c01180cd01a2033c71085f30b65354606780d10bea033c01682771aa2166c46b517f98f210a280dc1af043139e606880cd21d2152a6c8c08b01120c641ab86770cc13536045808906ba0d5a666c0d1019e17ca28bc4b50a2d33166c8859d1a9932fe96e9156997b149c1e5901b2089303e15d82bd259230f25ecc35d17b20a549c54bd9806e067c9c24bcd87a24af25d2c2bb01ea02aa5b4c58104a2411259cc3510c59259e1b4922f27cd234e1b48885910a4f9a34cc0eb195107d60fa8c0e8c1f04240a541f582ae259c5e6816502c62e9401e88d3199a2ce465f822322fe39e40fa8cc501d6517c5b441f5979a05940b188d3199a2e9473c917f03ea18c4309860f0c5e1a6406e8cbd28be038c5ec8c9505a633ac957545f83562f340b28163174a00f43688077002648d43574cbd8c6218bc65e84150bbd39e6318862f1cf145fe5e6822302ca058c5d2803d11a6333459c86310c5e130473c8b69999a45fc66280eb00ee1ab43a98ccd0c6218bc5b452ef88b60f928bfccbd0d3210548fb4cbf979a05940b18ba5007a234c66681f5167218c4317822b01c20404662840d00ee1ab43a98b69997e116c1f285990bb12ce65e688d30a9a089411082291672303c0b28163174a00f40ab8b690982101c278877f0dfa1d4c3598077016e481465f4c1b8c7645fc99e4b6992ce333430b867b197a2fe41f48b692932105465f82bf0a7e331422d92ef01d6000c60d90dd03d20e0465d53dd8c5e0cf2603c061180e0f6289bc1450a5e3e3262ac6310c5e1762624d45f00ed2f360918bcd02e6055c31793dc987303a403b4bcd91a6183c30a8bcd226e33325e6cbcd0982183c30a8bf9083244dc65e4c2da29e04bc37d8bfa979b183c30a8bcd226e30e25e6cbcd2936234c2aa8c0f02ce3334662841b17f1303e307861509c52fe6318862f0bbd2f8e3a9877e979b234c33c86730a9a15d45f18bcd1892238c6164bcd81fa527c14e91d500f631545e6803902ce03940d9937b17f12f8e33c86730aea153446986310c5e0124a4e949f23aa177c6668be302ce03940d9937b181d527e46983e9083613c4666877f02ce450c9098c0ea93b18c43178c490836177aa4dc6310c662d72a4cc60f0c2a13720eec1dd2859525e3a483b096d319e43398b6901bd525635c8ce6a9272cb4097893ea923153424d548f8ea61d22a46c44507b5522e2248ca6991f039c647942ca7f307b47ad530781d6508a922c2210a8a15ba8dfc63b19bd1a6659c860f0c2a1a625b4c543237d259e30b867b12cd2ce630786152489259e9fc831891a7172c5b485bb024619e431886130c1e19ec31786150b9228d44688b3911a604bc4b384e309ba080ca4685af0b6a11dc16e948b291e4c1c0ed548f81ee03c4212548d8c6218bc5c5548b80de055c7104b698c6218bc31985c916d13d1e0258f46a913192c19c54878222449a283c2db23e10e8e1d18507087d32be657850fa1f6143aa37d46f20954dae293936a992f325c01b4ecf88ee3b3a9fac1ff27e94076132901c9e7f357c7b082791e7d3ac60f381eb1d613ed622d845f1f69521607580e91e11520e01a802d004e007c1af938aa90308dc649547f8c9a1222a3ec53324a94dee08481e126f551ee28c8525034551e633e82b8a8ef34241ce8090a8eb05848255473895a343a67fc4eb19fd51c6456852128df)))) (q (q (ReplayFast.packedGroup 6 0x36f46dc850b20ad0476012802b1ef203847d480df08de36fa006c031001a36bc08e82db1e9e00346d7811d05b6054c6d381ef0dd636a405c8107031e452c0418db1069e4ac20c7c031033d04760068daf0062063c08e8db3059e067e2d6859904e104766db819f1b76041c0a98da7031e48dc37091cd229e00346d781ef0dd636a408e8067017200c48a58f0d001e36c41f382d50b3241dc13b419f9b76041c0a98da7031e48dc37091cd229e00346d781ef00ce02e40cf914b1e1a3d420cfc6eb1b52047c5e28bc31b660b3ca3385990b59063e0068daf061e054c29786eb1b52047c01884e704e500360a98da7001a0c4418f8db6801b36cc6dd818f1b8e16840cf81531b4e07bc05c81070b5a00348a5431f9b6636ec0c78dc70b42067c7bc9260833f054c6d38107059a0b446d88db706220c7c91b418f9b66054c6d381ef0172041c169818f220e1bac6d480330062020c0428db11b7a11d414f819f087d1bae0a9817d271a510a2d6cdbb02a6369c083802500563de40708fa901be36fc237846d1b861f146de434b85a236ca194c1531b4e00940158f7906510cb66d982cf1ff10ca661381031b6e44941888dae863f44048f6422f863e0d320c7c02500563de40708fa901be11c46df411b806209c205cc0b9057e00c413780b90236371c1658e32823702e415f8107006208bc238847708ea36fc6dd8dc31b7a063c13b830f1d6a046c6d39237211650b208dc03101720afc0c78277178a2f0c08b811b065a0ca46db920d1e71063e1178dbb08ea36f41cd84771b8611c46df80b9017e041c019801d004a00ac5e28bc30b3216a46e283f507c21d54896834b067e4e040c780bb023e36a21a5c22f0b3211d46de84771b8636ec05c82bf020e00c47bc829f1b620b0c6db838918560c3c3e28da6845f02e415f8025005600c47bc80df045e0a7c6d882c31b6e09c479f8f34845f00ac15f8025017200cc00e8031178a2f0c9c084b904e202ee2d585ac81730afc6d782c91b8e17cc6d782c11b620afc018829f0592371c23a8dbd1b760e6c23b8dc3004a3b446df82c11b6236cc1638db7017e02ec05c810700660074015833f27020d3c1a58da909f6063c37386eb22c21dac8d38db924fe36b41178695007e34446318eb51d853b461648dc71ef211c476850498d6a1dcc3e74f39858636c23dbc1ed0f6e3ce47d4904900ed1ede0f68007000a00fc0a38dad0dc246c48e685990f6e36ea6fecdb703da369c0f18dfc9d9711a42d083e09bd311642424bf79d6e36ac0818f7900da3cc43658dc70dba36bc75b8dab2142370c0f28de88d970b4c838428d851a07c40f28db721ce36aa146c3f71f5211a403582c5010603043659089239a3b2c14685a11b5e4a341878bf71b4e227491b428d81060b14234806b1f520a32765c06b1f521b2c8e68ecaa25f16641f2510d858a0a2a87bd0f721ff47ac6d750f78b3216848868dc6a14303f42378eb71b5601b47bc8db31e62037c8928c2705a636bc6db8dc703c637a66f68de91b4d353e6a783de9e873de415f8f42a0fb1a748f65049881a37027d4c0eb01da3ea280bc3eb18393fe613e8dae9f9b091414f4499888212627d4cdab1d6e3442719ce331b6d3e8636e8db29ef3031c06c82eb1b65080610093d89eab1b848e683e49ea3003c6d883e70b3246da173c2a105cd3d3e187826e9d9716641444bf7859e46c413a8ecb1b590ba622d876f22c24812133c2e9029900460f68067062200348b2914b232a0044133400d801600345fb4f3f8196031c06480c31e7e34447a1cf2b1b653cfe2d4827f1b893cde0818f371b7d3ce687f92089e6f116c6dd4f359b6a1c2c6d64de9a0b636e46dd8de91b661d6462b908928c236da799c76f0eda453c9c74f318036023406180231b7a371403d841b1b7e3b1c6dd4f2b80da03ec06f4f0d81060b0c8b24ed1858236cc8a98db09d9709e46da83211b5d3b265e7912e9d8f3ad407684591b82307c0c1876e9d870f842cf8dc49d7f1e1427b4eb782de36d275ac3f31b813a1623483e49cf309f413f8daf252a36b271ac473074538ce18e8db499030d7c82447cda2c20f92283cd1107f637021a6cdfd03be07940f18da91b8636dc26c84db178a2f0c1a685071b5d0d369338db11b76059c6888dc107f60224037834d1b8e15cc612434d869a46640038c80869b11a42d08083059201bc0348bc517860f8413c875b22c247346d6869d0d6a1f341878e3322ca059464180771b5636e401c81df03ca078c6d48dc31b6e022408b84db09b242141a68bcf006d38ce0748dfd82ca36aa6f6c1671b6937a62d0839508d20f9a6ebcfa92391365e15789b09b07365c6c183f7202d365e1f583f11b2d374658a84eb160531de6e88c769b9b2c0c1b48abe954b2a9452c837315452a961b58369148d261e552836b06d229224bcd3f312f20dcc4c34d6d94ae0dcc550435986ba0d626a8c4eb13f213ac09789309a932c2449c812f1401351e0ad907c809b42240264d45872a4482697c6310e0905c604181709a2f07246624cfd83c20532666c06107b50c160718304998b015c0a148db80b618c431988da98f331e42154c9180be050a46dc39d2919235e0fa8b92919f441c6a7889d80260f7a445c88b1e863dcc13c8d6c9117222c13e827b1a8d222e796827f1a950d661ac81fd06a5) (ReplayFast.packedGroup 6 0x26aa4d6d0bd0625266e1728645133618bc8ec866d135626b42ea899e935b055c4e085e31f4648a41b2832f282609049ea499b8b9e174c4cd49ab9356266c4bd836b0b9e48a44ce49ab8baa174c4e089830f670dac914479b938e1c2627589ae8d070bdc306463d931617544c8428389d2153427783e9134212042dd82830c7a1a0c4d6428386760a0c341c5cf13550a0e4be85bb135a190413285e30c021ecc384879b05060fec2d3463d931a18f42f186010f5e411c342868326120d94297941512f91d4602383ad0ea2024a3ebcf8d0fae1f7c86791f30e8a472c9f38be727e131165848c2b86764762614c7a30679304622d916a97ef078410c447d89de11f429b909c978b16a4a264bc38782165a467d0d50fae1f368f9878b27660d123e2c031006a4e6c68283d88f6f017c608476b89e21dfc3c187530df60f7c05e80b704311d6e233855107be2f8c27847358eaa1abc1ef80b700ed1bae23185510a791b7e2039265232230e2365cbfb21fa2fa2364c10b0da11b16231915e8d3b017402c81d88a1f143c5e445bd8222068a2d9c11103e6068a2d6c0f30acf015c05545078a66467c27f44e79df634ec13c8efc850317241408856893319d422a445786c2075221dc4b709c50f9e33b867d24890de602e805302ed067e2e88e3124da067c84d434f88da110c387434d811a11cc8c1434b891a41d2196cd830806362a193c5bd146d0b56038819e851b186c6854289a172430a13bc45301ee02a2133c44526d109660889438823719d49fb401181da3112006c00d1b76116c23484671b7e371c0088dc2801b00346d3811b01c20b546888db3020603fc6df8dab22d636ea117c0c904dd067e11b8ec8831f0a84172400d82ae00340c78dae801b36ec0068753023636cc07f81031b7e038416a8d1107ee116c8cc942d07ca371c6de8599250e36c41608003069a05ea0c7c00d0ea6046c6d981031b7e0b5468882770b3236ec79b8288801b370408d82d51a2236cc0c78daf04ee192435681031b7e038406280c3001a2f145e1840d033e508c6d68db9035208dc1938ec8831f1ab408d8db3020636fc07082d51a2209f413c8dc51b5a36d46e0840d284636e412c8db1058236ec22d8003045e37f208ec46d069d046e6d990ff0236371419683791b760b54688834b1b7a0d3c6dc83f11b76046c6e28379065a0d2c6de834f1b720e5408e8dc708d20a3416a8d1100ca0f848b08c5704ce0bac6db8dab059a03a40c7434f882a1262133cdbb02360cb408e8dc708d237141bc828d05aa34445e28bc304f2315c1728dad1b6a36dc1568567093a10540b28db91b4e0e5418881ed04cd0d2e6dd832d023a371c234828d07360d2c1f0875522ee0bac1668db1046644321a5c2d50a0d0cb66dd8dbf08b60b5468883f71f520de41468065065a36c41758db505a236dc6fe87cd1e190cb67bc8329a44230f2173d44f03520aea146c28d1b5e1c0c6e385a11b750a36167828d0e6e36fa146c599236e36c42f68dc71b760b54688828d21ee370a08dc11b0b320b9a08dc11b05aa34440388ff88237008c16a8d11001a3de45e28bc304fa09fc6d78dad1b6a44940d4823706460c8422b831b02363b246dc8c831b750c7e120827085cf0b54688827d04fe36bc8d88dac85ab0b9c6d982d50e06371a173c0fb1b650b5618f8dc505aa166c6dd42d585aa36fc6dd8469063e371482d8db907de0e541f0875b0d3a0ca46d782e71b6637b46d38311185236da173c0fd063e37148f6827b1b6236cc6d682cd05cd0ca619691b71b6646c4194432d8bc20c7c7d085b286530c7c6e282d51b7e416c6d68dbb08d236e41f7839507c21d548bb8db105b308c488642d5863e0b52007c45b03c20fcc16c800f119d0c7e18f8db285b30fcc16c431f9d6e36ac798831f065a371a18fc3291b7e3adc6d58f79063e36ec7638dbc865b318c6dc8eb71b563cc46dd83291b7e37041ff845f1f523adc6d58ded1b4e078476383951a9e13946de84731e850ca65fb8db2863f11d41698f2a85b307846a742d58bfa371213bd28d020636fc6da830f06420c746d387b71b6d067e01f8c391b5603fc6d9418f9b62078c786411da3ba36ca08dcda700e604746dd83fd016e02cc0c7811b07ca01c42cf8dae831f1d64844814d061e39e208ec32d1a21046e7bc80e11f5236fc0118db30d96371c06f8dbb08da046c1cd8dbc82370ff489040b982061b2a008c011244236ca008c0111ef236cc16986c8802302346de84611b7500367bc802b004a00cc6dd86eb1b52003422b846908ce118422d8dc71b8636f46df850b086e461c9da82d31b6500360068dc3002204743758da91b76054c6d380b9020e00940158f791b661cd46df811b1b5607848b58d111e5611cc6de8085220d046e00890651b65004608d8daf1b76054c6d380b9033e063c6e385a100220d2c6db419f81ba046c6d7800d1b8636ec0a98da7020e02cc7d48dbf1b660ca416982cd028e371c6d886df0b4241f20c7c11b1b5e054c6d380b9020e0b7c16c8db71b6207b4188843a8237046c1678db28237063c6dd81531b4e041c0188fa11a220fdc08d859907ca1d64844826f061e4794719418f801a370c08e81531b4e00940158f791b7e1b142378dab01be078407e8d11001a370c3758da91b76054c6d380b9020e441c001808507e2)) (q (ReplayFast.packedGroup 6 0x4cec5268d83a1be28f46b1c4e9195f120492f4abf94ba0d741b0850f156e2afc489812f14f92afea0f821312252ade33e8a8d146714fc6be49478a1e0d841ae867d0cee251a509c925025e2b0a4a3cb1f14662a4c56d896516ce04bca0f92d504124ff45c1450f896a19f433b863d1b1e0cf44a3867d06ba0d84287867714260e0425a904b099e2afc6be9327088a43ec5528fd11f9e37fc76d8ab71e1e05a46b18b49881a0c1255bc555035e2572509c4b5195e412a4a3c35d0cfa41fc0918677157e143c1ae8ab714260d8457c8947283e084c5a4463d8c8a18f45df450f896a19f41b0835d21b20ef41e5904b0a1e4e7c6be42c7858e0b0c7a64d818fd648f26bec4b519ca31cc26f4d458c3e138a451c8a324a134ee0d693e699d74ce448b4c5d86d21aaa617c213283d2b463f5923a957f500429f8c5c947327ac55f8ad112464cec56e4a378272050401b44a783be129a516c5211a7528960ef940a8dbf010436f400f81da003a28bc6330a2d28760729458942b11848844471820611c2505c45b202d27b60438cea93b7038ca2e497585a2442a47fc1ad27592306038942e8ebf00bc3af45ad839216b22d9c1bd0b6520e603f8dce906f12b4a38483583f643e2419c0f729151ebe31993548f0f01b4a10475f803630ba39cc51d27c9179e2918dde8bcb1ce47ad45a384ae096c11c94788aaf036c115454180ba431a253c0e520351296167918884e709cc138830f057e452a1ebc05b073a11141eb447f8a161c1a1f7c3ef1a89104e30e9288865b0cb46c183fb07e60fb46c0432d865a104c20383ff1b11104e806840d1af90cb6196900e864f148c24683158782113a106c2db04e904ce0998541062a28e41938a2d0f5e287427589ff041a1f1c3e487cb0d4a1e5c3a285570c021a041c5420d8a820c546c54133864e28b40998a37090236d4505413393fe0c9c51688350826083423f8215026511fe1938a2d13fe0c5451c87af143a13ac2a08835142a084c47f91bb0f8e1a942f38601146611ec24089752622282a209c327145a27fc18a8a390f5e28742758541106a285410988ff23761f243cb87c70f0e18e423f85e50aae25d42338361014e168c3038cec826720cc41b91650e9a1b4c8b0841310720c5451c8541064e28b44ff87af143a13ac31c83e9106a084c25383af0026129409988c0894f0c9c516831514721ebc50e84eb0a820fa48dd87c70f0e18e402588c10c0e307473b4413862a28e42a08327145a27fc3d78a1d09d646ec3e387870f821ddc96584c30c0e129c252841307be39da209c7c90f2e1f1c3af84810826157401e8213026520e62a0831514720c9c51689ff0f5e287427591bb141612044ba87c90f2e157410988ff06c218e4393852f0f7e411c50a80a719da12846878d2313b520d61938a2d13fe0c5451c87af143a13ac31c872a8a830c542a047af9b5628ca333c79b177d0c565128667146628544ba8315141617546da8a370bda178c2e088351fd90c563338327145a120418a8a370bda16fc2f187af106b197c81f47af8bc618044ff87af208e464c4f692ec862b19b431789ff106a20e42e7857d1efa501495f83bb006e12e49e183148ccf36a43228da70cce17545194da98c8a0c9c5168a0b09d228746d38667235e27fc9768db91b5228da6dcd22913fd369e4ff833b062928964ff8c2b06291a3e2bd868e862b276c9768da70c7e0c9c516852f0a66289433484b507161cfc39d8a330e4a411c3188d23146e19242be862d05de0c540a284e09b6f190c9708e3124da0b7494a4db594664bcc50a4db3813604126d8c5e1086536be10982e2878f05041e384d293db0d941b48ea705f227b26d6d1b706a536ae9b38a149b4f48ac4ed4d8ba2ae28e21d0c26b04910c9e1d08a39064e0a5c4ed4327864e14bc91589fe87431724193852f10a60e844f6836913fd0e86193852f0866178c51b885306ca455c33589ff25da0be41d08a3312ea201c638920687430be4193852f106a20e4292835f06aa0d4c0cc8195144a39fc25183a099b3128c42884ff02464e6242bc64926190c9e50a832708f608843458a390c6e27fc42b87cb0e8a4d2c1c84327946608843458a390c6e33649798a37064e178c7a2885699b308846c58cd91439362e3458a39270e25d4519863713fe19b441a883916d2215c3e387cb0d4a1d14300909323fa178c4ed89ed146e0be42be8807257e12ca66cc2210d1628e49c38a0b0c6e13b497a87c70f961a943a282210d1628e431b89ff0cee424c395860123fa0e2c4ed820913da0d94340856d05f23f141a982cd0e6d15062e48a38844320d441c8d8b142a369c9638a0b1a7615ac2b78221143a08249da89ff19b228dc98585e30a82276a66cc9ff1b5628e427693190cae276c3e58d0f04da1d143158cd9066d36ae32186611b53173c5194da7942a509c2e58a0a9b17148c50a4d4f8c6219fa69dc8ad095a4a42688c17d2801342e8f493e687430e8450e432d865a408a62bc5d31771132609784c8987b04bc0da4be78aea416c0b944358a3a10d41dd845288e311c424e49c1850e30f48be85631e15046608c8302874318cc335864d095a4d6ca3884cf048a0e824d5ccb1115d0c2e179830a866b0ccc19a82db063d266e7a683411ec91e6e256863da0960584271428385061e6c31e899b0676) (q (ReplayFast.packedGroup 6 0x6041ae81570c9a1fbe3f787f989c6504c16d84128fdf055c32683850ae3504c2714343830219dc33e804d0aea08a42b5854307ce0d0c6c784a586ba05ac4df8361094a25d41c28cf705b6435c17e8cc5115e0ada252c16b02ae0d8433d8671281a0cbc9e788c102863314457801b094a0ada1a1c18102ae19dc615850f06ba19f402685750ad614bc1b083e7221e22b41a185710ff217843f78ead1de63ff45f0913306da1b6470a917705560acc7c891291e911fe63fc8d8713de20e60978ac48ff3361c49347ef86c20d7442682a305620ab441c886308be317c08587f91d4a3a3c6e580e703621fbc62c47f997c22f4c89986d90ff237d46f5917706da44a262fcee71cfa376c1b7836d0212039c88348639d5e385c8998ef8909b17ec7e4457192ea0e1467b82bf05b63b6474d8be10db245dc7af91351f150d0e0ab8e2b1c3e39bc5f0908910c6349c0b78e52830319f433b804d0aea08a4104856b0a8614bc1ae850f06c20f9c88783810ae24a8c0b5816502de22b40c08343109a38ac6938e1f1cde2f8484488638d3639a2426c2e30d0f2724481812f14810d0e2978185830a0da49f38ee71ffa3a946bc873d0e7602040858dc501d647cc82386890d0e117c3029107058a0d0a0c2c3691cb906068878181030a24144e58a5514a604bc6e0418586e63b9c7fe8d7906e60bdc7c68be121121a6c7fb4181a21e2a7448b886310ca277c54f812f01be38ac6938e1f1cde213415f8185030245622b8c67707ce0e0433e8575041215ac297910f0ae234ac48b8a3b13be2654178863b18be1aaa695c2e3149a346631b872a8ae308242b894290ae231741b48915150e061c77345718ae2297c48289cb0c6e1aac1798c5f98be048c09788ad278915c62b8816b115a0dcc88d8d491cb915c61b98fd086eb27042b8404d86ba143c1b083e7221e013476f837505460d74287836107ce443c0268ed5055a34ac18781571a3239f476082311d7a44540f08ee7029a0b0c36c9177051534ae1ae850f06c20f9c887804d06ea0ac46ed82ad1d820114081854d0cfa19dc1c08ee71a3215bc75e854303c6498c28a816d1a6e01c41678e209a330d8460a884382ca1392389c14302ed0dd61ae850f06c20f9c8878ed9009b19f433b804d0ade0dd40b28f9d0cee19f4026856f06ea05940b18737055a0b3c7a04375809a139204cc1570701013604c804d1c06371c2b1804d06c219dc421817902f6062e0a98cc4809b15342a285630132062c389835d06ea01346e58be10db245dc6fd82a3055a37d46f5823104f2097c6f98e0d059e0e12026c563031601cc04c854d0e260dd40b980651b8e143c1b088b505560acc1588cc51066041c0408f8b1e7a3ee47d58e9b046201345f047ada29e2f821bac16106e91c4e039836106ba048c01e817302ae0e043d681ad01d21c4c37d86f90d6244b403b886f138238347fb883307e23fca4e0c3691b9d1eb66f382b11e151c4e0ef81ad1819062e04c871321122f840c5471381321eb4389818b8316059c6e582b11d351c4e38981230132158c2a283610cee05140b989c110860d746fd82a31bea097c88a8e0c938327046fd82a3055a37d41188dea9383048c0a2817306c219dc421cc750bce47523d6c18b02da0dd600682b11c99062e68c82b11ab902662b18dc70a9a143c1ae86771bbe02640d781df094e498c37d80430076453c5f0818b02c205b4695418b9c3e059c6934099811e158c2a18545010205f404c8c2b07023c640f487ad0a2a38e408580431086059c6a08f2300ca038c929809307e21adc35c8f1f0dc6415c0c58f2708c20dd48714843811e158c0be851508f63a0c0b98bd300da03f41a088431e06270406f47ad82c205b47418d4117c21b6435c87ac81330cf40ab8e8317c21b6435c809902da1eb46a04099811e05f428a8e39008602626efcddf06c2054c78881af03be498c01c80430286394a6e3c36106ba19f433d86710cee12b44568a2d102e04e46e3806f02ae51d40af84db06324f2451b854104823d026e3c677145a158c45690fb1b8e05b476f8817115a19dc51685631b8e05b44198e030cee22b40b68a2d0ac615346efcea117c2453c37d84a71e21373e1b989049b8f05e433e8677095a18f46c7833c9b8b07a40f38ea4836b06d437886ed215242c494f4dc38412501a6e0d21b10a136fe0ab88bc9b7342a46dc4dbda4a247d49ff4dbb9b720da438cc71927e136e66a491cb140136d625a84e09b5733dc15b4da981ca02526d3c36728b5362e39e91fc9b1324a427489309afb084c9f343358c520cd2685c74523f92ade31482fd1795143e28784898c9a12d4244492b95e627cc99c892a91f728a447d821313f528ce10989479a1633ea3ebd0ab1879143e287836106ba2adc3eb8aa70cfa28cc4a38a13942604ca4a3cad502664b5449247d7956e0d7433e83610a1e1f5c4a3837315e627cc4958d7d025e14bc144c2892395251e287835d0cfa0d841c089470fae2adc1b986771466362c6c490df067a17b48c08fd49b13143c1ae867d06c20e043eb8ab706e628cc17b84b51b12191426e913709c5362e33b864925e636242e786609b130cf45728fd0957f054c93547d786ba0d8433e8ab7026613e46be852f06ce0bdc3eb8c22956f04cc1ae83610a1e251c55b8677157e28ec52089030426) (ReplayFast.packedGroup 6 0xd844578c910b2e13cc88b469389920c22126c1570c9a510a0ddc24d05fa06ea31ec299013215ac33b8c2b0a5e143c1b082090b9b0da4a0f838d0e7a1cec377904721aa150a2b5c50f06c219dc6158299013219f42b7820906d2507c1c6873d0e7e1bbc8e890690a87289c3e9890089e7472c264d0cf1b1512ae1b481870fa61bb482387d50e310a6633b8c2b05310ab648c90df12450a661ae887706ba2b8414c804d0cee0d741568ada85c30d84271926b097222bc2ca42b1806600840a142ad95724d9c2f38ac309da2ac214cc3e706ba0adc1148157055a49ac14c42ad855a19341f381570a86037c1ae93c709910a6633d8671279e0ab432683e706c2055c35584f306ca150c06f8c150412026414c80210fe50a6606f82b107222d4414c873e856319f422884ab05560ac401b826905c113268a284c889e7082404c82ad071a1cec823852f06ba435457044bf8bb217da255c67d014a1142156c2ad0cfa19dc245c12b09c90c6632687f8855b19341ae83e702ae1fba012c019004a01b4389424d82ae05d4a258051028506ee75391c321ad0266338835d013206ec12683190cee19f41b0850f036a22b409182ad06121c5c38f87d50f96122c15384ab1271122e8ab899486330bbc17882f3237228ea156c35d055a0c6455142ad86ba143c04c88ad024619dc33e81b50376472c38b87d5055a122c255cb13030e47246c78aa88917026418c848b09530efc57c448b8b9a2baa18cc0230b7619f404c8817115a0a3ca0283bd10fa28da156c3610cfa24e4499828f0b9a24a2153c63718f5093612680990c36205c33b867d06ba0d8428781b5115a20dc44c82a7214e069c8d6947502ba15d44198b8b0bb238144998f13035e3b82153c61b247a33bc087926a849b15f458f41bb813227cc9b389fa836b12b431e41858b9e2c0a095c1650add0266583812b0cfa19dc2b7818506ba0d84287804d025606d433e86770ade082404c81bb049a26545008d490fa61bc4854941c849b13b454c89f1033f061c09787d681330d74095867722ea19ec338942709ca055c0a983190132093432493030c4e18ac0cf8b4c85334744834424d8cee19f42b5856f091637841ae84e506321b1c8ba85ed25ee0932144ccef04a6165a126c6770cfa15ac5a6821b082a165415682a725160b8210dd405179506d633e86770ade061458984ed15ce509c57a418590864a8a095cb070cee061461581b5025506ee49c84ed125106d602681b515de13b459241b5891a2bea0c2c12b0a1e0d74297804d06c2061419e8aa70a9a24dc0da89cb14aa294c097818709460a648e541b58c9e0dcc0dd8aff110e27d444184f3030e1e040da918b095612a4127824d0d2506ee1b9818913ee04bc1444189830e128c0da41858a5e19dc2a283810ac6443c2a691d90312265448b8a3b13be2a74413863705e204bc38b818518f506260c481bb16262bfc52a89f706e604bc40041bb830e3b6c9e283730946272c27f812f1dc61e320c4c9c1125e241476d8f0f05ee062410d8f8d03031eb437d412b8cee0d740c0867d0aea0824297850f06c2213443192a302d605940b7812b122e277c54f8a9d104e04bc25187170e3a42c437984fd0376109c047907b153504ae1b0850f009a19f433b857504120d742a28381221e14bc2a6812b126d06d6859945a825706d49e28aff13ea13cc43281870dfa04ac7728d310d6645320dac4bf1396295409781b4897f0dcc43284bf025e27dc0c387891dca2d2469848659c46396c70d8d2117c2103475f86e090c7265449c8a0116262c2452f8187187a335c8da484d8a5e0d841ae85c922ae214c3e08375278a433c413837325fe272a413ca3b23b6277a1a1c64f0679060633e86770aea0824287852f06c230ac1a1818106ca17244294431830e233a1a1c995127228045898d49036b061c0da41818cfa19dc2ba85450a8608a41ae82b70a1e0d84297818101be0d0c21880a50fe7055c326867b0ce249ac27193cf0c5612dc19b8269006d1aae71a84e286870d841ae834289930b7419b434395e627cc49b8a9b025e472c2168717030b411c2fc92548303008c41387f310ca4bfc444404d86c20d7433b83e7030230ac15b8185009a26544ef8d8f19d62a72026c35d06c2143c1f3804d0cee19f42b585750a8608a40c08c2b056e06141a1852f1b1e21342528863099210c46c385e10d560d94326850f0cf619c415582b105c20c6c97244c999f61f043bb83610cfa113c1d489ff160e132449b486386c224aa252cc4514022c4c6a48dc0868732e406f834d20f6220215bc1570c9a01c406a84e3070a18ac19b418587ce19dc33e804d0ad615d42a1822903020d742878361221e0d0c6c784a502ae0824297884d02de0adc1c28184874709f47af42b7819e06041a181570cee30ac326867d009a15d4114856b0a860d74287836107ce443c33d867124d6138c9e7862b096e0e8c19b88c104d20b3c136803710c6094c15b805b0b29218e5c585d91f250e8e0c081570c9a138c25b867b0ce249ac9e780cf0686213433e8677009a15d40b78c2b041215ac2a183e706ba0d944ba8cf705b60b7c1d19301071a1cf439f90cf23a2218c01b920f17de094483d8b4c90c7218c15b805b083e16549348b8b1e95218e125806104a646f420f832d1716455c506484d87ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd84110817f05160b041ccca2109d62862160c2c109d627d447a8369009a10c2160c9f911f20da4218852f26150a2e00d822102fe0b0414589f8858308840bf850f06c20b044fb8a3311ed0b06287817f044208cc1608361073223bc0c38cc923cd0e6611a817e8583286411a89f48133088404c836111d608cc4e8850f13a6006c4e589d5042605fc0c384eb0946141a119c67d26c10886091867d209608845838361044204bc49b42218a1e006c091817f0cfa412c110812f04662d741088b5484670884097801b0cfa048c119904b02fe0264160824b237a1c7c86787cb0e7a0e646be801b04c622c415b8b5f095718e42e28652873304bc53b838f84260e42160c23305820d262e8926c85830884097812305810c5e1b481ba858319f482582c10b8a2daa160c67d2096006c160873f23a2194c31c8b6a85830e441098b60856f174415b42218582048c33e904b02fe143c1b0831709d60884299894c862f006c1b0896085ef455c2dd85c5056e257a160c28b02fd0ade33d8671280a38bc2be93d0846705fc119828b99f6342c3e542358a663172119c67d0246412c0bf801b0a1e0d84119949309da2d4c4a7818721820da40bf42338cfa048c825850f06c205fc27584ef12762cac108c213049d05fe091867d20960d741b08a12825b084c68c409980360d841ae8099025a05fc2758921025e27a20bfc12d0cfa0d741b08099024e006c0bf812f263627a20bfc4bd0a1e0d741b0801b0c9e248448f88ed19fe128c68e83a919e6092c51c85770b2904b633e835d06c20264091812d20962472096c67d06ba0d8404c81270c76048c00d850f20962af455d8213025a194c299867d06ba0d8404c81270bfe156c2f587a4825b026400d835d06c219f40938abd04261f2c3a28ed2824f048c48b89df025e412c54e40998c76006c287836105ee02640bf8d5104220fa432a87c10f7e1ddc3908233062e049c097812d13ee20944fd89f309463ae4979868307321a3c4fe421186c2006c04c817f1aa2143c17b863b0caa1f043df87c923e61ddc3908797062e08cc093812f025a27e44fb882513e2061c2518eb90e4e1204a2d83490d060e6429885350aba0dc411a82110f3108ce1b0893682ff006c28783610132048c1ae867d20960c3c5808aff125a4f14299843081330d9c17b863b013247cc805945b02fe0e3485f873f17c21c9436c831322ee06261608233051505fe17b863b06ce193c8e08209061e048c0a2833d02e902661b38bfc809b286c2998a188037143c1b0809902fe013400d84f30956048c45683670cee19f415b8a271202287c0c38189236a14bc8f9856f0e7a0e3a15bc56b056e234a2b5c20907ce15ba279c04d0132006c17b86770cfa05fc287836109e61a4c5138901030e46d439787310de61f7c2a18dc3184513ce0268099003612ae33b867d0b9218ec1b391bf0ca608243df856f208e14bc928420b86ce0bdc5ff8308803719dc33e801b041614bc2b7848b82ba1392105c0992456013200dc099009a0dac0bf835d0416006c1c0833d1ca1082e1ae809902fe01341b08123115a0dac31f82ab04164dbc34244658e8a424a105c36b04160f9e297922a855727bc41c8926841719f433b856f041217e48df404d8132006c1b0850f009a05fc105835d1495082e1b4820b0a5e11941f388a3122a2a1c0c382ab27fd0f9e1b48465024622b41f3446593a623ac21889dc87cf119409783e714fe06b46de4465922a08869288d0b0fbd082e1b486770cfa15bc104820b024622b411083e7122a06ec31b85f912cd0f9e0978a75049f061c4694221824622b433b89dd13a213b44e69427139d082ea0f822082ff4a8c33e867702fe14bc245417fa546191433e879b013248ac00d809906ba4f841ae801b07020264951804d0a9a143c1b0824f02fe0f9c0b0816d221e292c32784f313a623ac4e88187094612ac73d8d3109fe082c0a6878d0dc21de43c284c7080e13da127c687049e274c47589d1030e128c27f82b38f221e3c39887dd0e31093e179824f121229d40c393f105571cbc398878f0fbe432c27f424f825e244a0bfc35d0036292c04c801b06c205fc27988ea82ff0d7400d83810a1e0d8472f8545221e388c04080990cfa19dc0c389d3109e507c8e58209041e471c38b8575116a0aac1598833208e39647238e3d1caa1a242328397058a093c118817e85c701bc036817685c300a41718844853315146a3401b9b1e006c33b8c2b053202642878361261614bc8fe873d0e76433c8f9904724a236ec15bc96b0513061c5ad812f144d06ee1c691e922ad006e1ae83e70ad619dc615852f06c2055c14c864d01320da431e801b278e06ea00dc01b0056033c0118143070a214c3f1880283770d842878099053219dc615856b0a5e19f41ae804d07ce0adc31e81bb0b9a15d41b4910f02ae1934187854d049a1aac42986c705120b8438985e70f011c4e1b0816d115e33143898ea91af63bac70781af243d1c4e1ae87128f030d740b98e6101fa475414e8713a22a36aa2f3c54d07d2179c21184f718ea05b43c1800d1c5a1bec25342e186ba0f9c15b81570cee30ac32685df0bb249ac249826d0b723acc19b42898cfa19dc2ba828924d60b842ca88e302e51b1e6488be68d5719f433b85bb0d562f9c279911705130a2484d46ab8b76) (ReplayFast.packedGroup 6 0x27320f8c01b0a1e0d8404c835d0cfa07c44f78901144e061c5008a2f042608cc3ce855b08f612045068a17077e287c2518789011e33e451a423393de24045138187140228bc10986ef0f16150c8bd81232096287a0f8c01b0132143c5138533145d061604c801b0a1e06141198a2f144e14cc04c818506ba08cc4f781f10a1e289c0c38a01003628bc10982890f9a0f72144c9ef06d22802119c01b01320d84287818503e208cc4ca8b13030e0a246a48b09278245ec3c690a90ef20c2c428824b15ca0d245904289813206141198b2126ce2bf2119c01b013206140f8835d04660adc56b8289068b4b5452642899b1e0a2215bc2890466006c04c850f030a07c461782ab96ea061c1558d8f151d0aae45f90b71b4d0a26119801b0132143c0c281f106ba0a2456b8acf158a084c92484a30eee214426384e907522acc7178adc8513472c38b90cf0faa1cf49ff81871afa2dd2119c01b01320d84287818503e20d7433e8123025e082c109823305560a24469420ba0962d8a0c2c1f10c92006c33e867704160adc1a281850cc2173c1b8842d024604bc8258b5d0cfa006c0f8820b056e0d1433b818504220dc2216c18708590dc632486610b9e061c1b891cb0e2e1c7485886f30fa62c542a8917b0cce2c0a1b8c123025e412c5814185868a0adc0f8820b06ba19f433b83710952048c097904b030a1e8a254c187185637048e587170faa4724218c1b527890dc610581f1068a061c15b801b06e210b621690ab256510b633b87a3030e173c33b8c2b23961c5c3ea8da715110dc60f882b7003619f433b8123025e412c1b887a30b9e2d721b8c67d0246412c15b81f1025e082c1a281870cee084c1b885cf18560a3453c43718cee1e8a1a2c6770c9219842e7835d15b50ade324835d0cee0adc33085cf13d50ade33b82b713f60bde2e787a2856f0d8400d81f10cee082c0c386490cc2173c47d828d1856275a146c3670e52369a105c50f0cee082c3d185cf1619082e33b81f10036143c1ae867d041630ac3d185cf16de084c5648a8325b6507c9b08b54841719dc3d185cf144507c60f88361013225aa0f8c6770f46173c1b0896482ff18ec63d409982fe0a3404c842d0b8e05fc146809906c219f40f882f704160adc6178345051e0e621a2cd8f120d0ade0bf8099051a0bdc8e5871d0de607c42878361056e198c1a242b7813205fc0f882f706c24ccc146820b23961c7c3e587f70fea24ec4848951056e12ac4a94345a666472c867873d1afa253217bc1f102fe026417b933315d612a458142f783e205fc04c867d05ee12b4147936b15c50bde9998b0683e305fc14682f30132006c28783610cfa137c17b8ae9161624c4446828f030e2c04251843114ae472c0cf87170e3a42c43ea86f30ef6331c27f83450372131c23181f106e20394643443180360a34448826302fe026415b8b170c720bcc2e28c7a85ef137c00d826302fe0a3404c850f23961c7c3e5843105ee061c59988b904162a0415b84ab16e10bde0bf8099051a472c38f87cb09be006c1318361127e1fec10582f7121910c60bf809908620a3226fc17f051a026400d850f06c22c544ae8b6f030e10c68e582c18e2e1f549ff428d86ba006c56a835d06c205fc04c828d08620b04275891d0426137c9698a4089bf10c41b0835d051a02640bf82c109d6247426f8ac10c72171496744df86ba0a3404c817f06c2006c21882c109d621ac4368aab0c9e0adc51c42c186c20d74974891d04260b02218c28d06ba05fc04c933315390a361ae817f01320a342188d8f246628ea218c4ef15320efc54d428d86ba0d840bf8099051a10c42778919077e246a218ccfb0f82433c18482f11b1e240a1ccc3bf16990a360bf809904260a34160c3910e561cf43029222851b0d74277828d10ce0efc434428d8cfa412c1ae84ef0272006c6c084ad099e017c109817f013219c496983910e7a1cfc86791d106120bbc3d7828d051e12ac56c428d9b1e28f20bfc0990036143c1ae817f051a27a44ef89e7058227941cc84ef13c20efc4f14399842610c41c692c10e8627243cb839928e510c66c7836b13910e6629793628583084c2758cf121050a360bf801b0a1e0d84327809906ba19f41468a210582286c1cc84df0eea1efc4288a03145238bc21844df8a1e006c0bf828d13f20b045108a1b0946061c85887d509fe369c297930b13a910c62558a2a8733288450d84a3030e193c1d484c70eea1df485886f5198e13fc0dc84270a5e023c5088451073210c40d38e2b140613b418284171a3510c625c815309bd0e6664884b9021e137a160c17f0036143c1468a21030e27e425682c117fa47cc3c5945b068a275430587e71a1d0b061b38d8f13a90a360bf850f06c2193c04c82c113ee084c1cc828d0a5e1732146c4ad28e6274c1b390bf237e4b040a285bb09de1384502828d14450e660bf850f058227dc109801b0732251a160c17f0132061c16082130a6610c44fa84eb271110c604c817f058214cc10984311b1e0dcc4e54431886205fa160c7d30de21bd437987790f4a1d0c1608d7d13ea14cc2ac84ef275d0b06275885082ff006c1b088f902fe13bc27588f111ea0efc479417f86c2143c47b801b11f20d740bf88ec8517416ca2a423581f20a72110c78b23cd05fe11a88ee81330264119801b0a1e)) (q (ReplayFast.packedGroup 6 0x1b481080b5205e11dc75981f91972051c0738e12819b0edc0448edd023e4f0a05fc3c1076e33d4325814501160a3455b8edd27864084199811f08b230947788eb1205e02d627d854f0bc9025e03e905b07d2078405f80cd061e025c8db8599016a1d74370914f239a1bec086902d17f606ac0d98e13055245c2086c59925dd02d6736845b0169025e08686c307d2416c05f80cd021a466c1ee8599061e03b40f08209028a01f4029806d06ce0edc1e081750e16393c084875d0dc247340a3809708ea19a421b4147a5de3e3c7fd902108b205c2086d05b057e0b3c25240cd846e06a413782bf094902fe82d80bf03523f0205fd05b07d2409c03e8e7324261b848e6942d2062340c104814500a601b404bc237155e0bf4697825b02ea16341e083230c5a12ec9b4407da0b601f40b68fe680fb01f40888107086213cc0f084df061e0fa411b8053028e453c37d8097205a3bc42aa8bfb094e06ac70980f10ace0f0412d4097820e078418781470dc247340768111046e116c89791b71dae09ca03ec06d046e50fc27984df061e10c482d83e900a610b4067919b0b3201f4813903108c202d203ec09700fa02240b684f309be0c3c21880ed021a3f8204bc0cf2336166406680870116022427984df061e10c41f480bf012e02d61f28759211233f204bc0b51f1e384c77882c3035e3fec5ee8096821b078422d800f2296043477b44a5894a3eca279c15f02da3a8a26fc23700da4a2c0af84a9a08622f2252cfc1001e3f1a218c16902da3c4a216cedd04b50f76940836686e3014c12d436780a61c12105c73701ba082a095c5190d1612d495186450a7e04ac2704345915e32442ca430b80b2096a160c5d50f790aae038803704e209bc25d8806817711d49ea91fb097602ea146c47508710a2625d81208507022c94d424f818e036c24e42338c6630c2117c4ed09d62662110c22f00f508468458be08417040c24e41f1850626a20cfca1519a250b20c2cbd12575049e053932081334dac3139044809b05f4442401b833e0d8404c896b00360264287819f024e01341ae818515ae19f40f88b630556048c10541f183e22dd20c2c0990a1e067c093804d06ba084c0c2822124960842110c35d0442061c04c819f15c108860268185024e084c04c850f033e0d7461e86f10dda42a485891e70423507456741858442061433e904b02460d740cf8099024e01346c78344830b06140cf812704260264287804d05e608445be8d8f150e19041328367055908460268211024d088609382130132143c0cf804d06ba2d6c1278ac4833f049c026818506ba19f433b81b5044208cc1448213033e0a345608c2b14820bc4320826506d60ab64d6838c851b0134093822104660844144419f8426067c109924b025e084c45f8c2b1b064c8a144c12706c219dc1ae818518560a24146890721be243a146c28d056e0ab2146c94121be258a144c677185608cc093822106c219f41ae8185036a0a24274828d0f3a4232146c22109d208cc25183e90cee1e8c615836106ba061402687771d720ea42ed8925219e0bcc8de824b0b2a15dc30689130c8225a2144c953123a0adc4844233824e143c1b0867706ba0614119891f12b230ac15b890a8467088433b867d06ba06140da81270a1e08cc55d8b57042619dc615828d14e908ce11081270426143c33b835d009a04bc615941f25b6290a110c50f00360d8433b867d06ba06140da8127009a08845b88ac712aa2d4ca0e87170e42227c6158a80844319dc33e81b50442248455e8ad3025e30ac92d8a4506121c5c3909098844319dc110895f18560adc48642218cee061c0f88b5f185629dc41e872d0e4a227a0f8c18705825072093c04d0132006c287836106ba19f433b812715422c2c4988b1b030e06d4580941d025e128c38b871d21621bcc3bd8cc719b6131c213808f0752114c57b4127824e143c33b867d06ba0d840c28099162606d457f8a9f161e24bc0268c2b14aa1904a0e87170e420dcc80e412781322c9433b867d0132049c0da8c450cee19f41ae83610132061409381f1036a2a740c38b05009a294c320822123921cb4392901c8443049c33b867d06ba10c20f8c939036a24b2093c01b06c201341ae8677024e13a40f882330442362486f893284672a6486f8aa28443061c0cf941d0aa24e9c38b41f1897a026400d850f06c2265449c8187278245ec6dc878c824f01340c280990a1e0d841ae81f1024e26540c38938824f19dc1b0850f030a013433e835d024e02640f88187126d049e615812683e312f433e867704421c8c0f88c2b094a26520f8c4a3024e0bcc6e0812f026204a42998935120a1fc48bd86410f1a1e84132857b0af22fd2093c917024e209c4118850809b006c287836106ba19f433b81f1036a01344fa89f713f20a244fd90df13e2120427482331c1645ea119c53313ed013633b867d06ba0d840c281f1036a006c287830b0cee30ac1b8804d0e7a0e441c5821306ce2752026d1f3009a28844ea81871b4d013610983910e7e1d0c392879707ba437c1198481195e156c274804c87bb275c44f8a30846728140c3823286e327a44f2821313d6437c6b189e086170d741b088ed030a23f40f88677185623ac15bc367187e227a146c3672422227a144c9f711de061c4ef423391e2084c4f089f1051a) (ReplayFast.packedGroup 6 0x341226fc0191db9135600c918889a700648a841f7803207da113c019044d12fe00c8c248977006461340df8032037a249c019092500de00c80368967006425944ab814e0aea252d01f202a13ec777447b8bba164a1f3d0c90ab90c7618e944e87730ee47b142e381fe1c4206bc26b27750356081912481a70bc40918c7a818b18ac6a2407184ca1704304406f9c82347c13c8e3a80db21c40d9887a80530d7c2db402788b60f7a012c4f9031900660138019004a035c014825b08f60cec06a80c500e201b417584be8053035c32680d7094a01c40378029219e1cf41f3402981a600a423d802501ae0cec46c84a500e201bc177833906ca48a2014c4a50052009406b833b01a620ec23d88d900e201bc03683070612092c091817304120e4439d904705c60ce41b292ba85c718a4269859481a7034c2dd847b01ae1294037806d095620c417191570f821f2c3a283910412433c8fc44ab894a12ac3e5874501ae01c403783e787ce0e2a069c0d70976189c06944bb81ae12ec012833b0052426c269c3c1115512ee06b807100de12ec1f3c36507ce0ce225dc4a508f612ec41886a3095512ee252838b0e7a433c25280d701aa0314038806d0b920bac6af8f6105c609e4183447b8052035c325847b0ba2485a23dc02501ae11ec19d84a511a212a62e48637269911ee06b807100de0d94a4483e78c56034a014c02911410d0e1b2833685c701c403782ef0c0a4182170c6051a29035e01480d7108a12941f3917482ff0bc40bf428f86c2029c15e426386c24efa06bc06f09ca14bc06b922b094904fe059807681af035c131813f10bd098e1a18024827f43a42ea885881af035c131806f00da05cc918812310be360442584eb25d2207a06bc263004a01bc104816b22ea49ac3d5852f109648c442f8d6109d618e42ac885b0f3e3ec48e892ea81a701bca074025851e034c13180d7004a0b84038806f00da139490a82e30a5e082409188290fd6138c209884b0c760bc445f8c7b0e3a16ec3cb842508f6156a069c0d3018a01bc03682e302f204fc115428f8976363c06b84bb095201b403782e102f20b8c0918521044a01bc036828f235a139431a8c15084a16ec63d82f110b112a61708521051e20ba06bc06d00de05e417180d71076082409184a509524b4c42f44bb80de01b425d4025897a01bc036917502f200941128ad0897712ec0bc42e1a42a12a410482e1094912ee112802485c345d429782e081af01c403780d70826232c9a789be81af12ec99b87bd0ba6035406b85f5018a0bac25d929910b512ee25280d501a60e1c06282eb06d63e52254c071248226fa252c4a900de45d4935852f2476129463e44a990fa01bc8ba926b0a5e129444d90e90baa224a252c4a525f22252252c0711f624c042dd8db0886f18a430f86250c5616d48eb93a8886318cc08984cb0a8110b62c082370b250f76028807a87630ec40d881af1c6d0ec600681ad1bc90d9e4b7896d09d225ca155c01b057901f611b805300fa088403d80c31a5e01b415581468647523c1d742ab80a601f411b8157044109ce0f081ed1e2d025e1ae835280fb08dc04b8271019e4a2c03e814500a634bc03681478c9a138c93586230c5602ea086c4b309a903361ca814681773e1c64b4097846e014c898810c80fb01f411b80bb012e033411b805300da4a2c138815104b6033c6779456812f02ec03e823704e64a2c9f4809702da0aaa04bc0bb04e608dc8b98e9d1c3201f4139823722e64f541f48e9b1d2a13040258e97012e0b761ca82c3a46a1d52155d40d28ad09ce05d810c828f01ac2349162817f28dc26940bb81764a2c0ab80bb046e051c13882bf27aa4fa48db9173083601f41f482731d3202fc74b8e931d3638647468e951f6a03b40f1804b01060e54260828d8ec2525a139c0bb046e45cc748816f1d0105c6260804b0761052e02583952849051e11b80bb04e24a2c0af816d063102ee02980ba821b01f411b80cd80a6096c2be9456817708dc89840b5a472139204bce9f1d2e0fbc74a407d883201f401180531a5e08dc0368097251609c49f493a301ba2e2ca3b80ba812f014c11b806d083201f40118097016a03341b38edd0b5634bc9e786231179033611b928104b502fe033806b1d2d02d604b8237083201b42544097883201f4011823700a601b405a826f25160b7404b8704816b096c0a88edc80fb02d436e807d1d3a0b740ab9294816b014c697823700da02d41ee827127d2033c06e947704b602ee2c693d0816b08dc945805304b6025e2c6923e80fb01f482d83e9046e025c05a81a904de43bc94582dd01763c940b78fe08177166405d80cd1c9e4fe478e816f1fa502ee7399001207a4fe42348f54816b01f482d83e900a634bc11b806d061e02d473990271a06183c12d86e1076e0f048e6942d206202345578ab701764a049508270816b0c3c1f4823700a601b405a917304e2033c06e825b076e0f0476e8439020e3ecc0a586e1239a50b47dd40b587d2166405a80bf019b1b848e692ee817f0f742d5830f00fa014c697823700da2f0412d860f17e6033471640b587ba16ac1368599061e025c03e83e900a634bc11b806d19ea3c948168e6d01f205bc12d83b7078202fc0668ef1021a079c5e086e1239a408422c80b4821b023423a8437156e0aaa05ac109205a))) (q (q (ReplayFast.packedGroup 6 0x194c6a786210b290a6606989a7003619340ab83d5167e2d3c32985950c4e18a42c08721053221ae43583388ca7172431c86530f821ddc867813307524cbc432c12f12950f5606989a7003617243518365169e18e432987bf208e0f5223dc86508f521ae16b911505690cd63138621066921a62ca84190b25219e0a1817a87ab4aec5a7411382260d121cfc64b27360f541cf91232562489c2dc43a185f60e82432c15724d519460978847254e1942431c12f274a476a42fcb2909de2d2a164c2c924ed1926324855c88f3204c07c817484d346dc1348430844f19341248291044e13645788338844f15b423c822690bb20bc2b380c9053d17ae2f5920690b719fc0ed82250d1921668db93408bcb13b475c427183de1792121c7370a1a4e42067c2430ad6033c138485382d21092415c08b010e030c067882a90a31c6439b484f97be35622c3d0850b0d005e1cd801714290bb602c82ec824f14ac093484d8a6a41ea425c3a508a5124e249841e909312044a248459baa3894006483f907e35b2420ccd3070f0d4c1c3883d86a607f4848483b90760dcc1b58a9a907728fc1b48a5090734c94229483781ba4c7a418c4b7256920be5d282b4905b4f141b4836b148120a634586648ff319bc334809128ee1fe2413c2cf23e1175e27d8d94881729a4205882d0bad01b6036921c8cab4b5c32a8036904b00cc1ec4561a6d2024489590f32669157e2af8560903f207c6a54823904616742cf8fe290473da42cd8f748ac33f7c2b08d6a903f3da41fb8f6c90073d7c9218f3c9003017c1ec47fb81c603a46ee425d8b1e09723fcc4550e1d1fae16f91a28baf102c2eb455f8abe35a41f98d668abf0fec2af475d81ba46122e6cfe31eea167c7f644658cd2147c6a7412d832e00da069c0d314ba1734489812d026617248ab87c1219e47cc3e587450fe6292c3bb84650c6e21743f5936714fa04bc99c8c7b265e0c3427682ef0752092c5338985064e148c1ae85950696189c30d85810afe029401b94410eba4cc23f9d3ff1a76472a096c7eb01a62a342e6891314ba04cc99d8a7d025a13bc1df8a668b9b034c2e68465217629f43f582250266261431d911914ce048c9a247eb81a629ca2e6c0d3130a034c5398a8d217629f42758a5d0b9204cc32b92e90f96048c3a285cc8c77123498844659526034e06984651325181604583cb810e2122069c63b0b920f2c3f5813301a61fcc1e682f10c76172430289368fe704cc17880d30fd618ec2e48c7b0fe625940978b668fe718ec2e4813305e231ec09192588c0b181458347eb81a61fac31d85c90ca61f0486787f302651fae3fc863b0b92194c3e090cf0fd51fe6069894b169618ec57d85c9259d1fce4a591db167d034e06984658c7617241e5c65308ca1f2a069c63b0b920f2c11280d315f50f2e2e490bb160e2c64275863b0ca22bec1b080a719da2c7c2518b110c9e1fca069c0d32231043665e83cb16d2094c08647f78116021c15d47f5a3aa352a3f9c52b003619a43468d4e80c701e403147f181d601da3f7d1d518c60af21e6c35716d20f349b5435986ba0bfc14a909106b216f23f5c8ad26b204ca069c0d302651f9e8ed81328e730eec39c45178afa145a3f1c58f18651f7614782e309551f5e15d931505791f4e619854127211f3604d80de8f4b038c3d245b7805a16da3cec0ed0f391f160748c1089e71cb427947af8ba24e723abc5d10ead035e2c280d68e5b15fc39647ada2d2007495286710cde19ac334804f00a24f322aec66b0ab91eae0338f328f4b011c93c47a183d651123cfc5cf1b6d16de00f85b68dd70794375401183ca00423cec45b183d08be11789a08aef35342bb455ba706156a117c997045e13bc4d4478f8042029402f9320899718b45e784cb28351e2628c852316891e1633b82b485db0abc176423384662d323c1c29504911e065b38b83267625923bec15f09c91dd60bd810f02f11d7623f93f521b910de30b84368eaf1924718472f8c6e1a122d8c5830b611cb61dd909a8e4346dc390472b806e15ac7c3428982a204dc144471389661c4a394c4b928311c4601a87108e47163405d471180660084388472184e20b3c15a47198192037424d47138b8e4a12388c0230b76137c382c56b21351b7609b93da8d8f044c0bb46ab82ee08d40ba45578196155a341c68300511a8e17c8dad066d1a4e319862d0cde1342198c5c3040d098613083308d1f0dec1be80de89af006c15d43cd8a4e12c425985c7079a135a344c2b506160ae2341d343244905660ac81468ccf14fc82042fd85fa505a264c4c923790a260cb82888cc7029422a4655896e16aa31ec5f926e118d62978a2c8aeb148c2ba460d86c21826053852b03ad18160978c7a8bff2104527884106e62a622f5d2f1067106de0db85028bcf032483545cda67e4462255c361095510c63ab82b480330064218410d80320432141c0190505051e00c81468177006405d40bf803202fa2e3c019146d086e00c821a8b8b006455b434d80320d322dbc0190f89160e00c85828b570064939457b803245022bcc0191d9102e600c80b88aef00645ec456f80324f0a2b5c01919dd157600c92d88ab700649c5454380323b3a2a0c019155d04ee00c813a8a6b00649da453180322f6a243c019090d143e00c93808a0f006493a44f38032) (ReplayFast.packedGroup 6 0x1f4035839507d651b463391cd1d95064e337858f089e45e40cb87670326436a0cbc66905be46aa0c9c6210c3217840a3c5b9028d04de8bc812d91c6081a093c1550ad2186431186d6822f18c41b080a7022e44643048111024e47bc82a813d095e4fb488180d901b61fe414f8702824f045c88c83610c12044404480a70356049c09684ab1dd2094c128886d0ad61f4c8ff842f07261cb41dd84350e6e035405c90e111c616e49a980d3026e082c1f485d5067a2e3c43d88c50ff6493c9298e00826f19b40968ee9095610bc1b081170c1202248ff82532232044412887d301aa049c2b5886d017216e4396863b04c61772096c1270cda045c88c83610c12044404480a70c6204b443683bb086a4d1c1d2835125f644e2096c11722320d84304811101120a3c09b93950ad616541dd8037052a04b209bc28f059a0d8408b8609024e19b4318819904863f32093c66d022e44641b0860902220224318861d0c3e186c95f812709e6165432c83c10b561772096d1ff21c1049e093811722320d8430481110112029c43683bb086a4d1c09692fb21c104b608b911906c21824088808910da1cb432c80a7086a049c0c987d90d19049e30d92bf0c3e045c88c83610c12044404480a709563ba4128886d23fe1f4c21a87370f06438208bc0a70a560d8410e8117257230cc6e988310776049c0ec87dd04a221b40ca8197025a4c4c06e90651dd1049e08b8c33077614ac418813706c5045e11281270e6621f43998225024e501408b8650824f14ac40741178e66029c2958361026e076408b8195032e1f5c09383c10d560894295880f014e0d840b581d90fba21b43f18197032a049c1e092e7041603741238ee890fb1f743f1c0a70a560d842c7886d2806049a399c225014e14ac1b0863100661cb41dd857f086a4d1c2ca846d11c61ccc82987e30d1921ee6b792531c0d1cce33593cd02d61cca3f1c5d525ce1f8c3ee436390da1f72096c363086a04b2026c04d02462ffc8e5404d8a56029c1b0911903b20824026448786d2029c8fe873d219e47cc8e593052391028e24380a30fa521de2439390905703a45f547eb8a16511a2ffc021086e17fc335882b004200cc01a8541173a2e6c1f68ba68bff008421b866b006a1fac8a485fe8fd719ac43b87eb0bff17fc49e48778c4218645d685b9250510de33591d500f6032c07e90f10ff100be01784370ca921c632193768e5718c439547d985260a549ca85350fa50c4e31f83130fb2430a38fc7450e3e1cc43f9486d84a6094401b435b8a1e0d6a08cc23b02311d8e3b1886b9f4e355413e8f5890bb0fac42e485f8c9a50aa42ec6bb0e9a0e541d7484989c6139425a908e907319dc17291ff06520aea418c087011a1142415c381012120a6318904e89b7136426d90848f9f11643e74825a2861d4c233889d1bc51ee688982d12339007600e88248f070b4404b476380da0dd2390c64710511c5623b85b88e273da42338f708e071cdc774427784ee1252360c629096644120c8c2950321195e1a281770cad0ec61d88ebb0762376471446578d561652329d1b727d20d4a267c4cf077a171a328d405006e094c279464b909224fa314c58104a21652259c627179a12ca2e2d08508c90bf632682fc8b0b148438984b3077a133a2b7d0a31a1d14b602c93488a2f026403144b1a136164c03080ba895f14ac90042fb87760f3c29842b386d214cc17d8187056512264b5812f16d911ee04f810488f320e424a4465848a20ba22bd1d5053a03f422a417788f205da1ecc29529050f5605283c306950ee631580ba874314949db439f80aa0f62051c52b01464b0a1b1d31d21c10d2601a92cc86734cf409942fb830e479a0c4c71503110b8e4748651135d0b5e3a38c4e85331f043e590cf23e61d143f9429184ca28c2136c01b06c509a624487d6844f31d4653841e838f18bc41841918b0a0e820a8c4b10771051e95287b882430bec2e240a189da194204dcb4d00c7034c03189a7013618c42be8bcd0b2a0ef4050882b27d614c41a4859326b6145c00d80910fde43ac5cf90bb0ec6329c895409b8242018c2be89a70b2a0d24069863100364e6c32587d700b60e7c41782b501360bac381826d0b7104f61b084648243018c2be89a70b2a0d242c980d30c9618c433582f906ba314c26587ef00b60aec15e82e327a5028633487ff095e15ba031c299134e0d8409080d307aa04f40ed882b00c6028209ec299134e0d8406981db02420f54415824d07920edc29884df0ad60924148813c80c716542c0861b0c52189c1b080630ad605443608339038e0b5c15d413d82ae1394578833682430a6485d864f0242172414c868d134e0d84232885f0cae1f043bb813d07524c5a09ecb3f1d722d12090c0d30532115c4d3836110fe0484292814703b602862ca85810c3618a4313836100c615ac09b8151032221aa031c0a1027a018a0edc2690e41051e2f6866702ae4da40a3926b0b25051e0ab864d07920edc1b0887f0a6218c42c4841509c6051c134822682430d7c2928225024211ec2ca856b027a076a23dc2f90792137c2b582690f0504861af82f9032a04dc0a8904d0241115e069864f08f5076e1af845703b60654050856a8913015c42e429981a6363c14c40bf895a02fa14cc2990c9e034c4d3801b167e2d3c34684890a5a)) (q (ReplayFast.packedGroup 6 0x7f629781fd09163bfa0fec1fd048714bc27241fd9eda03b422e8f6f0a9e001c1f4815f1a961214076876f0d62276ca348def03b33cb48bc8f56829b3dbc7b6800707d207647b8854f08ba0a1c77f814d1d0e057c6a59049260d05360f280ed08ba153c154853d09f205347628be10dc2068e3b98484829b044412181a3090a07f43b787ab1eca453c1bb814c848706ac0e182431bdd0aa6076874b0ee21212143cf6d03b23dc422e8f6f0a9e0574743828703de3b142d984f90a7a05a43ca8d4b0d624c1a143cf6d02ba3a1c5f090890d664c1c0b48d4a83b30a1c77f8169000e0ea41438eff05523a1c7b68d4b260e1ab48a1874703b20cc2143c3a9000e0a1c74382a982be107a143cf6d1ede1554076800707d20a1c16f8ec5022207fc89382a903450b7e7b682111ed10a1e0f08f6d1ede06ac5fd86f90d7249c46f781c303023b12108c211141508be1758f56800f0a1c00385df24fa3dca003c2d7050e3dbc1178007050e0b7c7b38f6f1a96101c98b83051bde0abc7ab42878626001c7b3814720da3db416f8d4b260e1ab43a982868627193c0a391d90c8a19d433b831307ba352a189cf711ede001c7b3814718d231ac020840706263bfc20e854f1eda11e412781c917c910767b78f71000e3d9c020840706263bfc27b815d0efe3a1c6da914308bd0c4e2a891671871085e9568ec4800f085c7b482d71ede13d46a583fb0a8613c484485491eda116c0038eff0626473435a89db1a2e37ba189c2171ed2017c16b942d07be3dac1c9854110021604189841c8ad30574743400788b60fec3ce876f22c21ac400383de8a9311242208def059a3daa2a1cf6907f60b5c0a3941b073a3dac166942d1bde1d642d68ca703861b3477f81ab1d8a49940ef8f7117f64f5c7b644f580be051c03d42fda27650b210bcf6905ae04540878111212e3a1c76281e705fa2f8436c86e1229e422435c87730df63dbc27284e30a5e19145308a0309e2352c0b48eff0f3a3db42248def143a06bc0729393042d13c635983fb0d36276c7b684491bdd135694185ed1ee911564098178862704440de834485bf051c1ee42dd82be352a16bcf691ede0b5c7b682df08aa12b47b782d71eda0fcc16e8e8709ca138c297864d095e352c0b48eff0aaa003c5038a6306ee0bc418944af8d361f148448eff08bf2f842d98ec488ab3dbc16b8f6d08b6051c3ff84551d0e13942a4854701be0afc0078eff02d2352c0758d2d1d8a06f495444559ede0b5c7b682df85be15541dac15d1dfd0b7e7b782d71eda0fcc25e84f102be1bf434d8d4a85bb12b466e82d705be3da41df83e91ede3db425e81470ace37bc16e8f67076a10646a5869b059a422437e8f6b09e215542a78eff1ee21fac20ecec502ba2f8474342dd9416011c16e42df85ae1ef42568f73083a10941e2815f117a2e2a16bc2d7092a0b7c22a8f6b07d23d9c1cb84bd189a112c6f78047075a1d243a9942d1ed1115616b8435828e0e9216fc2d7028e0b7c1d2c46d09350b7e16f84171a960fa416b81471ed23dbc25e8f6b074a3dc4237849a874b0e6c3ad82cd1dfe16b46f7434197c613d216fc49505af3da47358f6f089211046f78f6b05be057c16b42df88823dac16f8eff1ede12f4743834107f23dcc0bc836398c63d5a1a0c39b0eb650b40cf8f710eb213e4237854b211207fc198cbe11d890b7e7b78e6b089211046f78f6b02d20b5e6a582cd87f60b261cd8461249a276a14dc1691dfd0a1e5058f6884c30a1c3a4424788be11747ba85431ee1090e9d5927083b316cc27c850b234e3daa0a3c29b0186032c12380c9028e3bfc26a8f56828f07646a5803b1ede091c13081471eda155461c86af0d6a1ae43b98261028e3db407080c719ce024c2428e4308b2090a154cf6b09f2116416b91a6850f1d4c5054247828e3db47b882470a9e3dba123cf71050e37bc12381471eda117413080e105521dbc24242a984c21ac44ed42a1a2c23a12003c00718710a6e6f7828781ea3d5a130c1471eda3dbc206824783b2352a121c1931ed5076607d8f56833306cc61d9212832f0fec7b44193835606bc76281111a5106268c38ec4828f040c7ab41378c62414a096c1d9050e3352093c647251d005e0358085002d011631092bf022e0114396859321360f04093917923aa081a093c671024e01ec41080c905360ae2093c6690c4218644398331088210fc5ce8ba308ea0fd42d79283175901163378127008a0a842c782a9025a1152022c66b024e4ac408b86710cd218842ca83c107761fbc5568adf172201a409b82bd1596170c022844125fa1ea45d18bad03d60b2209bc2a5040d049e31086710cd2049c15d8595056a099c63185c2824f19c433786210c32045c2c78da1024e04dc15c845308aa4774236810311c62eb45ce80df01aa2ab45cc82d1172216e449e85a1068245ba09bc58f0cd2045c8bc8137028e4204471905901222e6c5568b99173e2ea48d98767072e1b145c881890ed1051e08b91790cde163c22781470332081c8ea92f3215e090a0a3c11722f2051c03e8206828f178408b86210c32051a09bc11722f2049c04f8137032619bc2c7844f032e066410382438c4a186433591d504c24bcc2ea80d30bda2aa434b41998dca01f45d64197a2f21b6c2c792a50f8617841038ca3195630dc64f8c6f1936) (q (ReplayFast.packedGroup 6 0x15ec8a781fb1eb63a1a028c0011c8615340d88f6f008f0004721810b08ce1e8427c90571ece0106a19830117d1003e0008e43040607e40ff8e871dfe3b140d68bf6800b4c1c60187ce800300047b44003808230e2000c0010006003c40b4003800600146f7804703163a1a023c145028e000c0028def26ca003c7b3800118d231ac272853f0a8a006c12c905d1d8a08447b64005800600042a680511eda001474384e50a7e15142b185bd1dfe017c7624005808e00040288f6d091a003c7b78f6707da057c0028d4b1ed6038c2308c830b321352023c05d1ed611840a380030ace37bc0078f67008e0e547b783ed0646307202ec1470006159c6f780511eda00042a680051d0e017438985631dfe017ca438ec480bf060425340059ede003c7b383ed0006057c6a589db0d5a1d4ca198f7123be001202ec0031ede003c7b383ed0002153460e875921121bf45f084f71d8a026c08888ae80a33dbc0078f6707da00042a6845b01ce0ba4242400f801e3db47b48f6f20b6352c1fd800f1eda416c6a58003106637bc02f89db0d5a1acc8a186fd00a212f40a1810f02220cc474340519ede451c000400f9ed23dbc001814708b60fcc007876f0eda1ac40288f6b00ba37bc4ed8d4b02be05a47438eff03c2064a02ec4450acd003e7b48f6f07e6116c000854d001e01746a5400f9ed23dbc0af81691d0e003c77f405d81d61212028cf6f07e6060a001c0511eda000c6f781c91dfe070c76281df000215340d580ed04321bfc3b98f6f0f3a3da2028c0511ece000c6f781c91dfe070c76281df000206ac2a6805d1a96010407482190df61ac403b84071edd01760018def039a00046348c6b20ba1df2028c0031bde072477f81c31d8a077c0d5800100a201740a6d05b1a9501767b4854d01d2086437d86b100ba3cb4a3480b787f63dba02ecd971ead01460018def03923bfc0e18ec503be06ac000854d1eda03b410c86fb0dfe1ac43b980511a96207ca3480071e5a0bb47ab40519eda3da422d80031bde072477f80010a9a06ac0768f6f07e60142003c44505bd000e0d580031a96017477f80b71eda001c15440b7816e3b140e2805d1dfe000c6a580011ede06ac0a6415d89763d5a0a6c03b01c631a4635809320ba1af47b886cd24c902de02e8eff0006352c01d80e3000206ac2a68c13094d01761128000800f10347b740038536000c7b68001000e3dbc0d5854d1ed20fcc22d805180a2057c743405183c22fdc0c986f68007000c7b38147082e057c0b48454800f03941128efe8007000c07180e50536352a001c0031edd001676280010a9a101c4ed86b30d9a129c1da400380063a1c0d58f6907da011c2c882dc8007011c0d5915d035600042a690890d9a2f845fb8ec5037a3bfa000c00707d200040018f67000a01440d5805d088637bc02385911a96057c7b48e87016e024c35d86b7229e20945f081891ee102de003800107d201440d5805d000a110c6f780031ece011c2c88d4b1ed23dbc0af8e87016e03949028eff0eb206f4844833080bb000421a800480a30014000814700a2110c2b3405180063d9c00383e91bde01446a58f6902d23bfc07283951bde011c1d7874d0d760252028c00707d20c146f740059ede00140af8d4b1ed6001c1f48f69029a3dac00380011ed211840018f67028e00140af8d4b0082019404283e9010e01440d581c903863bfc76280e918721b7c0ef86ad1ee21d84237820300af0afc06f405180ae0b5c65a80059ed6000c7b38001000e0fa4743800508363da46a58041059250b46f78759239a422435a8be11872067c7628eff09f207cc12c40059ede0014028805d111500167438f6b02ba001c1f48f69285a1d6484481691dfe07848c78005000e0fa4a1687550d3e000c7b38397075d0576743800707d20b5c6a5815d02f21ab48a18be1042d05e66a589db26be222c8bc8dee82bb000c7b38041000e0fa40d587a51bde07240e18eff1d8a302461c40038002001c1f484171a963da40018e8702ba3dac164942d1bde1d64419908903860cc20aecd4b1ed23dbc2a48434800700040a3800308820e92001c00700023da420b8d4b07d23dac001815d03860532001cf6b000e00047b484171a960fa4001815d906605361648dee8007051c0038001082a3dcc011815d1dfe3b140ef8f691ed6118420b8d4b01d23dbc1f481ab029a3dc4237820301be0afc001414d85fa4992000cf6d1ede00042aa8eff02ba3a1c7b681fd1ee205347b3800707d23da40bc84191a9612bc34d84f921122f84762850b033e3daa0bccf6f000e3db4000855510a63bfa000cf6d02f20574743800108b23dac04682471ead00060bc814d1ece017c16b8f690002079c76281bd255900067b78f6d000e0fa400081930d5a07643f88d4a83b305a40bccf6f1eda3bfc0bc815f1ed23a1c007c00f057e1b0c7ab41938ea6450c1ef8013231d05e67b68eff01da07f47b8814d1ece001c1f48d4b050e07646f789db055205e435a82030ee6064c16fcde91ed5076607681470ace11147b58459090a1dbc358946903b10a1e6a58f6d1dfe001c1f481ab05520a1c6f742a981da00ec62142878356352c7b78f6d03863b140ef82a917f507f67b78f6d03fa06ac1438e8702be352c18982df1dfd0c4e143856885bf4994154c6cd0d363da2143c1450485) (ReplayFast.packedGroup 6 0x465c1768f4d05b23cb2008cf6f1eda00047218f69004a3d9c0088f46804b3db40a38f71002637bc04384bf1eea17f47b9841900260092020c1c51edd00968ea8dee8027000472181b30025008627c843e801700946f78047009e3dbc0008e43028e3da400580ab088611147b680431ecd002e0108f711ede3da40008e4300163b1408580251bde06ac02080ad1ecd011e0108f7100163b140128def1ede109c0a38d4b00a23db47ab846d08860bb47b483fb00ba06aca48804680bb0004721883301363d9c26083412865008601080251bde11147b384431eda3dbc0008e4300863da2010c05d00424e7a02ec05d1ece11cc0008e4300163b1408580251bde3dbc0a380ab03562fa436786e3015e3bfc38784f9031a02cc0f386d11d0e02c60b18d4a815f00047218f6f00163b140858be90da6077c3658f6d0306080c087405d804a02b46f7404384c23d1a005c00b1ee2010c0d581d88087010c7b68f6f004a37bc0058f7108e6142c9018f670002390c02e8e8702122fa4367875328623da202ec0251bde002c7b891df037e3bfc285847324063d9c0218f6d1ede11fc1ff80011c8613040258393075a3da4008c74d0ede1e72005c0431eda00946f78f6f084e0004721854f015e02c40df8eff03ca02f407682190df61bdc8a794351d0e07ec0058f67088a071402e8438801703b42a781e504321bec36986f7011a109c0008e43028e0ffc5f480090016017402b8010816302bc0128def084e010c7b680511ede153c29780011c8631d42228f67202213044a7856d02c63a1c0de8f68815f00946f7842700863db40288f6f0a9e11740008e43035631d42228f67009613041ff80af090a1dbc3a683b2815f010c7b68f6f004a37bc0d5842700a231d42228f6707fe0004721804b22e2153c22e817d016202bc0768eff1eae058c15291791d0e3d34796823104e21f440db40519a9603ac0284043804a37bc0a3846d0886010c0d590728087051c0128def088611b483980251bde010c7b8844308da3dbc0df8eff087202f62a880011c860e4c1ce8f671ed213041f6876a8087142c1a740259ede00047218147011e010c05e8eff01ca06cc0d180131ee20094762850b03fe415c2bd8f670982038c743937b0a9a461a071c50b23be062441a835f190a1c62012c0bd1dfe068c7b880011c8606cc0098f6f0216077c087820303061b4c5f481791ece1be482b912d004902f67b7808d0002390c05e8d4b01c63da41fd89db01ce3b140d886c90222004c0b48f6681cf02f46a58f6f1ed20fec4ed86af0d3e109c08e8f710002390c28580e720ae052c7b340e7884e02f408e8f710a16352c7b78f6907f611cc0718f6d002606ac8ef908703ba3a1a05ecf6f00023da405e8f6703023db41f980e6817b3da47b780bd02c63a1c0008e4307da06f40738bb51ee102f67b7800107d2039c0c08f67017a058c74340bd9ed20e540008e4303d2481405e8f5b0db21a7c0b841e98982010c16141bda86a422ca1940e79ed23dbc0008e431eda004c07381ab03623b140b18e8703ba07a47b8854f037907a62858473210d07762a681bd1ee20766285912700661c1a0dec45b104a313a0d1c0011c86010c7b780e503ca06cc2a88c18823b352c071805180a23daa02ec7531ed611d47b48f750bc63a12028cf6f00a23db42a78d4b081a11740008e43007a01dc0d186b480a33dbc6a5814708da014424d80011c8600f40a38443088237bc7b384070b2206ac0d981b11dfe4aa476240519ede352c0288443088237bc7b38407060901466a58147037a04749af888b05da3da46f7805d00a23b120dec54d1ede0004721803d1ece101c2608c48833f0004721803d08da3dac8b68f688327077403b40139eda039c0008e430086024c35d916103b23dcc0cf81bd00aa064c0858ec5011204247438013028e01ec0b183e91dfe3dbc7b4855524c6116c1f081e303ca208c7b284bf1ee107660de8363033d06f66a5881f24a5064e7b680011c86010c7b781c5032616446a541939eda3da422d819f1ede06f40e280e70002390c021814701261aec35f91610da61dcc09a84850f3a12f42a78eff1ee20f941a6819308323dcc41181c985a63d5a0e2c3f31ed106f67b7819f1eda00047218043028e456c6a581bd07d2204a0dec0011c86010c7b68f6b191e3da20cfcf6d1ece067c1ff8f6e833f3db47b380011c863dbc93886bb0da6039c2608be900261d42056c445028e329c00090d1028e111465380ad0a3e099a056c1470002067c02d8445073a0f6c0468ca7015a06f41338001096a1ec4288886d0ad606fc434817a837b1114a24419f888a329c86890c4832743146f780e7073a3da422d80011c863dbc0c981631dfe339c89e879c832700040a38e8709ca05d41a682bf1a5a11fc762418b87e63dba088c0011c8606c408586ad0dc606340f581e91ee23d94239811083134bc4640883482f3000472181ad02163dbc0bc8be91a9606047b34183828e15ec23680011c861b9c4378f5706520b444cd4181873a015420b925682f3000472181df17f63db407486c91ece415c7b484f907f628920b4c4f920ad043e104800102e901762a6805d1dfe07cc087411183ee3d5a087c46d011a3d5c05c81f71eea1a047b2405d80fe119c03580011c86051c0f280e503662fac10c82bf0df6))))) (q (q (q (ReplayFast.packedGroup 6 0x1202bc52319c10146343830c809f4fbc2c9404b85f217aa024c57f0b29011e33f861706a5010e195831e80830d7415e8785014a0a5401b403d8a1a2eca015c2150721009e08b821f01a5009631e81ba802714ac1b080a7025a12aa008c57d0961001e00280071786018c008808b010e135c40e4011800e01e42c98abf0ad5001e0298011000d003ea3f81570825001e00783b70782001c43689a6801f003c029801181161fa400d83ca801f001c0298704800f18c4002807d0eae0044029800f0bda0cf4003401180a6003c0698b8e801f00ac0188158800f001c000400b9f0640f42d0902680133e142cf9028800f50ec2e640058c8a00140a99442800b1e8c33686450f7a43a4002842d000e01f438584230012137c27283211b21001e2cb94510b260f2406740058f4619dc003926b213600141e089a6800f1ef40b387a30cda19143de90e9001213940b2816121d219143d1866d000e002621183c907821094318846f0936030c42484df0ad613648428592800f109421183c107921e8c33b92f725c613942c980050c5612d4869811b25e21eec21290e908460f0438c87a30792434c08d88510f7a0cec0aa83890ec50016302821a8003001477f800702c63da46a580b7000200240058f6b1ed2001477f8c6918d60b246f781cb1ead000600780051dfe3db4003800101d602c2000c00b1ed63da4a1691cd0d6a001477f80070002390c9ef80b08013001c7b480051dfe002c7b580011c8600247b681631a96207c01e80eb032500260028eff000e002c7b58f690736000472181631a9600f47b782cd07f637bc39a88330d3e3d1c7b340079ed2002c7b5839b08c2001c63c86d8800f002c7b58f691d0e0024a1683e90736118400380011c8604240358085028e183c5f093f9061e3b147b2829d1e5a012421587650d2a08c46618f4c8013002c7b5839b08c231e43aa40079d0e3da40058f6b0002390c6a5803d0012001ca1640099a9602dc7b440078eb2473484486b5027e3d6a002c007002637bc004800500ca1fd2002c005000e3db4076800b1ed6118c0f28085002245940038f6d1ed2062c0058f6b0736458400380271ed9004615f8147045d00267b483e900163dac1cd8005000e3db42a980ed08c612143b79161004d001e0058f6b00123d9c00280011c863dbc26080111d8a009427c8041021e4bc441a9247000e00147b78551165a490495180d3166101060058f6b00123d9c00280011c8613041cb83e90eb63da2012cf6f00163dac00280091ece118c1cb86eb22fe1e4a008c10b035a13ec5f4909f11fd0026012800500123a1c0008e43021200441f4800b1ed6118c0f28085220e03a47ab88211a950026004905b1a960104762808903f63dbc074806500163dac002846303ca02140a38551033e015c41540419a9603a40008e4300ca002c7b5800508c6079404284fb11fe1ba40608025857e1cdc7ab40119ede002400281e50002390c2a8814d007a30e48c88c0c8013000472181ab036620cc6f7400580163dac00284611ed100160028009001f01047b640099ede00140cb8d4b0012416c7b340099ede0014003c3ed1ed100160038f75000a3d940f18f6f1ee2002c7b580850002390c0a380251a9600f40748c3900121abc35982c70d721b347ab82830022003c0ff8def0aaa3b141528f6d035a1b244d88f66804b001c7ba80051eca3dc41048001028e011c0258025058e010c141404b80d63da2023cf710412000407680e51eda37bc7ab80870172010e1018174804b3dc40038f7508ee00147b281e31ede002c7b580850002390c0a390e30d7200446f78087004a06b476281ff0392037a012c1e300163dac04287610dee45943a68beb17f615347ab8f6d08e2105c0218f66802300046738e42801301940124007800e37bc0008e4301ca00147b282cb03c6002c7b580851ed201ac027400780123d9c7b8814718d231ac00383e900823db423789b1106611240084007800a3d9416581e300163dac04280011c86001c6a58065007a03a4012d0f51871001e0048f67000a3d941658f6f1ee2051c6348c6b1ed201ac0038f6d08de26c44198449082e00461b0905d092d001e0f1800b1ed602140a380ed0aaa51b45f587730356001c6534009800a3d9416581e31ede002c7b580850002390c26080111a96009403380091d0e302c6f7804700163dac1cb80011c86012c1d687490e9e1d1c36a8429026a13e40d581ad25e23b12012c00b1ed602147b780051eca078c16580111a9600047218025008e37bc072804fa92a438a023c3e923a900960058f6b010a3dbc0028f6503c60b2c0088d4b004a03b40728f6d1bde49ec7b980430e921d4c1f78f688087002c7b58397000205c4721402580163dac04281e305960e5c0008e430982012c146401180ca101c07490f500050016104800102f600047218f6f00223d9c2608f71028e00147ba84cd097e37bc0448c0b02163b12002c0011c8600447b3804b1ee208140a3800508de134c7a68209058a3d5c25d8089010e3b140e88c771bde1f845e34011800a05347b7819701d20004721803d1ee2001461c86af0d7200446458dee8023021c0ae40059ede3dc40058f6b0002390c0a38f6d002603b42aa8def010e12fc7ba80111a9600f4002840d18723d9c35686b500b61c343b98f57000e) (ReplayFast.packedGroup 6 0x846108827918c9081600182050423011c6284205808e2e840238ca1042e011c10284151965081610282170432011c2118c9d007e0fa42cc8047072a09e464a8c650b5232dc23483e1239a1ad461c8c3502d6084210cc0471959085e318862f042e177c6834217808e2e84044804707f63282108c1f517d908160238c551965000e10b80028387011c13e8ba08007000c10285bb0845000e10281c3084618c431786150bb2000c0a288bc80070854023800302c23002001c003008e2fb2001c62f0c6208542ec85990c2a22f402393dd193a011c6568321061e05940238c3518ca000c35686af0e021ae48f68ce718fe44445ea41c3840a0fa410a86310c5e2ebc5d58bbd072a17645db859903862e540b088d6838718c488f8257008e19ec31981f507c62e4c3ac8c93115e42240608be103862e5a102cbf9011208645de821104090866318862f24f9085e03080470c6219ec3198257069232241ed8449018108560238c94842310442038ce8840b338c2048d0683ff157c0444047808e07fc102867b0396184c30a82d1231a0b9c9808c212605011e0ff842f039618bc19e8cbb0cf2184c33d86110ce6034c5548047289e45549804205a3fe18bc19e86311322260c89f836b197507fe0e586151b7d072e318862f0bb218bc3188b8b0bda34342f18631171106369a8932b256502260c68088838b14940e5418d831a07fc87485cf166d06360ff818d067607fc59b88710113022459d418d95de299c0c6836b03fe0e2c39e90cf166e51441258338831b2cdc044818d011226745938117038906369b38b26824f14840c6408984220814044859903fe04cc4a18aef04062ac417c922906ca025c8db8126840b02241028b288423299c038836b15dd05a6335816903a502264c581ff0bc6166491482e506d602244bd41cb8cd6072a102c117166d080e852871f0fbd07fe59e899f02662cdc59480d320d22bbc08b8943053212a4558836503fb0d7405d86a283f70d8424341f78c820e2c85e90b483e71e0409941b989da06e2005c133237a2ae2004c009001507be38489bc83d726dc75c89ae83d31dd443341e7893e15620f2c6a90fed077e5e7884a83bb0b8c09941d9a67a46f451f4009801216742cd8f7a832f07bc0cb41b7908e4dd209dd3fb027502ee0c8857d05f2202c3358631036e02ea0e5c35f261d072680485511e3905760ae8d5c838b29944a08a09165e2cd496d8aec803350442e38581213600642c941bf976220842cb419184a206420dec555072106e62778b60836f094c95f8062836343ac3fc41138c62044a013c027105506b60138bea819b009c06641a3804e1e620cfc0272239065e01391068327009c3b0411da51604720c6c4b3099e13420c5c6450875062625a854709b9060e7d68abf0b0506065aa8957025e0a9a0bccb7312b64cec5ac4175825e32fa0b8c5db0f7905a61af93be82bb0e8c7e3408581820dc2041cb8104ca2a22040d2c500c5004e0918012804f020c06988cd20d21f0445480271b1e22ca03fc24b0a2d009e04280810f16331c45d91f30dde020c03f813302ba336c01387fc82bb04cc94e88748107020c404815d010605a40b8880c82d3237c3458083052e201404188df0f66235417b881082bb05a43f2808382f205d446f8081010a0604041888f116e05745b081830de21bb439290b10a02140c94b852f0c06182c3228d8f09c221540a29062830705e40418181010201fc0ba81b9024605745b088c300ba229a0aec8b70102021403f8cc70f221bd466d81328107237c34581750106020404288bb198e140431a88b2810723343c8873111be1a2c0b4815d0102020c44b834710ea0d7441488a8830305a43fe417982d21ff40ba8081010a225c66786ed2162340445d417582ea05a40bc87fd0102020c44b8ccf0dda1f541a3887482f3237c09588c682eb22a444b88df0a3a05a40ae835d261e1ff446381718426333c3798743072105a640c88a9022e23320aed2a50f85052e0a58d8f26ce05d20a6cd8f01a5052e6c780d3171903068e782bc817f0c34099409181220efc6c7801b095a18cc85d83c70182313483790d902e205e4464814d017e18a41ac80d3029605a40ae414b8296168a0a6c01b029a0d2415e814b8896052c113417982f20efc060881710a105e61df80c120de313433a8d8f083e05b45df817581a62d420b8cfff21461df420f41698c8a2e32060c3c5073102461df8d8f003612b433586190c421894334866f0d2631349b480910eba43cc85d80c10ace080460740c18cd24da4048866b0f7203020aec269003e11920acc63105f61c8a0a6c57f074d052e078841e828f0f640e9413f971a2d4408b89c6826b217462d412d846e0c2a08ed44f251a0ad2088c0c923ed043e1b98070821b12d45d9410b897242b2084cb910f5a10da076d023207216847bf40e781a2160c38a40e38e5a0d2206fc68b107d033e1e286c08173186c05c40c38e220d22001c407000501761ab805c818319a42b040bd88321fba05cc613066902de18d88588167018412e402f8cd615f43189405009e192432a82f9005d02c633485ff087902be82586750f4502b6545836b162d02ae13285ed1f11022e4a38ad481130cec9d0406b98e22ce2033c42f23fe040c39b832926a50176293810c80b7468415d40058baa)) (q (ReplayFast.packedGroup 6 0x1e090800710e6089436e872a8117269c033c0670112004c08b802926ce14942a68011035617248ab87cb0e8a1efc82387c10f161ddc04589af13260e442769251041226241af8cd88117004404586810a7214ec2e491570f961d143e386a5102a264c300839106da0262045c5c90c6e4d344c94067802600a40089367064e4bcc246842700ce14bc9e540678b92455c3e0878b0482311c96f40298cce034a013c065004d004e00985c922ae1f040a681f312ca2d345b381330a461ddc86785c923b602840978a9301124cbc246864d0116055c1d486670ada10ec383844e8027270c0998b4d0052034c83487c123e6433c0098adb0312019c88f81950fba18320c4c64f169a19ac29580a706c20852033c52b06c2048c3c7830d049608bc147829500ce1f4a014cb1f0c6e034c83487cb0e8a17249a691fd06ca00a456d407f80fe46f2075c92523fa24da068c879002103361c58b068117034c3268157011603344e18b4d0aca006c82884e2819b4c2c069408b81a6055c045864d109208ac0fc84e4816b006c0f2408b81a6089485d8223043a082483487cb0e8a03ac04581c109d62c1c12c815701a202d406640d185f241a40ab864d09c613940c484a10a5e39fc008408b83760374068822502ae42ec111821d011606e4272808913760d3443b8b4c8377055c112821d037602d605a88bc8377089485d80eb0412091c04540cd8ebe0332045c225038204cc10490bb01d606ec83487cb0e8a055c0458b1505f24ba409186830022090c9d841c1841241a43e487970b92079c29781570c9a420c6da8010837741a43e487970b922d840f3852f160e06ec8418dcd182e0042075c2252176082433e835f0036070483487cb0e8a097407585c90116079c2978ce50a66004212ec98d04b337341c6408b81162c52123c64f16ca18e46e885c919be0d943518dcd09d60c5c56a4245825e375a120c5c9086508be1ae93530861089e1ae82f904a20a540ed937e827714a409d412b8256004210fcd3309f635fa0efc32d083e0222009d1bd2396092c00940038006077a085c0030215086e00185c480d7000c03540438006010a10cc00309b5085e001831e842b000c42d42118006161a102c003099507d6001882683db000c3db41cb80060b520e1c0030ab906b60019464832f000c82a4191800650da0c0c0030f0d05fe00193ce82f3000c2834175800647ba09ac00319c104b60018240824f000c8f841258006091208fc00321090466001867e821f000c31640ef8006189c1dc40eb89d626ea066c68f0d4502de27686a70bc9026e28e80108133120c0d6404b800618b4842850f0606046436340478b7e0222008c011136e2ddc08b8b44804b17440174011804a26cc0088025008e0a5c34582f712fe263c3d989b4808f012c4dc402580960044012868b16fd00960018011004a1e246704025809600440128b13153e0a5c52a8b0d05ee043c5874025804a012c5bf402596ee004417b8297004a011c536402580220114012404b96ee256c0258b590b9204cc008933902ea13b412580890136020419386270c3602562bf94408097012c04a83cd012a026c1288011114a049a04ad3671345012e6c78094804b006c414401196222dcc01288f7042600444f38d7d06d21cec823804b144e06ec2fc872e8097009400889e716e6288c1b488f704260014044848107ce25c42748a0f079a2862012c01116e6256c109804b01322b3c012933b1486363c55d409986d20a64a0f8099016e06ec4dc80cd168d02de2e48b7e813341a45bc404b84262b3417983690406507c38d8123025e092c0258b4124b22d52025d45116ae02645a1401196e6256c008804b02662c44178863f04260dac96a93511b5e0614156871b024a1cfc3a0873b0a6e092c392904720ce4c242f485fb032e038413c80ef011e02dc1ae82bb057a0a4c17540b7936651444da401180222a12025c01101a62dfa012c36b04260092008c95b16222dcc0758b77136e00441b28b7f00060be404b8295240e4bc4405835d0cd6191c0258333016e51444038f7d023e15e2008c0031016084c17c866b030a2dfc5bd81910b9e0042075c1331b1e05e202bc00300ad0336091812f00ba2d6a04aca830b92288c1788181183605fc125812324b2026a023cab5056e2d0a001c047195a07d410a8003008e05b45f6407587fe0222001c0cd008e19ec3188075012a095c344801f05720d2488f81cb0b32000c317863319522e846328699038632cc2ef83e901d6327465088db199a32940538ccb028647345f686b527bd03ae2cc80471942116c64140cd8006011c0668239222232240308ca917422f5464e84030609033603a8095808e08445d04075808e18c431780750bb22e2c65940758432166400180470cf632cc6548ba10b5203ac6508cb707ee04b404a8bd5026a0ad4a278c95063a0c8464c8c01059607b40668075042e327209ac0470006166410c8ba1196632842d48cb7195202545ea812d18a23ed409a8c9d11b632946658bbb0eaa31fc8bb82d8826b03ac6414095808e32a4075812d18a200fc1fb809505421aea096c0470c620814697812d193a00e409a8bd48433011c5d080031952103c04485bb0842011c1028218842f236c652420580c234ba001c21700060814023821984fe314210bc0471741) (q (ReplayFast.packedGroup 6 0x34606e812701cd02be00c8d8f015e1a2c516852f132248ac4c140af895a048c6c7801919ba26444dd88e7130606346d7817d0a5e14cc06840918122270c00cc64502be0bdc2e7857d0cda19dc05780190b2618143f6415f895a33749b38645032a3134825946f077a04e4271816123b21ef433686770b1e06640ca8d8f189a12b4825864509c605848ec87bd0cda06442c7815f05ca48620cac4ad19ba4d9c32286750cde19f43d1819507a20ef42c791ad02a606644d3419b8a2a344c05483b083331fdc10d8036832b19d43228bbf26ce12b46c7906f02c21384935852f0b2a092c0998a7327262bea0c4c477011d021e04387cc830f178c4b441859b46175c69c414d829a3c8479480eb1a7d05360c2813d029a350a0c2cd3d01de3c920bfcb9d029a2e8a0acd3bd106e12720a7c5c115210166326805880ef0fa403b408987d602220a6c3f50111052e1f98088827f0fc4044413d87ee022209dc3fb01110486201808881df103c04440eb87fa0222072c4070111034e1fc8088819f100404440cd8812022205fc481011102ee1f68088816f101404440a9881a0222050c411011102662748088812b172c044408f89f2152a045c4f921c1021627c81a68023143400840818a0a004203fc51f002101ae28d801080d312d400840678a5607ea02ec0e5033100e601c820c80932f242a540438cd601aa01cc2db008500968ea82aa800f0d2488f8211023e0c0a001c14b010a000c00880b7004a01fc03480670d1a1474003813506d20202012c06700fe000c0088519004a025401c808105f201a400383652416025c0ce82930a6a1ce42bb83cf0cc5001e05480b7011642a43bc8133019a4cbc18683a9049649749148006807304cc05b83690176000c00880a91a220912012c0390151000e03484f9000602fc04c80a9016e025404280670176084c159839101021cec3a190470f2e48b49b18007004a4ada001c0850152000c01cc0a1016e0dac033808b017642a43f34003819e0204054807f00d2019c099852309f202dc04a805d000600e4905837b06fa14d404590a90ef20c34997824b0752012492e844f000e1c1c9a581848117433405b40398176148c25184f9016e05f497880d309fe14bc07590cc8007017405d835d0cd6148c02b82f9094613e405b808b012a0d941b7836d012e0d54149829502fa4bc432680d3198e13fc21384630a5e03ac3788c3d19b6083c047814f08a6114442680030072056439b819b008103ae8548779061a4cbc12583a920f21652069c4f90f1a1e4485487790dea0c349978cdb04960ea404780492641033e06780bb016e0da403f804d0265033e05480b706d2061c1228132800f001c5c740cd800e122205fc00725a102ee003896a816f001c59240a9800e2db2050c007152d02660038b86812b001c470408b800e2372042c007138d02060038ae080ff001c5a8405d800e045c091805d091101a60038b8c80cf001c09f404987760122031c5e31711016633582f9021d014641680cc805747545d8808480534cf48de805080274cf48de8976800f00a4003801302660164069802b126e2c6499d8d8f160d01660998029000e034c83487cb0e8a004c1c58365005601644b0829903fa2b5202cc00701a641a43e587450722004c014802b07160d9410981fd01d500ae327868d20d21efc823813d022e00445a5853328fa18dc97c87270bc22d3c3d780888053001c00989a70266264c01481ef00564bcc4e280591312074c2e482e280b341a43df9047214900ae01489af0c9e04cc00381ef25d204a4098899301a641a43e58745137a00ac40d89a70f821ddc00985c901120164125931707520bec0f584c30cd2128440385dd03ba0a2427940598b9226f423e86370eee433c183860b05ea130c25483ab06da0dbc0d18069050100a64d393670025009e065866b0361002e2058088800f002c4d3800b0026001c291802700520f041a58da122e2016405480c9018e124a014c00b004e439400380890a46004c014801101a617248ab87c10eee4d9c4d589af0bca0ea40ab932108ae14b40b9402780520044069800b0b92004c32785170c9a009c0449317075202dc4d740278a46020424683150c4e0252005c00b0026001c2e491570f961d143e091f3219e04cc075802700c601fc3f98b0680c7004c55c93671585009e00585c922ae1f2c3a28007002603ac09980d30f82433c31b80a1025e507404480bf18f62ae455392f304960bbc00d81db00c5002e00980d305f20d7405d814d044e194c0058027160d002e009800701a602ec17c835d0b92002c3358133044e194c4058063126e46040508433011214bc1ea80ef1a1d018e0698027868612a2005c0d3101617248ab87c1219e018c125800b0112033c59f80bf10ca04ca005c06304a6034c05d8227101604cc2e4894b0142161459f40078026019c04583610c0a001c04480d300c6094c1288361049614940d585c922ae1f2c3a287c723c21f043c58777219e153400580bf02462bec09d84a907220db43418b3f050a0dbc1048027002213b429c8cd8800f022c00980d300ce018c2e4809906c2181412982510c9a199c0038fff0b1e162c1d3872910d90266045801301a6019c03185c906c2181412982510cce001c2c7858b013221b41d384b70add02660bf866d0741) (ReplayFast.packedGroup 6 0x19dc33e803d18e237840674087806a007c01680310b0601cc06593bd1a12043c287811f024a024403280c9010e09b421889c2810f00d403980cb277a3424092809100ca047c4e180cb018e03240438c4a812300b4018801f00e6032c06481490cda024409685f30b61024606580c9012217cc06b409180e600b4018801f0b06024411f85b4812301cc0168031003e160c2da80cb018e01cc0a480e900d2023c00c867701da03cc33a80c9006a007c21692950d4210c40108277012103be9de884903be03ac07b837502c203ba079c0c7021903b60288073005a00c400f858301ba05240748677018e01a404580ed020603dc06081d281db031c018808b00e60524074867700e6032c06380c9006200b400f85f303a616c406b808705ce36ca06ec62b029219dc33a866d03aa075c07b809d040a077a066c0df013220b205bc2572431014605b810101f203cc08380190cea077c35085b7273610b40288450816f08a405b810101f2077c00c86a10b1e01dc424815701f203fc064827502ca486205ac0b5019a36340a58d9e819b02a409e902a816f040407c80a183be0194046c0190d4102160998b61010a218c4724085921a04bc037405183be0e74030808d0b1e1634066801900ee04fc08590c5029215044368677023e08ec11c82e500d238d4272802101ba054442185ef070e058408d808503360dd44354009801217bc1c380ed130e01440508d7680a3409c09d8d9a803b0064095401581a6054400c80d3016e05b40ef80d3002a02dc0b681691852030c5d1805110020f4c350801d03da0c0c0ba82b080a305a405b801501a605b45d18161020e030c2c481130752062c9b9813709c6073425080691ba6109c272852f09fa1e343c887790e8a5024028418b8316506a0b4c015016e034c08a809501a605b46cd90370276409a00ac0b701a605b400a8d5b084a0054217803f20be36740028062800705a400141b9a746000a0c5c18b000506d617b800281bf037c00141b190e2000a0d7c721000506b60e38002834f098c00141a58582000a0d1c79f00050676a1e8002833351440014195a006000a0c9d39700050636971800283033df4001417da3b2000a0b7d1a5000505ae5dc800282a30cec00141498cc2000a08ac65f000503a634580028187197400140978cb6000a049c65900050206323800280ef191400140738c86000a032c5cf000500fe2e98002807719940014015802a01cc2124015800602dc06981490676000c2e985d501a6197c32e801502c205ac0b78e8b1e0203a40f0803b035a00640a8803f00ee1ab435791430d72030c00180d30cbe00540328cc5039a073c08c40659b5237c201dcf5d05ca03a408a8065055e37c400c803b115e01dc0d58c4080cb3d7417280e9085e47fc00a806502a200fc03b86ad0d5e1ac438686b901023d4c04b82310f720cfc0d2905f058a3e12040c2a5054637c408c8093035606bc76694630101025e7bb862b1ea6025c1188f0d04be3b34284926f20be40cc7c0416f8006174c2ea80d30cba0054032928d29022f140c8820d04ea3cec74c94851f860afc01f827300ee1ab40c98cc108d63edc71a8fbe82a33cbc9468f3a8293052400185d30baa054414889d6829309e424780030b7618042e985d500c5041e3d180028187041c0a440b79c96000c03580b70ba617548f180631ce902de0018e731c9610bc8ff806b01a60cec0be80b71ce2008c5f8864521d2023c03481f51c8a09f413d8d251c7e030c88f8180816f14bc739806b1c9605f405b816f1c6e1544737416f9c96034c832816f059e349413e8e44816f000c87485c11702215c21282d30d8501ae0358e731cde399c09d8d25016e318c72541858b1e301a0bfc00318c2032402a822104ea173c35040b79cca39bc05d8e6680d702dc2dd8e4b104201aa05bce65016e39ba002c005000505f60018005037e01aa0bcc00312ca51444b44171a772000a095cb670006054458381330256057e05c8a6b022e25f20a8c0030676034a0a0d0e9000504fe3de800281a7000c3de800301a6175462b85ed00c63fa209cc1db023900ae015825681a73f747f280d3027635a405d8fe71fb2318c7cd40b996ce02e453e813300062c1c095d371180a092ca2892de8173000c002833b02ae21c412680b90cad049e14b8002824704ac0014121a546000a077c8450a2604fc68940cfa6fa1252066c17f10e502460488121019e03bc06681231a6903be80984fb1dd9033e07780cf043d048609080ef019e3612090cd99019a4062048c185094a048404840eb81d6049c6b980e51fed049e05d813f1af103ae7f98d7102763fba073c10d21b9034600181c502ea125205ad025206a04ec6cc40b39ad63f6c09f8fde81631a2411b8784815f476c1b58bfe80db01b42898d13016604fc42240919dea40ec27d903080d7349473980eb1ccd006600c800280b70e0c058404380620bfc84a8239107a518a00cc0430032412c337867d0cea08ca024c1f9011d010e021868b0a4206d2021c0af003604e40a084ad19ba024400c86451b1e039c05a9303117a05840aa91d90cda19d40d680d1189a010c024854107ae016a021c583003619142568c73008605e40a8882e8093023c03580488247364c27d8d9881db3ff4076898681cf024400c86450bb605c433086750f35)))) (q (q (ReplayFast.packedGroup 6 0x2f402a80091092054c2a08451134d010e09f8019004e061490c402782fa0484028820b01a6009c217804280a301248f180590bc63fac0008265034a04fc02e805114b101760008265034a048403b922906ca0da402e8a8925262b5202ec5e30b760174916805f8a5e14cc034818c80bb1f6c3ef86a50e8a06f43004059834a012458e80511522018c9b84051865e490488a404b829602ec09d80d31f2e416c6a94049807e05aa021c0fb1762475441c403d80ee212483684e4807702fc0564035817e2c5a018c07709c613940248068805b00b46b380e51fad00b605d813b1ac9009e00b8d6b027a3f7a006cf9d01a602a46a9400b80f6077a004c00902a206bc040809c8013002407d80fd00a20034784802d001203f400c800b0096003403580c9018e01440788027007603ec02c402d801203f400680f100a2379400580190096031c0648027007601b2006c0c9018e014400480f101fa009c0058019009600ec0188035003e00b4287808b007a010c006806f029615546e4813316c207846169212807700d400f802d0a1e01dc0b3803b0cee046c0738125070d012e01880c700a2002407e8035003e00b4287808b02864ef40a3403d808600c40638051001203f40058035003e00b4287808b003202140378555029601d401e80f100ba0e7c9cd858f0ad601940bf8177049204549b9804b1c3a3a240d994528097078402f8bd70096330c713405d9d56398c0f0805c8087021400480fd010e4ef40214087810a01bc01880c700a2002407e800b006a007c016850f011600f400c80f101f603241cf858f0ad605fc124829503a6050c7268fa51bf63a6c0d98ce719862f7476c406f801203ec028806f1e150216028800901f60214037800901f601447854085801203ec0788031018e014407e800b006a007c016850f01160d940a38019028600f40438faf011203847d5817f0109021e0a58555010d022e0ca867d28f64372043c3650062007c0a3814303c6021c72481e300ba37da043cdc91aae3872042ce9b1ebe0c440428e11191a39a2042c45b033d01be0a58f0680db002407880fb01fa37e400480fd00d6002407d80fd00b32f5c74c404b809601640368f1502963c62036cbd71aae155475240599cba052c72b404b9c12052c706400b818e03241bf803d0032002407e8035001601941cf8aa50087010c7fb8ffd01123fca021c06d1fea02ec7f8400b8012012c0b3803d018600c400c816d0086031c064837f01e203f402880cb0bea21242ba819502e24e6ca3d800b06ea0164036806b1fea51ac7f8406d80ea052c7f74059830e401a025c17d0087002401e8115003203ec06380c906fe3e740668f94808312644d3403d827e00240b3810701d2025c4244021960e04bc49a4011817e192a005c5150a26052c1d840098032002c04385db006200b400f856b00821654004800b0082077c01e80d10022008401a801f005a002411c8031018e0d6ca3181228043049c9de4011819601040ef800b001200f406884950042033c03b8010804319f4021809a8023032c01a8021003e0024005804103be00f411c802d26f200ec008809106b500f6314801f005a00c42b580cb018e19d433b80e901261654067909526f2074c01e4041803e00b4018800b00b2002402880352736163c025849100da045402081d303d101b6018801f00124e6c025849102ea050c22381350016163c1d4802d0ad6016401a850f0196021c02880c902f605cc061815126f209d425084d90492021434884e71006213c09d80990aa24b7c6d2404b8016163c9cd83a900b200240438051019200c400f810508f6012c662844d032a07a40619379094205440b9827509b202140348533016901660058009020603d40ef80190d42163c172835d26ad005e054814b1acd002e005801700324e6a00bc1070062005c00f8009280a00b42b580c9000613cc01a850f0cee010c420806900b1005e046800a801300d4065801721d63424043800b00a2031c0648031005a007c00c8077028221242db86a10292086411b823b047a08e408f886d0be619dc034808b01ba050c00480f703720b94435806d06e90026172814d016a06e40048553107e21aa00bc017010201bc04ec157109101be093801781ae032c01a801703be03ac00f8031018e03241bf8d0900a200649cd804b04da07a40d08143022a046404d844d011e066c1ba8f1b12c1012e08b809d05ca041200bc0d7010e032c064801f005a00c42b58275006a031c1bf8d0900a2040c07b801900ee005c33a8677022a07a40eb808b00d2012c90c401780ee03ac24a80350196031c064837f1a120144018817d002e09b40d080ef088e046200bc031018e032c01a808700ee03ac424817d02c2006424a80f70206032413a837f1a12014411681d1032e022c034811f09ba461c0508fa5109e01bc1b381f1027604a409880171ae903ae00c80e900a203b406380c906fe12449cd883b01d503b62ba939b03bd035e04385da814320fc4168099100502460a893bc810f00b4018801f0b0601cc01a80870a62024408180d7040e043c050935c81af021c135801f006a00b429883368143032c8d4409181420242043c09100ca02340ef8087012201949de80eb154a4ef4315802d0062007c2c180cb018e032401a85732602513c1c3835b2906) (ReplayFast.packedGroup 6 0xb60048b1e804b099432080470049008e004801714b90026010802d002e008c0178117001216ec9558a72805f00242dd92ab1225008e00b8022805b04cc010801700460014014873d071e1ecc00f8a73151a080c02b8a4a8053006400f81ab017204bc867877723b60c248e5860b098a29cc04c8a4b00ae2a32012c5a50b4e181c26280bb098d008e00885bb25562a4a010c993002e1ecc4c2401f803e0042009c03f002304cc008824b002600240104013802e2a4c004c0130cd6050409980110052008c172802d00120d9401240098fda32c42be8073049621840c0804f039616c42f0800907164dd4170873c8013006400b8b070012295a016c029004604cc008824b180a264a011c01306ba008a014c1330022092c014802d180a01c4591402d805a00a400b922914b900a601785e30b8200a41b280130022005c018835d04a617b45398fcb01c6063c2ad40318032050400b815f00220b94018402f805200b600b8a9480530dac591801700224a2c2e085e30155004e09980110496004c0198021980a2c7a009c013005200bc09980110496005c08b8021005a0762019c013005e00a4099801714de29640268a4680270064017814102660044125801705ca095c65887ed00261c5c016904700e615f40278255046e16c42f086850c7e25f4018c009130100be00c81410022005c41f882d005e0b94004402f802e2a940148117107500a600c81410266004412580170052433c39e802f107e0dd41c791c4805f006400b8011049604cc014802d0282433c39e8717208e0e0401786850bf217ec7d3838b2002082c42892f3163d00be31f838b14b900b638b90472576005c0998011049600b4342863f1492132452d402da19e1cf41c59180804b15f40da867710c2013c876835280471814017400990c21fb46588257002e01dc08380050cda002404c815d039606049454021802e068a008c0210062008c00880330042005c016814f0c7e0bc45ff8307071609ec4d640238022008404a81930bf24dc40124011807249b401c8073033a00840118017002100e60198017007229640388b1c807300cc0108017012a17045e1804114b500ce0108033007200c42e08b1c807300840198023002e01cc0ce926d002302540c98011132100ce1b58021002e025401981490326186c2c9814e8067008404a836b002e0094002814e804b03a401080950046005c9368025002300440c1807908464cb42fb83c310a1009600b8982804305040108033007200940cc811700820dac57d404180e22d3a012c02100720d840198017163e2e0c5a6836b245614ac05384ab0fba14bc0128cc303ad00e61728021002e074c1c089791f4d00ce00b8a93002e0084019811714e500ce00b81d314ba005c1c082e527c23e9a010c0210266005c5468039006624c201cc01916c204cc8ed8717219e411c39e803921262c5201cc1991632348c5c24021826600dc01c812f00824b540108b1e8083008401ec017152500e60998037007200cc00b8021121d00e601b8021126500de00c80b880670dac0fb81788043041c3368077002e06642c980050c4e49ac04c819100423d2a018c005012900b6518922913f500ae03b9067184605148e94027817e2bda012c1c9200900060b780008043059c000401f822a000200bc1510001004633b944f01620b3c0d48430801f0064583400d93b204bc488400ba4560082004c29d0fda43946588053001200da003c5e31709000e8ff913e800305f433b8001000e000ca27800b023a06c4058842f13da0b9a005c2e5001600340258f98801b0b947ce400b834a270a001c007000205f433b866d00ee0934005800d0092085c31580031d4d00360068121001e034c0ab803c801f0b947ce814b1f310036005800102fa19dc09f800f007e0034361807d0049003e8cd8138801b05f433b8605000e0004006842f01aa07fa006c02b003205f40008677027e061409c81b107a6001c09082ab051e027c052822b03d1002e0ab8318800746dc16d8039064a1ed41c28069027242440019462800f001c0aa8077040215c2003c0c701b2000409f8121003209d413781b1007e007c350824f0015000600081550002036c003813f040205f433a8121051647fc0078f951f3a034c33b84e5018a00c49fa8f050aaa037a003c00123fe04fc0908007007e093c00640078002036c06c85f523fe001c7d181a500c5003e100815b10bd001e00091ff018e04841278f9d01a6005c8ea881300820a741554001801e0044003802700023e74090813f0092069420d80d300ee020c016855500d23c140b184e2805b048404185330bf63e7c0c48fa2800f00440d2802724320d240be8677005a181400390d702ae0de4298400782fa19dc30281a5009219d43368077008600cc88f80a71dd2030412d80a300c21a74149934724de001a021c1a502422e0c537805f24562be2019c1a5223e01240908019115e05ec2f38557045617d40808fa30bf6034a016c011034a009c05b401180860044015c02d01650046021802702fa19dc33a866d027e048403b801923aa0a2c06984990082181415580c1057200ac14e8053046a162c064829f038600cc0d6835103ae0d1463b8010808304840be813f0cea0a2c8ea8040808705f433b86750242006409f8077030a010c8ea828b1026)) (q (ReplayFast.packedGroup 4 0x440328001134a001e00c80070022019400089c4800f000c2918019008a006c00f4003802e006400880650002000c4c383810016001c54580bf0041001e00c801100ca00040038b228017002c003801900220194000800c8007006400880650002000c0058007001b008c04c8a8a800f04cc00c801100ca4dc41b5922b07161cfc39d8725208e00ac0348533000d002e00c801100ca00040078099162d000e00c801100ca04cc000800b00060444105824f092a05642f88fa51f921a047e2846f011e026c01289c4801700640088065000200d401d800b004e2d3a005c001026600dc005800d0bf606da005c5fb26e1000e0088065003a3ef400a82e523c6000c21791ff025e40e47fe80250d0240d4047807f00162442010cfa504163ff200cc02102662c7c4e18b4d005a019c56d400b8032002a00fc01f1a9d00b600f8174804f007c9b94025803e04d2011c01914f500864b2801901722c7c09980af0079002600b805a8003005c012802100460d84004859914b20994013866b00022a9408e8c6c804f007c0108023032e002457c8025802e00240108023022e294400c8117000a0d845838599061e099408e8109034e009c24a8f7f01322bda011c02d0042008c09980090032178c5838937000a0c3c09791db00521c743d3877b0049) (q (ReplayFast.packedGroup 1 0xe00c801100ca00045918017000600640088065026600040038009001a002c0d3894906d600a45fe400d800e005c00c801100ca0004538400b8032) (ReplayFast.packedGroup 0 0x8003000a004c5c44005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33690 : (runProg 6 (evenMask 217) (s33690,get4 s33690 0) p33690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h54 h56 h63 h64 h76 h84 h90 h96 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s33690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4114,Z7789,(R u1 Z3 1)⟩,⟨(R u71 Z748 71),(R (R Z5350 u90 90) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1830,(R Z6190 u24 24),Z1830,Z1830⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R Z6993 u28 28),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4428 u38 38) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z5481,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u56 Z2047 56),(R Z6452 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 Z3231 63),(R Z7191 u24 24),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4950 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R Z5610 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6680,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3498,Z7418,Z3498,Z3498⟩⟩,⟨⟨Z603,(R Z5215 u22 22),Z603,Z603⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5838 u50 50),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2542 121),Z6858,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3726,Z7624,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4256 u90 90),(R Z7821 u99 99),(R u65 Z23 65)⟩,⟨(R u76 Z791 76),(R Z5390 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1867 u99 99),(R Z6268 u99 99),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u121 Z2958 121),(R Z7058 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z290,(R (R Z4498 u53 53) u117 117),Z290,Z290⟩,⟨Z1103,(R Z5514 u96 96),Z1103,Z1103⟩,⟨Z2083,(R (R Z6506 u24 24) u99 99),Z2083,Z2083⟩,⟨Z3328,(R (R Z7253 u28 28) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z436,Z4972,Z436,Z436⟩,⟨Z1375,(R (R Z5641 u50 50) u96 96),Z1375,Z1375⟩,⟨(R u126 Z2386 126),Z6739,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3572,(R Z7469 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z646,(R Z5256 u22 22),Z646,Z646⟩,⟨(R u65 Z1695 65),(R Z5986 u24 24),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z6879 u108 108),Z2632,Z2632⟩,⟨Z3762,(R (R Z7695 u24 24) u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4319 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),Z5421,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,(R Z6324 u99 99),Z1951,Z1951⟩,⟨(R u57 Z3033 57),(R Z7096 u24 24),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4650 u50 50),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5546,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R (R Z6544 u28 28) u99 99),Z2151,Z2151⟩,⟨Z3382,(R Z7316 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z481 76),Z4997,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1461,(R (R Z5726 u38 38) u50 50),Z1461,Z1461⟩,⟨Z2429,(R Z6789 u108 108),Z2429,Z2429⟩,⟨Z3617,(R (R Z7527 u28 28) u108 108),Z3617,Z3617⟩⟩,⟨⟨Z681,(R (R Z5298 u22 22) u50 50),Z681,Z681⟩,⟨Z1750,Z6028,Z1750,Z1750⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6897 u108 108),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3859,(R Z7725 u24 24),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4364,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z5444,Z917,Z917⟩,⟨(R u7 Z1990 7),Z6400,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3118 u108 108),Z7143,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z334,(R (R Z4716 u53 53) u117 117),Z334,Z334⟩,⟨Z1177,(R (R Z5582 u53 53) u117 117),Z1177,Z1177⟩,⟨(R (R u107 Z2238 107) u108 108),Z6612,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3430,(R Z7360 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5038 u53 53) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1546 126),(R (R Z5770 u53 53) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2488,(R Z6838 u24 24),Z2488,Z2488⟩,⟨Z3661,(R Z7586 u24 24),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z710 7),(R Z5328 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z6092,Z1788,Z1788⟩,⟨Z2825,Z6938,Z2825,Z2825⟩,⟨Z3898,(R (R Z7752 u28 28) u99 99),Z3898,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4203 u22 22) u96 96),Z7794,(R u1 Z9 1)⟩,⟨Z758,(R Z5358 u90 90),Z758,Z758⟩,⟨Z1834,Z6212,Z1834,Z1834⟩,⟨(R u57 Z2946 57),(R Z7002 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4432 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1044 u22 22),(R Z5488 u50 50),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2058,(R Z6468 u99 99),Z2058,Z2058⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7220 u99 99),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4956,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5615 u96 96),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2334,(R Z6700 u108 108),Z2334,Z2334⟩,⟨Z3510,(R Z7439 u24 24),Z3510,Z3510⟩⟩,⟨⟨Z615,(R (R (R Z5231 u22 22) u53 53) u117 117),Z615,Z615⟩,⟨(R Z1605 u127 127),(R (R (R Z5853 u50 50) u53 53) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2589,(R Z6864 u99 99),Z2589,Z2589⟩,⟨Z3733,Z7632,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4274 u90 90),(R Z7826 u99 99),(R u65 Z27 65)⟩,⟨(R u76 Z802 76),(R (R Z5397 u50 50) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1893 u38 38),Z6284,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2962 121),Z7063,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z294,(R (R (R Z4539 u38 38) u53 53) u117 117),Z294,Z294⟩,⟨Z1108,(R Z5519 u96 96),Z1108,Z1108⟩,⟨(R u57 Z2100 57),(R Z6514 u24 24),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3339,Z7263,Z3339,Z3339⟩⟩,⟨⟨Z450,(R Z4979 u96 96),Z450,Z450⟩,⟨Z1384,(R (R (R Z5659 u38 38) u53 53) u117 117),Z1384,Z1384⟩,⟨(R u126 Z2393 126),Z6745,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3589,Z7481,Z3589,Z3589⟩⟩,⟨⟨Z651,(R Z5270 u22 22),Z651,Z651⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨Z2646,Z6885,Z2646,Z2646⟩,⟨Z3787,(R (R Z7705 u24 24) u99 99),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4328 u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,Z5426,Z859,Z859⟩,⟨Z1963,Z6342,Z1963,Z1963⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7121 u24 24) u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4660 u53 53) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z5560 u50 50),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6556 u28 28) u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3388,(R Z7325 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5007 u38 38),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5732 u38 38) u50 50),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2440 107),(R Z6807 u24 24),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3632,(R Z7557 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z689,(R Z5313 u90 90),Z689,Z689⟩,⟨Z1754,Z6040,Z1754,Z1754⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6910 u99 99),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3863,(R (R Z7729 u24 24) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4380 u38 38),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z5452,Z954,Z954⟩,⟨(R u7 Z1996 7),(R Z6410 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7154 u99 99) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5591 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2253,Z6622,Z2253,Z2253⟩,⟨Z3446,Z7367,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5047 u53 53) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u63 Z1557 63),(R Z5777 u50 50),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2500,(R Z6843 u28 28),Z2500,Z2500⟩,⟨Z3668,(R (R Z7590 u28 28) u99 99),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z719 7),(R Z5333 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z6112,Z1818,Z1818⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6948 u24 24),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨(R Z4060 u90 90),(R Z7762 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4231 u22 22) u50 50),(R Z7801 u99 99),(R u1 Z15 1)⟩,⟨Z773,(R (R Z5366 u38 38) u90 90),Z773,Z773⟩,⟨Z1838,Z6236,Z1838,Z1838⟩,⟨(R u121 Z2950 121),(R (R Z7018 u99 99) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4444 u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1050,(R Z5494 u50 50),Z1050,Z1050⟩,⟨Z2071,Z6484,Z2071,Z2071⟩,⟨Z3318,(R (R Z7238 u24 24) u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),Z4961,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R (R (R Z5628 u53 53) u96 96) u117 117),Z1358,Z1358⟩,⟨Z2344,Z6713,Z2344,Z2344⟩,⟨Z3521,(R (R Z7449 u28 28) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z626,(R (R (R Z5241 u22 22) u50 50) u96 96),Z626,Z626⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5956,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u118 118),(R Z6868 u99 99),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3741,(R Z7678 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4294 u90 90),Z7835,(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R (R Z5403 u50 50) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,Z6300,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7073,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4564,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1116,(R (R Z5528 u53 53) u117 117),Z1116,Z1116⟩,⟨(R u121 Z2117 121),(R Z6524 u24 24),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,Z7290,Z3353,Z3353⟩⟩,⟨⟨Z460,(R Z4984 u96 96),Z460,Z460⟩,⟨Z1389,Z5670,Z1389,Z1389⟩,⟨Z2403,Z6770,Z2403,Z2403⟩,⟨Z3596,(R Z7501 u24 24),Z3596,Z3596⟩⟩,⟨⟨Z657,(R Z5275 u22 22),Z657,Z657⟩,⟨(R Z1736 u50 50),(R Z6004 u99 99),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2661,Z6889,Z2661,Z2661⟩,⟨Z3827,(R (R Z7715 u24 24) u99 99),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4340,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,(R (R Z5432 u38 38) u96 96),Z897,Z897⟩,⟨(R Z1974 u118 118),(R Z6358 u24 24),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7128 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4686 u50 50),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z5566 u50 50),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u108 108),Z6572,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3413,Z7329,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z522 76),(R Z5015 u50 50),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1490,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1490,Z1490⟩,⟨Z2461,Z6817,Z2461,Z2461⟩,⟨Z3641,Z7572,Z3641,Z3641⟩⟩,⟨⟨Z699,(R Z5317 u90 90),Z699,Z699⟩,⟨Z1758,Z6052,Z1758,Z1758⟩,⟨Z2695,(R Z6922 u28 28),Z2695,Z2695⟩,⟨Z3875,(R (R Z7737 u28 28) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4392,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R Z5459 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),(R Z6424 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3199 126),Z7164,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4940 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5596 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2264 u12 12) u43 43),(R (R Z6640 u99 99) u108 108),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3454,(R Z7381 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5200 u22 22) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1564,Z5818,Z1564,Z1564⟩,⟨Z2504,Z6848,Z2504,Z2504⟩,⟨Z3692,(R Z7594 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5340 u90 90) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,Z6152,Z1822,Z1822⟩,⟨(R (R Z2874 u117 117) u120 120),Z6966,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4071 u96 96),Z7771,(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4239 u22 22) u53 53) u117 117),Z7809,(R u65 Z19 65)⟩,⟨(R Z780 u12 12),(R Z5374 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1860,(R Z6252 u24 24),Z1860,Z1860⟩,⟨(R u121 Z2954 121),(R Z7042 u24 24),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4456 u53 53) u96 96) u117 117),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1072 u117 117),(R Z5509 u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2079 u120 120),(R Z6498 u24 24),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3323,(R Z7243 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),Z4967,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,(R (R (R Z5634 u53 53) u96 96) u117 117),Z1367,Z1367⟩,⟨(R u126 Z2377 126),(R Z6727 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3564,(R Z7457 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z635,(R Z5251 u22 22),Z635,Z635⟩,⟨(R u1 Z1669 1),Z5968,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2613,Z6875,Z2613,Z2613⟩,⟨Z3756,(R (R (R Z7690 u24 24) u28 28) u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4300 u53 53) u90 90) u117 117),(R Z7845 u108 108),Z35⟩,⟨(R u65 Z843 65),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),(R Z6310 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3020 57),(R Z7078 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4624,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z5538 u38 38) u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6532 u24 24),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3373,(R Z7300 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z470 76),(R Z4989 u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1393,(R Z5696 u50 50),Z1393,Z1393⟩,⟨(R u63 Z2415 63),Z6777,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3613,(R Z7516 u24 24),Z3613,Z3613⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5290 u22 22),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1743,(R Z6016 u108 108),Z1743,Z1743⟩,⟨(R Z2665 u99 99),Z6893,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3835,(R (R Z7719 u24 24) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4346 u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z913 u84 84),(R (R Z5437 u50 50) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1981 7),Z6372,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3102,Z7139,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z330 71),Z4702,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5572 u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2228 107),(R Z6588 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3424,(R (R Z7349 u24 24) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u107 Z535 107),Z5031,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1498,(R (R Z5764 u53 53) u117 117),Z1498,Z1498⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6832 u24 24) u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3647,(R Z7579 u24 24),Z3647,Z3647⟩⟩,⟨⟨Z703,(R Z5322 u90 90),Z703,Z703⟩,⟨Z1762,(R Z6062 u28 28),Z1762,Z1762⟩,⟨(R (R Z2714 u84 84) u120 120),Z6927,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3883,(R Z7743 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4414,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u20 Z973 20),(R Z5467 u50 50),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2024 u99 99),Z6440,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3205 126),(R Z7168 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4945 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5602 u38 38) u50 50) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,Z6656,Z2295,Z2295⟩,⟨Z3470,(R Z7394 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5209 u22 22) u96 96),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1574,(R Z5826 u50 50),Z1574,Z1574⟩,⟨(R u57 Z2521 57),(R Z6852 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3710,Z7602,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5345 u90 90) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1826,Z6178,Z1826,Z1826⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z6987 u24 24),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,⟨Z4092,(R Z7779 u99 99),Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4116,(R Z7791 u108 108),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R Z5353 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,(R Z6192 u24 24),Z1831,Z1831⟩,⟨(R u57 Z2940 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4429 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R Z5482 u50 50),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨(R u56 Z2049 56),(R Z6456 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7198 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4952,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1282 u90 90),(R (R Z5611 u50 50) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6684,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,(R Z7430 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z605,(R (R Z5216 u22 22) u50 50),Z605,Z605⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R (R Z5839 u50 50) u53 53) u117 117),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6859 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3727,Z7625,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4260 u90 90),(R (R Z7823 u99 99) u108 108),(R u65 Z24 65)⟩,⟨(R u76 Z795 76),(R (R Z5391 u50 50) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6272,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u121 Z2959 121),Z7059,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z291,Z4506,Z291,Z291⟩,⟨Z1104,(R (R Z5515 u50 50) u96 96),Z1104,Z1104⟩,⟨(R u57 Z2089 57),(R (R Z6508 u24 24) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3333,(R Z7255 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z440,(R Z4973 u50 50),Z440,Z440⟩,⟨Z1376,(R (R (R Z5643 u53 53) u96 96) u117 117),Z1376,Z1376⟩,⟨(R u126 Z2388 126),(R Z6741 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3574,(R (R Z7470 u99 99) u108 108),Z3574,Z3574⟩⟩,⟨⟨Z647,(R (R Z5260 u22 22) u38 38),Z647,Z647⟩,⟨(R u65 Z1703 65),(R Z5988 u24 24),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6881,Z2634,Z2634⟩,⟨Z3763,(R (R Z7696 u24 24) u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4320 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z5423,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1954,Z6328,Z1954,Z1954⟩,⟨(R u121 Z3046 121),(R Z7097 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4651 u50 50),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R Z5547 u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6548 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3384,Z7320,Z3384,Z3384⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4998 u53 53) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5727 u38 38),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2432 107),Z6791,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3618,(R Z7529 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z683,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z683,Z683⟩,⟨Z1751,Z6030,Z1751,Z1751⟩,⟨Z2674,Z6898,Z2674,Z2674⟩,⟨Z3860,(R Z7726 u24 24),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z87,(R Z4370 u96 96),Z87,Z87⟩,⟨(R u20 Z924 20),Z5447,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1992 7),Z6404,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3119,(R Z7145 u99 99),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z335 7),(R Z4929 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5587 u38 38) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z6614 u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3441,Z7364,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z577 76),(R Z5042 u50 50),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5772,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2489,(R Z6839 u28 28),Z2489,Z2489⟩,⟨Z3663,(R Z7587 u24 24),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5329 u38 38) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1789 u43 43),Z6094,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6939 u99 99),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨(R Z3922 u96 96),(R (R Z7753 u28 28) u99 99),(R Z3922 u96 96),(R Z3922 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4224 u22 22),Z7795,(R u1 Z12 1)⟩,⟨Z761,(R (R (R Z5359 u53 53) u90 90) u117 117),Z761,Z761⟩,⟨Z1835,Z6216,Z1835,Z1835⟩,⟨(R u57 Z2947 57),Z7003,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4440 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5489,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2061,Z6472,Z2061,Z2061⟩,⟨(R u126 Z3302 126),Z7222,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4958,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5625 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,Z6708,Z2336,Z2336⟩,⟨Z3512,(R (R Z7440 u24 24) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z620,(R (R Z5235 u22 22) u96 96),Z620,Z620⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5855 u50 50),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2590,(R (R Z6865 u99 99) u108 108),Z2590,Z2590⟩,⟨Z3735,(R (R Z7639 u24 24) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4284 u90 90),(R (R Z7827 u99 99) u108 108),(R u65 Z28 65)⟩,⟨(R Z808 u96 96),(R Z5398 u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6292,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2963 121),(R Z7064 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z295,(R Z4546 u38 38),Z295,Z295⟩,⟨Z1110,Z5522,Z1110,Z1110⟩,⟨(R u57 Z2102 57),(R Z6516 u24 24),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3341,(R Z7265 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z457,(R (R Z4980 u38 38) u96 96),Z457,Z457⟩,⟨Z1385,Z5664,Z1385,Z1385⟩,⟨(R u126 Z2394 126),(R Z6760 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3591,(R Z7490 u24 24),Z3591,Z3591⟩⟩,⟨⟨Z652,(R (R Z5271 u22 22) u50 50),Z652,Z652⟩,⟨Z1714,Z5998,Z1714,Z1714⟩,⟨Z2652,Z6886,Z2652,Z2652⟩,⟨Z3789,(R (R Z7708 u24 24) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4330,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R (R Z5427 u53 53) u117 117),Z864,Z864⟩,⟨Z1965,Z6348,Z1965,Z1965⟩,⟨(R u121 Z3059 121),(R Z7123 u24 24),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4666,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5561,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,(R Z6560 u28 28),Z2171,Z2171⟩,⟨Z3390,Z7326,Z3390,Z3390⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R (R Z5008 u38 38) u53 53) u117 117),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1475,(R (R (R Z5734 u38 38) u53 53) u117 117),Z1475,Z1475⟩,⟨(R Z2451 u127 127),(R Z6808 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3633,(R Z7562 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z692,(R (R Z5314 u90 90) u96 96),Z692,Z692⟩,⟨Z1755,Z6044,Z1755,Z1755⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6913 u108 108),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3864,(R Z7732 u24 24),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4382,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z5454 u38 38),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z6412 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7155 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4937 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5592 u50 50) u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2254,Z6628,Z2254,Z2254⟩,⟨Z3449,Z7368,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5052 u53 53) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u63 Z1560 63),(R (R Z5779 u53 53) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2501 u108 108),(R (R Z6844 u28 28) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3670,(R Z7591 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5334 u50 50) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,Z6124,Z1819,Z1819⟩,⟨(R u63 Z2842 63),(R Z6955 u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4062,(R (R Z7765 u28 28) u108 108),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4236 u22 22),Z7803,(R u1 Z16 1)⟩,⟨Z774,(R (R (R Z5367 u38 38) u50 50) u90 90),Z774,Z774⟩,⟨Z1844,Z6240,Z1844,Z1844⟩,⟨(R u121 Z2951 121),(R Z7020 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4446 u50 50) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1051,(R (R (R Z5495 u50 50) u53 53) u117 117),Z1051,Z1051⟩,⟨Z2074,Z6492,Z2074,Z2074⟩,⟨Z3319,(R Z7239 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4962 u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5630 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2345,Z6715,Z2345,Z2345⟩,⟨Z3522,(R Z7451 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z628,(R (R (R (R Z5243 u22 22) u53 53) u96 96) u117 117),Z628,Z628⟩,⟨Z1659,Z5958,Z1659,Z1659⟩,⟨(R Z2608 u118 118),Z6869,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3752,(R Z7683 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4297 u53 53) u90 90) u117 117),Z7836,(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,Z6304,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7074,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4575 u53 53) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1119,Z5530,Z1119,Z1119⟩,⟨(R u121 Z2119 121),(R Z6526 u24 24),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R Z7297 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4985 u50 50) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1390,Z5680,Z1390,Z1390⟩,⟨(R u63 Z2404 63),Z6771,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3609,(R (R Z7512 u24 24) u28 28),Z3609,Z3609⟩⟩,⟨⟨Z663,(R (R Z5286 u22 22) u50 50),Z663,Z663⟩,⟨(R (R Z1738 u38 38) u50 50),Z6008,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R Z2662 u99 99),(R Z6890 u24 24),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3828,(R (R Z7716 u24 24) u99 99),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R Z5433 u96 96),Z909,Z909⟩,⟨(R Z1975 u118 118),(R Z6360 u24 24),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7133 u28 28) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4688 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z5567,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2186 u108 108),(R Z6576 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3415,Z7334,Z3415,Z3415⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5016,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1495,Z5761,Z1495,Z1495⟩,⟨Z2463,(R (R Z6829 u24 24) u28 28),Z2463,Z2463⟩,⟨Z3642,Z7573,Z3642,Z3642⟩⟩,⟨⟨Z700,(R Z5319 u90 90),Z700,Z700⟩,⟨Z1759,Z6056,Z1759,Z1759⟩,⟨Z2700,Z6923,Z2700,Z2700⟩,⟨Z3880,(R Z7739 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4405 u53 53) u117 117),Z141,Z141⟩,⟨(R Z967 u84 84),(R (R (R Z5460 u38 38) u53 53) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),Z6428,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),Z7165,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4941 u38 38) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R (R Z5598 u38 38) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2265 u12 12) u43 43),(R Z6644 u99 99),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3456,(R Z7388 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5201 u22 22) u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u63 Z1566 63),(R (R Z5819 u53 53) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2505 u108 108),(R Z6849 u99 99),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3696,(R Z7595 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5341 u38 38) u90 90) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,Z6164,Z1823,Z1823⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6967 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z4072 u96 96),(R Z7772 u108 108),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4240 u22 22) u53 53) u117 117),(R Z7812 u108 108),(R u65 Z20 65)⟩,⟨(R Z781 u12 12),(R Z5375 u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1863,(R Z6254 u28 28),Z1863,Z1863⟩,⟨(R u121 Z2955 121),Z7044,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z287,(R Z4462 u96 96),Z287,Z287⟩,⟨(R Z1073 u117 117),(R (R Z5510 u38 38) u96 96),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2080 u120 120),(R Z6500 u24 24),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3325,(R (R Z7244 u24 24) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),(R Z4968 u38 38),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R Z5636 u96 96),Z1369,Z1369⟩,⟨(R u126 Z2380 126),Z6732,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,Z7458,Z3566,Z3566⟩⟩,⟨⟨Z637,(R (R Z5252 u22 22) u50 50),Z637,Z637⟩,⟨(R u1 Z1672 1),Z5976,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z6876,Z2619,Z2619⟩,⟨Z3757,(R (R Z7692 u24 24) u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4306 u90 90),Z7846,(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z5418 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),(R Z6312 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3022 57),(R Z7084 u24 24),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4635 u53 53) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1127 u118 118),Z5543,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),(R Z6534 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z7302,Z3375,Z3375⟩⟩,⟨⟨Z473,Z4992,Z473,Z473⟩,⟨(R u76 Z1430 76),(R (R Z5698 u53 53) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2417 63),(R Z6782 u24 24),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3614,(R Z7517 u24 24),Z3614,Z3614⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5292 u22 22) u50 50),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1744,Z6020,Z1744,Z1744⟩,⟨Z2666,(R Z6894 u99 99),Z2666,Z2666⟩,⟨Z3837,(R Z7721 u24 24),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5438 u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z6376 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3104,Z7140,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z331 71),Z4704,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5573 u50 50) u53 53) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2234 107),Z6592,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3425,(R Z7353 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z5032 u53 53) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1499,Z5766,Z1499,Z1499⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6834 u24 24),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3649,(R (R Z7581 u24 24) u99 99),Z3649,Z3649⟩⟩,⟨⟨Z704,(R (R (R Z5323 u53 53) u90 90) u117 117),Z704,Z704⟩,⟨Z1763,Z6068,Z1763,Z1763⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6928 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3884,(R (R Z7744 u28 28) u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4416,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z974 20),Z5468,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2030,Z6444,Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z7179,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4946 u50 50) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5604 u38 38) u53 53) u96 96) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z6660 u108 108),Z2310,Z2310⟩,⟨Z3471,(R Z7400 u24 24),Z3471,Z3471⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5210 u22 22),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1590,(R (R Z5828 u53 53) u117 117),Z1590,Z1590⟩,⟨(R u57 Z2522 57),Z6854,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3713,(R Z7613 u99 99),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5346 u50 50) u90 90) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,Z6180,Z1827,Z1827⟩,⟨(R u56 (R u54 Z2881 54) 56),(R (R Z6988 u24 24) u108 108),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,⟨Z4096,(R Z7780 u99 99),Z4096,Z4096⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4195 u22 22),(R Z7792 u108 108),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R Z5355 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1832,(R Z6196 u28 28),Z1832,Z1832⟩,⟨(R u57 Z2941 57),(R Z6999 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4430 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R (R Z5484 u53 53) u117 117),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R Z2052 u38 38),Z6460,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7204 u24 24),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z386,(R Z4953 u96 96),Z386,Z386⟩,⟨Z1296,(R Z5612 u96 96),Z1296,Z1296⟩,⟨Z2328,Z6688,Z2328,Z2328⟩,⟨Z3503,(R (R Z7434 u24 24) u28 28),Z3503,Z3503⟩⟩,⟨⟨Z606,(R (R (R Z5218 u22 22) u53 53) u117 117),Z606,Z606⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5843 u53 53) u117 117),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2548 121),Z6860,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3729,Z7626,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4263 u90 90) u96 96),(R Z7824 u99 99),(R u65 Z25 65)⟩,⟨(R u76 Z797 76),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6276,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2960 121),Z7060,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z292,(R Z4524 u38 38),Z292,Z292⟩,⟨Z1105,(R Z5516 u96 96),Z1105,Z1105⟩,⟨(R u57 Z2091 57),(R Z6510 u24 24),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3335,(R Z7261 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z446,(R (R Z4975 u53 53) u117 117),Z446,Z446⟩,⟨Z1378,(R (R (R Z5648 u53 53) u96 96) u117 117),Z1378,Z1378⟩,⟨(R u126 Z2390 126),Z6743,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3575,(R Z7472 u99 99),Z3575,Z3575⟩⟩,⟨⟨Z649,(R (R Z5263 u22 22) u38 38),Z649,Z649⟩,⟨(R u65 Z1704 65),(R Z5990 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z6882,Z2635,Z2635⟩,⟨Z3764,(R (R Z7701 u24 24) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),Z5424,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,Z6332,Z1957,Z1957⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7102,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4654,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z5549,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6550 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3385,(R Z7322 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z493,(R Z5005 u38 38),Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5728 u38 38) u53 53) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2434 107),(R Z6795 u24 24),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3619,(R Z7547 u99 99),Z3619,Z3619⟩⟩,⟨⟨Z684,(R (R (R Z5303 u22 22) u53 53) u117 117),Z684,Z684⟩,⟨Z1752,Z6032,Z1752,Z1752⟩,⟨(R u20 Z2675 20),Z6899,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3861,(R (R Z7727 u24 24) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4372 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z926 20),Z5449,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1993 7),(R Z6406 u24 24),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3120 u108 108),Z7147,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4930 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5588 u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z6616 u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3443,Z7365,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1553,(R Z5774 u50 50),Z1553,Z1553⟩,⟨Z2490,(R Z6840 u28 28),Z2490,Z2490⟩,⟨Z3665,(R Z7588 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z714 7),(R Z5330 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1790 u43 43),Z6100,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2831 56),Z6941,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R Z4055 u22 22),(R (R Z7759 u28 28) u108 108),(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4227 u22 22),(R Z7798 u99 99),(R u1 Z13 1)⟩,⟨Z768,(R Z5361 u90 90),Z768,Z768⟩,⟨Z1836,Z6224,Z1836,Z1836⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7005 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4441 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5490 u53 53) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2067,Z6476,Z2067,Z2067⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7227 u24 24),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4959,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5626 u50 50) u96 96),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z6710,Z2339,Z2339⟩,⟨Z3517,(R Z7442 u24 24),Z3517,Z3517⟩⟩,⟨⟨Z621,(R (R Z5237 u22 22) u96 96),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5858 u50 50) u53 53) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R Z6866 u99 99),Z2596,Z2596⟩,⟨Z3737,(R (R Z7648 u28 28) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4286 u90 90),(R (R Z7828 u99 99) u108 108),(R u65 Z29 65)⟩,⟨Z811,(R (R (R Z5399 u53 53) u90 90) u117 117),Z811,Z811⟩,⟨(R (R Z1895 u38 38) u53 53),Z6294,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2964 121),Z7066,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z296,(R Z4548 u38 38),Z296,Z296⟩,⟨Z1113,Z5524,Z1113,Z1113⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6518 u24 24) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3351,(R Z7283 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z458,(R Z4981 u96 96),Z458,Z458⟩,⟨Z1387,Z5665,Z1387,Z1387⟩,⟨Z2396,Z6764,Z2396,Z2396⟩,⟨Z3593,(R Z7491 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z653,(R Z5272 u22 22),Z653,Z653⟩,⟨(R Z1734 u38 38),Z6000,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2657,Z6887,Z2657,Z2657⟩,⟨Z3823,(R (R Z7713 u24 24) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4332,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z866 20),Z5429,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1968,Z6352,Z1968,Z1968⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7124 u24 24) u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R Z5562 u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,(R Z6562 u28 28),Z2180,Z2180⟩,⟨Z3395,Z7327,Z3395,Z3395⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5013,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1485,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z1485,Z1485⟩,⟨Z2454,(R Z6811 u99 99),Z2454,Z2454⟩,⟨Z3635,(R Z7568 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z695,(R Z5315 u90 90),Z695,Z695⟩,⟨Z1756,Z6046,Z1756,Z1756⟩,⟨(R u20 Z2686 20),Z6919,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3866,(R (R Z7734 u28 28) u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,(R Z5456 u38 38),Z961,Z961⟩,⟨(R u71 Z2007 71),Z6416,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3195 126),(R Z7156 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4938 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5593 u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2256,(R Z6632 u99 99),Z2256,Z2256⟩,⟨Z3451,Z7372,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5196 u22 22) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u63 Z1562 63),(R (R Z5784 u53 53) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2502 u108 108),(R Z6846 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3689,(R Z7592 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,(R Z6126 u24 24),Z1820,Z1820⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6960 u24 24),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4064,(R Z7768 u28 28),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4237 u22 22) u53 53) u117 117),Z7806,(R u1 Z17 1)⟩,⟨Z778,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),Z778,Z778⟩,⟨Z1856,Z6244,Z1856,Z1856⟩,⟨(R u121 Z2952 121),(R Z7027 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4450 u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1054,(R (R Z5499 u53 53) u117 117),Z1054,Z1054⟩,⟨(R Z2077 u120 120),(R (R Z6494 u24 24) u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3321,(R Z7240 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),Z4964,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R Z5632 u50 50) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2346,Z6716,Z2346,Z2346⟩,⟨Z3524,(R Z7454 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z631,(R (R Z5245 u22 22) u96 96),Z631,Z631⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u118 118),Z6872,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3753,(R (R Z7688 u24 24) u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4298 u53 53) u90 90) u117 117),(R Z7843 u108 108),(R u65 Z33 65)⟩,⟨(R u1 Z830 1),(R (R Z5406 u50 50) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1902,(R Z6306 u24 24),Z1902,Z1902⟩,⟨Z3018,(R Z7075 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),Z4582,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u118 118),(R Z5534 u38 38),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6528 u24 24),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3359,Z7298,Z3359,Z3359⟩⟩,⟨⟨(R Z462 u12 12),(R Z4986 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1391,Z5688,Z1391,Z1391⟩,⟨Z2405,Z6774,Z2405,Z2405⟩,⟨Z3610,(R Z7513 u24 24),Z3610,Z3610⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5287 u22 22),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1740,Z6012,Z1740,Z1740⟩,⟨(R Z2663 u99 99),(R Z6891 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3829,(R (R Z7717 u24 24) u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4343,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5435 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1976 u118 118),(R Z6362 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7137,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4695 u53 53) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R Z5568 u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,Z6580,Z2187,Z2187⟩,⟨Z3417,(R Z7339 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5029,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1496,(R Z5762 u50 50),Z1496,Z1496⟩,⟨Z2472,(R Z6830 u24 24),Z2472,Z2472⟩,⟨Z3644,Z7575,Z3644,Z3644⟩⟩,⟨⟨Z701,(R Z5320 u90 90),Z701,Z701⟩,⟨Z1760,(R Z6058 u24 24),Z1760,Z1760⟩,⟨Z2706,Z6924,Z2706,Z2706⟩,⟨Z3881,(R Z7740 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4407 u53 53) u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z968 u84 84),Z5465,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),Z6432,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),Z7166,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4942 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),(R (R Z5600 u38 38) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6648 u99 99),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3458,Z7390,Z3458,Z3458⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u63 Z1568 63),Z5821,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2506 u108 108),Z6850,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3707,(R Z7596 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5342 u90 90) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1824,Z6172,Z1824,Z1824⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6978 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4082,(R Z7777 u99 99),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4248 u22 22),(R Z7813 u108 108),(R u65 Z21 65)⟩,⟨(R u76 Z785 76),(R (R (R Z5378 u53 53) u90 90) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z6256 u28 28),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u121 Z2956 121),(R Z7046 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z288,(R Z4464 u96 96),Z288,Z288⟩,⟨(R Z1074 u117 117),(R Z5511 u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2081 u120 120),(R Z6502 u24 24),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3326,(R Z7246 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),Z4969,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R (R Z5638 u50 50) u96 96),Z1372,Z1372⟩,⟨(R u126 Z2382 126),Z6733,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3569,Z7459,Z3569,Z3569⟩⟩,⟨⟨Z641,(R Z5253 u22 22),Z641,Z641⟩,⟨(R u65 Z1692 65),Z5980,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6877,Z2620,Z2620⟩,⟨Z3759,(R (R (R Z7693 u24 24) u28 28) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4314,Z7848,(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z5419,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1922 u117 117),Z6316,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7086,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4636 u53 53) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1128 u118 118),Z5544,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2136,(R Z6538 u28 28),Z2136,Z2136⟩,⟨Z3376,(R Z7303 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z477 76),Z4994,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5703 u53 53) u117 117),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2423 u43 43),(R Z6786 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3615,(R (R Z7518 u24 24) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z679,(R (R (R Z5294 u22 22) u53 53) u117 117),Z679,Z679⟩,⟨Z1746,Z6022,Z1746,Z1746⟩,⟨(R u56 Z2671 56),Z6895,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3854,(R (R Z7723 u24 24) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4356 u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5439 u53 53) u96 96) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),Z6380,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3106,(R Z7141 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4713 u53 53) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5575 u50 50),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z6600,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3427,(R (R Z7355 u28 28) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z573 76),(R Z5036 u50 50),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1535 126),(R Z5768 u50 50),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6835 u24 24) u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3651,(R Z7583 u24 24),Z3651,Z3651⟩⟩,⟨⟨Z705,(R Z5325 u90 90),Z705,Z705⟩,⟨Z1764,(R Z6076 u99 99),Z1764,Z1764⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6936 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3885,(R (R Z7749 u28 28) u99 99),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z194,(R Z4422 u96 96),Z194,Z194⟩,⟨(R u20 Z980 20),(R (R Z5469 u53 53) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2035,Z6448,Z2035,Z2035⟩,⟨(R u126 Z3209 126),(R Z7184 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4947 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R (R Z5606 u38 38) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6664,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,(R Z7412 u24 24),Z3472,Z3472⟩⟩,⟨⟨Z599,(R Z5212 u22 22),Z599,Z599⟩,⟨Z1591,Z5830,Z1591,Z1591⟩,⟨(R u121 Z2535 121),(R Z6856 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3715,(R (R Z7614 u99 99) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5347 u90 90) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1828,Z6184,Z1828,Z1828⟩,⟨(R u56 Z2884 56),(R Z6990 u24 24),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R (R Z4107 u53 53) u117 117),(R Z7787 u108 108),(R (R Z4107 u53 53) u117 117),(R (R Z4107 u53 53) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4196 u22 22),(R Z7793 u108 108),(R u1 Z7 1)⟩,⟨Z754,(R Z5356 u90 90),Z754,Z754⟩,⟨Z1833,Z6200,Z1833,Z1833⟩,⟨(R u57 Z2945 57),(R Z7000 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4431 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z5486,Z1023,Z1023⟩,⟨Z2057,Z6464,Z2057,Z2057⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7217 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,Z4954,Z387,Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5613 u53 53) u96 96) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2332,(R Z6694 u108 108),Z2332,Z2332⟩,⟨Z3505,(R (R Z7437 u24 24) u99 99),Z3505,Z3505⟩⟩,⟨⟨Z609,(R (R Z5222 u22 22) u96 96),Z609,Z609⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5848 u53 53) u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2556 u117 117),Z6861,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3732,(R Z7628 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4264 u90 90) u96 96),(R Z7825 u99 99),(R u65 Z26 65)⟩,⟨Z799,(R Z5395 u90 90),Z799,Z799⟩,⟨Z1871,(R Z6280 u108 108),Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R Z7061 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z293,(R Z4527 u38 38),Z293,Z293⟩,⟨Z1107,(R (R (R Z5517 u53 53) u96 96) u117 117),Z1107,Z1107⟩,⟨(R u57 Z2093 57),(R Z6512 u24 24),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3337,Z7262,Z3337,Z3337⟩⟩,⟨⟨Z447,Z4977,Z447,Z447⟩,⟨Z1381,(R Z5658 u38 38),Z1381,Z1381⟩,⟨(R u126 Z2391 126),(R Z6744 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3579,(R Z7475 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z650,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z650,Z650⟩,⟨(R Z1706 u99 99),(R Z5992 u28 28),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2638,Z6884,Z2638,Z2638⟩,⟨Z3786,(R Z7703 u24 24),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4324,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z5425 u50 50),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1961,Z6340,Z1961,Z1961⟩,⟨(R u121 Z3048 121),Z7109,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4659 u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5559,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6552 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3386,Z7323,Z3386,Z3386⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5006 u38 38) u50 50),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5730 u38 38),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2438 107),(R Z6796 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3620,(R (R Z7548 u99 99) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z687,(R (R (R Z5308 u22 22) u53 53) u117 117),Z687,Z687⟩,⟨Z1753,Z6036,Z1753,Z1753⟩,⟨(R u56 Z2683 56),Z6900,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3862,(R (R Z7728 u24 24) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4376,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R Z5450 u53 53) u117 117),Z943,Z943⟩,⟨(R u7 Z1995 7),(R Z6408 u24 24),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3121 u108 108),(R Z7153 u99 99),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4931 u22 22) u50 50),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5590 u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6620,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3445,(R Z7366 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z580 76),(R Z5045 u50 50),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1554,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1554,Z1554⟩,⟨Z2495,(R (R Z6841 u28 28) u99 99),Z2495,Z2495⟩,⟨Z3666,(R Z7589 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z716 7),(R Z5332 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),Z6108,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2832 56),(R Z6942 u108 108),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R Z4056 u22 22),(R Z7761 u28 28),(R Z4056 u22 22),(R Z4056 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4228 u22 22),(R (R Z7799 u99 99) u108 108),(R u1 Z14 1)⟩,⟨Z772,(R (R Z5365 u38 38) u90 90),Z772,Z772⟩,⟨Z1837,Z6226,Z1837,Z1837⟩,⟨(R u121 Z2949 121),Z7007,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z247,(R Z4443 u96 96),Z247,Z247⟩,⟨(R Z1049 u53 53),Z5492,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2069,(R Z6480 u108 108),Z2069,Z2069⟩,⟨Z3317,(R Z7234 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),(R Z4960 u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R Z5627 u96 96),Z1341,Z1341⟩,⟨Z2342,Z6712,Z2342,Z2342⟩,⟨Z3519,(R Z7444 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z625,(R (R Z5239 u22 22) u96 96),Z625,Z625⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R Z5864 u53 53) u117 117),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2602,(R Z6867 u99 99),Z2602,Z2602⟩,⟨Z3739,(R Z7671 u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4290 u50 50) u90 90),(R Z7830 u99 99),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z5401 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1897 u53 53),Z6296,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4562,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1114,Z5525,Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R (R Z6520 u24 24) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,(R Z7289 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z459,(R Z4983 u96 96),Z459,Z459⟩,⟨Z1388,Z5667,Z1388,Z1388⟩,⟨Z2401,(R Z6769 u28 28),Z2401,Z2401⟩,⟨Z3595,Z7496,Z3595,Z3595⟩⟩,⟨⟨Z654,(R (R (R Z5273 u22 22) u53 53) u117 117),Z654,Z654⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z6002 u99 99),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2660 u99 99),Z6888,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3826,(R (R (R Z7714 u24 24) u99 99) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4337,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z878 20),(R Z5431 u96 96),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1971 u118 118),Z6356,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3071,(R Z7126 u24 24),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z5564,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2183 u108 108),(R Z6568 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3412,(R Z7328 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z519 u43 43),Z5014,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1487,(R (R (R Z5743 u38 38) u53 53) u117 117),Z1487,Z1487⟩,⟨Z2459,Z6813,Z2459,Z2459⟩,⟨Z3637,Z7569,Z3637,Z3637⟩⟩,⟨⟨Z696,(R (R Z5316 u38 38) u90 90),Z696,Z696⟩,⟨Z1757,Z6048,Z1757,Z1757⟩,⟨Z2694,Z6920,Z2694,Z2694⟩,⟨Z3868,(R Z7736 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4390,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5458 u38 38) u50 50),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2012 71),Z6420,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3198 126),(R Z7163 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z360 u24 24),(R (R Z4939 u90 90) u96 96),(R Z360 u24 24),(R Z360 u24 24)⟩,⟨Z1235,(R (R (R Z5594 u53 53) u96 96) u117 117),Z1235,Z1235⟩,⟨Z2259,(R Z6636 u99 99),Z2259,Z2259⟩,⟨Z3452,Z7375,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5198 u22 22) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u63 Z1563 63),(R Z5817 u50 50),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2503 u108 108),(R Z6847 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3691,(R (R Z7593 u28 28) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z723 7),(R Z5338 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z6136,Z1821,Z1821⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6961 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4065,(R Z7769 u99 99),Z4065,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4238 u22 22) u53 53) u117 117),(R Z7808 u108 108),(R u1 Z18 1)⟩,⟨(R Z779 u12 12),(R (R Z5371 u38 38) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1857,Z6248,Z1857,Z1857⟩,⟨(R u121 Z2953 121),(R Z7033 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4455 u53 53) u96 96) u117 117),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1060,(R (R Z5504 u53 53) u117 117),Z1060,Z1060⟩,⟨Z2078,(R (R Z6496 u24 24) u28 28),Z2078,Z2078⟩,⟨Z3322,(R (R Z7241 u24 24) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),(R Z4966 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5633 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2347,(R Z6720 u24 24),Z2347,Z2347⟩,⟨Z3563,Z7456,Z3563,Z3563⟩⟩,⟨⟨Z632,(R Z5248 u22 22),Z632,Z632⟩,⟨(R u1 Z1666 1),Z5966,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u118 118),(R Z6874 u108 108),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3754,(R (R Z7689 u24 24) u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4299 u53 53) u90 90) u117 117),(R Z7844 u108 108),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z6308 u24 24),Z1919,Z1919⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7077,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4623,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1125 u118 118),(R (R Z5536 u38 38) u50 50),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6530 u24 24),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3372,Z7299,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4987 u53 53) u96 96) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1392,(R (R (R Z5694 u50 50) u53 53) u117 117),Z1392,Z1392⟩,⟨(R u63 Z2409 63),(R Z6775 u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3611,(R (R Z7515 u24 24) u99 99),Z3611,Z3611⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5288 u22 22) u53 53) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1741,(R Z6014 u108 108),Z1741,Z1741⟩,⟨(R Z2664 u99 99),Z6892,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3830,(R Z7718 u24 24),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4344,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5436 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1977,Z6368,Z1977,Z1977⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7138 u99 99),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4696 u53 53) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5570,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2188 u108 108),Z6584,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3422,Z7341,Z3422,Z3422⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5030 u50 50),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1497,Z5763,Z1497,Z1497⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6831 u24 24),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3645,(R (R Z7578 u24 24) u28 28),Z3645,Z3645⟩⟩,⟨⟨Z702,(R (R Z5321 u50 50) u90 90),Z702,Z702⟩,⟨Z1761,(R Z6060 u24 24),Z1761,Z1761⟩,⟨(R Z2713 u120 120),(R Z6925 u99 99),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3882,(R (R Z7741 u28 28) u99 99),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4408 u53 53) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z969,Z5466,Z969,Z969⟩,⟨(R u71 Z2023 71),(R Z6436 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),(R Z7167 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4944 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R Z5601 u38 38) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6652 u99 99),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3469,(R Z7393 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5208 u22 22),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u63 Z1571 63),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2507,Z6851,Z2507,Z2507⟩,⟨Z3708,Z7600,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5344 u90 90) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,Z6176,Z1825,Z1825⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6985 u24 24) u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4084,(R (R Z7778 u99 99) u108 108),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4254 u90 90),Z7815,(R u65 Z22 65)⟩,⟨Z788,(R Z5380 u90 90),Z788,Z788⟩,⟨(R (R Z1866 u99 99) u108 108),Z6260,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u121 Z2957 121),(R Z7049 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z289,Z4486,Z289,Z289⟩,⟨(R Z1075 u117 117),(R Z5513 u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2082 u120 120),(R Z6504 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3327,(R Z7247 u24 24),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z431 65),Z4971,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,(R (R (R (R Z5639 u50 50) u53 53) u96 96) u117 117),Z1373,Z1373⟩,⟨(R u126 Z2384 126),(R Z6737 u24 24),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3570,(R Z7464 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z644,(R (R (R Z5254 u22 22) u53 53) u117 117),Z644,Z644⟩,⟨(R u65 Z1694 65),Z5984,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6878 u108 108),Z2623,Z2623⟩,⟨Z3760,(R (R Z7694 u24 24) u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4316,(R Z7851 u108 108),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z5420 u38 38),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u117 117),Z6320,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7090,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4644,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5545 u50 50),Z1129,Z1129⟩,⟨Z2140,(R (R Z6542 u28 28) u99 99),Z2140,Z2140⟩,⟨Z3380,(R Z7309 u24 24),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z479 76),Z4995,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1447,(R (R (R Z5713 u38 38) u53 53) u117 117),Z1447,Z1447⟩,⟨(R u107 Z2428 107),Z6788,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3616,(R Z7520 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z680,(R Z5296 u22 22),Z680,Z680⟩,⟨Z1749,Z6024,Z1749,Z1749⟩,⟨(R u56 Z2672 56),Z6896,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3858,(R Z7724 u24 24),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4362,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5441 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6392,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3115,Z7142,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4715 u53 53) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R Z5577 u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z6604 u99 99),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3428,(R (R Z7358 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z574 76),Z5037,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1536 126),Z5769,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2482,(R Z6837 u24 24),Z2482,Z2482⟩,⟨Z3656,(R (R Z7584 u24 24) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5327 u90 90) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1787 u43 43),Z6084,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6937,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3886,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4424 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z986 20),Z5471,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u56 Z2038 56),(R Z6450 u24 24),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7185,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R Z5609 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6672,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3475,(R Z7413 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z602,(R Z5214 u22 22),Z602,Z602⟩,⟨(R Z1600 u96 96),(R (R Z5833 u53 53) u117 117),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2541 121),Z6857,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3725,(R Z7623 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5348 u53 53) u90 90) u96 96) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,Z6188,Z1829,Z1829⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z6992 u28 28),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,⟨(R (R Z4108 u53 53) u117 117),Z7788,(R (R Z4108 u53 53) u117 117),(R (R Z4108 u53 53) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33690 ok33690)
