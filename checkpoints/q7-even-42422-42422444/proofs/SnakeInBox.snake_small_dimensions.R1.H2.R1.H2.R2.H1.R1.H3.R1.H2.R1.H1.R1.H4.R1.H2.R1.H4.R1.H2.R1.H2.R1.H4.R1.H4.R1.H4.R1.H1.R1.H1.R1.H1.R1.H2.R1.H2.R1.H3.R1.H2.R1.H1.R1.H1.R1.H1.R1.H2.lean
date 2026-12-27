import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102261695397899) (lf 936856480538820676) (lf 57349)) (node (lf 1351717) (lf 9150593961442522431532) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1103496267042521096) (lf 1679437) (lf 1679437)) (node (lf 1153058410315284712) (lf 6272640657369000624136) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 79791760605864921497911300) (lf 15033171979) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 909359) (lf 109963377180726) (lf 909359) (lf 909359)) (node (lf 14698569875) (lf 138004279771158) (lf 14698569875) (lf 14698569875)) (node (lf 3195163) (lf 6272640659568023879692) (lf 3195163) (lf 3195163))) (node (node (lf 14026940557) (lf 116558433779736) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 109964048269376) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 134701315194918) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 101165136805910) (lf 3490133) (lf 3490133))) (node (node (lf 101165338624136) (lf 116555346772008) (lf 101165338624136) (lf 101165338624136)) (node (lf 97926090784102505085681668) (lf 13691076684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080093896) (lf 134705745313866) (lf 136355080093896) (lf 136355080093896)) (node (lf 10200743947) (lf 1044942876695887908) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 1335429) (lf 12885426187) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1008908577555300404) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697804) (lf 1130496974353940492) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17249018081) (lf 855758701897170952) (lf 17249018081) (lf 17249018081))) (node (node (lf 1400971) (lf 10200875032) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 9150566945342316298294) (lf 1466419) (lf 1466419)) (node (lf 14899888278) (lf 134701180551200) (lf 14899888278) (lf 14899888278)) (node (lf 3195179) (lf 1044949472155140108) (lf 3195179) (lf 3195179))) (node (node (lf 14161240211) (lf 981879282806915112) (lf 14161240211) (lf 14161240211)) (node (lf 12953559213) (lf 8412724209487914467392) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 138004279935018) (lf 7181492323) (lf 7181492323)) (node (lf 3539301) (lf 909811792090497050) (lf 3539301) (lf 3539301))) (node (node (lf 8043618172539877081226) (lf 136347495776296) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8412670172896167502018) (lf 1117009263874359380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1958118) (lf 5460866824533992112136) (lf 1958118) (lf 1958118)) (node (lf 136348770959400) (lf 882796791127900198) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 2483101701) (lf 1026932871938015243) (lf 2483101701) (lf 2483101701)) (node (lf 1333088032240467976) (lf 1117004865827602484) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040730831) (lf 1130494775867523092) (lf 16040730831) (lf 16040730831)) (node (lf 3514795) (lf 127552476348424) (lf 3514795) (lf 3514795))) (node (node (lf 139275) (lf 7527091320773662916632) (lf 139275) (lf 139275)) (node (lf 1499191) (lf 8043645209526441345082) (lf 1499191) (lf 1499191)) (node (lf 12691792317210304249880) (lf 16846225440) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3359031) (lf 828753600833699860) (lf 3359031) (lf 3359031))) (node (node (lf 10256524826167014998022) (lf 954863182198259752) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105565935583414) (lf 8412697192288196706376) (lf 105565935583414) (lf 105565935583414)) (node (lf 125909316706469) (lf 138001460543550) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408249) (lf 91265370996768) (lf 3408249) (lf 3408249))) (node (node (lf 6375596059) (lf 7084387488397454164012) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 1117015860944126048) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007251) (lf 666607516339306504) (lf 2007251) (lf 2007251)) (node (lf 11543085067) (lf 7453367404769078444074) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 13221666949) (lf 1117009265149542484) (lf 13221666949) (lf 13221666949)) (node (lf 3020201997) (lf 16643981364) (lf 3020201997) (lf 3020201997)) (node (lf 1008921229322191048) (lf 1103472078725873686) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3244303) (lf 1044916486805815308) (lf 3244303) (lf 3244303))) (node (node (lf 1302663) (lf 7822320290746845429784) (lf 1302663) (lf 1302663)) (node (lf 105015642742935) (lf 9150539925943575281722) (lf 105015642742935) (lf 105015642742935)) (node (lf 745549) (lf 1103512761596231716) (lf 745549) (lf 745549)) (node (lf 3211591) (lf 999880487445659668) (lf 3211591) (lf 3211591))) (node (node (lf 18143619768329) (lf 105560230330408) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 954875278302806092) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 1103512763743715396) (lf 131407277777063) (lf 131407277777063)) (node (lf 774702701744422923) (lf 122052099637280) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 87046201075363972919787536) (lf 8265060173910305767468) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1663051) (lf 137997836353544) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 7453178234893030866952) (lf 2023543) (lf 2023543)) (node (lf 900819990360948790) (lf 114361558040656) (lf 900819990360948790) (lf 900819990360948790))))) (node (node (node (node (lf 548869) (lf 12483387450) (lf 114355115524166) (lf 548869)) (node (lf 55528894308389) (lf 125355869110316) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 1130525561388253192) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056411) (lf 7674593206973476683784) (lf 2056411) (lf 2056411))) (node (node (lf 684626317392527492) (lf 15301640203) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243495) (lf 918834386655871030) (lf 4228243495) (lf 4228243495)) (node (lf 5973385237) (lf 1130494776270176282) (lf 5973385237) (lf 5973385237)) (node (lf 3211553) (lf 7453250294686092181516) (lf 3211553) (lf 3211553))) (node (node (lf 1543675923) (lf 8412724187497681911832) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 918839884214009920) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288929) (lf 1130534359494672422) (lf 6510288929) (lf 6510288929)) (node (lf 3277145) (lf 882787995034877974) (lf 3277145) (lf 3277145))) (node (node (lf 50031738707987) (lf 1026940568519524392) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289283) (lf 8486484175180238897236) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545429098538) (lf 1130525566220091472) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 100059182333963) (lf 127554355396644) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 1335431) (lf 954873077803057163) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 1026926274868150324) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 137998105100300) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 882780299661443080) (lf 3162371) (lf 3162371))) (node (node (lf 9887797105876965343236) (lf 7822194189957278826520) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959873587) (lf 1008906379203444790) (lf 3959873587) (lf 3959873587)) (node (lf 135254830104726) (lf 138000118136864) (lf 135254830104726) (lf 135254830104726)) (node (lf 3391789) (lf 6051207677487115059220) (lf 3391789) (lf 3391789))) (node (node (lf 10182981044251920580612) (lf 94565113888808) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356244535) (lf 125357211287616) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 16443179078) (lf 15504007363) (lf 15504007363)) (node (lf 3359083) (lf 7453250302382673575962) (lf 3359083) (lf 3359083))) (node (node (lf 10335977612) (lf 918828887084269612) (lf 10335977612) (lf 10335977612)) (node (lf 8412670172895966150788) (lf 1008926170412744794) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040902862) (lf 6124949611188743929864) (lf 16040902862) (lf 16040902862)) (node (lf 94567328546860) (lf 999890383050162214) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 4630618117) (lf 1117004866834595916) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 14227767348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1130507970007253012) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 666609712812425228) (lf 3227913) (lf 3227913))) (node (node (lf 253963) (lf 819738702179123224) (lf 253963) (lf 253963)) (node (lf 11437512780695877238806) (lf 7822320309438543102010) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586587) (lf 1130496975964553252) (lf 6107586587) (lf 6107586587)) (node (lf 3440955) (lf 127555698065428) (lf 3440955) (lf 3440955))) (node (node (lf 100615582834835) (lf 918836583665713192) (lf 100615582834835) (lf 100615582834835)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229124) (lf 138001460691006) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506553) (lf 127554757672992) (lf 3506553) (lf 3506553))) (node (node (lf 10671579287) (lf 7822284272944942678060) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 15301689444) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023635) (lf 8191020976244990836744) (lf 2023635) (lf 2023635)) (node (lf 116557292929076) (lf 1044949474168406058) (lf 116557292929076) (lf 116557292929076)))) (node (node (node (lf 188423) (lf 1008926172627337306) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 8264979114614571089974) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322158224) (lf 1130496975025029142) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178773) (lf 6125012663782550487052) (lf 3178773) (lf 3178773))) (node (node (lf 1187857) (lf 9150485864056349065240) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 8412724206189379584058) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 134702523793446) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 101165136347158) (lf 3342663) (lf 3342663))) (node (node (lf 48930482233365) (lf 1026930672914726952) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161584323) (lf 8412697194487219961932) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365787996386) (lf 138002668585030) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 864774695634010123) (lf 747687702794911780) (lf 864774695634010123) (lf 864774695634010123))) (node (node (lf 2885984291) (lf 8043735273822407524396) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 1130494775062216712) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130791) (lf 882780298318970888) (lf 16712130791) (lf 16712130791)) (node (lf 981884783653765174) (lf 130857454469230) (lf 981884783653765174) (lf 981884783653765174))))) (node (node (node (node (lf 548875) (lf 918839886428602432) (lf 999910174259609674) (lf 548875)) (node (lf 125905692565667) (lf 918834384642424884) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323595) (lf 1130534357481406472) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056381) (lf 7453250292487068925960) (lf 2056381) (lf 2056381))) (node (node (lf 900803498022609030) (lf 136348502524010) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4362461225) (lf 8412670160794827784246) (lf 4362461225) (lf 4362461225)) (node (lf 117112149942421) (lf 1130511268944838682) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227941) (lf 127555697999884) (lf 3227941) (lf 3227941))) (node (node (lf 10134659219) (lf 125354526933016) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 8412670166292385923136) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668560) (lf 1130511270018580522) (lf 140752589668560) (lf 140752589668560)) (node (lf 3318163) (lf 82469278236694) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 1035951066443415592) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840344261) (lf 8412724220483030745172) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906480301) (lf 1130534362313244752) (lf 15906480301) (lf 15906480301)) (node (lf 109960491499560) (lf 882806693175001126) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 1597579) (lf 1035937874518523976) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 981894675969933364) (lf 126455045701766) (lf 126455045701766)) (node (lf 5302214727) (lf 1103512759985618956) (lf 5302214727) (lf 5302214727)) (node (lf 3227907) (lf 936823494653034504) (lf 3227907) (lf 3227907))) (node (node (lf 11611021453) (lf 94568200896536) (lf 11611021453) (lf 11611021453)) (node (lf 12550824099) (lf 1026920777712959542) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 138001863180320) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244337) (lf 7453178241490100633620) (lf 3244337) (lf 3244337))) (node (node (lf 10268876933) (lf 112155286732840) (lf 10268876933) (lf 10268876933)) (node (lf 96111964126363120197550110) (lf 7822338331533634011208) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848542276) (lf 138002669437008) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408241) (lf 127553684307994) (lf 3408241) (lf 3408241))) (node (node (lf 12617678988) (lf 1116987273641361452) (lf 12617678988) (lf 12617678988)) (node (lf 98531217785703672605851654) (lf 125358956118106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 7453115184498247565320) (lf 974899) (lf 974899)) (node (lf 981879282806915079) (lf 1044949473899970598) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 9463472261) (lf 981901273039798283) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 1117012562409111604) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 101553310987325458780586000) (lf 1130514567077117972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 828743704692031500) (lf 3178765) (lf 3178765))) (node (node (lf 647215) (lf 8043618169236979400728) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 8043699252721969889338) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 1103489671851704356) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 882786896731209748) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 1035930175722176552) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115624304824) (lf 126457259802696) (lf 106115624304824) (lf 106115624304824)) (node (lf 9003074085041038983332) (lf 1130534361105285182) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3416479) (lf 15570763808) (lf 3416479) (lf 3416479))) (node (node (lf 14966579351) (lf 105564659515436) (lf 14966579351) (lf 14966579351)) (node (lf 114912455598217) (lf 1103458883646619656) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056371) (lf 6124994647185017716744) (lf 2056371) (lf 2056371)) (node (lf 125353386082356) (lf 107764488273988) (lf 125353386082356) (lf 125353386082356)))) (node (node (node (lf 1237127) (lf 119856096428122) (lf 1237127) (lf 1237127)) (node (lf 1062952877763674276) (lf 8265006136212335362102) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1745107) (lf 134700241305622) (lf 1745107) (lf 1745107)) (node (lf 3326229) (lf 8781343810401557757964) (lf 3326229) (lf 3326229))) (node (node (lf 5435957261) (lf 8412634115505134338072) (lf 5435957261) (lf 5435957261)) (node (lf 136901614297241) (lf 1035930175990972474) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101321435) (lf 1103489671985922086) (lf 15101321435) (lf 15101321435)) (node (lf 3342667) (lf 738672808166719510) (lf 3342667) (lf 3342667))) (node (node (lf 101715094462613) (lf 1008918473160097832) (lf 101715094462613) (lf 101715094462613)) (node (lf 1017928978064244931) (lf 119860458373196) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 136904835916005) (lf 16443572294) (lf 136904835916005) (lf 136904835916005)) (node (lf 981868290710913048) (lf 7674611236765148987428) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 12013838499) (lf 9150539918246993887276) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 1103486371437723656) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577781943) (lf 6272631650169745866760) (lf 16577781943) (lf 16577781943)) (node (lf 1116992772475125814) (lf 127556100079678) (lf 1116992772475125814) (lf 1116992772475125814))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911876090232839) (lf 127557308186704) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 12214255668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 1103472078054785036) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007277) (lf 936849886690279432) (lf 2007277) (lf 2007277))) (node (node (lf 352267) (lf 16643981323) (lf 352267) (lf 352267)) (node (lf 532525) (lf 116560447045686) (lf 532525) (lf 532525)) (node (lf 134154714382484) (lf 137999044771866) (lf 134154714382484) (lf 134154714382484)) (node (lf 3309863) (lf 882782498684698636) (lf 3309863) (lf 3309863))) (node (node (lf 10403111059) (lf 136349643374616) (lf 10403111059) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 116561118134336) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17181712592) (lf 1130517867088445482) (lf 17181712592) (lf 17181712592)) (node (lf 3375461) (lf 936831191771381782) (lf 3375461) (lf 3375461))) (node (node (lf 14698111123) (lf 125351439925288) (lf 14698111123) (lf 14698111123)) (node (lf 125908377247941) (lf 123159530176596) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960527) (lf 138004682096728) (lf 7449960527) (lf 7449960527)) (node (lf 126450682626059) (lf 101166210547750) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 7158066364012550996100) (lf 13422362635) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 981896874993221684) (lf 2751782949) (lf 2751782949)) (node (lf 7449731143) (lf 1130488178797658132) (lf 7449731143) (lf 7449731143)) (node (lf 3293443) (lf 1044946173351772168) (lf 3293443) (lf 3293443))) (node (node (lf 13758472325) (lf 981868287690702872) (lf 13758472325) (lf 13758472325)) (node (lf 169328347856916) (lf 12214681654) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287234073) (lf 138002668584992) (lf 53332287234073) (lf 53332287234073)) (node (lf 3391797) (lf 6125057704176870785044) (lf 3391797) (lf 3391797))) (node (node (lf 954846693886673028) (lf 136347495333928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691405471) (lf 8265096218100487585864) (lf 106115691405471) (lf 106115691405471)) (node (lf 195719848296484) (lf 134706147819630) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359091) (lf 127554354970656) (lf 3359091) (lf 3359091))) (node (node (lf 4228128799) (lf 7822239236948668891180) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 136354072559706) (lf 1646665) (lf 1646665)) (node (lf 1666396739890462770) (lf 666607513789169672) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94565113888779) (lf 1071984265803972646) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 10000375941) (lf 1026937272601968724) (lf 10000375941) (lf 10000375941)) (node (lf 102266058326154) (lf 1117018059967332404) (lf 102266058326154) (lf 102266058326154)) (node (lf 123709085556937) (lf 1130534358286712852) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293453) (lf 7453151215494289850380) (lf 3293453) (lf 3293453))) (node (node (lf 1302673) (lf 8043645190834743672856) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 112162668904506) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967331803290) (lf 1130517866685792292) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195205) (lf 999880487445512212) (lf 3195205) (lf 3195205))) (node (node (lf 1253401) (lf 954868679756480552) (lf 1253401) (lf 1253401)) (node (lf 140750441922744) (lf 8043735291414593568844) (lf 140750441922744) (lf 140750441922744)) (node (lf 13208400238163494748198) (lf 138001863344196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 105562176487435) (lf 5906153504) (lf 105562176487435) (lf 105562176487435))) (node (node (lf 10625612834976808763408) (lf 8265042159511796252716) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 114362699776136) (lf 1130485978969063432) (lf 114362699776136) (lf 114362699776136)) (node (lf 9224480056518695862450) (lf 7674521149379438624776) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 136348770959412) (lf 15570763846) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 40134926016521) (lf 14630871130) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763625100) (lf 7822320307239519846454) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794259) (lf 1130517865746268182) (lf 1794259) (lf 1794259)) (node (lf 3277079) (lf 127552744325132) (lf 3277079) (lf 3277079))) (node (node (lf 270353) (lf 8265096191712208519192) (lf 270353) (lf 270353)) (node (lf 1116998273120780440) (lf 7822320312737077985344) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321375) (lf 1103492970520854566) (lf 15101321375) (lf 15101321375)) (node (lf 3260753) (lf 1044928582104989718) (lf 3260753) (lf 3260753))) (node (node (lf 84122707067016) (lf 981901273039798312) (lf 84122707067016) (lf 84122707067016)) (node (lf 55530505183301) (lf 123158993305676) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117020816129425608) (lf 1103496271471706186) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 83571944275992) (lf 127555698196516) (lf 83571944275992) (lf 83571944275992))) (node (node (lf 15235080355) (lf 981879283881033772) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 134699301781512) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 25233924214) (lf 7453223270889304653832) (lf 25233924214) (lf 25233924214)) (node (lf 918836587893719098) (lf 936856480001867844) (lf 918836587893719098) (lf 918836587893719098)))))) (node (node (node (node (node (lf 90117) (lf 102263910383674) (lf 999906875724726340) (lf 90117)) (node (lf 55528894275619) (lf 123156845821996) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921925) (lf 1130517864806744072) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153058410315284664) (lf 828753600028393480) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 79791760605869320014209030) (lf 1035953267681312868) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 8043699250522946633782) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1130534358420930582) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 828753600296828940) (lf 3244315) (lf 3244315))) (node (node (lf 14026940553) (lf 8412697165899917639704) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 7822338327135587500096) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 137999850078246) (lf 53332690018385) (lf 53332690018385)) (node (lf 3539285) (lf 127555698081814) (lf 3539285) (lf 3539285))) (node (node (lf 1269787) (lf 1117009263874179112) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 136353133035596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080077512) (lf 1103512764146368586) (lf 136355080077512) (lf 136355080077512)) (node (lf 94567060045864) (lf 127554355249188) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 1597573) (lf 918844284206678088) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 12482723892) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062962225558880396) (lf 1130507969470382092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17249018049) (lf 882780298453483528) (lf 17249018049) (lf 17249018049))) (node (node (lf 1663115) (lf 774702702281457688) (lf 1663115) (lf 1663115)) (node (lf 3691421747) (lf 119858981978166) (lf 3691421747) (lf 3691421747)) (node (lf 135254830104726) (lf 137999715434528) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244331) (lf 999876089399148556) (lf 3244331) (lf 3244331))) (node (node (lf 7748434236364146507923) (lf 1008900880973791272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581245) (lf 9150593972437638709312) (lf 1581245) (lf 1581245)) (node (lf 15504023779) (lf 1130534359763107882) (lf 15504023779) (lf 15504023779)) (node (lf 3359079) (lf 127553683849242) (lf 3359079) (lf 3359079))) (node (node (lf 10403094669) (lf 868392) (lf 10403094669) (lf 10403094669)) (node (lf 7822338331541218279556) (lf 14227947604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040902862) (lf 5534653800828964536328) (lf 16040902862) (lf 16040902862)) (node (lf 1105960) (lf 882796792335859750) (lf 1105960) (lf 1105960)))) (node (node (node (lf 4630585349) (lf 1035940073541779532) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 13690830900) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1130496974890811412) (lf 14966972619) (lf 14966972619)) (node (lf 3383707) (lf 1071984263790706696) (lf 3383707) (lf 3383707))) (node (node (lf 253969) (lf 7822239225953552613400) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 864793390150582330) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 138004682096672) (lf 1794139) (lf 1794139)) (node (lf 3408183) (lf 7674593213570546450452) (lf 3408183) (lf 3408183))) (node (node (lf 10256632912558071889926) (lf 1008906378532012072) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105565935583390) (lf 119860189937736) (lf 105565935583390) (lf 105565935583390)) (node (lf 130307766132933) (lf 1130514569895690302) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424633) (lf 1071947978161569824) (lf 3424633) (lf 3424633))) (node (node (lf 4228112407) (lf 7822257251347178405932) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 15033253984) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 7453151213295266594824) (lf 2007219) (lf 2007219)) (node (lf 100064618266676) (lf 882798991359115306) (lf 100064618266676) (lf 100064618266676)))) (node (node (node (lf 13221798021) (lf 14228185172) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 7527109351664846848054) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8265082710607389065360) (lf 1130493676490096662) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260687) (lf 8781316788803793485836) (lf 3260687) (lf 3260687))) (node (node (lf 1695879) (lf 8265042148516679974936) (lf 1695879) (lf 1695879)) (node (lf 135801968320663) (lf 116560715481146) (lf 135801968320663) (lf 135801968320663)) (node (lf 794709) (lf 1130534359360454692) (lf 794709) (lf 794709)) (node (lf 3227975) (lf 127553281654804) (lf 3227975) (lf 3227975))) (node (node (lf 48930482233367) (lf 12885426216) (lf 48930482233367) (lf 48930482233367)) (node (lf 5570601027) (lf 9150539935839179931724) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288167) (lf 1130534361507938372) (lf 135805324288167) (lf 135805324288167)) (node (lf 774702708119928856) (lf 15569977376) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 10625756967207516176400) (lf 918828889097732140) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 50033081294923) (lf 1103472077786349576) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147495) (lf 738665108095631368) (lf 8121147495) (lf 8121147495)) (node (lf 918834388870463542) (lf 127557308973136) (lf 918834388870463542) (lf 918834388870463542))))) (node (node (node (node (lf 548871) (lf 900825483422728199) (lf 127557308121158) (lf 548871)) (node (lf 29140078338053) (lf 126455380754476) (lf 29140078338053) (lf 29140078338053)) (node (lf 5167996941) (lf 134705744773128) (lf 5167996941) (lf 5167996941)) (node (lf 2056379) (lf 747672310840082440) (lf 2056379) (lf 2056379))) (node (node (lf 7379382255801213173892) (lf 1117019160485757030) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468967) (lf 112162400469046) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 1130496975293464602) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244321) (lf 765688908372852748) (lf 3244321) (lf 3244321))) (node (node (lf 1812111379) (lf 8486511163792654336024) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 9150503900445091135552) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287299617) (lf 138001058709546) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342681) (lf 882787996242837526) (lf 3342681) (lf 3342681))) (node (node (lf 10404224882845061103626) (lf 1117012562409111592) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125907840311491) (lf 981901274113589332) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630361895557480490) (lf 134705745363024) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 105562176487464) (lf 1071984265669754916) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 1597575) (lf 981894678989979720) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 12885426228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 1103496267310956556) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 1044942874816839688) (lf 3187075) (lf 3187075))) (node (node (lf 81000834017446539126980612) (lf 8043555118842196099096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 9150593966940080570422) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 16443179040) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522861) (lf 6124994653782087483412) (lf 3522861) (lf 3522861))) (node (node (lf 10268876947) (lf 1116987273641295912) (lf 10268876947) (lf 10268876947)) (node (lf 35738356244527) (lf 126456722931776) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 16845832262) (lf 15504007331) (lf 15504007331)) (node (lf 3391851) (lf 101165405241370) (lf 3391851) (lf 3391851))) (node (node (lf 12617728148) (lf 954857684640104492) (lf 12617728148) (lf 12617728148)) (node (lf 8412670172896167501956) (lf 9150593986731289870426) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909393) (lf 6272523563778688778248) (lf 909393) (lf 909393)) (node (lf 819749699241558060) (lf 127554489466918) (lf 819749699241558060) (lf 819749699241558060)))) (node (node (node (lf 2483200005) (lf 1117004867103031372) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 1008926169741606964) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436448841) (lf 1103489670777962516) (lf 5436448841) (lf 5436448841)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681))) (node (node (lf 253959) (lf 100065759117336) (lf 253959) (lf 253959)) (node (lf 105015777091763) (lf 8043681238323460374586) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107521051) (lf 134702523777060) (lf 6107521051) (lf 6107521051)) (node (lf 3244351) (lf 1044939577087213588) (lf 3244351) (lf 3244351))) (node (node (lf 10268893331) (lf 954865381221548072) (lf 10268893331) (lf 10268893331)) (node (lf 4362592289) (lf 123158724870216) (lf 4362592289) (lf 4362592289)) (node (lf 9003074085041039229092) (lf 1130525565012131902) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539321) (lf 104465953177632) (lf 3539321) (lf 3539321))) (node (node (lf 12819095707) (lf 8265006130714777223212) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 136354743648356) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 1044916486537379848) (lf 2023603) (lf 2023603)) (node (lf 119855827861556) (lf 127554758049834) (lf 119855827861556) (lf 119855827861556)))) (node (node (node (lf 319495) (lf 1026940570868416602) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 9150422830154240180278) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229187940496) (lf 138001058545686) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195157) (lf 6272586616372495335436) (lf 3195157) (lf 3195157))) (node (node (lf 1140957193) (lf 109961363914776) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 9150593969139103825978) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756454942) (lf 138001058676774) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162443) (lf 82468069965846) (lf 3162443) (lf 3162443))) (node (node (lf 48929945329673) (lf 13422362664) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235326147) (lf 8486484170782192386124) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394278) (lf 16442392646) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 900803497686532120) (lf 747687704002871332) (lf 900803497686532120) (lf 900803497686532120))) (node (node (lf 2886000675) (lf 8265096202707324796972) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1130496974085505032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040055) (lf 74771488571400) (lf 2040055) (lf 2040055)) (node (lf 1008906381418037302) (lf 882809985267433534) (lf 1008906381418037302) (lf 1008906381418037302))))) (node (node (node (node (lf 286739) (lf 954868683447631936) (lf 127556905533514) (lf 286739)) (node (lf 125905692565637) (lf 954863182198259764) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 1103463281961631756) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105589) (lf 855785093397463048) (lf 2105589) (lf 2105589))) (node (node (lf 1138699) (lf 136348770959466) (lf 1138699) (lf 1138699)) (node (lf 385065) (lf 8486457137089800208438) (lf 385065) (lf 385065)) (node (lf 134154714497220) (lf 137999044624410) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162407) (lf 7453340366678639755276) (lf 3162407) (lf 3162407))) (node (node (lf 10403094675) (lf 126454038577176) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 8486457142587358347328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101313232) (lf 134701583482922) (lf 15101313232) (lf 15101313232)) (node (lf 3342687) (lf 999881586957139990) (lf 3342687) (lf 3342687))) (node (node (lf 12550660251) (lf 123152416636968) (lf 12550660251) (lf 12550660251)) (node (lf 125908377215173) (lf 8486511196778003169364) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307430383788) (lf 16443572312) (lf 130307430383788) (lf 130307430383788)) (node (lf 112159246352424) (lf 101166210400294) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 1335443) (lf 109960223342664) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 1008916274136809524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 1130534357749841932) (lf 6375989323) (lf 6375989323)) (node (lf 3252619) (lf 74772696842248) (lf 3252619) (lf 3252619))) (node (node (lf 13758505101) (lf 864774695634239512) (lf 13758505101) (lf 13758505101)) (node (lf 12550824083) (lf 125356540198966) (lf 12550824083) (lf 12550824083)) (node (lf 48933972287513) (lf 16442245152) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260721) (lf 81368558338068) (lf 3260721) (lf 3260721))) (node (node (lf 14295441557) (lf 119852807651368) (lf 14295441557) (lf 14295441557)) (node (lf 11732417495893667069982) (lf 8265060189303468556360) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 195719848542244) (lf 16443179096) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441009) (lf 747687700647411744) (lf 3441009) (lf 3441009))) (node (node (lf 1302559) (lf 11543150636) (lf 1302559) (lf 1302559)) (node (lf 12027736542807803314182) (lf 126458467762266) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811091) (lf 630578720528236552) (lf 811091) (lf 811091)) (node (lf 1008900883591462956) (lf 999890383050309670) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 10000343173) (lf 1008922873824018516) (lf 10000343173) (lf 10000343173)) (node (lf 94569476931722) (lf 14630469684) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912858317001) (lf 1130517865612050452) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195149) (lf 7010429357724455305228) (lf 3195149) (lf 3195149))) (node (node (lf 81605370723245044590002182) (lf 8264979098121896673304) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091735) (lf 8265060181606887161914) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 134701180829732) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375425) (lf 1044942875622146068) (lf 3375425) (lf 3375425))) (node (node (lf 12282159251) (lf 102261695397928) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231151800) (lf 1117002666804592712) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 134703328313412) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 107756837699616) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 7527172396562072010796) (lf 14966841503) (lf 14966841503)) (node (lf 128106595131529) (lf 1103463281693196296) (lf 128106595131529) (lf 128106595131529)) (node (lf 1859795) (lf 828744803935240200) (lf 1859795) (lf 1859795)) (node (lf 126452897726516) (lf 127556503666756) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 1368199) (lf 1117012563684425818) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 8486367065097252634678) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 137998776188950) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 882782497342226444) (lf 3162391) (lf 3162391))) (node (node (lf 2214731785) (lf 9150503878454858579992) (lf 2214731785) (lf 2214731785)) (node (lf 136902151184537) (lf 126456320278586) (lf 136902151184537) (lf 136902151184537)) (node (lf 123710025195727) (lf 1130511269750145062) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178833) (lf 828753600967917590) (lf 3178833) (lf 3178833))) (node (node (lf 101715094462601) (lf 1026932871938015272) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 8412724216084984234060) (lf 1613893) (lf 1613893)) (node (lf 128108608659657) (lf 16846225478) (lf 128108608659657) (lf 128108608659657)) (node (lf 1008889888475185176) (lf 765702102512386084) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 15235063971) (lf 116559775957036) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 1130507969201946632) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023607) (lf 828752500516749320) (lf 2023607) (lf 2023607)) (node (lf 12214919222) (lf 936853182003937342) (lf 12214919222) (lf 12214919222))))) (node (node (node (node (lf 1106053) (lf 1008911878976176192) (lf 127558247759960) (lf 1106053)) (node (lf 125355399856260) (lf 864793387331960884) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323533) (lf 1130493675819008012) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007229) (lf 101164197281800) (lf 2007229) (lf 2007229))) (node (node (lf 614411) (lf 837753097467265048) (lf 614411) (lf 614411)) (node (lf 532521) (lf 8265123229802647207990) (lf 532521) (lf 532521)) (node (lf 14967005335) (lf 1130525562596212762) (lf 14967005335) (lf 14967005335)) (node (lf 3326247) (lf 1044942875085275148) (lf 3326247) (lf 3326247))) (node (node (lf 12013723795) (lf 837764092583575592) (lf 12013723795) (lf 12013723795)) (node (lf 12953559227) (lf 8265123235300205346880) (lf 12953559227) (lf 12953559227)) (node (lf 1859683) (lf 138000118513706) (lf 1859683) (lf 1859683)) (node (lf 3391845) (lf 1044949472826228758) (lf 3391845) (lf 3391845))) (node (node (lf 14698373275) (lf 1117018059967332392) (lf 14698373275) (lf 14698373275)) (node (lf 117111747289221) (lf 9150611997831264501844) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960495) (lf 1130534363252768862) (lf 7449960495) (lf 7449960495)) (node (lf 7113867275) (lf 999900283486847014) (lf 7113867275) (lf 7113867275)))) (node (node (node (lf 1089541) (lf 954875276826345483) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1008918473160097844) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 137998641659924) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 936823495189987336) (lf 3318163) (lf 3318163))) (node (node (lf 112711552835717) (lf 1008889885857579032) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387137825643986964) (lf 136351656640566) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769369) (lf 16845045792) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424565) (lf 6272631656766815633428) (lf 3424565) (lf 3424565))) (node (node (lf 1237015) (lf 426024) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 954873079279550536) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108474425541) (lf 138004682702958) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391859) (lf 101166210138144) (lf 3391859) (lf 3391859))) (node (node (lf 6375612447) (lf 8264961094718503436332) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 9150612004428334268512) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023669) (lf 6051198663690790535176) (lf 2023669) (lf 2023669)) (node (lf 1116987274648551468) (lf 855785095679164458) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 11074117765) (lf 1035944471588290644) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 15301640244) (lf 1417261) (lf 1417261)) (node (lf 114912724066449) (lf 1130488178931875862) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326221) (lf 7674512144379207122956) (lf 3326221) (lf 3326221))) (node (node (lf 1695889) (lf 8486367048604578218008) (lf 1695889) (lf 1695889)) (node (lf 105015642841255) (lf 8265096210403906191418) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126020317460381850) (lf 134701180977188) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227973) (lf 127553281507348) (lf 3227973) (lf 3227973))) (node (node (lf 18143619768341) (lf 981890277923356712) (lf 18143619768341) (lf 18143619768341)) (node (lf 140750441906360) (lf 8265096220299510841420) (lf 140750441906360) (lf 140750441906360)) (node (lf 131407277777123) (lf 1130525565414785092) (lf 131407277777123) (lf 131407277777123)) (node (lf 1105931) (lf 15569829920) (lf 1105931) (lf 1105931))) (node (node (lf 10625756950164884619280) (lf 9150485875051465343020) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1044949476249731208) (lf 1103466580228128776) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2040053) (lf 675614716802023432) (lf 2040053) (lf 2040053)) (node (lf 1105972) (lf 130854232637510) (lf 1105972) (lf 1105972)))) (node (node (node (lf 40134926082057) (lf 123152416636939) (lf 40134926082057) (lf 40134926082057)) (node (lf 385067) (lf 8265042165009354391606) (lf 385067) (lf 385067)) (node (lf 1728707) (lf 137998776336406) (lf 1728707) (lf 1728707)) (node (lf 3293463) (lf 7453223273088327909388) (lf 3293463) (lf 3293463))) (node (node (lf 5436088337) (lf 8412670144302153367576) (lf 5436088337) (lf 5436088337)) (node (lf 136351858475160) (lf 8265042170506912530496) (lf 136351858475160) (lf 136351858475160)) (node (lf 14967070927) (lf 1130514568285077542) (lf 14967070927) (lf 14967070927)) (node (lf 3342673) (lf 855785094336987158) (lf 3342673) (lf 3342673))) (node (node (lf 101165338640532) (lf 1008922871206674472) (lf 101165338640532) (lf 101165338640532)) (node (lf 55531042054213) (lf 9150611993433217990732) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093924) (lf 1130517869235929162) (lf 136355080093924) (lf 136355080093924)) (node (lf 83572212711448) (lf 882795691616272420) (lf 83572212711448) (lf 83572212711448))) (node (node (lf 12013887651) (lf 9150566939844758159404) (lf 12013887651) (lf 12013887651)) (node (lf 981897982156300426) (lf 137997836664840) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 206716307161176) (lf 7674584199774221926408) (lf 206716307161176) (lf 206716307161176)) (node (lf 981886982677020730) (lf 107758045675588) (lf 981886982677020730) (lf 981886982677020730)))))) (node (node (node (node (node (lf 155653) (lf 1116994971498381370) (lf 127556502880324) (lf 155653)) (node (lf 29140078370853) (lf 1026915280154820652) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436448843) (lf 134699301928968) (lf 5436448843) (lf 5436448843)) (node (lf 1121531563521933496) (lf 7231871349203642138632) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 110511187370117) (lf 125351439925259) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243499) (lf 8265060179407863906358) (lf 4228243499) (lf 4228243499)) (node (lf 5704933445) (lf 137999044313114) (lf 5704933445) (lf 5704933445)) (node (lf 3277083) (lf 7453232280287582666764) (lf 3277083) (lf 3277083))) (node (node (lf 114358941221000) (lf 981868288764755992) (lf 114358941221000) (lf 114358941221000)) (node (lf 1414164371814629418) (lf 8043699256020504772672) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018337) (lf 1130525563401519142) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178841) (lf 855766397270605846) (lf 3178841) (lf 3178841))) (node (node (lf 50029859659795) (lf 14227767336) (lf 50029859659795) (lf 50029859659795)) (node (lf 117111478853827) (lf 8265123246295321624660) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 1130534361910591562) (lf 61030076604459) (lf 61030076604459)) (node (lf 94567328481320) (lf 936838888352776228) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1138823) (lf 918844280247222283) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 954868679756480564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027648652) (lf 1130511268005314572) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17248821441) (lf 7453367386077380771848) (lf 17248821441) (lf 17248821441))) (node (node (lf 1155085) (lf 7379472332187444281368) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 8412724203990356328502) (lf 3959857203) (lf 3959857203)) (node (lf 16510501014) (lf 134701314785312) (lf 16510501014) (lf 16510501014)) (node (lf 3309867) (lf 127552744783884) (lf 3309867) (lf 3309867))) (node (node (lf 1220629) (lf 1026915279751708712) (lf 1220629) (lf 1220629)) (node (lf 1548461) (lf 123158187999296) (lf 1548461) (lf 1548461)) (node (lf 15369789635) (lf 138001461477438) (lf 15369789635) (lf 15369789635)) (node (lf 3424615) (lf 7231862351899992031258) (lf 3424615) (lf 3424615))) (node (node (lf 12684845205) (lf 16643981352) (lf 12684845205) (lf 12684845205)) (node (lf 8412634141899923931268) (lf 136353669906516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958094) (lf 630578716770140168) (lf 1958094) (lf 1958094)) (node (lf 327691) (lf 936839987327451174) (lf 327691) (lf 327691)))) (node (node (node (lf 1409392645) (lf 112157300195339) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 981901273039798324) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 134702523645972) (lf 16040714443) (lf 16040714443)) (node (lf 3178761) (lf 5534689831825006821388) (lf 3178761) (lf 3178761))) (node (node (lf 385041) (lf 8043600154838469885976) (lf 385041) (lf 385041)) (node (lf 11437512784544503578662) (lf 105565599039546) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087579) (lf 1103473179177041956) (lf 6376087579) (lf 6376087579)) (node (lf 3359035) (lf 747678907909849108) (lf 3359035) (lf 3359035))) (node (node (lf 10256632915856673923078) (lf 1116992771199516712) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105565935550622) (lf 8412724213885960978504) (lf 105565935550622) (lf 105565935550622)) (node (lf 128108474179749) (lf 1103496270666399806) (lf 128108474179749) (lf 128108474179749)) (node (lf 3449251) (lf 882798990016725024) (lf 3449251) (lf 3449251))) (node (node (lf 6375596055) (lf 837764095804915756) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 136354475212896) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056439) (lf 7674512142180183867400) (lf 2056439) (lf 2056439)) (node (lf 109960223064116) (lf 127554757902378) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 1105927) (lf 14227767307) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 7822257256844736544822) (lf 95119232770189) (lf 95119232770189)) (node (lf 941365585509941392) (lf 1103473178237517846) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293455) (lf 675616915825278988) (lf 3293455) (lf 3293455))) (node (node (lf 1695903) (lf 8412616101106624823320) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 8265123232001670463546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794701) (lf 1103475378334548006) (lf 794701) (lf 794701)) (node (lf 3260743) (lf 693636810684973078) (lf 3260743) (lf 3260743))) (node (node (lf 48929945346057) (lf 918844280247222312) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033746499) (lf 116561923440716) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 138002265882694) (lf 131407143526567) (lf 131407143526567)) (node (lf 819738704125280280) (lf 130857453862944) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 1335331) (lf 9150503889449974857772) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 1130493675550572552) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 747672307484590088) (lf 8121147447) (lf 8121147447)) (node (lf 954863185621057590) (lf 15570763864) (lf 954863185621057590) (lf 954863185621057590))))) (node (node (node (node (lf 155659) (lf 900825487919087680) (lf 15569977414) (lf 155659)) (node (lf 55528894341157) (lf 11543593004) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 138004279656456) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105595) (lf 1044926382142177288) (lf 2105595) (lf 2105595))) (node (node (lf 900799099506311300) (lf 15435874315) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 8043735279319965663286) (lf 7449600047) (lf 7449600047)) (node (lf 5704818709) (lf 138001058578458) (lf 5704818709) (lf 5704818709)) (node (lf 3277089) (lf 1044928581433901068) (lf 3277089) (lf 3277089))) (node (node (lf 5570207763) (lf 9150593950447406153752) (lf 5570207763) (lf 5570207763)) (node (lf 105015911276699) (lf 8043735284817523802176) (lf 105015911276699) (lf 105015911276699)) (node (lf 12986944728738332016672) (lf 1130507971483648042) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162463) (lf 1044942875756363798) (lf 3162463) (lf 3162463))) (node (node (lf 10404368998033136959498) (lf 14630469672) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182403) (lf 9150566961834990714964) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676941) (lf 138004280246352) (lf 15906676941) (lf 15906676941)) (node (lf 105557411561483) (lf 828755801064947750) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 1204363) (lf 1008916277022687304) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 918844280247222324) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 1130525561656688652) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 8781532959386884407304) (lf 3195139) (lf 3195139))) (node (node (lf 9887797121270329483274) (lf 8264916047727113371672) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12282388643) (lf 123157516910646) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 16845832224) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178801) (lf 675621313871790100) (lf 3178801) (lf 3178801))) (node (node (lf 117108257235091) (lf 11543085096) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244511) (lf 12885770304) (lf 35738356244511) (lf 35738356244511)) (node (lf 1035953273856082082) (lf 138002266783818) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3441003) (lf 127553684160538) (lf 3441003) (lf 3441003))) (node (node (lf 12617728140) (lf 981879282806980652) (lf 12617728140) (lf 12617728140)) (node (lf 56630151028807) (lf 123159932829786) (lf 56630151028807) (lf 56630151028807)) (node (lf 24696963152) (lf 7231754255613330292744) (lf 24696963152) (lf 24696963152)) (node (lf 918828887084204043) (lf 1044946175365038118) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 4630683653) (lf 13690830855) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 1026940568519524404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223437) (lf 134700107087892) (lf 6510223437) (lf 6510223437)) (node (lf 3293449) (lf 6124985642184786214924) (lf 3293449) (lf 3293449))) (node (node (lf 385055) (lf 7527109335172172431384) (lf 385055) (lf 385055)) (node (lf 101717107957927) (lf 8265042167208377647162) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 138001058660388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277119) (lf 882786895523250196) (lf 3277119) (lf 3277119))) (node (node (lf 10671562903) (lf 981886979388424232) (lf 10671562903) (lf 10671562903)) (node (lf 175926223028256) (lf 9150611991234194735176) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003056068993060733092) (lf 134705745215550) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3187075) (lf 114361557975072) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 8412580083304722071596) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 136354877866086) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056419) (lf 675614713043927048) (lf 2056419) (lf 2056419)) (node (lf 123154362794036) (lf 104465953390654) (lf 123154362794036) (lf 123154362794036)))) (node (node (node (lf 581639) (lf 1026940571136852058) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 7379562420672666271798) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1103486372377247766) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 693631313126834188) (lf 3227925) (lf 3227925))) (node (node (lf 2214731789) (lf 7822338305145354944536) (lf 2214731789) (lf 2214731789)) (node (lf 106115288719513) (lf 123157785346106) (lf 106115288719513) (lf 106115288719513)) (node (lf 12913153249393756454942) (lf 1103486373450989606) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195211) (lf 82469277925398) (lf 3195211) (lf 3195211))) (node (node (lf 48930482233353) (lf 954875276826345512) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161633475) (lf 981896876067078220) (lf 14161633475) (lf 14161633475)) (node (lf 1108013067185963174) (lf 16845045830) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 918817895927611416) (lf 1044926384021225508) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 11208532131) (lf 8412670155297269645356) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 134702523547656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130743) (lf 74772696530952) (lf 16712130743) (lf 16712130743)) (node (lf 1026920779659116598) (lf 882809986475393086) (lf 1026920779659116598) (lf 1026920779659116598))))) (node (node (node (node (lf 548883) (lf 981890277923356679) (lf 1071984268219891786) (lf 548883)) (node (lf 94569074278532) (lf 981884780365135924) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 1130484879725854732) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105581) (lf 882806691161735176) (lf 2105581) (lf 2105581))) (node (node (lf 106507) (lf 868363) (lf 106507) (lf 106507)) (node (lf 4362444841) (lf 954863183674900534) (lf 4362444841) (lf 4362444841)) (node (lf 134154714497172) (lf 1130514567479771162) (lf 134154714497172) (lf 134154714497172)) (node (lf 3227943) (lf 882782497476739084) (lf 3227943) (lf 3227943))) (node (node (lf 12013707411) (lf 1116976278525526040) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 954868681233039424) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17181712606) (lf 138000118366250) (lf 17181712606) (lf 17181712606)) (node (lf 3490145) (lf 127553415725078) (lf 3490145) (lf 3490145))) (node (node (lf 14698143899) (lf 1117015860944044072) (lf 14698143899) (lf 14698143899)) (node (lf 117111478853765) (lf 1008922871877861460) (lf 117111478853765) (lf 117111478853765)) (node (lf 1957999) (lf 16846225496) (lf 1957999) (lf 1957999)) (node (lf 116557292929064) (lf 909828290939273254) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 1597587) (lf 1117002667811340360) (lf 1597587) (lf 1597587)) (node (lf 126456052375686) (lf 13422362676) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449731147) (lf 1103464382010146836) (lf 7449731147) (lf 7449731147)) (node (lf 3260675) (lf 127552476200968) (lf 3260675) (lf 3260675))) (node (node (lf 112711552868493) (lf 900803493190074392) (lf 112711552868493) (lf 112711552868493)) (node (lf 837769598262853778) (lf 1035927976967716918) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865689) (lf 16844898336) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309873) (lf 81369766297620) (lf 3309873) (lf 3309873))) (node (node (lf 117108257235077) (lf 123151745187880) (lf 117108257235077) (lf 117108257235077)) (node (lf 11732412989545260630046) (lf 9150503904843137646664) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603336999258325028) (lf 138003608961118) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457393) (lf 882795691481792544) (lf 3457393) (lf 3457393))) (node (node (lf 2214846491) (lf 7084369473998944649260) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106405347334) (lf 1117012562409242714) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 811059) (lf 5534689829625983565832) (lf 811059) (lf 811059)) (node (lf 1008900883859898412) (lf 127554489614374) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 11074084997) (lf 1026937272333533268) (lf 11074084997) (lf 11074084997)) (node (lf 102266125508746) (lf 1026943867054456884) (lf 102266125508746) (lf 102266125508746)) (node (lf 123709085573325) (lf 134705744871444) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244301) (lf 7231790286609372577804) (lf 3244301) (lf 3244301))) (node (node (lf 1187979) (lf 7379562404179991855128) (lf 1187979) (lf 1187979)) (node (lf 135802505339063) (lf 8412634134196832010298) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126021967331868874) (lf 1130514568150859812) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3440961) (lf 936830091722801172) (lf 3440961) (lf 3440961))) (node (node (lf 12282224791) (lf 12482723880) (lf 12282224791) (lf 12282224791)) (node (lf 1153027620231151800) (lf 13422641224) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61029808136231) (lf 1103496271069052996) (lf 61029808136231) (lf 61029808136231)) (node (lf 83571943604235) (lf 107758045659168) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 35736342700049) (lf 7822320301741961707564) (lf 35736342700049) (lf 35736342700049)) (node (lf 128107132035209) (lf 1130484879457419272) (lf 128107132035209) (lf 128107132035209)) (node (lf 1859763) (lf 7231799291609604079624) (lf 1859763) (lf 1859763)) (node (lf 9060565044) (lf 114361557975110) (lf 9060565044) (lf 9060565044)))) (node (node (node (lf 1122313) (lf 14630838362) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674252) (lf 864791191127326774) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916739) (lf 1130514567211335702) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 909804095509102604) (lf 3211543) (lf 3211543))) (node (node (lf 139273) (lf 112160387203096) (lf 139273) (lf 139273)) (node (lf 105565532897432) (lf 12483117114) (lf 105565532897432) (lf 105565532897432)) (node (lf 123710025195679) (lf 134701315047462) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211601) (lf 747680006213517334) (lf 3211601) (lf 3211601))) (node (node (lf 101715094446217) (lf 1117004865827602472) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042021443) (lf 1008918473831350348) (lf 55531042021443) (lf 55531042021443)) (node (lf 136904835915977) (lf 134706147213382) (lf 136904835915977) (lf 136904835915977)) (node (lf 1008889888743620632) (lf 1044928583044513828) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 11476983971) (lf 8265123224305089069100) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1103489669972656136) (lf 120410282221763) (lf 120410282221763)) (node (lf 2039929) (lf 7231862342004387381256) (lf 2039929) (lf 2039929)) (node (lf 12214255627) (lf 1044949475510583358) (lf 12214255627) (lf 12214255627))))) (node (node (node (node (lf 1138821) (lf 1116998270033264704) (lf 130857453863000) (lf 1138821)) (node (lf 1026915284114751620) (lf 900822184887795764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886822541) (lf 1103473177566429196) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941693) (lf 127555697967112) (lf 1941693) (lf 1941693))) (node (node (lf 1155211) (lf 954846689523728408) (lf 1155211) (lf 1155211)) (node (lf 335889) (lf 8412697182392592056374) (lf 335889) (lf 335889)) (node (lf 16577716375) (lf 138004279803930) (lf 16577716375) (lf 16577716375)) (node (lf 3522857) (lf 127552744636428) (lf 3522857) (lf 3522857))) (node (node (lf 14161207443) (lf 918828887084204072) (lf 14161207443) (lf 14161207443)) (node (lf 12685107373) (lf 981890278997311552) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 1130525563669954602) (lf 6913040483) (lf 6913040483)) (node (lf 3424613) (lf 999881586957287446) (lf 3424613) (lf 3424613))) (node (node (lf 120409073901723) (lf 15301640232) (lf 120409073901723) (lf 120409073901723)) (node (lf 125907840311429) (lf 125358553464916) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927759) (lf 134706148212846) (lf 7449927759) (lf 7449927759)) (node (lf 9329000488) (lf 127555698212902) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 872488965) (lf 981896878281670732) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 1026932871938015284) (lf 2751782921) (lf 2751782921)) (node (lf 14027448523) (lf 1130493676355878932) (lf 14027448523) (lf 14027448523)) (node (lf 3350935) (lf 1044949471886704648) (lf 3350935) (lf 3350935))) (node (node (lf 13758734477) (lf 10200973336) (lf 13758734477) (lf 13758734477)) (node (lf 1387137825643986964) (lf 7379562422871689527354) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426767385) (lf 138003608223776) (lf 66526426767385) (lf 66526426767385)) (node (lf 3473717) (lf 7674584206371291693076) (lf 3473717) (lf 3473717))) (node (node (lf 30238650343447) (lf 864791188308672552) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911309471) (lf 9150539933640156676168) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474425509) (lf 1130511271360757822) (lf 128108474425509) (lf 128108474425509)) (node (lf 3252619) (lf 91264163037216) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 819749697295401004) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 125359358771296) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056437) (lf 6124985639985762959368) (lf 2056437) (lf 2056437)) (node (lf 1116987274916986924) (lf 101166478983210) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 13221601413) (lf 116555346771979) (lf 13221601413) (lf 13221601413)) (node (lf 3020251173) (lf 15435874356) (lf 3020251173) (lf 3020251173)) (node (lf 123709085556881) (lf 134700240994326) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162383) (lf 666609716570521612) (lf 3162383) (lf 3162383))) (node (node (lf 1302667) (lf 105563317338136) (lf 1302667) (lf 1302667)) (node (lf 105015642841239) (lf 8412670162993851039802) (lf 105015642841239) (lf 105015642841239)) (node (lf 794715) (lf 1130525563267301412) (lf 794715) (lf 794715)) (node (lf 3342661) (lf 936830092259754004) (lf 3342661) (lf 3342661))) (node (node (lf 13745439023113) (lf 1008911876090232872) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 8412670172889455689804) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 134705745264708) (lf 128108608643239) (lf 128108608643239)) (node (lf 83571943735320) (lf 114355115524128) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 10625756967207516225560) (lf 109962706092076) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 127556839309448) (lf 1130488177992351752) (lf 127556839309448) (lf 127556839309448)) (node (lf 2007269) (lf 1044917586049024008) (lf 2007269) (lf 2007269)) (node (lf 425995) (lf 127556906319946) (lf 425995) (lf 425995)))) (node (node (node (lf 79790579942186610048679940) (lf 1117015861950873696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 385063) (lf 900819988146356278) (lf 385063) (lf 385063)) (node (lf 1728659) (lf 1130525562327777302) (lf 1728659) (lf 1728659)) (node (lf 3326231) (lf 738667310608580620) (lf 3326231) (lf 3326231))) (node (node (lf 663569) (lf 8486457120597125791768) (lf 663569) (lf 663569)) (node (lf 1116998273120780440) (lf 8486403099391829803072) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14967070879) (lf 1103496269055787046) (lf 14967070879) (lf 14967070879)) (node (lf 3277139) (lf 101165136658454) (lf 3277139) (lf 3277139))) (node (node (lf 828746454143238280) (lf 1026937269984591912) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042086981) (lf 125358016593996) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541542600) (lf 138002265997386) (lf 128108541542600) (lf 128108541542600)) (node (lf 1116976279532273688) (lf 7453367401470543560740) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 981896882577490058) (lf 1103492968507588616) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 25233924184) (lf 738665111585325064) (lf 25233924184) (lf 25233924184)) (node (lf 1008908577555300359) (lf 127556502732868) (lf 1008908577555300359) (lf 1008908577555300359)))))) (node (node (node (node (node (lf 286725) (lf 12482723851) (lf 127556905418822) (lf 286725)) (node (lf 55528357437477) (lf 9150611975841031946284) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 137997836812296) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153058410180968632) (lf 747672309632122888) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 110511187435657) (lf 15301927012) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468971) (lf 8412634131997808754742) (lf 7449468971) (lf 7449468971)) (node (lf 5973385285) (lf 1130493676758532122) (lf 5973385285) (lf 5973385285)) (node (lf 3178785) (lf 828755799320117260) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 119856968712216) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 8265060184905422045248) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 134705745018918) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227993) (lf 1044939577221431318) (lf 3227993) (lf 3227993))) (node (node (lf 50031738740763) (lf 1008926169741606952) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907571876035) (lf 8412697198885266473044) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098570) (lf 134704133767248) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3489988619) (lf 999889283538681892) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 1204359) (lf 954873081225707592) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 981890277923356724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 134699570216972) (lf 1695823) (lf 1695823)) (node (lf 141303889002688) (lf 7674728314962298044424) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 9887652990688889487364) (lf 7527046284777389129752) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3557187603) (lf 8486511180285328752694) (lf 3557187603) (lf 3557187603)) (node (lf 16510599318) (lf 137999849668640) (lf 16510599318) (lf 16510599318)) (node (lf 3326251) (lf 675621310113693716) (lf 3326251) (lf 3326251))) (node (node (lf 46732801155093) (lf 1035922479140667432) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 1026926275271098432) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 134703329247300) (lf 15369789603) (lf 15369789603)) (node (lf 3457383) (lf 828753601236353050) (lf 3457383) (lf 3457383))) (node (node (lf 12684796045) (lf 900814488306352172) (lf 12684796045) (lf 12684796045)) (node (lf 8412670170696942895236) (lf 8412724223781565628506) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040902862) (lf 6051162634893771505672) (lf 16040902862) (lf 16040902862)) (node (lf 94567060111404) (lf 91265371258918) (lf 94567060111404) (lf 94567060111404)))) (node (node (node (lf 2483134469) (lf 112159515033676) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1008922871206674484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 138001058529300) (lf 16040845519) (lf 16040845519)) (node (lf 3211529) (lf 5682263784414951669772) (lf 3211529) (lf 3211529))) (node (node (lf 647185) (lf 8264961083723387158552) (lf 647185) (lf 647185)) (node (lf 11437512784544503578646) (lf 7527172404258653405242) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586635) (lf 1130494776941264932) (lf 6107586635) (lf 6107586635)) (node (lf 3391803) (lf 7453250299084138692628) (lf 3391803) (lf 3391803))) (node (node (lf 10256632915856606773254) (lf 12214255656) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015844192414) (lf 1008916274808094792) (lf 105015844192414) (lf 105015844192414)) (node (lf 130307497435301) (lf 1130517868430622782) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473785) (lf 909820588183601184) (lf 3473785) (lf 3473785))) (node (node (lf 6375858207) (lf 102266124582956) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 126459138850916) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023651) (lf 666607517547266056) (lf 2023651) (lf 2023651)) (node (lf 109960491499572) (lf 909820589123387434) (lf 109960491499572) (lf 109960491499572)))) (node (node (node (lf 73735) (lf 14228217940) (lf 73735) (lf 73735)) (node (lf 130303739125925) (lf 8043618185729653817398) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322190992) (lf 1130494776001740822) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326223) (lf 1044917586317459468) (lf 3326223) (lf 3326223))) (node (node (lf 927828394321723526) (lf 900803495471939608) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9076653869361651925142) (lf 119859250413626) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696397) (lf 1130496976098770982) (lf 696397) (lf 696397)) (node (lf 3293511) (lf 738672804677025814) (lf 3293511) (lf 3293511))) (node (node (lf 18143619751945) (lf 954873077803057192) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624713411) (lf 8265123241897275113548) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 134704133701702) (lf 135805726941351) (lf 135805726941351)) (node (lf 864774695634010119) (lf 828753601907441700) (lf 864774695634010119) (lf 864774695634010119))) (node (node (lf 2617548835) (lf 112161729380396) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 1103473177297993736) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 101164196823048) (lf 7986798647) (lf 7986798647)) (node (lf 954863185889493046) (lf 130854232637528) (lf 954863185889493046) (lf 954863185889493046))))) (node (node (node (node (lf 286731) (lf 918839882200645643) (lf 1044949476315889738) (lf 286731)) (node (lf 88255274378863047984037892) (lf 136350985551916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724082885) (lf 1103512759717183496) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056429) (lf 8781397851398063046664) (lf 2056429) (lf 2056429))) (node (node (lf 900803497552822404) (lf 15436177510) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362461229) (lf 8265096208204882935862) (lf 4362461229) (lf 4362461229)) (node (lf 12544182333624451366932) (lf 1130507970409906202) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326241) (lf 855785093665898508) (lf 3326241) (lf 3326241))) (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 8265096213702441074752) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490641) (lf 1103489672254357546) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277151) (lf 936831191234428950) (lf 3277151) (lf 3277151))) (node (node (lf 10404369013426501148682) (lf 1026943867054456872) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 117111747322053) (lf 119860995244116) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676909) (lf 1103512764549021776) (lf 15906676909) (lf 15906676909)) (node (lf 109960223064104) (lf 855785095410728998) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 1335435) (lf 1026930675263766600) (lf 1335435) (lf 1335435)) (node (lf 100066766635142) (lf 954873077803057204) (lf 100066766635142) (lf 100066766635142)) (node (lf 7449747535) (lf 134705744805900) (lf 7449747535) (lf 7449747535)) (node (lf 3219847) (lf 909801896486158344) (lf 3219847) (lf 3219847))) (node (node (lf 9731940485) (lf 9150359763266782461976) (lf 9731940485) (lf 9731940485)) (node (lf 12282388627) (lf 8486529194683838267446) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 138001460477984) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211569) (lf 1044917586854330388) (lf 3211569) (lf 3211569))) (node (node (lf 14295408787) (lf 105557411659816) (lf 14295408787) (lf 14295408787)) (node (lf 34638576148527) (lf 136352327729216) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 134704134553680) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 909811793030365210) (lf 3285391) (lf 3285391))) (node (node (lf 103364428988556) (lf 1008900880973856812) (lf 103364428988556) (lf 103364428988556)) (node (lf 12027628456416746422278) (lf 9150612001129799385178) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 974947) (lf 630578719320277000) (lf 974947) (lf 974947)) (node (lf 954857684640038923) (lf 936839987864404006) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 4630814725) (lf 13690830859) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 119853881704500) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223433) (lf 137998641971220) (lf 6510223433) (lf 6510223433)) (node (lf 3326217) (lf 6272559594774731063308) (lf 3326217) (lf 3326217))) (node (node (lf 647199) (lf 7822257240352062128152) (lf 647199) (lf 647199)) (node (lf 101717107957911) (lf 109963645616186) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 1130507971080994852) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309887) (lf 7674728321559367811092) (lf 3309887) (lf 3309887))) (node (node (lf 12282175639) (lf 1008908577555300392) (lf 12282175639) (lf 12282175639)) (node (lf 106115691421881) (lf 125357748158536) (lf 106115691421881) (lf 106115691421881)) (node (lf 9003074083391570215076) (lf 138004280098878) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3219847) (lf 12348751904) (lf 3219847) (lf 3219847))) (node (node (lf 12819095703) (lf 864785693569187884) (lf 12819095703) (lf 12819095703)) (node (lf 128107132035269) (lf 16643981418) (lf 128107132035269) (lf 128107132035269)) (node (lf 2056403) (lf 6051207670890045292552) (lf 2056403) (lf 2056403)) (node (lf 123154631229492) (lf 107764488126532) (lf 123154631229492) (lf 123154631229492)))) (node (node (node (lf 1122439) (lf 119853881704459) (lf 1122439) (lf 1122439)) (node (lf 846771849111306380) (lf 7822284278442500816950) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12470404363979179180050) (lf 1130507970141470742) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3277077) (lf 7453178237092054122508) (lf 3277077) (lf 3277077))) (node (node (lf 139277) (lf 8265060162915189489688) (lf 139277) (lf 139277)) (node (lf 136902151184567) (lf 125356808634426) (lf 136902151184567) (lf 136902151184567)) (node (lf 1576312102422429726) (lf 1130507971215212582) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3260747) (lf 127553415413782) (lf 3260747) (lf 3260747))) (node (node (lf 84122774184073) (lf 981896874993221672) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235375299) (lf 9150566957436944203852) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 138003608223814) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 954846692946640920) (lf 828755800930730020) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 11476967587) (lf 954857686116761644) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 138001058430984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023655) (lf 127552475889672) (lf 2023655) (lf 2023655)) (node (lf 1116992772206690358) (lf 104459510792254) (lf 1116992772206690358) (lf 1116992772206690358))))) (node (node (node (node (lf 548899) (lf 981890281211904064) (lf 999913472794493008) (lf 548899)) (node (lf 125355869642914) (lf 1008906378532012084) (lf 125355869642914) (lf 125355869642914)) (node (lf 130306155323589) (lf 1130485979237498892) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105533) (lf 101164197134344) (lf 2105533) (lf 2105533))) (node (node (lf 221195) (lf 16644104312) (lf 221195) (lf 221195)) (node (lf 368681) (lf 9150539923744552026166) (lf 368681) (lf 368681)) (node (lf 1098995421161226388) (lf 1130517866014703642) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260711) (lf 7453367388276404027404) (lf 3260711) (lf 3260711))) (node (node (lf 14161191059) (lf 10201415704) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 9150539929242110165056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589668560) (lf 1130514568553513002) (lf 140752589668560) (lf 140752589668560)) (node (lf 3514795) (lf 1044946174291296278) (lf 3514795) (lf 3514795))) (node (node (lf 12550627475) (lf 15033172008) (lf 12550627475) (lf 12550627475)) (node (lf 125907571875973) (lf 9150593983432754987092) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960551) (lf 134706147213400) (lf 7449960551) (lf 7449960551)) (node (lf 123154362794024) (lf 936849888703545382) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1597603) (lf 13422878792) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 954875276826345524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 1130485979774369812) (lf 6375989319) (lf 6375989319)) (node (lf 3285391) (lf 909801897425715208) (lf 3285391) (lf 3285391))) (node (node (lf 11610988677) (lf 954846689523826712) (lf 11610988677) (lf 11610988677)) (node (lf 169328347856932) (lf 126456051843126) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526963769417) (lf 138002265882656) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375413) (lf 127553281196052) (lf 3375413) (lf 3375413))) (node (node (lf 14295408773) (lf 125351036878888) (lf 14295408773) (lf 14295408773)) (node (lf 106115691405495) (lf 112163608428616) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603336999258325028) (lf 16443572408) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3482023) (lf 90165859352608) (lf 3482023) (lf 3482023))) (node (node (lf 2214846487) (lf 7527091331768779194412) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 14630600794) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 679987) (lf 5682263782215928414216) (lf 679987) (lf 679987)) (node (lf 1026915282100977708) (lf 1071947978161979430) (lf 1026915282100977708) (lf 1026915282100977708)))) (node (node (node (lf 13221568645) (lf 1026937269984591883) (lf 13221568645) (lf 13221568645)) (node (lf 837764100167843978) (lf 15033172020) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085573321) (lf 138004279754772) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260685) (lf 666609715362562060) (lf 3260685) (lf 3260685))) (node (node (lf 1187975) (lf 7822284261949826400280) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 918836585679126586) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331868826) (lf 1103496268921569316) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3547567) (lf 81369766608916) (lf 3547567) (lf 3547567))) (node (node (lf 6715326495144419672198) (lf 900825483422728232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140750441922748) (lf 136352864600136) (lf 140750441922748) (lf 140750441922748)) (node (lf 13208400242012121219110) (lf 134703328460868) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 94567060045835) (lf 127556502716448) (lf 94567060045835) (lf 94567060045835))) (node (node (lf 53330676293657) (lf 8043681230626878980140) (lf 53330676293657) (lf 53330676293657)) (node (lf 127557309112516) (lf 1103464381204840456) (lf 127557309112516) (lf 127557309112516)) (node (lf 1728691) (lf 675614715594063880) (lf 1728691) (lf 1728691)) (node (lf 9329000500) (lf 12348751942) (lf 9329000500) (lf 9329000500)))) (node (node (node (lf 40134925950981) (lf 14630469643) (lf 40134925950981) (lf 40134925950981)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 1103496267982045206) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 76971719786508) (lf 3227927) (lf 3227927))) (node (node (lf 5435957257) (lf 8043735262827291246616) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 136351925076026) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321423) (lf 137999849930790) (lf 15101321423) (lf 15101321423)) (node (lf 3244369) (lf 747680007421476886) (lf 3244369) (lf 3244369))) (node (node (lf 828746454143238280) (lf 13690830888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412161093) (lf 9150593979034708475980) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835899593) (lf 138004682096710) (lf 136904835899593) (lf 136904835899593)) (node (lf 1035911486239457304) (lf 101166076330020) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 12013854883) (lf 8412697176895033917484) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 1130511267736879112) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307161176) (lf 738665110377365512) (lf 206716307161176) (lf 206716307161176)) (node (lf 864793387331960839) (lf 127556100227134) (lf 864793387331960839) (lf 864793387331960839))))) (node (node (node (node (lf 1204357) (lf 12886007872) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 954865381221548084) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062963875027697860) (lf 1130494775330652172) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153058959936815292) (lf 855758700689211400) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1269899) (lf 1116976278524985368) (lf 1269899) (lf 1269899)) (node (lf 11215908652483279650832) (lf 981884781439172662) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16510599378) (lf 1130534358689366042) (lf 16510599378) (lf 16510599378)) (node (lf 3162411) (lf 909804096448970764) (lf 3162411) (lf 3162411))) (node (node (lf 12013756563) (lf 954857684640038952) (lf 12013756563) (lf 12013756563)) (node (lf 1548475) (lf 119859653066816) (lf 1548475) (lf 1548475)) (node (lf 7181475939) (lf 134705745051690) (lf 7181475939) (lf 7181475939)) (node (lf 3457381) (lf 127553415872534) (lf 3457381) (lf 3457381))) (node (node (lf 120409073868947) (lf 15435874344) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377182341) (lf 126458065109076) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040902862) (lf 138004683096174) (lf 16040902862) (lf 16040902862)) (node (lf 136348502523944) (lf 1071957877524906022) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 1409359877) (lf 1008918476045942860) (lf 1409359877) (lf 1409359877)) (node (lf 2751766537) (lf 112157300195380) (lf 2751766537) (lf 2751766537)) (node (lf 14966989007) (lf 1103473178103300116) (lf 14966989007) (lf 14966989007)) (node (lf 3482023) (lf 8781587002582412951560) (lf 3482023) (lf 3482023))) (node (node (lf 7527046280383705464964) (lf 7379517368183718068248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 169328347742228) (lf 7822284280641524072506) (lf 169328347742228) (lf 169328347742228)) (node (lf 12691900407449987481672) (lf 16443572256) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3522869) (lf 738671708655091732) (lf 3522869) (lf 3522869))) (node (node (lf 84022336846697872777953286) (lf 918834384642424872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864796144299327646) (lf 116561655005256) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 130307497681093) (lf 134702925660222) (lf 130307497681093) (lf 130307497681093)) (node (lf 3375481) (lf 936839987327189024) (lf 3375481) (lf 3375481))) (node (node (lf 4228112411) (lf 100067101294636) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 126458870415456) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 7231790284410349322248) (lf 2007267) (lf 2007267)) (node (lf 11543830572) (lf 127555698245674) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 11074183301) (lf 1117009264881107028) (lf 11074183301) (lf 11074183301)) (node (lf 3020251149) (lf 868404) (lf 3020251149) (lf 3020251149)) (node (lf 123709085524113) (lf 137998775877654) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211535) (lf 8191020978444014092300) (lf 3211535) (lf 3211535))) (node (node (lf 1695883) (lf 7527172385566955733016) (lf 1695883) (lf 1695883)) (node (lf 100617327796375) (lf 954865382698156090) (lf 100617327796375) (lf 100617327796375)) (node (lf 745557) (lf 134705745002532) (lf 745557) (lf 745557)) (node (lf 3162439) (lf 1044949472692011028) (lf 3162439) (lf 3162439))) (node (node (lf 48929945346069) (lf 1026926274868150312) (lf 48929945346069) (lf 48929945346069)) (node (lf 4765294659) (lf 8486457149184428113996) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 138004280148036) (lf 135805726957799) (lf 135805726957799)) (node (lf 774702707851493400) (lf 127557308121120) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 10625756967207516225552) (lf 7822338316140471222316) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127557309112456) (lf 134699301470216) (lf 127557309112456) (lf 127557309112456)) (node (lf 2007253) (lf 693629114103578632) (lf 2007253) (lf 2007253)) (node (lf 1138740) (lf 1071967774337515594) (lf 1138740) (lf 1138740)))) (node (node (node (lf 79791760533807327459983364) (lf 15033491552) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 516143) (lf 9150485880549023481910) (lf 516143) (lf 516143)) (node (lf 14698569923) (lf 134705744887830) (lf 14698569923) (lf 14698569923)) (node (lf 3162395) (lf 1044925282898968588) (lf 3162395) (lf 3162395))) (node (node (lf 9731940489) (lf 9150539907251877609496) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261784) (lf 9150485886046581620800) (lf 136352328261784) (lf 136352328261784)) (node (lf 1008928926708908190) (lf 1130517866820010022) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473749) (lf 936849887629803542) (lf 3473749) (lf 3473749))) (node (node (lf 101165338640520) (lf 1035944469373550632) (lf 101165338640520) (lf 101165338640520)) (node (lf 55531042021381) (lf 1117004865827848268) (lf 55531042021381) (lf 55531042021381)) (node (lf 1117020816129425608) (lf 1130525565817438282) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 10201653272) (lf 882795692824231972) (lf 10201653272) (lf 10201653272))) (node (node (lf 8338730055520019054755) (lf 8412724198492798189612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982089117834) (lf 1130514566271811592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303956300009) (lf 1044925282630533128) (lf 141303956300009) (lf 141303956300009)) (node (lf 102263641948218) (lf 909834882774548548) (lf 102263641948218) (lf 102263641948218)))))))
set_option maxRecDepth 524288 in
private def p32797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x433684b8c6b8066096210fc09f043d002e00590e5217e43346358d0a9a6319dc09f4c6ba126002c86680730c221834305809906b60d041a182c105c203640d981d3039631ac6568d31221a05640ad808900a6311a88cc10f2215445e03e8005027d443e02a904c8d5f029c14f86530e9e1aba875c0530111437e051843d01cd4336308860b05a243ac1a3400b80e6002c0f690cd0016424c308860d0c1643f486f81b303a6073c0e5835b06820b048875113a226034a885d10b01a5445639e8676a21f027487c87b1221e016c039808902b234c61408c6b195a3234034810f01f204fc69891138cee444639e8660a21f1ec4635910d97de01a414080f5195a32346988161021e442e3319059027d442606986610c6619dc0a346b58c761ad2883c5ab192d44060de81c118f930f600483b08f63025c04c8c8a80171844306860b00164402317c74d0ce5002e005809d21f2424c06c81b303a6073c0e587b101320a1c3178c3ca1af08244d94c3d80e6318c6438ca319ba03e421d90d702b2056c0b08c3d17ca016404450d780d2435a882c069008203cc0b090ff80fa42c606990b10c8918be849809d21f2002c3d881e90396073c0e981b301ca1844307827100e60974866862e9a6331ac69a80690876034a317c09d0c1216ac6358d3100d218bc85d8d2ca1f701cc866c2d1045d1ec6039822f05a2342a005c6110c1e027487c8271212618240108033006e433c3d8910301b203940d981d3017e0ffc0d584010016073c87d400b8066433c0f280210c22183c87c827100e6026414390ff00d2433400546858e5e1a12866c23f04ba18bc69690cd17fd18be14380990c1210d42c289f904921a84317865f01a603e464284cd1979002e6438ca319ba335408780f90015440e308860d0c1644061a1834705a20d6a87fc6110c1e43e4138860b21fe0d1c16882e118d543fe01990cf006e182407281d3039e0ffc6318c5b18ea31f412e8585099a27e287dd0fb18d11ec6308860f013a43e413890930f620b4449689a3214a342a87ec6110c1a182c06c909ca14b182c12289548f6300cc867803700421844307809d21f209c43058609068242941a38349017e03940d981d3039e10041ff90fd18d2317c63e8c6318b631d4140809901f210ec266825d0f621ab287ec06921f643f4143809919aa32dc6bf825d01f210ec35650fd8b0a268a87dcca91916347468b80f90502025c087800b8876133400550f98c1607d412c50f782e6129287ac2c10692418a879c27d00d6182c06986ad0cc20d2431983410d2a0b0411250c5a18a1a4a878c1bd027d418e14f9063044943be3a68692a1db01bc04450eb839606b2874c74f0d014396308860f0c1609d413c80a121c9439e13c90e583de0962822c4010c1210542098d771ac63644036842b06be0eec3778d9b088613fc2809044a1c71d3436f46ef885601b40e0863781a6198431986e3075d002e0c686810d0a18bc31b865f0dde034c00583eaa1c31a1c0ed50df8c221834305909ca1bb076486dc0d321b342c434350d7821e435606990d38cc2434631986770281433e0e59096a19b05d404450cb8cf21cbc34b50c98c2206aa863c13f00fa19cc862c74d0c89430e34490c18e9e19aa85fc60b217b028412a50bb88260fea829c0a320a542e631d86988e571d4439550b38d32034c31d8664843f182c30490b2842f085c010821ea16f027c85940cb819a032c85ac1eb044942ce08c81a08d5b0a7c06986ad21631d3432e50af81fa0a7c356862b0cba034c2158d76a15b13fc855c50103bd42a621b8d76a127424c3058347214f074c0e790438b9e410a852c60b214703641a350a180e6427e0f6822e811f01bc047473580e607b4118463f8c7e1cd284ec35b0685426e01180370429426602b903ca127424c84850978c16182484ac09f0341424e1698d3aa123173c2e284a4a11f177c1c784928c870c1c36286430e7e17e283cd0790d8942362ef8602a11707dc0fc85d8a1130c8c23545758bb615d430046418c821d22843c14f05d102ce0598424a0eb41d436250858e82420e3a886b8a10317b42ed862305de180a83fd05500711b4e1a682c70da61b063a986c0a0fb04cc0d5507b8bbe11c40998494a0f31d4c35b507785460ae283ac7530e7d41ce3058315062e0ac412946bb8e8a1aea838c1fd04a511ae05981ac88c3118406d846aa0df007c01a83a2a0db098474c506b83e207bc8305069a0c2419e05081ef04a5181e3108606a0cb18842c150638d261d3435643198c160c7418c50618c160c62302c5eb0c09417e190861ea0bb0f0471a505b8dca41663978678a0af037c0718038a0ab07c40f985d8a0a7110c1ff50518bd61802827c44701cd1c363a6870ca09b01bc1ea808ca097176c30350498c162bd2823c06f07a60232822c3af08a21b7c3a686f2a087171425144a7894e172425050418c1a146281fc50f0c3d30265ff84cd181140e60518367207140f6037810307a2023281dc06f02060f440455039881e10f41fb5037864a187a81ac5cf0b8240ce191861e84a307d412850318bf214cc817c7410e371d4438d502d8b22187a815c117024206aa814c45708be039a813c5d30b9208bc2b650258bca17ea811c47508ee00e22cdc5990b36034a810c2a906520c1211bc1f5046d407e225844f16ed) (ReplayFast.packedGroup 6 0x34f606e860b03ca07ac8d34463a37e182c16083410586323c087816101e606cc03384632372076a231c611237e06b430582c106820b0c647810f02c206cc03381410ce61d3432291f91a920ee428080e501b2142c6a383cb08c6106469e51f982c203cc033823d010547de1a4860b06560b041a08161237e06cc0338c8919de025c087832921a3062c8688682a3eb058407991f486570cac0b080f3036647d611e827d218d0cae30891bf035a0584079813b0366039406e80670c12322404b810f193219cc33c86770e9a1cbc39e86450cc61a0c0c5818d065633ec1fd8c3d082a33dc67f8cf30786010c03f432b812e06cc2e885c5099a34140e982eb19de468c19583e701a547ce01e803f183e068c62051f1851a348a664d1cf1992427e070909ea3df0efc1d851ed81ca448e2b085a8a22f037430590b5044a448c65450c780ce445c3888699044a004c00390c6a22f019c326867b222d47ae21d90a8a3d3182455151e780ce05840a251e58b4a330a86cc0d321b207828f1c43301a5478688a8682a3bf468c56146a58e221a928edd1db193d47761ff8cd4a3b70c0c69146db8e7a1b6a8ecc1ef04e9475e08891768dd31b443745133a266034a8eac05b04ca474e0f78214a3a3197c06951cf814243e28e6d14103b147260f690faa387019c07580a700fe460e86e86549933043c09f4c7b8606091a57ac099048d1ae63a886b88d8b425c08981b08c87017c02d81b082ef31ec61c8075043e182c57a8a5f054a32644d18643187201d463d81770c162bd41768b2d14be0a9410f86110c1e1adc3a986c50612090c14a8a0d04ea068c0bc50c989be2e8a64cc2b9024a05e20bbc21f0ba217140bb918705cd1b1e3a886c6991b019c07981b703b204fc61dd1150d1530de84b8113043e30ec61b816718bd31ee61c891700ea087c63d4c398c86268c64c8c8518722f7411e8c8d19120b5c8e48c5a987332648648c3900de014c04481032306450e64b85ab193d32664d18643219230e40ac82c1029e316c8a18069028a19cc3a68645239a2f7411f823d190e3274644805f03da326410d91c30a8a010c64851cd82ea32328e5c16f094947260b08916857b421415e51c78df61b4432d51c58e2219628e1c0f500fe0f1464946d58e861b52864c125219147061df8c90a37f07348dec21f208546ee0ec91b9a1a21a2a65dc5c50b9e127a63dccbb18f546de3978662997732ec62f816d17b132ee0b2816317c131ee63d8cbb02c2301a321c6432346469419386110c1a0d5a875c0d901c243aa380c5a51905190632087008c8741243218ab8a36b146427f51b182ea06aa321c2a923622f3c2f28642a3630aa48d88b2d0c160c1c36287530d6e46d46929197191946d62de85cf05e6297c48b82b9024a049c24a8ba2a36717142e784e9094546c614d89a28e871d143a151af8cca034a8d6cc8f043e31ba8a2d145057146ae15282b8a3530a9418351a784b234328d1c349234641228d2c60b1586468e55c832916594686890919f8aa6167a8cec2a5056d466e6a184351aa1466604f860b04a9465e0e58346843f072410f4c3b82c2057461d519588821692335c66b0e9e191a853cc8b0b0a325284ed1750c22183430590a7213930266048bdca327111c2d251918882039a8c7c27b04fa339a8c6c44709fd462e1b28018a307014c8c15189847e331a8c3c113219d46160f68214a30701bc044918181b616928bbc071039e45da8bfc0e50b4945f6356917b884e16928bcccb7036e31d28bbc2d302ad450e8a18c5b036a317a8adc1b3195206d40db8c8b043e31a234fc74d0d3d306e8ad8c1b184145d62e2914d22e7173c252517181fe02228b7c439085e109c614863ca2db30a4639803d02c201f2879c1eb21e642944d1516b8142182c12a825904b6079487951698c120fec6148401007a02a28b3c1eb0aaa08aa8b2c0d32223444485a51638e7a1a528b0c10f2211457e0ae813ea2bb08e411e8be4a2b7098412f8cc8a29b182c0e782d3068d450634590dd8e7a1922866c06b047a4502319d0930502002c3059153229a43343198071039e087c1698c890682329c1a481b522b6055c0ac817317d2019c86e515b843e184408881aa8c67002c866914d18ce18cc0db8ca6a2b316ac67f50cd8c16024c04b80991912339c0e590cca29b03e465346338016319c034909322a60a0406986610c6619dc653914d02c6340a8a6d14d22af01a40a0515582c207628a9c43919ed44260349108a29b041c087914ca2a303f4069514f8ea61b128a6d0cf1911452e07283469853182405183fb1852104c6b4514981f203d45f05147856e451684285f8a28706dc0de8c849837097460d5141807e01f235cc6b9056d44fe67d85551ac9194e3a78652a27b0b0485a513b9912155464951398e9e1a82888d1110d2944de0359120a26b06d406980a9226719743a68650a17718440288053035d30f621e90ba8c7b10d421c8d648c771ba4069863d0ccd18ae34986990c5618ec32286e7187944c633080d2a25f16ac68c512d81a61974330862b0c6619143718c3d987a0202895c0d307621984894c73d0dc5449e34c87110dcd4496035806d19ed448e0f28258a24307ac113511f8aaa446a85dc09d0c1242ea88ec6110c1a182c2e885c505d20d6c1a0511b86ca0eda886c5550761)) (q (ReplayFast.packedGroup 6 0x1da125c067225901de1998077001632bc1258077239e002c19991bf0c2218343058c8519520d5c19ac3031589092e1998cc300ce46fc03b83330016473c6198caf0f6206cc07280dd0c12092c654858523ca034c330873d0dc60cd464a83ff192631be1ae836723820eba19ac303066646fc03b91cf0f6206cc03380d30cc61cbc36683350582473c308860f0c16427c651827104ba271a125c7b11872092c6544c5ba2c231a2125c1b30606092c350874f0cbe4794069424b8c16092c14a8952866701dc8e780e501ba1844304860d0c1e16940058357186642a4199834b053635446868d2518b600dc0f683ff04e2350c2c2892898b701dc8df8c8f239e1ec40d980e100ce08bc16082d71a8231bc21c816122310cce03b80e50b4a002c306861106ae42a48e78c33237e183c3058c5b0666327c69189c104e207b403b91cf237e476c64f81b301c2019c1178d3b05820b5c1988c830d9605840878b2d8e7a34c2199d1bf00ee473c3d881b301ca038406e80670c122cb4356823f066608bc66491a5006e07b42c291dc866746fc03b91cf0f6206cc0338b2d01a6198c39786cd05820cca62dd1bf00ee473c3d881b300ce323c6a88b2d01a6316c3564b2d8b322cb2854c29720870a644b14c5b847e19846678c5b0e7a427c6378677058234460b08c988c7b18f46bb84311b0932c632e80d293830d2c18189c098b7333c69282d7213d30ce13d827f1a1901de07285a500ed30963d88c8b03d61c022cdc437192501de62d81cf00ee0cae195828b051a33ba195cd090512354203bc0f518b6073c19591bf03660374033860b00ee342464f8cc31aa2366c854809701a619743a686450b36348c12c81ef19c6469c0b68d988b3746fc64f80970366019c85480d30cbe1d3c34080e501ba1824181818b031e005400284cd1b0a0fec1ff8d7708020d9c89a8d6318660efc61e86ef1b2101de07a8c5b039e0cac8df80771a0a352c64d859b1a3a0c0c61284391add30962cd8d1d03d646fc64d80970366039406e80670c12034c32f86610e9e1cf435086e3049a16146bf83ff1ade0d741b3855523de356a2cdd1bf1936025c0d980e501ba019c304860b04b200dc0f281ef07fe33746bf823b086a1c042aa8d6e80ef03d462d81cf0366019c30886090c1a10ec1ab80771962025c06986610e7a1b8c2cd8c25194e33bc6888cfa9a7b0d2c58f4c259a7a08f46124d3d8c1a18440e7835701ba182430581e51a7a09646548d171a230d2c679c4cd163d309621d81b300ce025c06986630e5e1c3c330873d0d2a183430881cf06ae08941608c251a2233cc65b84cd1919309621d81b3184a350a688c34b19e7025c21d91ba996318343088c5b039e0d5c21d91bf036603743058c89191e3214645823d0696096441081e5237501de306861118b6073c1ab843b237e06cc04c80771912323c64281eb047a0d2c8dd4c25899a13ba579c6091a2e13345d9459b81ca037403386090c160ffc01b835d06ce09646888ce72086345203bc43b01ea06cc033809701a6198439e86950dc6197c3a786ed0d0219743a6865118b6073c07280dd0c1217342e2859b07f60ffc2b7840106ba2bcc1b38449187a32c4612807722d1309604b8cf3183e010c0544077812e019c2aa9121076201dc1df9135184932c60338ca7196a32c4821c55523dd2bce06e80e50c12316c0e7843b0366019c04b80d30cbe1d3c34086ed0b360ffc1ae86610e7a1b8c5798ca7197232d41e1910c95e70cac62d860d0a2e037430480e5039e10ec0d98067012e034c32f874f0d021bb42cd83fb080219743a686f30ca2182c821830315e62bb428391690aaa33fa821cd471a82141c1e184508b37025c21d81b32086350c26685850b35410e304860b060613145734c5b8656410a380d0b3044d166e1f7801503190cae19581d118ce08f419581d118ce074c6378c5f0ba2171417580e50b36468c646870121e646fc62d8097051203cc0d980e500ce445c34c87110cca193406983e7085e10e48b68c74a22f0a243058225065225522cdc32b03a2319c87981d318de0a2407280670b36089c2a985a91906155463950f381ba182c0f281eb04b231a22cdc067065607440e98c6f237e316c62f80f3012e17442e282eb03660394308860d0d321c443328357234a166c380432b8656447487981b305860a2411e91c5021e019c88b51e5887232d28e2d1bf190943ce19590f3195d46ee145806701ea034c330873d0d2a089c2cb8b2ca1e70cac8dd8cbd223a08f48df8c85012e06cc07280f523ca10ec8b590f3195146ee0e98cae8e771d4439d85b8a22f445c34c87110cf6051a8dcc0a7238a1a6288ec32b194d3236304860b23d20ca457346498c122c7a197c16119190cae197832b0c9204ec072911d0b4a18ca324c16101e6019c8dc868b0e7a192433b91bb047a01f28ddc1610366019c0028140a373058407981b303b1469e033823b008201f2197c32f027617442e282eb065646fc07285cd234e169464f913b0ade2ada8d3c161021e3232231c30306610cbe1958463065e33ba868d0dd0d610cbe8df8c890656058407981b301ba019c30581d921a21a3419783030e5e339c359825904aa07bc12d8cc7047e0a7a868c10f012e4342231d1bf02c203cc0d980670586323c08791ba86570d24195846323ed) (ReplayFast.packedGroup 6 0xf8c04b8067030e16946a8800b087235246578281078a06d40b680d30cba19843a6873d0c8a1b8c03f8009075d061e0c283e3012e019c2e685c50c1641146a8856f08722bc414086e30e7a198406981b5030e329c2aa823d12a141160c285a49af70b841a34af18872019c578835d06ca346c89f91f90769346e3048d0381460ffa578c43900ce0ebc1db83c50aaa340a0c2c3e3030a111c6a88d1b0b562bc268dc3e3030a111c6a8843f0b9a171468d8d47001633fc2b78555047a267a6b6c0d30cc21cf437183c306ca0eba68dc185088e0f8c614c5ab1aa12bc621f8d6887c703d41f148039af636442c285cd0b8a182c5788cfe87c70f8c4018d1b185135662d28d769853061422185a50886060c3088d77085e30a405281ac9a37200c0c283e31a360a1421c8d59088616926acc0a30c120614221807707f6025c0c18611208a06b2401c3e3014618240c2844307fe0d9c03b84ff07f610041ae8d1b050a025c0df806701a619743a686f30cc21cf437188030ca214048b48d6d079a1142401c067075e1ffe1e283bf1ab10f8e8f891611aca061468d91f10c1201dc21384ff0606182c21a842907c60f9c56b87ff100616946c8845d01cd47f61a58ac2a2c310c421591610c7947ee04191f7a28207828f8d1f11a360a1404b81bf00ce034c330873d0dc6197c3a78303099647e48fb83aea3f30f146be51f78d02025c00a818aa3bb10fc2238d909a3706fc0c280970c12182c8ee80a308860ffc01b8d1b04b2060c3088d15085634648f4cc3d0359346e304844301460ffc01b860b04b2182422180a307fe0d740338d151a361b8c39e866101a6470465151dd830a464c31e91dd051a06fc04b806701a6198439e86e323d2473c68b8d15239e0d9468dc067075e0f1468d51e9a3ba47a48f8c4cb1ac947a61468097037e019c06986610e7a1a5437191e919f644fc11e8227002e0eda8f4c09700ce034c330873d0dc60d948e291e9075d47be050865d0e9a1914033860b04b207bc6638041047e02048f4c3c51a0547161b2806701a6198439e86e3238947760c291931b0a18f469180a121f20c9c19581bf012e019c06986610e7a1b8c6bb8d9986ca47741e28d98a3bb019c1d751a58586431a8b0d1951af5356e033860b19ee34540508259047a079411344c5a32a46920c2c185098a47c46b78d5b22c230b46a591dd1b3647bc1438439012e019c0f58555047a1c02616d161012e06fc616516181d603dc8b04c2d9b360a1c3048d6f0872028c03380d30cba1d3432885ab1b1230f421e90f31859356e0c284c51b3647c46b784390146025c68e90f91a0a0a2c2aa80f523d2352c0df80a321f234146ad8d6f047a092a6adc6091ade0efc1e18d5b20723622578c56f0aaa2bc28f8c4c5099635fa8f7c00b1a0947a604b807700ce182c05090f91a0a09641a3828b03ca07bc1608cdd0476089434c87110cca034c8eec1b5197947162aa83b6a1e7097c879918a8c6718cc67551bf868e0b842544d51a12635426b1c0671a1235dc6b1823d00860efc040518b807a02aa696c067047a42d20c2d1c1232a06142d241898852019c1b281889a23019c0c4c3c3076106160c48d7f1b12037c6b78365078634b46a581851a3a34448c59100a2cb42d48b6862a9a23182c03b8347078606246bf83650852019c8df82c11afe10a407b809700ce1b8c372873d0e5e198433c80d3050634141708cbd1a2244620c2c0770c160d1c1608d8901ee025c03390f904b234140f281ef19ba08ec02080810c8a1d343148019030a4592696c1891ade0f0c1b280df085203dc04b8067037e34b468e828501a6198439e86e3237f0ec48b6c5530b4134b6033860b21f2096468281ef0512468c66e46efa2da034a0c4c5a5031213342e285cf088a34b4254462d8c16028412c80290c5906268ca81888c5b1844307860b0142095412c80e703de46fa0c4c1890c5a0a148e086eea34f019c1e183b48ddf025c2668d7b01ee0704033842d01a6198439e86e30cbe1d3c3408d650786062c00a83ae8c5b13340e080970c5a46ec3778d148c5b35ec21691a51ac906260c38189238a469c63e80770c1618b46a5834706860b041a4832f1979469e8e091a7099a47140c480770c1644646a1834706860b041a4832f196d47160c48187238a18b46a5918ba29a34d28b2cd89012e10a48c58d1d050645928c5cd890852025c8b5462d812e182c1818d1d014243e48dd82591a0a35fc0f281ef05123374020862d232a3622316c06701ee10a4069865f0e9e18b48c58d6ea38b469c2668d2d238311142d24d2d9a86453469651a7899a0c0c8d38d15237635928dfc10104f146ee30580a104b200dc304844507fd469e18181870ddf465421b84cd012e1824307860b234a028c22283fb07fe00dc1ae8367084a029413f86ef04b244b2377c09701ee0f0c37751a580ce182c65b8d171af603cc05090f904b20f0c67d81ef051233548d1c0d3047601048b6c66121ba02028b0cc2d187a3622896cd1d184234642668c3d1a2d01de07a8076a23b0c0c57346678cce034a88ccc7d099a31d288bcca31a1a0a1c6a8510d8a0e13b2879c40107f5429e0ae8140a13f019c0b081409a6305dc664d0a7193d0fbe2c283ee99470a148f843e98c2206b2199c2850606005400b819107d2093203bc0e50b4a))) (q (q (ReplayFast.packedGroup 6 0x70c6418c7515e716146344af18586457a4adc185193e32242aa85c50b9a15bc14680f7084e019c0c3888d01a6198439e86e3234d1bb607980f719711b7e8538c52885f438c3224405830a01dc304860b191e34340c7c09f18d606820c3c1c3038e31f410f8c9a830b03d40c2818f030e1014849800b085e454a0c3c1850c12182c36f911d030d19961a58ac0830f063c20281870cca3542324cc8d0c911b7e0c78187030a10142628665887245a2319c34b0c91131630886090c1a354469180a121f234241ab8cc3047a0d2c4ad4405a2f6063e0c2818f098a002c2028609131918b6033823d0dbd13160c7818700ee182c1a384c504f618b48ca82c1012e33fc1708c79021e06f4884462d898a09ec03b818f0c160d1c1608187012e019c11e90b50d321c4433280d3038248042d244c5830e063c8ca80770c160d1c16083430692019c68c80a121f242fc12c8cff04b6079411e827d20c5063e0c2809700ce18cc0c791cf1866034c32f874f0d022bcc2628d410c6618b2262caf3098a061c319809700ce063c8e78c3301a6197c3a786ed0cba1d3432881850c122bc46a38d5123f2350c0518c3d087a43cc6114af195e618cc04b8067031e473c6198af095e7063c8e78d0b031e473c686863318660614308860d15e632341ab864895e7473c04b82c105ae316a262c1870c66025c033818f239e30cc069865f0e9e1a042628af31a8e11042d485611a9d2bce0c2862d812e3522262d1cf1a3211042d485611a41063e0c78cf7030a10be304823d1319063e319809700ce131419580d30cc21cf434a865f0e9e1a04217818f060633bc6a8823d0aaa44820c7c185012e063a217c5c5098a17342b781850c1210bc8f48cee885f1314319809700ce0cac069842f23de339a217c185030e131461485c50b9a15bc03b842f0c5a18248a68d22885f06140c384c5185217142e6856f0c66025c033832b01a6197c3a786ed0c16037c21f843d15e60964217825495e7348c616855515e530a62e285cd0ade182467f914d1b212bc6069865f0e9e1a040c28d48898b1314319c1bf036a32ba262c633098a09ec0c2809700ce034c32f874f0d022bc46a48cee95e3198439e86950882019c11e91a0898b061c0c286090c1633fc2628d468c674654319494d88021192319c1870c1633fc68c8d470512028412c8255037e10be0f2825b15e1061e2178186898b08f44a64405847a18ca0c3c405030e1312578c09700ce034c330873d0d2a061411e86ad044a0b0464644c58b5635da202c18700ee182c2028347098a0b4469544c58b4a01dc30583470582025c033844719ee35bc11e827d038245ac06991111a2910160c38185012e019c26291cf0b4a30cc223844523e235946a08d1501a6197c3a786810d421bb4199840507d513160c385a5012e019c22391f119ee3504144823d01a6198439e869522da33dc03391211ab5061e26281870b56424a0c3c4c51ac613140c391cf1851061e2628187012e019c1958af11ac6034a578c6610e7a1b8c57844c58b4a061e0c38d63098a473c0c3800b1853445c1e1809700ce034c32e865f0e9a1d3c32286810d42331c6bd8303185135ee0c2809700ce0644002801301020a5c1234cc78b56348a0c3c4c500ee182c223818723e235ec8804187888e131403b85c50c16173c8df8445012e019c0c38445098a473c1e19204898b13146638d63837e30a2663c4c51a5a025c03b80670c16034c66386610e7a1a546b1834721260b048b386329ac713146968cc70786090c69681851ac6480c6774d63812e019c069865f0e9e1a0432e874d0c8a06140c1823d208a02042aa80051aa2476c0c84d2d86560a048494cc78c1e184406f860b089213144a8825504b207bc13c8037012e019c069865d0cc21d3439e86450dc6331c2d58d991b09331e30483fd082a16ac6b14951a25e348a262c3c300ee019c3058447098a03340e091f11a0a0d0c1a3823d06920b0436f91651a391b7e06f860b04b209540f2825b20c5131636f8243231e1b7c03b860b098a0d1c1608445012e019c06986610e7a1a544a88d2d19f5254604b80671ad91b7e30584c5088a037c1e1809700ce468c12c81ef240e09f467d8cc7008208fc04086450e9a1b7c4a85209810219143a686df075d481e06f860b078601dc1a183492346095412d844500ce034c330873d0dc616843568553047a062467d51a399ce09f411e916d20892536181894c898b111406f83c3012e019c3059209240e09640f784c519de333c13e91a2898b0f0c04b806709894826222809700ce061e13d818701a5481e2229205812e019c68684c584fe131406952038c12182c88e5201888e11046c44c2d830a025c6cd8d1d185a47e46bf51ff987607828fcc36507dd47c60df81c11a95061e8b686610e7a1b8c32f874f0d02062468881871a8547a68a68d50a2d3060c308863d23d235a28b0c16d03b545362aa8bb29ab31b843a786ec885f109c215842f1ab144fe05080e687f7028c1fd4af180ce0f0c578504580ce034c32e874d0c8a020400387009a930c0c0c74af1875e0ed41ae83651a3644fc6c24951a2da0622262c0670cbe19843a7873d0d021b8c1d78187837e061404b801506ca064418184c4830b03d40c281870b8a173c252914d1a550f8e2d28d50830f0f8c6a08185830a) (ReplayFast.packedGroup 6 0x1a4a36fc4cd0d2719dc34986488d330294306861106ae1124654912d0c651a4e175867982e645c2332c00b0c12182c5f58be118120c0c33246778c2217442e2860d05ca0d4c32443ff8c1218341ff8cba8ce719bc65c8d8901f2478a337c42922a118b630685170c1232a468e8d190b330d2c266850716351016085818a87ff111c8da43e38b0a477a195d1330155068685d808c830f133488c82c31a090616266920282ef332461c41418b0a4122066c16f0111032e028917080ef1334886400b82820f8c0a080770c12182c06580a30016068401a83ff08860d0c1a383490582061a005c0cb0146002c06180cd0282061403b86090c1632240bb8c8b06860d1c12c8349058200dc31683fe82ef0614644823d0196324c00580cf018603340a0817700ce17342e291c1212615bc89d90a5124e4484872862b187a0f0c64b40cb80ee182430580cb013e068401982590196087c0a0832b080a424a262c72f0cdd1016005818502ee456c2c291788657050403b860b06860d1c1a482c12326061e304860b013e01dc0d08107043e002c0c3832f038a32f20c3cc5f037631f2065c00b018603340a0818500ee019c3058c89047a032c05090bf04b2096c1a1834703ca43d2065c23d030a3254005814100ee182c62d8c8b068e0b0406586990b4a168438884410aa61b9c64b81891925002e0a0818701ea0cac8e0800a8657061c05180770c12182c20281a1006a0ffc21384451a5a0caa202c1870282061403385cd0b8a3224649823d04fa1314849856f08721554612879922d5061e0a0818707c701dc881418781ea01dc304860b030e0f8c04f81a1006609648c743e3830a09f46444187830e05040c2817707c6166484943e3a2f6061e0c3832b8c12182c04f80770342041c019821f0282019c1a1834704b20d241608c3718a60264069865d0cc21d3439e86870cee076409f8c5e830f05041938185192a32240c38427086a0f8a0c3c23d030a325404d814100ee019c30580d322d61984645873d0d2a44f41a34141830a01dc03386090c16061c64791ad013e087c0d080f5006600d408381130282350c1ff8427088a10f4221840504b2445c6a88d4b0132071436f80d2828306140c391ad191e1824305809f00ee06840898c4902ba041c013803301ea05dc04d814119de473c6868c330b0a354431e832b038a464c6a5432b80ce0cac069463d88623502195c067165905060c28187235a05040db8cae8283061c0c291ad191e1824305809f00ee06840898c4902ba03d486686450e9a19cc08380670281061e0c2832b030e473c61991c10c7a06e4848821f190918f630480a3030a01dc2e2860b0b9e18f43498c928c7b182405180770b8a182c2e786ed0cf218f236fc0670cc21cf433b85ab0dbe31e231ec18500ce18f2376c18500ce087c31ec7b1193e03d421c80d30cc21cf4371863d18de346a31ec185193e10f4883418786560614033863d0186033c0c384431a3642441ae8367043e32446498c890ffe010c11e92088c7b09fc304832b0146061403b860b0c7a324c67b80f5043e068411e8113189d18f61958609014601dc2e2860b0b9e18f4349c21f0cf3068401a83ff088612a231ec27f098a06140338c9f191244ec21c80f5047a18f468d836719220efc822862b001e089a31ec185087a110c4ad8c96898b061403b8067088a46ec68d803506ce425c6488c931912322c02183bf01ea08f404086450e9a1a4c8d0432b830a05dc376832b239e316c10f8c290dda0cac8e78c5b0c12182c04f80770342044c08380f5043e328c31e806700ea184430684c51aee31d46288d1702ba026433c80d306ae47941a5817911b919e603390d2898b1bb419591cf18b61824305809f00ee0684089810701ea087c0c281771946019c03a86110c1a026c57984c501a610d41f38c5902ba0d5c661817906962362262c18502ee473c57980670cc21cf433b84c50b0a310a262c6610e7a19dc0338d30865718f4616821f18e61bb431e832b185a1824305809f00ee068408980f5043e342c376832b0c7a30b410f85d10b8a0bac0c281770cf2090c578843507ce1312578d19904b6026c304860b013e01dc0d08113020e03d410f806701a61974330874d0e7a1944322867715e2305c8f98c671882029c0ae8c1f00fa09948c44c178136019c06986610e7a1a5432e874d0ca2096c0c28177047a1ab42cb8c8d0e0208a41f2800703ce0b0c0558c6304ca305a33cc6791aed18f6376818502ee331c8e78c5b043e03d46148ca30c79320e1a581d88c7b316c304860b013e01dc0d08113020e087c31e818502ee019c695809b01a6198439e867715e6320c2c28d31a14e3162641c0671887429c6214af395e6320a695c0671a2e31d4628809902ba4352663c6ed0656331c690c5c5043e45ca663c63d030a327c64a8c89198e06e46424cc7813603d48e24c73838606e462f4c4f98e6331c6274d0b99f631d4628823d198f0b0c0ae90c68ddb169422391bd030a111c0c384410dda109c0338c95192e324c13f809b1ad931ae1b286368cf31824305809f00ee06840898107043e06140bb8067013610d42c28ce7188631a40ae82c3027e19e4397866301a603cc6544c5b830a34c2629cc69065e32a2596c22f0cc20b045964af180ce320c62c8af11a1130b60c28c929853)) (q (ReplayFast.packedGroup 6 0xfa607c8c8286b306fc03582c319310d4688a86ca866b13fc23c84da86671c44367425586b2185c1a8422b8da21bc2066c053019906863a6867e830f09f407790b504be46e20c2c09501de098402380a682ef04240ad813e8283182c12c40d380162fba03bcd2100ed032e104903080ef032c8e7807702ee16842b08c9c811300dc1d44077819601cc005808917e601dc08181a100162fcc1ea8d4e80ef02246a180cb239e1ec41ff91950c7a32bc0da80f9239e30cc6a0806d01a6198c397870f1a8e169422380771a950226306861106ae032c8e7860b011232dc68b834b06690226065860d0c220d5c11581870112061485d8141045642ec03986110b8a173c8b891cb035507560f6821a828318448e7860f04ea0c0c08180730b7a173481e808d07aa15240ea81410c22183c13a860b1986306c4e041d583da08620c2c60d0c220d5c8e78c331a46473c654834b030a347421f80f9086a06fc3d886090b8a173c68a806d01a619743a686872156132c27f41858c1233ca044c0cb0c1a18441ab822b239e061c85d81850112182430680d901b646d2044d1cf0c1a18441ab895100e617142e78089094a05cc0a781d51a7506163168185060632f41a58254830f4654065860d0c220d5c11581bf239e30cc3d885a501b6111c1f4862d030e0144339865f0cc21d3c39e86810d421b8c19985a1239e061c03985530ac2118c1dc808c88c7118c1d88d728457473c33291930455132e0e884a488c710c42148d6887cf002c60641878c1a145c305806d1a2a35bc6b48cb50606141c3fe40cb830e32240358c950136323c13f8c390c2218343058357190a06e41a580f901960f9c0bb8c9f014210d48a184cb0d5a096c2cb825703ca1c021f3cc8f191230e423183e70c65118e07c81b900d6026c06986610e7a1b8c223859f0aa6446c64940cb830e323c306861106ae322413f8c8501f2325404d81b900d6326c2cd80d30cba1d34343834b00162f74065919502ee02842318c9c8997002c5ee81030472321c8878c9c8197326c64280f900162f740378c9518721824306860f192e145c2838b1b03c20f940ac8b0701961082123c0572075061e0c38d43012e32bc0da82472336353c6928caf01f233bc035827d01a6197c3a786a11aa2002c5f9806f07fe040c1ea84cb011a343400e8462899709f40058bf300de18440f585850492097412f8ccf184601548d8917088c7040c03786110c1e182c1ea910f011a0084028827904ad0ffe6a885ab1a8d091e6779193048d0f8e03780550119091e8ca8caf036a025c07c806b04fa352c21980d30cc61cbc38784cd221a351a0eac60b06060f8a0c3c18704fe18442e885c50c1a0d5c12381d519f632dc035834b01f20ffc6bf81d105d631d41618a7683ab091c306861106ae17442e281d503a20bac265864884ab18243058ac1158613342c28d9a848f061c13f81bf012e18241238cfb1b0a32dc035834b01f2118c1ff8d7f07d2029412a84ff21561a34397866322de034a12ac42704a90ffe65b81bf012e47ac069865d0e9a1a1c0ef85051af9091e0c3824703aa0fa41ff8cad00162f84028806f0b8a173c33c84a487ff09fc0df80970c120d2c07c83ff1a12454c2cc84ff21561a343978663224a034a2cccd09087e45621ffc0f9069606fc04b860900d60ffc21a80d30cba1d3434390ad04ab01ac050860b087e095412d82650b561ab411c8cd887ff01ac07c834b037e025c30483ff09fe42ac346872f0cc6034c2188d7687ff01ac050860b23ba095412d8265215e08e467141d58c1a18441ab81870c120fa41ff866f0696166468491531a0a133440a81d48cdf0144037860d0c220d5c2e885c50dbe32f22ccc60d0c220d5c2cc81bf012e03e4035827f086a034c330873d0dc61834308835703aa10d4035911f1add16666cd84cd0c650ffe005860917c2302469e41d781421844307860b21ce09520eac27f037e025c30485d10b8a133433b8649163e0bac0b9890703ae075427680d3236e1c3a123c60d0c220d5c0c3827f037e025c65d822b00de0fa404e80ff01ce10fc892895106060ffc337865f0e9e1a0435082470026132c0c8424781fe014404e860f048e093412d8585017e107c8238d9e87ff200c6b4422b8016182c6088beb17c2161418191fc830f0ffc30580a104b207bc12a825b04fe06fc04b818719f6335465b806b04720d2c07c917c830f0ffc8bf860f0c220284305825504b207bc13c81e5006600a412d827f037e025c8bd8187088e039c07f8698830f1834308835704fe06fc04b86090d3203fc07384410a2e44940c38cff194e16646824187812e06fc13f86730cc21cf434a860d0c220d5c2e885c504560bac32484cd030e337411c82248457025c0df827f0ce6198439e869522da08ac11382c10472055c0b98ccc8d33002c5f48be122924574035834b0d590ffe8bf83ff08c7345c18186110c1a0d5c65b834b0c162b121ffc3ff088209fc0df80970c221824306860b06ae118c6738ca706060d2c07c87f715862b041f384cd01a6341432e84ff0e9a140434381de88c70ffc8c984628d27198c069446380d61834308835704fe06fc04b860b0cca01bc1f480510d320c0c34984cd197a0d2c07c8ac307ce034c331872f0d9a118c0c386791a691a4e028806f0c1a18441ab85d10b8a) (q (ReplayFast.packedGroup 6 0x358e72e81651c890bd631085eb05ea180a63cc42b078631e41da4d5b807a101c0544d5184f609f47404d4b80be04e21f6c58507d92f660268bd89a930f2c24584c08cd70f2c245866b00fd351e18683409a8704240878e468cd719ac0944d41823e425269ec7b10c8d34ee03490d49a6b018c01c4d318a5217c42ec424984f607a412e82489a5b06dc88981449a57072c187833e9a470c3c12b4d2186860c346114d19866e0aac1894d15817a06c2688c51d0a653436311861e9a17188438b4d098aee1c5a682c4930ba6152267fc473211d33ee27983f899ef116428c4cf38e261cb21d5c2bb0b6a14da1d0c3a100460eaa677c101017d339e02e841519c70d9c1d14cdd88e6125a66cc473092933561cc849685cf17cc1734ccf87261262664c6250a21331e2e9854b0a92018c1b483a2998711c424a4cbd8732153a364c4f109ad1aee36486bb235532ee2f9814f05cd32e61b98492996f066c26b4cb58a4e00e2658c7410bf532be2ee862c995b11cc2494ca9826e125a653c5270a4a00e2651c19b193b11e426b46d5863a187a1a6c6d50699326e099849499330a941844c97813602646474c918e861cb2647c51f0b15323618791968dcf01ac3739129217244c40078226990f007c10a4c8587f6340c1b384249907017c10d4c7d8ca61b8263dc3b118f310bc040473780d21cdc82d81468ca3011403480ed014e05dc3178650866309fc1a5833098eb177410d4c7380860efc1d88c6f885e01fa633c4fb18c711e426a4c5f8b22108a604c0a71812076a62dc057208d31660b8815698a7070c161813e98a311e427884d4989f03c4024840d0155312605e81ac988701040404c418a5a176261cc7ff074530de2388492986710b43754c2da30602a2614c1d102ad2bce0298af298470d0c1a2831f18453096143913098470aac8304c1f8672039a348c1d3209d083e0f482490d22083a60dc471211d305e285845098230d7c1d74c0d839e01c48c84c098ca61a22603c4470b4d300e336865497ff06840c6480381f201144014bfb854a0c125fbc40d01512fce081904c9007097c4014bef8c5e09ca5f5c50b03b509ae136826b0c3d25464a8864497d300dc1d24be18dd6199c32286e917c12f96325868d03b52f860408bdd80120eba5ecc48b02512f568358214965b1bac8704af382ea43b2262c4c50c691d3607a825f0e992bc61af83b0958b073c561c11102ad09ce0de810f22ad09be139861d04dd2b062a283a6938312ac0ed418b821e06d432a86510cae44540d0868d027e062c0ec82c112b70c041a4833e92a318bc39448d98202106405f4815a22a455a401c2490d4a196405347ff86d60da42ec46918d221a8a3fec05321d91fde192871e8d5f03bc02382610d5d1ec632980a68f33096c23147538be60baa3a8c5f305c91d3e89383b08e9b00f4053459f80ce167a357c0950d5d061e04a818686570254195470180d61c023a2c0ed226918ae036862a8e7b06dc8824739813231ea1f7c09b07dd13be04d91f8887710ec27747378866446a397c095238518162ed860482ef06dc0bb4729836e427a393c1b723e91c962158d108e4702548c5471f80be085238ec3cd20b90206033808080fb019c03e407f80ce01fa041c0670105062e04b818a844b01ac11240ab812a02aa124c0990491063604b818c8323025c0c843b380da0eca1d8c06d0761029e04a80a687db026c1f643af80da0eba1dbc06d076d0ed603683b4844f01ac113422980d608a20a3c069028d050e0348142828b01a40a2413f80d204fa1f5c09b07d502a604a80a8815b0254056424d8132093238bc5db20a1033603880cc8e2b1d1439247138e8a1c72354c7510d5118c639e86308e0f1cf438346918e7a1a42336c73d0cd91bae3a68cb08c531d3431446d78e9a1baa35fc6d70d7d1aae36b86aa8d3b1b5c34e47118e2e1c52387c7370e4d1c2e39b871e8b731d4c2dc47098ea61ca237ec7530e451b4636887128df71b4438546f18da21bea36ec6d10db911be397846e8ddb1cbc38746d98e5e1c22346c72f0d1918e63a786d88b731ce42dc446f8dfa11ba00cc639003118d631a80188c6318c400c46298c5200622dec0f300ce16f2371c303037e0a1419846df821e01a48784405836a1012367c0ff00a243b2366c5e90ae91b2e2f5908c8d43028483846078bb6181a34cc063208d0fde05183f6817f027405f454b8bba152a117c073045d0fe605183f887fb028c1fe423380e608ca118c073046108d6039823484b3028412c42538142094a128c0a104a1095e0508256862b182c18a46018bb6180224ac5df0929135e30484d689b3182426c44db8c12136a26ac60909a9055e0388156811701bc045409180de02422a4c5dd0a9115462ee85508a9b17742a6454f8bba153a24cc5df0931124e2ef8492892f177c24b408d80de0232301c5db0c050c5e30583168627182c18941418142050234ac17123ad1a06081910e846f01cc11b467f8016304233cc00b180d19de0058c028ce7002c5ff466f80162fea332c00b17ed198e0058bea8cc3002c5f4465f80162f9232ec00b17c119260058bd88c7b002c5ea463380162f72316c58d0c3d16f68e6807c880b025c202459f8a160f348fd459b883211922ccc6270c3d132e07a90cc88c709fc07c834b053d0ffe31283212059) (ReplayFast.packedGroup 6 0x1d160378bd30c7a0ee4032802b003613c4661850f20722b048cb83a31b72370c6dd84010832469c04d84311b421d146db517f80de371a6dec06f00e609f46de47c98dca44a482c9131001a455a3c9c5010f26113c1dc80e301ae01bc3e484691c611f263c983b901c6035c23487c89c7f148c2a54745808e1d12445c5d30b8e12923e5c2391c191f26227917101c601cc0378e091c7612dc8e1888b0aaa169c71f479f8b061604291854e8f2746e43c9844f077200a48de83c50f3e138c2fe87410e92420c388850d09ba45fc10091c5057e1f2c65687c8a39b147429845bd80e23c647c28161036e01042de51cb851246928bfc0e301ae01cc03884691e323ebc7c28161036e010411d85bd8b7a0d240398faf00e23c6439382c122fd1e7e8de83c5077e46e43c9844f077245c407180d700e600a42348faf200247147c2823b0f3d47162a28c82a37b45c48de84b7112d46f622783b92379470e25b84ab10be46fe2f7885aa37b038c06b91bea373113c8dc91bca37f11a480451bd8772038c06b8469201546e61e2844f0772038c06b846920311e4e22783b901c6035c3c984691dbd462e84182be8f27113c1dc80e301ae1e4c2348ed48f27113c1dc83bf22b23b3c8c5879322e2160a3c9c0731d860e642a28ebd047613943c9518b87720efc8ac8ecf00e63b0c5608ebd0476462a8dbc02b0036177c2ee83a7189546d67f283c51fb1456e1dc9158958300ac00d8ac09dd715148ad4eb380e23bac0ae8eb299ab11c466a51b185860a2469651ad8b2202f4212463b8c760eda1f5c36507d5469e0708027224a42528d1c0e1069e0d128d0c6b90e8145a61068538980702a4601812898f7005c0038c7a8fcb0c7c8b447958fca1e528cdc64521c60eba63ecc7d0151465e015801b0a860e9a855d0ab0435464618e833e98e70d7c6394f6980e601bc703823f1ed1463e039806f07820f34703518b89c61e528c4d09f056d45fe07080711e323fce16183451fe545ce07180e100e245ca8becef11bfa058479b517b8bd6216a8bcc07300e201bc7058ef702c23d02755c07300e201bc8bc8dd102d63aaa8bcc07300de05940af8dbc90b701c481e47e590b6088c3f25173894a11e427f51719aee038c070807109fe17ac23c84a4a2df45bc038806f1ba7386c0b18dd2a2df01bc6f3516d804e006c09c46d58c161b528b5c01b005216342c8821c9a2b0c9468a5169833606aa8b3d08305711ede10282090f6d45963808017076d457e2c78550a2b7006c014821aa2b3038c06b8468a2a7192c37283c3075e002403f433183720cc28a8c27d0e0118ae3158226a29b174c2eb81fea2930c7418a514786be0ef41d751438516089a89ec493027144ee1d880d1044d44d602880ff011544ce06d85a6a25f1054896c36707ed133e2679094a24f422c1175125863e187a890c4cd0321447e23d836f0bb144760e1814698cf0fcc633511b81fe023288cc5111aee40a288bc325035a06c40899094a22711141b783f89a330c6c68c511180e201bc0bc510f80e608c401780e6a21b1d0438d8530a20f182c18d861ea20b178c2fb510388e2417e2f985d88e07189482f46ff80a6023a2d9c5ed0afa18021d5c37b0756123c2d985b70a6e427c15c43ab8dfe1c0c38586bf075544061bd90f98a3e14c2251c5f3094543d623c84a8857b43d438585330b5e16d415e85f8a1eb1af43a382bb0b6217e2879c61d21e306b40d58059017d42ee29190ba99c7152c2a4806319c5439e2f9849ea1cb165c2908586a1c30c942c880bd04e943561c383970071434e7018f91219b0efc7c947178c461c5a85fc5230ad942ee2b985489d0f098474350b58146027c26c50af85721d2e35f874b0bf542b62ee90ab8b1e187a853c09d014209d4137858f0fd54296299909f8e161af2846c09d013e06ba831c5ef09493ef61028fbb8546451a795c3e50b0d3a3e28f8532903b0274016801d013e04e40d7481b8146027c23984da902f0c8c8384813803a20460178214901b00f403e455b8ab61762404c63f0b591fc629185d88fd70074017821a8fd311a421047e78146027c23c84da86ab202401680dd02ae04ec04e809f103a1fc43f3906306a91f9e06e809d013e0cfc361c32303590d56361832306a91f8e04e809f0fc318740d646c38d861ea619290708d873cac83d80a30fc21b0c40984ad0962206c4068c510a32116440b84e110211b0e2f282a9013a028404f83291f763a3c16386c30352420c09282b904be1ea23f0d07b01461f9c25684b10fd61f84628851908b21fa427087e29e57028404f8f2b1f7a0c0c7e646d38bca0aa419486d28fe300b406e8157103a20248388617064a0c8c19f87f0903b027404f817103511fc605090510fe220743de83291f7609144495071813a027c0d650638c2e06b282ec09d013e06a2828c5eb0c0541362f586230c0541260fa8230a08f017405f496792fa25b41bc8966a08b053c81ec471094940ee309860d03fb07ec0fe85d8a05b17640fe90609d030c946774d9f86d211c41d48573074518a603581e70c51366e21a83650aaa0eda6ccc5550769364607780f91b4936260b281449b0b3f441e48fe09aff01540454d7d8a7235ee81785f89aef01c42534d738a3e14da6b7d13f01ce027c8304d6d992216226b4c36508620f146b2cc6f075d))))) (q (q (q (ReplayFast.packedGroup 6 0x1403e47578c4a145232cc3c31fc1195e1e68fd48c7b01bc208863d078238f2208c3c5082118f60378e4088230f0c80c413d8cae18f46df87570a3218f46df86570cb210441e283bf00e601c409e8f551fa23c2c7d180f302c206dc393823d04fa469416091a31fd91e0e0f58700827b18f46df86570cb20f14208807300e204f48da8f631f6a3c7c0798161036e1c9c11e827d234a0b048d18ff6827b18f46df86570cb20f14208807300e200a409e8ef7238a08f47788325034e39941308782827b18f432b8659078a1e4c039802901ea04f47a09179238a06dc7b58041047e2f9403e413d8cae19641e2863d1aa21004207878b0832096c3df813d01363a7a3c5c657047a1e2c6044d91841a0afc6c3d09f0a711e2e191878a9aa30ee46c84c09847a1e0a3dfc27d047a0f140148401081e04f473b8e9f238a10c439e8e7c827b09f411e80f5078a0194014803d0156195486e916300fa05848e28f3703ce354409e822488230ee41df83c518121d5c20887be98133b0c6ab4411878a0efc00583b901c6035c039807100ca00a430f8da91e163e8c20880f504fa3d542328fff036e10042c8841b0862094c74c8c091f851efe1e283bf0786002c1dc90191b0e400430f85431d9a370a32cc63d1b7e195c3ab85190cb21efc8064283850644da3dfc65700e219647888f5902c203cc0398fa70f261efc7fd80431b4e08f403e4da780e23c447ac81b702c203cc0398fa701c2192c34681e106921c9c1a582c1068a3fba32cc63d0cae0ee4038806f079619648da8fcf02fe45b47678d9181c6035c23246598cae0f2c6df863d0eae002c1dc80711b223d6c78a8ffd1ae203cc0b081b71b4e36a430f80711e2a01cc7d591a31fe20a248d2823b0cb23e0a6d4c0e301ae3af26d3c0711e2a01cc7d582c10e4d36962f990449b23195c1e58dbf0c7a1d5c3c983b90f7e3d4c0388f09036e05840798d5300e63e8406b80e308ca002c393823d05820b0c7f58d9106920d3c0f0861f0d16106c86e880d1d2936460708344981300f46e547bf81ae0ee407184651b7e18f432b8757001600a476191c5082e187c191875918111e2e14c878a8eb308f47b447578772038c06b807300e2019401480f50eae0f0c1df83c50eb208f43ad9003202e3c7480d91c508ca3e1c7b08401083201040db8d511d451d6e31280e100e2143c7ae8f190e4e0b047f947599f66143c7d7475780e61d5c7d4850f1b6d1d5e11e87a28caf36fc31e806f0052195c3ac8e331b6e38c471a83c71c4647143ab8df68eb301bc01487bf1c7639041dd842b1c5247146fe851900e601bc70581e700e2376c07080650c4a37b40db80fb04fa08e43ac8e21068a0b0411291630eb644c23acc27d036e0194161834b044a1d6485947bf80de01cc01483c1077a382471e8e27238a37ec3abc2390f45195e038806f0cae05fc8b7877e8caf0ee407180d708ca36fc31e8d770f26195c3df87569aa309f40f38261065602ac1d6865522c6089a3dfc06f180a2fe41de8bf48eaf1d5c200850f0d5a0ee4038806f00ca00a43df8e331bb637b46fe8e29036e013c6c8861f0822164420d8e3704a636cc2188d5101da37c41954d9180de37f40398e0b04720c8c604c78b05320c943c147bf8eae143c35683b900e201bc3df8dd71bd637dc0b18e3518121e7c81f807300de381c07082390eba0bcc178878b05320d2c3c191911c3d30260378df700e6381c01485910836094c6d78df104721e0a3dfc3b900e601c403783bd1c0a37546f48df51c56079c0b181b70f7e187c208858d083638942be8dad013610c42a980ed0fef08e48a847bf80de01c46ea81b71bea00a419281a7063e095c6d680ed1be2011c60447578d5a006c014916b0e3e31d4192903e8cb300a43fb46578f2618f46df8d770802103c20c841707723b0c32b86ad0f7d195e28786ad220e196432b46ad80e2424232cc0290e061c7a32bc3490cae0c8413c46579da201bc6c8807100ca00a412b87570d5a354432b8df71b9e37f46f18df9036e369421890da8caf01cc038806f008e02ac32b86590d1a1ad414f82391c1637946e88da582c606dc0f04d5180e601bc13e827b1c011ab60378d9100e601c40328daf1b4a369c6d88da91b4635440db823908621ab2768c06f0052096c12b8dab9be2369c12e8daa8f7f1efc81f4df184be09846f84ecf87323b368df917b0af11efe19287bf0532207a761c02b0036177c2ee83a69d7b105c2324dcb84be0caa6e4c0270036177c09c4dc583360aac18a441181c6035c20884648e971d2c8d54dc38056006c1d3858d07451e5e3cb8f849b8316c415c4dbf8f2621fa6dec741210641da6dbc0731f4e463c7d24745a0160f34806463d8c7a01bc6e087451daa0f3476b477199861dbc27884df0ee11d16037863d1b823b641dc915b1dae0f2c766802b0036330c27883a31b6e10640d4463d8e8a0f1477187450f260ee431e9159077e0f0c7678dbd1dd63af26dec0731d861e5e11d87968c7b0ee43a283bf078a0f0c31e4db781c6038406b8027212a0c7c2cd81b08c7b3b8466184f11dba46dc037863d0056006c2878ed1232e0e8c20c91a703511d160378dc91b6e45c42f586211b8e18041e083bd1b7a37143a28dbe9b6f1e4c0378dc9222201bc8bf83c1077a37146e58dbf1b7a1d143b984bd10f9) (ReplayFast.packedGroup 6 0x3b9610482bc9dc300a412c4d0d8bb6343276ccc9920f2467276bc597173d3b560f7854e9da30e442a74ecf8d7e0ae26decdbd20493b363c990249d870e7475ec2130a9d3ace1ce84249d47080415f4d2d80d234b23e2c0650f893a6635f91aa904f01944134e7783ea0962732c56f0af538de2f28a189c5f409450c4e2d8c1644922cfc0f70b3d061e03581869c4303dc8a94df581e6458263cc0f718f11cde0e28736900709ec4014c53813a314a055c047015536660e09120993f177c8814c95887236625fbc0f117ed1ce61428738992704ec8d943ef886a0fba277c43109dd10ee0e3843a8e5f00f4397476f839a1dba42fc04510bd322e0e9834482ef01a40bb472381d61c8a644c0970136325464980991916473c64491bb193e17342e28df4899f07342674e1f8c42414270ac0512235381e179904c9bef37dc70380be9c130fec1fc847306ce125a703c02104a538162aa862a9c03066c26c4dfb8336135c2eb90609bf3025c04c8c989bef036c129803707f137d62aa856f111922163dc858f110937ae0cd887c9bbf15c43004ddd85560b926ecc2090a65375e019801f043537560f682329b9700441d74db38baa15b26d6c0f50c5536a602a91849b470d7c1d94c7b84ba118a2d4c4450b5118ae63d862a98b3111c0e984fe96a33f747f485851f7d1d165a8859716a91c762f885230ad110462088e3d0e3a3902208c4110e8925961be837b12c91dce01e8772899f04842674c5380de03fc8274ac180a20f5488d49c183ce0a24112421983de086243ec47309ad214e2ec87ff0fef14ac01c47bf868e0d1418d90608f2f040c1ea808a8efb07d4129477381d634f403e477185a632323b7c44309a213fa3b6c11922ed1d7608882cf18b11d6e2f785688eb3073c1a24755a11608c23a4d1e103211c461e3840d009203c4215835f228e1b8489486390dee0e0425784508b3744a41d7450f80ae0f4c04543ad8bc6147488685f8827b15548a1406580e201cc1d68065027a143c1e28ef700de08f409281791dda059c3ae450f80e201bc09283b91bb60f041de8dd91baa37746d4859b1b46143c6bb807100de376c5eb8649024a40fc0bc8dcd1dd605a46e78261064a1d7a31ec1e70fed18a60928cc28b7b06dc6eb450d858234aa265d05b076d0eb62868065075a0f0c1e284cb00e63ebc3df90170a3201941e183c50eb5132e286813d075a0574084812500e201bc0bc87bf0ee20ee403283c5077e04f409290030eb2166c032813d007e0f14039901b1f663a8c808809506ca132c32286291dd63e1a286c50d075a04f40ae812500e201bc8b8876e8a1b0ee407180d708d204f41d6806507860efc1e28125077201c431e9001094e13a43aa8ac10b7a17f43a487110a191d5603884a701c603843b645bd80e63ebc56087968a1b01cc7d78f85047616f428643ad827a04943aa83ad0a1d1db666c84fe875b1d541d6813d02be1db43b987778c4214623b9c06f024a01c43b7c1790ef91db63aa806f027a057c09280710962314a1d6c13d0eaa0eb4032450f998645c442984ab096221f21d6c15f077a042409283b900e201bc0bc84a70d5a1dcc28784f10ede37a40db91570cea19f488a86530dd21a2c1d6876c8edf3b0c2cd8da9234e1dba3b9c77322e212dc3be476f824a06a23b6c3bd0772038c039806f1c0a1db43bb85550b4e38b23b6c0e301ae01bc2a983b708ca00241b2840110be38942098dac875b031c1d68777237e27043b74755827a04240328125077201c40378dcb1bda05e40db875508560eb42188e3b0eee455c71b91bf0cea1d643b786531c520ddc026876d10be104c6d947559b9601bc09e812500e205e43aa8ded036e01cc0378e0b021209f46ebc0f91a75372e037813d02b637b22cdc0e301ae166a6d7c1b718e304248ab4951838a455a3acc02b003619be207903919b20e8a185ccc30745019609e8065061604940398f3d047a3acc037834f80e205e43ae430b80ca01c4185834f036e3c3c1e68f10869f019409e816700e601c43378fa51e1e04241a7466f80ca04f40b380f3007e0ee403980710792113c0ed868b21ba19b403e875909963bd47d08fab158204242418128869f2544265430b81c201c46d781b7036a06e477e8ee51e0a19bc1a7830b068519be6d781b700e206ec7898c71027a01bc33781250772456c81f8dcb036136be1dc80e301ae11a4032813d1b5e1a2c86e816700e601c46eb8ef5021220526ebc167099536be2808065027a059c07981da80cb01bc09e8e1700ca38ca42fc0ed015101966ef848300de122c71184ab00e2375c0af810910be01bc6d781251bd606c4076806490bf0ee4015801b074601cc0378e0700e2375c67384191c5e38c404d842904fa03f442f8d3a9bbf01bc0388dd702be0494629c17919861dba42fc1b71bd5214e42984b710bd10160228128867f19b4341406580de01c46eb81b7021201cc70380e100ca076c3458689222a43a40bb8c530582387c1a7833f06020c2c2028dde980701140768c029be3174c24b4dcb81c6035c20d84649b870b040a24dbf85861c9a6dbc5ef095102ae13080aa9b4f1d1c2fe4d5189d61b4433e4c09848a4082320c6410bf92f965f28e1707963f3a5f2c3c5077a385209ec13d0f7f13a46bb4793a10a0ae23c5c0f5047a09f43758d3b0c8a)) (q (ReplayFast.packedGroup 6 0x8c1b38bd520e6153a5adcb5b21233acc2bb831f0bba16345c287e90bfe48b40cd9091243a45645ea854f071611e490d5159817206b21a2c34506293b5627191f099c70c7c0cd921d1d6647ec15591591daa469c24082f119c53b5618f819b23f63acc2bb82ab0bda3b5430a8602a41b138c5d14ce3804248324aeceb323f625743118b8516f32de45cc4631a43a18c467150858b2e2efa4aec95d140541ae2c6831f210a0e441ce87e920d5257614c829712b948ee30a835aa473138c91c5073863e47cc30581ad21e6027406d9073184637dc19a523989ca28da51dca4709ce28ea91bd1fb246548d61a29072a463110c1fc4ed59daa4182759ceb323f648c4919c4e316cb13945b25231a4622de62738b78a46347ec5cc4ce399c6331c26d46a38e8e1c3c2ab4631a412421415882b321a907a60f486310d462bd2917c6150aa14896291854c8ea7053c3a94ddd866e377276aced504a62d9e010803707452d6e8fd8b5996ce2d6c27284dd16b1482690e90690a951fc62ee87f096632cc42728b38a0d70c7c90e858d0a92152c1c5906b2411487e91288e8a2a312b425884b511c535b66b685f89537137c2718a9a9d670c7c8a8921d0b1a3acc1c8854f17aa02e402f81ae9d67487c8a89089063e48742c691fb245a11e463384db08d23acc5ea854f19ce06b2759c58d01723aca916d12123f6261414b89f2a457489c52452298b1a008c05c839d1689489e26f8a52a44b12bc2598b488c8319045cc84b7167d488e5cc84bb120145460cd91fb2242066c8a84b4b955612ac53f4641895a12c45a5448f8c82123a910c2a30bca0b1290fc627170948762ea8527234d486690c8b0ea437182c2ec917323d5483609c920ca43312dc57c4b1b951e12c453d490d89c6137c58d48e9921a23a425588fea3e703748f950918b1a424470047e9813a028c06a80df0fd1009604f8025241516de2db90aea42f47ac18952158052039a909c09f005e469a3e7c5e50bc62ada3e6c7cf0f9a4822908c44d089e28b22c4c5210b2e162251fc4e5147d28e651c8a56a41f11342d6520d863e06aa51cc4e509ba28e2905c315062e02848f55209863e47ac01c9207832e469a8f5c2b1056600e253ac52703fd29ce53a90e514e52a0e27284dd15052d165a2842293eb47ac4fa52058252430c0ed51fba3f611cc6f5819b09b6110c249839924070d9c1fc52018bba182c15885270bb1239e25d84b720f6239a6eec5f31bb947f609981b0a3f730dc1cc8ba69013112c40451f9840a0ada842c549210a1542751c1251d4547d629191a0a3e7074c83951f189ba2e3a789c58d1e252e162ee858d1c592d6e5c284e116b533560928cd4950b2a6c2708a84a3df415410a51eb89c227828f4c209125147961068d7d091a0af28f1c2052005478630580390562214a8efc623220d406e68c8337203547761cc8492a3b713745da51d786ce0ff28e2c4711e11470e2f28ab8a37b0e6461b51bb824a0af235cd0310e8216d435c4d7d841a35f48b48f058b6246225d4cf050bf92dd65ba84e509ba2db25bacba909c22dd28d0c60b23412da627284dd16d146e6106820912452eae106916e96ef2eac27084dd16ed2eae5d584e516dd46de2f8852b0bb12ebe5d784dd177546d610682091255292e51d84e1149546ce26e8a56a34f094c8304a4d949a137452a4ba7974e13742728b70953b2a9426e8a9c974f2de42708bac96e72dcc2708ba6a34b12dc8c885329243083449051a38bf6125c3a0812522cd46861558c9ea32f124c1b98d7aa32340bc2fb518f80c20e928c2c12520ed45fe1b9812522dd45e6102898ea2df42cc6b94f118b623c42852d0a5057d18f607c863ca2db049466c516b977a13945be516188e62e26031805f092d2d7e5c484e116bd456e5c784e116c945662ed860b055617b42ec4ed59daa094a8a9c31b01ce094c19c8312951b2a3426e8a8ea2a32e3c26e8b989af735ec87c49bd841a26f28a1c4df09ce2da276ac5271da944de26f84e716e132c6151873b19614496103903096cf137c27384e316cd448626f84e31759446e1558d19066e17b4177877d05c94436104892ca2070cf489f4cb58aa2152c1ce8cb4a1b7082448f50b3a13e0afa848c31f0336135c2e985d720d2153c20a81aca10b1754834507988f2439a3f8c5f30fe141161068fdd9fba409280dc77d1bb9405e2f185f8a0230834801c2a3056d37ee18f8dfa9fff0c6c155833706293ff6222856e9fef427c15d4ff3887a145a7f7c43d07f13fb630582ab1a613fae1eb805707bd3f7615191a09fab17bc2ec4fcf86da048482b8d029e3b036c78e4fc38146408c249849506ce04bc01c4b459a0610f4212490991ca2d1425e890891cb12dc25d88e49f670e6c6544faf864234327d5c065106d20d60328834906701944194fa98f3e15427d3c0e51e393e9609291aa9f47060c64c4fa1806a008c09c4f87a20a29727c2c32705893e0e15182ba9ed30e448d64f6188b6039a7aec12705713d662ed86210c3d3d560a784a69ea7064c0d64f418bde127a79ec4b116853c7612c80371a052d1e25684b1168d3c662e985c7093d3c4e1c890ba9e2346842fe4f0f89ba2942785d11f1a053c262f5849e9e0b462c3a04efd80720acc77bc47d0bb1032e28f80ca9b0b361470d4ef58046086a775c5bb0c3d) (q (ReplayFast.packedGroup 6 0xc7c0cd8ca309b613ec482812514b63b34559476389c60ac43188b9c8e631d8c8f543398ef60ac439886310ef20ce426e8b6913ee2934238907b18363ecc48182171312160c0478b41040a01ec6ff477b856218c43bd923724891dee158863109ba1de45288bb08ef30ac43188bb524791d8e1c491a28a6f0ac431887311795146e2728b7a856314dc5e185370a360acc15882a10bae1dec3ea8763092a124c0928133026e0dcc3bc8d730f661ed44568039097a0e144ec47798ef6146c2eb8763092a04dc09984930faa14dc15888bb0f9a12f41c28a328ec71d8c3bc87d58e6214dc5e247bb8712124a3bdc7bb0ef6422429b851b05560a843ea820d0fae2a3c24384891ae51f5e28f85e520611f5629b8a028f771f8c844477b8ec642243bcc5370a360aac501820d1fba2ab23b1ca570a6f146c15982b10bae1cc429b923f0ec612542498133026e1eec47384bb070a1de43bd91ea8f77224c4488915007212e41c28b528ec748fc29b851b05561d8c3dd87d509ba2a7c82289f88fab0aac15085d7063e066c65b84db0886241409291c3215d1eee29b873123b614dc3988891112648fc28d82b30562175c18f819b196e136c27d8905026e00e427283f516fd1d8e29b87630a3614dc3ea87d7247e0acc15885d7063e066c65b84db09f6241409b803907ea28fa3b1c4dd149d14de28d82ab05660ac42e582a10bae1eec5508b651c1241ec29b84b70976216c24a8493024a04dc1b98d730ec627ec4524d73841a3fdc6b9453789ba14da704caa11da92d963dd87e38a360aac4d98a190bca1f8c49d4aa18a360ac42e585d7063e066c65184db09f62a84482813710b63f0a550c19b0a36175c26d8ca30fce1eec2e5924d154212ec25691731202446c5b24aa185562a8465cc4e313e52a8610684e31fba2a624fdc38500711eee65c87bb0a360aac39889fb041a13749168aa099731cc478787bba112146c15982b10542175c398831f1bd6066c26d84fb120a049409b8a61103632e43dd803907ea13944f24cb9841a0aec35e870b197235ca5d5c4e5148127ee26e89fa920b125c0d784151c11146e28d8bc30a36280c5d5851f120a08348188da79e0a14ca5d5c51b0e622f123fbc5ef0bb214a629487f694a3177c18f84730336180c2f98a26920b295c28dc4dd0a351f8e28f91248a37294428d8339247e41ec23887e31b4e12ec66184931156241409283731755369e28d8339176e1f8c28d833914a2147c4908d6f9b4e14ca29bc9fd1546179429b47e3a47e146c83d833914a226b452788b9097624cc10387e28a6f08344fa451b863e48fc23885370be6177c301819b14a235bc3058c9f0a3641ec4fe8907041a12ec5d38c1b16863c448d24d6f863e11c42f985df0c06066c5294bb5863e066c23c8ca3234e136c27e84fb005200dc1fc846b1add289e18f819b24a2328a29bd23f144e2ed44fe8bb508e22edc551851f041a0a8c15b86bd0e1632e429b4a27a47e2ed44d68299144d2ed618f925294a3137484485df0e62182c9278471067229444fd8bb5041a48b45508d190be607f412952539bd6066c928c4fd0689493e3989241941e2cbc14a89a4a47f138c91f4339863e484c19c523f9daa2e8c28f89f3247e42240cd8fff153217948928984a47f138c90acb1923c30a644f950898e622f1427191e08673066c8d3831f033600dc18a8339194611e427d84db242a42241fc523783360c7c2eb82ab196e1f9c27e9234a3c31cc45d2502d8baa1d6a6d3c70b1b4d1f8e3f185fc996317946584a4b890e12248b749f58bee1f8e8178e8e8e631cc43f1863117791cc63f18bc30e6240b43f18b5913ea491c5254731863e17ac816851f0fc6176c318912120f611c461b917b183641c47d9849506e60e240979237034647840c99085094a055c2d9861521f21c6438d87090e62161c2d683e108921082890d1211731481e18f8033240d261e4b884e1130d02e605c81b0a05b176c18f819b0bd6328c23c860309fa0aac159902d1c0e493a88dc19b063e0fd491f91ea9ebb0a8c7ae47e3a23618c492086231daa45ec3f18ba6a21b0834886511ba482381c2f5911b0bb60c7c0cd8ca308f213f430182b3249f055c924524d89c62922490c209124138b60c181aa8fc7176c71685eb183611c461b8fb30c02330c1c4857d025e1f8c8f0524ba13e3762924c5eb0949443688689b2a48f08348bf524589ba2ec28bfcc3722fe330a920d241205a137492152378bd6176c18f8471186e45ec09b92370c05490e14c89fca48340b426e8b1ea05b176c18f819b0bd61f9c651847909fa180c15592348c07182c81691a685e30bc430146ab841a45a413186ab0e4148fe09880b9035d48f627184dd170d48de1c491eaa45b400c84f8e8ea43b0a8c90dc20d231346247475209853227e28fdc5210bce165c7b0c2230aad114e2298f60a3e30dcc61b5171835606b48acc059027141ce25c8b3c86e311ec1b8506b88860fea759c47b0bb12f5621e83fa92bb430437046319d6618c43118b85246e25725adc05d035d18c675991fb063e2d6c916819b194647cc8b8906b20e60d142eb85cb09b6028c5ea8630a0e7066c18f8eb3194645c483582ab20e64822848c2051319338e86a854897ab18543004b5b863e42445ad819b1946338c90e91f3068a175c26d844307f2) (ReplayFast.packedGroup 6 0x2aea53fc481033229fc57dd23109b529fe26a84d707f2066482b4195832a135a53dc2a9144529e653c8a7b095a29fa564c04118f12a862f889db0bb127be4f78df3047a3d9a54fc4b715912a76102919c952f3b548904a5183a6129a527c0d90685292e16784a493f717cc77b49d593b212b44ea49db855a27ea46cc05d11b112ae4ed8a01095627c2517d07b05fd27ee15780388f1f01943c748e193f6238425d8b3893f712d425688e28f1701ac3c549f988e6136c0d18cd891d3487c4749073172d27be11f82391c05278e70e823d1f3926b686a89158be611f415785d88f9b408c01c812f0929190632087cc920b17cc8434855817a108241bcb4b152d1f563ea8aff162e12ac59147d5a43212c42568afa8f9b2d5c5d284ab17891ece15a87fe8d93018409c4115822a045c2ec4487816206b222ac48109ad0eae0cc84810d910bd679e8b8e857b44dc8ad419785660bd40cb82b10c4a14543bc851908b20af440b83ab09621eca1d5c2b10c4a14543bc8519102e116441b8338832f0ac417a8859057a215415886250a2a1de428c82bd102e0c7c3058f591c0e106c0d681b1032e04e400d833885eb0bd422a85df07560c7c15592130562182c66184710be6180c42d87d488ab0bd41d58455122a0bd41d5845517460a6426f8b1c88ab0bd41598455090e27cc1d58904890f0eac3e69227090e35f23ebc4df163d1f3628f8a49041a40c42d8918888ab0bd41d587d708aa0bd41d584df0c630a6458f44558a3e0ac418f860b174a3d643108519083606c4524812507e7083485243ab85560ac418f819b075611ac83091a7062a115401491028757066c1d583f287e3108464283f120a50bd615982b105ea18c41c787cd13ba12f483d88b08f9b0acc17a863105620e3c3e68b55097a41ec48b492188e2465a3e6c2b1071e491c51a84bd20f622f2318c7cd0c621f5a48ac91513dd1f5e48289f28f9b0bd415987d70f9a1d8a452c4590a251f3645287cd096228d490e8a808faf0ac418f860b033606b43eb841b082628fc70085c1207d229615884590fae1f3426f8aa3243a294a448c8b7097a28ba436c4871af520ce41984b1096a2292419c9d5097a22a217ac2f5179e20cc53047d7863e066c1d583450bae224451f43ab85620c7c8f9851285eb0eac17a82b087570eac15887d713de216448a47d78562216448289ab13720a8c43643ab85620eac17ad07b05e90e3e67f838e87570ac4159885907561f5c1588859244e083452543ab8f9a2e8a159c2b1063e182c1d585df0566189430f89210b2526266c382b692430eac15e82b29067283c90e8aba857b182c15885df063e18944c4861e85670eac15e85d70b960acc155849502661ed62528c29093d0af64d683ab149e20cc49082bd093217f41b987410e3643e48b487b509c2278a15ec921024a294415e820d137b278c27089f8906726b41d58a4f106612641b985fd0e821c6c87c853922d247a2419c3ab135a29441d582b113f60e3c4de831f2426177c305883308e217cc30187d58326068c3ea49bd875626b452785fd14a21d048418629137929462fe87410e3647c487c4a4f935a0eac5278a5f1986147c903831f2426177c305813708e217cc249885b06e6214c298902f1f0d293e52f83ab149e24845264a4f935a17d41d582b113f60e3c71787410e3643e41b9849902660be42c18fe4871f0e3c22c908f08ea146430a841f20a6144a526ca4309c2294a4dec2b9057e0a8c4de48e78486239a51fc19b09b51dce13087728fab0ce43ea492185620c7c239819b234e00dc49049fb85620c7c0cd8deb234e4184235877909e600a489f49ad935a0eac5e78cc308e204942498a6106e646d48b749ad85620c7c3058f590b2618841d58989986e105c28c49219bd633ec26d48e787c2162a472c2ff05d1161e28f858690d7137c2738b6c875718c41d588e710d6239248ac4df13f121ae435890589be27f2435c51f10d6489a473cba313e6147c4358a4891cb137c52791e513f121ae1068d6e8c632164158453786fa14da1d5c631075621aa448c0a3246921ae158885910a90eae158831f0c163d642c982b110b21d8c158862110b20c7c3058f5905421cc428c841b03620494915886b24360eaa436ca4910d7462410690da8faf137c5db47cd9492487454c463185621f343eb863110b313c465147d785620c7c30585931eb11f363e687d690ab2e9426f8bb88fc7189428c47d7974a137c5da8bb88fab144c28c84f70c2a184c78584208f9b481c18f92130562182c7ac86210f9a381c28a851909ee117420d81b10272008400d91528f9b2ed490a82b1042e182c18f86211eb21f3422c841b082e06c409287d50757137c4d689d712420eaa3eac4df0faa0dec5a147d5a0da3dfa3e6c51905611ed69048b1c8f67209c19c477b99de14623bcc31f032647ca3b1d0c9176d15d62f486210ae91cc63108cf687e70c7c90982b10336469c235802901ce0fcc2798e008c6318c426f84e116c518c65c684e716dd14de1bd8b348673117422a80e685630ac43188bbd056218c429b83390bae139439884bb0ec641ec24988e5071e23c23b1c4e509c6175c91e885910aa2d7447d819b2236136a398c4dd06720aac15085d70a6e0ac431887630ef22da45268a9d10da21ac7d985e50e611de615582a10bae)))) (q (q (ReplayFast.packedGroup 6 0x495e8718704995716ec2e084a4972316ec2e088ffa1ee32aa1f1c6130a02146447f83e3197e1a0465043e3820622740ac8b9107c638540468ccb183200ec0b980ed161a318247fc6130a32140444e85dd0bb6012c47f8b911c2a160c0ac8d37185e05cc0768b0d18fd2e4644e815907720f542608d370e0a05cc3178daf18fd23fe2ee85db197e0f542c1489d91fe2272523c5dd0bbe2e444bd8209148d49560cd8ffe91ff05ac0b481250bb623fc17f8caa91ff2ccc3678bde913b22742ed85df091223fa44ec5df113a122445b489d8bbe49542449227113949562ee85df11f7122447d5253885e210a928c1e7249f09f41135247882a0ea263ec0f11086101c63e4f0581ee3c1288cc4f90a290d362f2834c972713dc88c48fd972612ec47e490b895a12d44855245854a09141844f618bce3d826b6c5210b2e35b291fc6fd0d6d48f6810824304e148de2ef9036a46b083410e522d8bb215bc845922ca467093c18c4be980422fa2916c2db045d489e104821ca43f163c2a549fb93f600e21b6c47906d937fe7b687cb1bfd3db611e823f1ed9487628381dea433019c07a827b0d251abe1a5827f0d5d484e0f68c82a1a33c0411f90d0a41317cc0a784a4a40b182430f4b0d821206dc902405180a22c32903c05b19dd47fe58d836700ed440688084b1232147ce6618061092547a62f285f8a3cb16342a851db83da0b841174e05887238128e1c0eb0101199e0dc80fb0ccd40567bc82391f393eb67d690070aaa40528d8c4f107f5456e4cd8939041a24aa52cc205040e2962780c04122b5374e020807e8d67077c34686b29b9f374c0b681611e0120be6e7816d105d373e6fe81631b9d469611a823105b2422a8d1d0551905465e22184d1225945ce1e28ee2a2df07d42b08230a1a3434414f515b847e01f28a9c64b0db21302892c36508620ec2890c03d00fd442e06c80e508c9440e21e9202860f0aa418350eb8132025c73547b3806e00d43d950db836e47fc09f50c982b6394236ed0990a31196e36e865aa15f015410d82150b1e15225f5c0fb17d542960fa822ea11f04448758156a113014c09c47018022005c3804c178782305a843c367246141ce034806b059141b62798ff309a9369e18d84d709b6110c1b38c1f24151ae60a7817e843b08742d78da6843b1ae42fc408980c6022410e5045829612921b7c5d309ae136c1b79230915b110c1fb48a9a08a22b425688a8a0bf27c450084af115d411625d84b513d540be81184929fef0cec12a4fb388fa12927c3c2ed04a93dfe829849e9ee7018c5b24ef18c4218026d6c5551fb121fe13e8dac8ddf019c377478581420274137878490c710dc8a348498856451a421c43106ca0eba41ac10b036a0632418c505037637d2335c03f0cd5051e0e28146905f0584778482381ea02023e8c31f06291f1635690328f27218c3c985eb10fe20d460d84e510911e4e43185ef10fe01943c988311836139442147938b9217bc43187c5092601943c9887f0fa2139441147d186e601941cc83ad105d1e4e2f980e301c235dc66184ff024a32b41b983930fa20a8c3c990168fa30eb43f647c581c603843e98d7709fe32b41b987c507260eb43e8486390fe138c4314f6f8baa171c1744f3d8b1e37c42a74f11872632b2710c42b1c4136be0ad8dae98bf02f462f4ec38b223b0a65ec58d1979314e0e98c52815703bc0554f0f8c421452717c58f1c5d2ce63058b3885e317b431082f0902b057c40a4f0b80d646c26efc06922151f2603487c88bd317a46ef474f8aaa1d3c09e4f058792010c03f4ef78d2e192c003c07d000e089a6b2c1611c420f0c82c8729002a00146b24b95a0de1b225a3c06107450d361a685f896772d1c59d84b717293bb612c82769dab02c413c4ecd80ae023a75ac09d0146108a759c09f0146136a756c1530949371e0a982e893f7276c4fd41238b92172c0914025863e027c05080dd18460092586c0ff017d2c16292838d0a9120b66e38b0509ce2c323bac5510a9614941d1476b8eea12dc25d876a8eeb1dd425e882c9d1743a43234e878ace1762599c32303612cc659884e309ce2cca53cc5f10ad920de53c88369cfb11cc23b90949c5f149c108854a833306c40d681131a9504ae0cc812b035d38261579094965f1f9c53f803895772aec5974e018be63aca6f9c1330a2a06a426784949bdb13944984905842a07b44824deb89e214526edc4f11939371e26f84e116052b960998cd895a70e3423a849695a32b4457284e115a52b4626e84e515a1361e2388fb29afb17bc77b4d739d0e3dba5bcd23316f133fe84a81ac96cb028c5b24cfb89c626125e2c6091789321e643825d04c23a2a643ce7d04be3dca642d09d00ed2fde4a484e71295272e4e484e313951d4e172875305fd2f164ed8bb488ab066422a4bb588f2417a362c61f0d8a06b219ac33509b12e5e0248bf6971b072408c815696ff072c84a4b6f8066321a5b6c6ad035a06c404f8b390226461c030807716cb0d9c01c4a9f953e2b342588ada953f12b454f4b5587fa14941b3854e96a72d2c75a8dc702c23ab2469c8d3095a233a5a5cb411bb6059c7764b4182b605746f64b39806e00cc3049095219e039458dcd1b00ed0db61b683f694f32c6c25b8a78963b386c11e8f98962f45cc6bb4affa462127a55dcaf70652) (ReplayFast.packedGroup 6 0x1e4637822f00423ba48764c6f8ac631ba424c5631c8a03640ac92c11b4243b40109297045d158e42485631b424b0403c484981b208bc010884902b243b49608da0909308d49548e57045e008406c8079011a4294727809903f208d40d98e6308720a1c3ad83b91c920f5472d80fb24dd158e2b185531c9239842b08e631cae132c39cc1631cb9132e21c80d918b639541608e490e72396c1ea84ca8e7310e41af80fb077634b41d88e530dca072c0e990591a86051c72f456381b208c411a8021058243b404681591cc205167248c5b07aa397472a8e571cb649ec82d884880f3368403c8735046a392c94f8e451ca20b440a240799cc2368403381b30aa615842b18e631cae10e403c8e45039e07247298e471c920a3404b80f318e6474472a9139257a08bc85281e51c9e0a5c39c52bd81c2037460a8c13045a4a7c16f81511a6a392a03cce610ac2398c72b84391b4201e4948cda1045e07b411f8e4a828b4af472440799cae398c2a981b30582051433e86e9076a0edc03c8011002a377c14682872522394a963d2a9046129460e78a50a3db47b473052c58cfa1ba41da52c39cba39240b18e45039206a2376c6ed0dc94b0672e816d1c911cf616090a51c9e0a1c04c822f03da392c0fc8021046a16540d980d90e7a02341dc8e57087249bc07d8e5b07aa1d6a39ecda10e7a4afe21c8e56a57b39846d080f31ca606cc03392bd0582428485282351c96393c2b08e571cc610e495190dd2002374a95ece611b4203cc72991ed1cc6395c696c1b3051a10e43e48d2d01324aee0088e4f076e154c82452b9a14a026472752b7858208ba948d2911c9d451e21586f72252451a265c1031c9206dc84c808d1caa00841af82310aa6132c0a252b586ca0ec2959c69b0dd2368a958ce4505c2394a862d0c501014abe2158e56a55b05640b081571c89256e13d825d21a2256c57a52ab83763922954c5611cc10c2e02b830aa54f007405180d51cb2398404683d51cb621c472b50c985820b441708e4521921b7a952c1b904fe1baa951c099050a44c2950d0c504514a7e11d8e5105ae393269ac7ff1a6931be72882d71c8921c694c80fb00da10a404d806f22de21c489881b9037606d47298e5f1c8e027c2d58c6ea2df09ec13e82811c9e39348b78e62a53b0974727529b87aa024207bc0f701014a661e08e5ca52f0b5c728529588720ed2949d0a11c954a46852928f85a239423c1c0990f054a3604c809b1c9e396421e913ea5171a047305289847208f47308e4b1b4216ac3408e5a851703f4145823d07863812881c40f22054a1e0d981b7036a3914723811909a24254942c31f03611e5e0e7928302ae007c72e83c1078a396c6d087971cc14a0e728915182e6449e6d09001878a39723a7c74f1c911dc62d58e628e9f06d40dd81b91c8e397c729849b093a3054609874f224e39323a7c7711c9e395c5c681731b4239741e28159013e01c43a78c6f9cc64604348474f8e9e32540048c6e8e9f10e40f5823d0e9d3d3e0488ee982e63942714c55506be10e41db46b388c60d2c0dc86b28ab7157c2ad48e991d238a41e1900091d30eec1df8e3a91c323a44709151097a12dc47c4de79e9e379c0b28ee8a503283c50184ad13e53a9e0b2816b02da3a9a8aac0f322a9417e454905e89470554251527f97ea491c5fe527d8bba0752932c09924c949ee0db8144a4f3018c1d4524780ba17742ef9246a4ef056417f524786ce491a93ac5db05fe3112939cc0524e30f8c5e9526f9a761f24936c015075d49ae50b89bb041a2a9283ac4ff066a039a7eac057011921a62388fd4907f163441f4847a04a41d481047f98ff20914423483f87323ad241ec869107e137441e486989c213944345269872630da19ac60901be0374051809f0669499e04e80a10c2a185c13b5265850a377a430c4e709c2218281bc591206d36ce2ee858f0e0521c689488428fd316343f483911d691fee3fd824510e10c66050809f05560c62439c5cb1b6521864398860a4c7154c1db46678dd2199a930c0a1013e0c7418b4873903621ca65ac58d1969497e2c685489be30e646f88cbc9d9f43e46bd87210b623b3a770c2771dc244fa8c8d19121f149760998d14a4170c74905824f242d482e01c819f24153af62c7839f1d79496e2938211197949661be90f8a307302c8dc8d8a8e47460c39151b9878635c28bcc1090285454e2ee85db0b0634da87bc42b07693eee2f28fba98ff24d452a8207135d2e468dc917913fd0f8e24483e2948f16d415b489d80fe45040f143e3913a04941f18179148e053c2ef8a98948f177c5248a470bb6177c5d24a478546227409283e302f20b042ed818105ee04ec2f285f90e7e1b0416383270c26186c1ab48ff8bba176c2bd4405a2a601fa1f1c89d02b20f8c2458b91080a34dc6ae8173213231fc6c58daf036e44543458bea880b22741f1848b0b76170460c83d321ee349a1f1c89d0b76170447f83e3080a291c44e850b195605cc69b8d2f07aa30662ee85db0b05101644e81591722496466f8ccb02e631840848daf0cea19f486086fb24b638542028c18a4b70ee41ea84c10a16335a92cc89d0b76170492c90f71a6d496692d868124b1496e2ee8055043607bc10b861b0c32385413a5259913a05641dc83d3195605cc6938d2f1a52142c21584c1228e)) (q (ReplayFast.packedGroup 6 0x322a08fc0cf18b2130c3a4872880d301e40168027006a395c0918e4700d2109c21b84310856397c72c8e5b09a20fdc19c876e80d339240908e63060601a472f811f027a39142658107036e0d42090ce57024239342aa80691cbe047c09e8e4509964a240df82828243048c7238121006a007c013802d00663054609822f04621574550411f804e00b403c80e9029a039c21f8e5a80d300cc1988e4d256e0cc47268069027a39140e281231c8e132c083811f221202647278147861e39da08fc033023d01a61988e4d006610ec034811f84a6154c11840699ca601a472b8107027a391421d81470cfa1ba41988e4d038a048c723811f099600cc8848011076e154c173823280d3395c083813d1c8a10ec0a3867d0dd244541988e4d038a01a4265869722124a8c95d46978246391c0908c15182646942a9825288770cc472682c1027a13a40918e47024200cc6db82328607048c72380350066026404d8e4f06063962198c13d1c8a071426581070ac6392419883518e7234ea198c0330132393c12c81231c8e04f4722810706020c3c72982c3028e0d441984303888a09640cf8d0285071b9c38083b6824704f40c181231f65094e72b813d1c8a041c013802d00f203a40a680e71cb610fc21e8e5f0e6e39620f5c365076d07061178e4c837f06dc724413d9cae06fc73181c1005a009c03c813d01ce03a47748e4d0232391c04b84cb0aaa10e472481b50dce45920e0cee91c9a06fc9448e62837f04f4730811d02363054609855b0b4d04f60df8e531dd2393403581191c8e025c265802d01b6109c2b1813d1cae4a247318c0d088e11140e08e5a827b395c1418e5b1dd239342b182531c9e109c03581191c8e025c265813d1cc6111c22281c19cbe39640e0929918d504f60f584270232391c265813d0aaa1a6c3c186e903820c0c72f836508863962141c56304a6393c21380db037e394c7748e4d0232391c265802d181a10fc72b8e631cbe15540e0878284a706fc72982531ca20b4c3a74253884e3ba4726806b0232391c04b84cb0d2646bc8988685217244a41298e63050610f472b8e5b0aaa0c0c00b928902790c0e213929907610a0e08c8e47012e132c2138ee91c9a01ac349868504a6398c898912901b606fc7298107003e00cc72c82590602366472f843f1cae396c2aa836503120ec46d083b90f2e05240454253820e00cc22384451cbe39648658d98837f0464723811b020e00cc193843b037e1a141418447088a397c72c8d990606094a141c43b023a046c60a8c130506156c73042838b4e10ea0dfc43b0dda046472381bf1dd23934035809709961a4c957811b0876046472381bf012e132c7748e4d00d61bb4349802d004e01e421380e70d2e0c9c0198e5b0206368411e85a70aa60a0c12946ed804e00b403c80e9029a039c2208e5a887704647238ee91c9a009c01680791cc63254074814d01ce396c21f843d1cae397c72c84cd0875094e1298e4e8877366c376843a992b398c08c8e47037e3ba4726806b012e132c95f91312252052c72b8e29192a39541dc8ecd224d094e12c914904a53ba694b8ee8a1970c0412c455d8aba3982774c033045d132e7748033045e3ba48658e63051a132a865cee900664b1a743c5651d0d3ba613e8e4c9b1308f441149c184724a2c72547c99c920d66079816d00fd0a262a983b4839f040c21f8e4900de01e495380e683671f241d7414d81f6392203cce5700f205320a8c3bb182105361ac8e5b02a2391472481d11cbe141c72e851325860f040a688e280f30d6472d842b02a239140e48e47012e06cc03c8e4d00d6392407d81cf1ca60a24898912901ca0ee41da8c950aa6169c73141519cba39241ac8e5b078210ac07d850b02c6054439ec67d0de21bec22884e709810d661ac8e6082a3058c03c8e4d24f6054439e43599c9201e4726827d01f236246d083d501b20d640ac809086b301e472683591cbe416c89c8097001a391c0e481cb1c8a394c77482c313810d661ac81d11c890d660e68e4703a6394c03c8e4d05860d644e0d0cb1ca601e47268d891b421a047258239138144e66c48da107aa01e4726806b03661a4c82c91d1227239128e8c0d91e9d472e0b98090a273392403c8e4d1dd2350c0e58f0b1ca53ba60d991569b13395c7748e530396391c04b81d31cbe073c7228d8900f239340d984370f153ba69608ee91c8a392407981d11cbe06cc1a5913903c2141472e51399dd2391472480f30392391c04b81d11cbe01e4726828900d606cc34386eb20b710dc72b4ee9a58201e4726823d00f239340d980f5239536260e78d6298df07f412c4849881e119239ec2c31ca5158e07c8e4882a306cc0e781cb109239120a2c0f51e0101e60a280791b424a5c2b14079a58205440a28e4901e6073c729807900fa193435a873d045e42940f68e4f18f6392a39ed297028905460a280e101ba305460980410086392c72a81ed046208bc2f882df02a234d20a2c0791c8a47b473181451b423624960873d1c91051663781451cc1132e9478e52828b158c16091ed1cc6391406c8e570996154c1188021028a02326c4ce4500f206cc6d092c11c9203cc72e8d8920b2192c0418d2d878a395a637ce450e723922424cd4322ad158e2b181cd0351158e11780d9004243b40a684a680f303642b18e451092) (q (ReplayFast.packedGroup 6 0x424a0dfcdcf1bcd06462c7854e829b164442a41478f262c5a09ec41523ad048607c81ce823f0c8c1ab407984c2097c7ba406b882633bc0118fee80d303ec619401786c20fb2009c415208d003e0a6800f02420414140806a801f003c72b80171c8a05342158439086e396c731811f1cbd003e00780131c9a01a4947814d252101a600b8e45029a368403481611c9101a600b8e45037e003c0098e4d00d2005c722812101d205346d0806721fe00140208ddf1c960b0485040698132025c72781471c8d004e00b814d1b42358c00b8e45029a368403483490026192c3468e49036e4552009c013024203a40a68da100fa04f4001807880d3004c00780171c8a01a40df8078827b005c0df8e4480f3005c722814d0f163682034c0171c8a0484074814d1b42026404b80c91c9e391c28690c68027053411e8da0801f04f40a68da1001e08fc11e81c11c9607b4726400f824203a40a68da100ce005c7228e530386003c8989163222a01a472682c3044a004c88e4069827a05346d0806900824a4a034c13d002e391472981c3029a3684033812101d2003c0348079060643fa007c13d1ca6005c72280990006003c72781911c9607bc0e081eb0c8a43bc11290a11c9908961618224838305346d0823d038107ae09080e9029a36840348079060601f20c8c13d002e3914729814d1b4208fc0c88e4d05861e220c8d2b9027b394c09e800d0582005c722814d1b4239241a5832e827b005c72281c3024203a40a68da100ce1bac34380171c8a070c0a68da11c920d2c8aa412383da34d200bce57027a393413e814d1b4208f4091864521c643bc19981eb0322089c00b83b283d705340828120824705346d0813d1c9a08f409080e900d201e4091815702b24a0c0414123829a368409e8e4d047a048407480d701aa01a460a8c130be608a472f849b1cba0f1409180810106392c02181eb20aa34d472a422984fa05346d0823d086e4aac09080e9029a368403382830322396c1e18228827b01a403c813d252e055a114cbe100060cc209ece57029e056409080e9029a368409e86451e024a4a09ec14f02b20484074814d1b42438c72891512142392c11f8f01027a154c1da84392552398a090c1211cad03de02183c901ed07ae034807902b2055c1678e50838f10f41a741918aaa01aa090c14d1b4240040c88e5b0242393413e814d1b4208f42b18e0500d701ac7314191824239340a68da1047a09f42158563078618ac2a9828b1cc607ac2d3412180e6158c0a68da100ce01e41148e5b21be396404d8e57024210c41b2823f00d6392c7288e630e6a472485082d70502154c7298e45038618ea090c2291cb601cc03c81211cbe10fc89f80e71c9e01ac1b64121829a36848008431013608a472d8563029a36840358e630502048412586ef0aa6010439a8e4a824305346d0806900f206440e381c51ca6391409081570c8a056404142299cc208a42b087708453395c03c85ab046208a4887436d9cc616143ce435188ca0ffc234434f879e2122199c14d224d0cc61e180f686074ab47244301a4a60202173c5971345094e02090c483bf015c876414d829a39820e7c2812261053672b916f039e396c0a68e4903be391472e824d885606dc0b183c1049a0044937424d82c60f0412641cf839e077e0ef8e5b07aa040c7a741df9c92077c0dd8e5f1cae21c49438e5883bf395c0ef8e5500ae0f4c7288173011d077e1af83bb1c9210ac0a68e5d0a163944724806902e645dc72983af06961b9434681de849b06dc0d9423788560eec57841eb9cae393413e806d029a109c2d58e63088a111c72c8e5f01360d9494c81ea8453398c2228e59088e397c94c8365013601b40a6842703ea393c13d81eba55618da0c8c1c5038e4ac209ec7351c96193435a86450d3e04f472981eb1c8a0b5c0c841eb8c8a1a7c09e8e530e6a392c32686b50c5e070c6e18191846e393c63d8e48827b1cd472580e900f20b44119823703ca256c727412380821f22035c13d1cba398472b855300d6040c6d084412246393411e827d1c92158c0b68d2d01063bdc43f86450d1a033c82d90ef05ce397c114834906960b046458e5280d71104730807903d639747308e51032209346d0827d00d639242b1844100f205b46968253079e3954021834f01ce048c04f81b51c8d048e220807901ce4a3409190fe85cf14240f04253888201e43c8878f01cd09361ea91cb039f073c2534191888201e40c88e4d047a27046d041eb9c9a06462b0910e827b11042d34121827a393c0908e56827b10d482490e30aa607ac72b4121886a1b5c1b284ef0986438c93185850c5e1a7c0348079046a08c40f2824d0602425472390c91c91047e7248da10242047c091c0a30279048603981211c99047e7248da102c2031c06784270242393408f8e530696048c16081910a02436c0f08e5d0b4e0014345856121ba395c8b9835883230b04724834b1b42033c2138079182a304c27f82530be6130c23c8d431c8e479c84586750cf643a419981910dc60c0412c8e4e8247394c1a58da102c2031c06890a11cc2392c2b090d1046e4a7208fce491b4204847268123023e094e3b7813d9cb210c472b411f80f2350c723811f06024a3c1a341238276109c03c8339180e159c72b84311cb20db425241218e4e36fc1608e531666) (ReplayFast.packedGroup 6 0x49f40f6806f02c63f946ca8c830e3e1cd416c858f19c5041e0688107037a048c0db8b6b05820ee409f91150d16043c5f5900c821f041c0db82c1027e19f437481ed08560a2411840d180de07b47b9812316d60b040de90990772015466090ed02b238cc04f87350aa60344805900f08620932068c0d10126027c02a90ed02b22bcc0918b6b058206f407d810f1fb1034639a855301ba0274050809f00aa43b40ac812316d60b040de909907720344126900b0316096c6d4424d876a1b9482c8c0d0dbe3cc20c5c0c51f8a3a748038f2d050a101c7f8818b0159043e0db842b049a377c0878f30998301540f6806f01aa38ca171c7f10435048e5b58cc102463c1c8e48f028247015493e806f05c2033408882df05c6353c06a812299832dac02a927d00de0c9c66080cd02220b7c17180d501b647fc0914cc196d6015493e81ed00de32047818c8315e61cd416c82cd0a46035408a812296d707b40378dd516d6409c83141bd837a05d47a841bd9eb642647af842b1982015493e81ed00de428487686cf058203540748e790e6a02547198107055e044408981171dde3c8c74381bd1eca0a048844e33a1aa086a718c71d03a938b67658ee31dbe3b6c13f824c83ab01540ea4e2985ae4282671ce3f0a46338a0e0c1c100ed35b62f18d6c9c4f016c10d4e09906a3a2c6db4b4181022d0401f800e9c0b1114118912d09023a1a6f3c5730e39324622283f890ff02848274469878621fa072c0d901ca11a22c4d105192216224ecc4b1095a27626f2d10d1276373e10390d69b873fa46d68f9c9b83097c0074dbf9f92097c75044d989e613626dbc03f01e6059c03e4d59813209ec898494592862514256894087d70fac6ac88429b6b18941ad82d5023d36860e68443212e00d468d4d9b840246726ccc2090cf535968ee85d31979358e74c87209aa317948a24d438b62459a69dc1fd04dd34d62b98e3e9a5b13dc28a44a389f2128a681c1631b69338e08a8904992b38bc671480d81d62032645c103253531ee2718b1898e313944cb4c6b930a31662718996860f0ca41834c33854a462260ac5d5055e338a609c14b1115083e2918580826b09ec107412d825a04d401c48fd836a23f22b3c0430acd093607d824c981b058c93d4be1836e479a434c5df10d11f2e11f87ca976b026490c4989806626225b8c3231da925ce3058972832f14bc0cb42b38a5e0aca1f5c43107d50546215815096db03ac8904b6b82de423a5a0c03d23852c5e039913e95e30bb47fb401d80620072575c09521d52b8623891f294ff072485b481582122052523c3211dd92706051911a9313007c53f49738c222db24b4c6171bd5167e0b6859e804b057c5a0401d803a00924b3c6091769259615691b692b7134c7e7490b9aa231c2482c05f20fd23f607681da909310f442448f3839644fa474c4d120a507ae0f588e9078a0f041de8e2683d707ac47983cb078e38c2479cff9079a388a0f5c1eb1ff521d609b812f0a5121c62c68459083f0e4420f48558e921b2a404c6d505611f26297857a8f3b0e5424b4797845a07fa3c9c62506460d6a3c7c1251c591e2e2f78471093d1b562c886d489fb060c6ed41eb83d64022211cbcd0b2e2f3a1fac58d07ea0e2c211419589fa06523c4c4a502221ed23c1c5db23bd1dc68598d108ebb08248598dd88eab1d54174474f9e763bcc0b08e028e9311c4661849300c20e9401a836b06ce127c25281d102e245dc0ab875d00ee327a39cc337055632ea399c4e513bd05f60a7909b02fa276c48247158e661c547b0465b80920e0432d80a88e6f083438d9083148e14ca393d1ab213e43e2380c18324891bb657084e315d51b9e2158d648dc706dc0ed469f82d22faa34bc16917b119ee152898885f3189431082f8886b0e448f2434f88860d3a00bc435002d19ae335897312ce19ac1bb89688cd725944b3463b8c4a441a063c4c10e0a1c1c871868b075e033c06381da8c6f10dc28283af24ae13022d3c5a707b118ae1948b008b4f10f41fb4595886614142754567879620c48a083588ac705a45f590c317b11576085866a8a6b06b402c81aa8a1b09142c4450989ee129a213c209084e0afa277c4ef047e08e46f244ef9bc608f479944cb861e133a223c055011d10ee653854c84773ee47c5823b1c850db619281aa85eb0db42d885af05ea2ec4529898d0412492c15b4427a13e14d21ffc20913190ede23d84a482fb017c02a817c85eb294c2f18bb30a46178417a89070ad2178c5d98573168612f41db42f58bca2a8c2f18bb30a4617841db85690ae6369417a43c9a0f62e3a1b6ca530bc62ecc2f28aa30b2a26341db83c9171e330c092836d1dca2ec21b6c4710926148c8de839306da2dc45a188090d790f2643c85e31766179455188750bc212c425a8b43120e053c252888b0b82173c2eb847d244e2ec41e483ed852e27f21e4c573217e163c71f81230a910ede4c685e31766179455185b10b5e17f43a0871b210637648fc8bb113fa148c1b68dc1024a345415e436d9986468409291ab15cd0d3e1b38d0286670c7c189432f89ce2daa181ca01089a2792161c43d08260fea145c90b11f901e603c8e7f04ba3a32141c6150c3a0d4a125c459084908a60e69094844f0aac704422591da23bc25688f283d723a41e48e32839f164423241c1a326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20be417885b1e6e0594773485b905e378a429c2a5243520ae84a86c2904f41dc3fbc1251a291fce0fe806e8fdf28cc2728a2c80df0c9403741a99be6326c09984990a32145402e8419099e06a23f6c5831b25006e00d887e82ef006c0bb410f8036043a083c01b020d04fe00d813e85c7006c17147db80362412096c01b02591f4e00d8c9482fb006c0be47cd803621d23e5c01b11e510ee00d843a8a53006c29447c580361fda3e1c01b21bd1ede00d920a8f57006c55047a78036329a3d1c01b20e91e5600d902e8eff006c90b47658036369a3afc01b165d1c7600d8b648d5b006c5e246918036307a328c01b0f990ce600d83388b87006c4ed456580362702229c01b08a514de00d91ea89df006c65a448180363f0a20fc01b10a50d1e00d90d485df006c89f42bb80361a42073c01b01cd078e00d90288073006c01c41dd8036408a0dfc6d5032d051e885851681c3090c87040718b223eba037c591017a09da032c10108c900ae2c0854a80532cf429b8b4c804f006c6fd8cb7049e041a00dc7a3028e00ac6bb84f100ca45ec07081e303ba06fc00d871d0056381c013917b0272051c70f82ef0052188c038806f0aea34243ca87d31106049c1048dbb1d52059475f41e383ba00ac0a3871d1c3e0bbc11187f283bb06fc00d871d0056381c013917b027201c40378b5b1d562d2a0dfc02b0e3a381c3bf40298e3a00ac311802881c70a8c092914480571e8c0158faa81c320ac41340d784722f9a014c01b00520d1c10a402b8056051a039c58d083d00ae38e81bf05760bb40158073052e1d7a039c1bf0e3a0aec176802b00e60494014801b042a1202039c0290036085438e8027064636d442d813903ba01cc037871d09de189406b801b1666078c07080bf0f6e16343e2402b837e1c7415d82ed0c4a1ab4039806f068e00ac3818dc909de1dfc070c07300e201bc0708c65047a2f5a070c16102b62f4a015c02b0b22038c1fc858f0e3a18940df82bb068e0c8417680e100e601bc0138dff0af6047c19b91bf22e2314484a448180e601bc2778071105e2d4c11c8eaa868f1c7419086ad003600a463a90aa857706fc38e86250d5a01cc037801b00520aec1a383210c3e163c240434780e601bc00d8029042a27ba15dc07300e2170c2dd82e8837f0aec038806f068e19440df8764868f0aec1a387ed0fde0bec3e19111041246ea1a3c71d0646189435685dd0c3e163c14b87aa83c701cc0378eb9047a36ea0eec2970f4d030e0f180c303b90aee2b282c105f6444409982bb0e8247a444b42bb8582159417d871d0c4a444428c81250e3a189467b82c1068e420c039807100de1f6c15182bb040208243e58887079e222c0c843478e3a0c8c07080d7003602fc1ab81ad068e066c15e4b5b80e63aac762482b89be20aa4fdc4ef02da058c41782391ba126b60c18306903f0c7c6e247b188560eba3bec4f121e91c7e12e9020835306ac74081a88e3b207c14d87a28dbf0a8c6a846a3864a02f42c882788d3f06ec0ed465180e201bc0bf45658aca01c4037817f0efd1596038806f037d120610d89ee888b147435143f7847e382a1dac06116b50cce2bb83930c02185468243138aee48bc2bb86010b8e1532171c5dd0c16480477e42d98a4e07b42a54289895a26aa142cb9118fd097e84a81a8849b05d40d8422782ea186c0d841b383520ac484a40d183da0154068822f011a035493e806f02ee03440f6822f029e111a008d26f002206ca0eac095013639ba0dec227066642520c5c31d062505de2f984a51116173c2eb813e8287026404a809b1d11048e1af8122827f38044fd412380da10e4895411d911642ba087c6090bb2041e240847f0071034639a80d103da041c2b08565215d041e85080550e6a07b46f3821a81fb164412540d187a6426408380d11e3642647148fe281a301540f6821b024642840f682310aca015493e806f01a202848e789ac81a307b41188553027e0ee40688107021e10ac08e809d02863abc78b8ef91cce4ad407e804504be1ec4370414380aa0354876814f214104761c38123214207b41188565027e041c02a927d00de43540a191db023a01dc5504143a1aa08c42b28c811229048e0f68122827f07b48e08123824608ba08bc367022d048e0f68e310461045e1c883f8821f3c547148fd8820f07b411780d121320ee402a927d03da01bc16081071dbe40648058d8d02be45e410d867d0a8e0e443748843201e028c5b28c151c0a1c74118410783da08c41dc8553021e041c33e86e921ed041e160810701a23adc7b1810902be050a087cf5b020f03441dc81b7021e428416081072092154c08b81770cfa4454374868b02461a7c80641238aa643da08bcee31db610ac9628c0c820f36a41dc9099021e428439a8e310be2154c16080fb036e04ec068805500de07541c385470722045c876815902f64724716810902ee19f43748123020e111430483f6824743dc7e28ff1200e10a4932411784b603fc04382750c2e0c8430082ff1d221944764410f83da08bc84c83b92016034476f8daf0cfa1ba4421900f1b1a04ec02a806f0582041c3678ea10ca2096c3be8dbe820f07b45b282af24fa086c0bd854107220b642ec848123ad034684c81bd16d6048c068802d006a045c08781071b1a045c15781ed00aa0b8c39a410f80aa) (ReplayFast.packedGroup 6 0x18ae51985f8869b179406585f90e82420c53b84b50c560b1c0af8a770c560d3425a8859149217942fc87412106209c15e434d897612d45cc415f82be287a163c5e50bf21cfc36082a906520b1c0b1834c82bf12d483b815f02d21b4c571462b94ee12f42f280cb0bf21cfc3608741210611b431a92690c560d340b4816320ee0b1c1548a1c8c6b12f400e86351986049483b8a348c6b0e4c6678493026e174c3ca8211032111b62f28e630bf1032e46e8a77096a2c6453b84bd019649a458040cb81960b8c2f2846c85c70a8c31a40cb94ee12d42f2895705c6289446a85f90e8e1c3c0658b11170e47ec46d42e392ae29dc25e85e512b217e43a3870f003a49a48fd82e315f925662f289d492af29dc25a895914ee12f42f28957125e0a8c934846c93ab11b41518921145111b659485f90e82147c6bd873b06e611b24e2d003138a3a1c8f189d4938b24a438f8952937f0a644e249999332478c502493d927a26d64a38295137d24f649e8297136929de53b8e6f0536251a745c94309c6250253bce6f14ed3a2629188689cdf39bc744829b11413a2673788dc9d0f400c11c92209cdf3a1c73785e50bee1d04841829b130a3d7449d4e87945639bc2f285f70e82420c7ae8b189cff478c4ac4b878ae62e1a737ce6f053618a6314893a9cdf18a45154a3394661d02733c5811fc9391652484e7148532c689a8b138dfe06c256ecdf1197a2b5609b812f0f4d05368d6871d0299131e56e885915a900662f285f70e821c6c74790f90e561cfc36086c7210640442638018894306542788ac309412c1e271926a95eb113c4f04abf856239145014a1b93922c4c2868abe8d4b16847f346358552286a264c4e3160d131e812873f0bca0a8c242446f962227248088a248033013c64b851f0bca0a8c83b8203196241cc1b1810d003218d4352846f098e13242c38c8f060e0a1c57a4e638e82420c38d8cc3186e04941b9907721f2296a5b0cb6109c22e2a548ca13152248d44dc49f593ea147c8c88e618402239e1b988e688db11b42494e5f83ba3976127914c9cb703846b64b918b962e42013d0b5004d121e190848693b303ec4ec48d781f6235a373c0f30dcd13be6ef84ee93af15cc4eb4989806a26226efc5251bbd075604b81d482831844307814104ed1d96759876490ab17ac42a4595837616522aec16b0ab9305e07c92a480d306ec03446b381f21aca5bace7d19352dce07a90d095f3110c8d849d98856305a46bc1bb243912ae46b84aa8f6f49843db48e780de239c62f49d58652271246bc9d513b212dc4f548d591ae12d425888d491af235c25e8af896d3008c05d806116892d1e5ba90f916d22dca248c5d90ffe12445a345b9896212f448044858a3e35ec24285b89cb3057478f4df38c121f9c6f94bc3a41a2f0a27ecb9d09c62ef2254cb9d14122bbc5e484df048a0aa45d884fd06110d3e03b834f0951381e54884e315492a6e01a8e06951b2a6c5464e579666044c3614e558f2641ec17d4e53952a284c4dc924514c924fe4a084e7127d24d66f6893492f725c44bd84e512d924ce5d18ae3163230244f94931926213844994e5183360d12727c47909e23d02726c62519ed2a3e54784ad0976230a725ca17095a284a724c42f22492e1e717822f13ad2d7677d81651c252abe2f285e3155d2b768a18b5d09c22e1a56acadd09ce2b526c6c5d31b1a1e9a547c8c7096a2a3a723cb9f096a244a46dcb13096a236a553cb9f095a2efa549caa7095a2a4a722cc0915d938ce83d8e2c9c632bb42728ad89c5b17bc714c4710f12330a51dd2391475382e54584e7153131ee55484e315292c9663d8b249c0f11ec3da4e05955a12b454c4dbd864629441ab477f86361dfa4ebc5ef217d274e192858f0d4609e405b87748e97049424a470193a613844eb42e38a4617bc2388ae1186e0e3417146298c5236f22fdc74b0bf604943a081ab0d8e1c02700c41912e636fa6fdc51911b22cca6f9c4790f89211e12288469bcf0e3432849e989ce13844f44de3864a42b26efc38b24bd342668490be9bab00e43d38e009ba304bc09b843a9b9311f46bb4da9871a36a26e2c39924bd36fe31290329b77314483683f89b6b11f475649918c1242b23e9c58f0fa525fe4c884e312fd36a6291839f1789369e23884a29b1b04bc24b4d778be63ab26a8c5c3193d0ba62ea82e89a9f111c766855085d3171c17482d90461342606883dc9a0b3e945774ce3870a1942660c01f017d32de19191fc996b14d405f86c2832b11e40ca417f82f605fc098808c994f137c273896e92e3138c2738970992b036406d84fe990301740d84c7f8bbe182423985d8983f290c60ac4e514ad30368f98038978b177c0ee87aa867b0cf40734b918bae0b7c2544b6b8d9e0e6e1928276825b11d40ee812d073612625b2c2711c4e09d25adc4e712ed22d625a84b111692d3657083a5186d2d2e0e980e6967b054c0bb4b2f89e241e2586c2ed0f2529e61168a78959b0cec0734ac788f61f1255ec2fb1fc91dfe348877e9543049483b8a5e94db056c5864a33a10646146614a2d85f61e4a4edc325189127065ab8905969e28d4479d22712d5225e56684e5158d221e312811e910718941ad487f89e21d5a315c87f14da21fc3158abc90ff2b3c1948a8090eb07f412b485b8bbe40ca20ec41d186d)) (q (ReplayFast.packedGroup 6 0x17f43a086c72106056410584e3142e26ec1028942841726e45378a1314ca394c10582a523560914182810b055104ae5468325017a1fa41fa86a3042608440958038825b00642fe87412106032c096839902660ac46f88cdd04020b1c26e82e3942e467453442c7942a4674533410d8032032c08682c720f6381c7258a91160e0872163c10d0032032c83d8e071522147c5838d6e855304a4196834c821b162400c80cb0bea043483d8e071c96489c4a2410da0f617f43a0872b0e36381c28f8d6f1cc243e207eca71095a29ba025ca831509006615480fd0032297c08682c70a5e012c15185e5228a04942fc87412106400c1008df1137e1f943b142c78032297c15185e50bf21d0484180fd139e47e44b0410d8032297c15185e5228a0494154852f019604340258cc3058e1f9456b84e715bd0b1e4358b60809717942fc87412106400c363871f00950aa615480fd0032297c16382a30bca451409285f90e82420c3f28999246a065c4de42c78bca17e43a090830d8e1cfc36089c485530064593801901fa273c91a8a5e8407028409ac09d04e9012e2f285f90e7e1b043a086c721063eec151914500960ca48108e87026903f600c85e50bf21d0484180fd104e297a07ec0191702032c00c80fd0bca17e43a0908315420db483d85e50bf21d043638183060e13842738adf03362e2a07ec0190bca03f400c80cb021b41ec58a84e7161103f61018d1480330aa42fb80cb003246f408685e501fa17e43a086c721060b1c4b4806b0aca376c0d88183024a0c1c83b8a22858f478426f9242855317dc00c91bd021a03f42f285f90e821b1c15484e3157d0066065907b021a179407e85f90e7e1d043638019058e0b8c2548485054629ea171c0fd021a17dc16384df019615940cb829913ed0b1e06580fd021a17dc83d85e50bf21d0436382c7032e24ca163c29913d900662f285f90e821b1c158801905530ac42f285f90e821b1c499410d8bee17942fc87412106209c05e80cb021a46f42ee8591064a0aa4304819518ce11e43f3856507ea0b1c1d584f11a2a131428985ef08ba1f6c77042c7864a182485685f50c4d0aa62f285f90e82420c413922a821b17dc2f285f90e82420c413810d14b509de050809d04ed0066271801915d230244ff40198bca21b400c82a8821b17e43a0872b0e3618d207ec0fd0bca17e43a09083145627448f1896281fb17dc07e810d017a0c940d88125237a179458c87d710b20b8c8a28a2a821b17d42fb80fd237a04342c3890c821b179451282a30fee451207ec5f7019641ec08680bd0bca2c6459491011af624141b980fc821b032c83d85f70bca05642fc87410e560434315886d13e9043651282a30bca17e439f86c120e61d048418a2516222c3c8a29003021a0b1a31ac51f1af63984747462b89c62c822b2c479147e1594513406b98a213c403585128bef16242f280cb20f617dc31585f90e821b1c27382bd10b2376c4d68ad88c5717942fc87410d8e0af442c8ddb135a2b8a2fbc5890b3220b462884f108f23d041f085e50bf21d0439590e51655166683d80ca8b13032c83d8b788b0f163c19285dd0c1216620f4cc970b0e323c14381e8898f206c41e44c59cb62972250ce1504f111be2c08e2e88db090c2c442a98bca17e43a0872b0e7e28ec4fa819708da0aa44238485135511b650f84e3144104b641f925b025a47721b1c58d0f3e47921a6cbff0cd10b1e2f285f70e821cac84189f509c611ba112c47315f621f2065ca770196089446484bd096a29f454a8c371c5a49a41b98ab5075a2ac2112c0cb122e29dc25a80cb1746032c2f28471092a080e0718a5e819729dc06582250406230c25888bf151e137c27388c5118213c445242038196089453b8203237a23042388cc324d222fc25b84e1118e1284462422594ee12d40658a9914ee032c25e820324d22a02101c0cb1986049461b83731566057e7678a188197057c10180cb0bca29dc11285f90e82420c36382c7120222c4604848909be41dc1a6829511350d3642c88b8858f17942fc87410d8e17d482f82b11812234a112c8dd02bf29dc25a84bd04062cfc1128a770196080c25a84bb058e0d8c1a685e50bf21d048418a77058e057c42c82bd0b1a0e4422c824b0d9e0f621a6ca770196080c25a84bb044a0b1c1b1834d08da29dc25a82c70bca17e43a0908302be065c5ce415f896a057a236c4c7246a28dc50f84e110b229121b1c2b115b50d3645489ed1386065c42c89e913bd089653b84b50406032c2f289c90bf21d048418e7f1449080e10180cb0bca08942fc87412106330c09290770532228a112c5e50c5622ca101c5e514ee12f423685f90e82420c661812520ee49a451a40cb869a22f453b80cb069a18d42f285f90e7e1b043a086c721060c94151900320ee41cc100810d11f6163c91e82030912233a101ca7701960d3431a85e50bf21d048419077104e089442c848911da138447b410d809617e43a0872b0a3e325c6bd82030e7604341b184c517b1089611288b7095a22ea112c5e50bf21d0484185f520ee209c112848909ca23e231ac5e50bf21cfc36087410d8e420c38d88bd064a0a8c8019077104e0804092908d092a126466c837321f218d42c7839f247a1b4c46684e111a11b4e0ee85d71cbe093c1108f85031518d647884e11205) (ReplayFast.packedGroup 6 0x207421d82571f9609740de88bb200a174c292888b15fe0b5c8098fb5080608e448e41bd8bba41bc5ca853f1d9a1cec0d582d3059e05544b381bc887700840198b670875061e2f985811b2a0b042ee8fa90e7e152c6638d4f172a222c43a82d7030d1cfe2c08fa900ba1dd2174c2e90a951ae60138793110e0b54169877d057918a672b882a87cb0bb4441404b91c20bb435c402787ca00642fa80271caa012c01385f507ca006444d8e550c5201ac19a80e307261cfc3b28741210645b48d5406b8b1e0c8c305806a9137009c1f2889b0c5249a4158801906461cfc3b2874121061b1c8d581250356060c46784e5151249144db48cf955249144dd489b8bea0f9472a80188ecb17f455684b715011cfe53184e514d118a650884e5142d0f960138e0a80d748dc93380e3071a0e7c328824f04e1009e0358629113623544c48019064a26449338629004e233c0c883e51d7a0e3401c8393243e11cc19289910b1e17d42c083250e7d009e2c78b71064a066c013836f03220ed409683a306d21d9246ac62900d6226c1f2862900d617942fc87412106235466e812520ee24d246ac5e5056217e43a086c7025a060c49d8e311932268c122892c8f6f13944a447339d7a379a314c0190f2618a42fa82fb20f60af2314c62900d600643c985e50bea0bec2fc8ae50e82420c7228985091241da314c06b0c520f960358b5b130901ae0358733174d038e0c88ad51e7901ae03583e50bca038c66c473f8bde40ec138406b87ca17942ee806b0b1e1edc00c8b5516e21cfc2fc48d38c4a36fc3ab87e30dba10fc23283cf07cd1cfe39f86c111a636fc5ac48d38b9a01dc0c8921f064e316c8ae9220919f163c29387a7016e291a3dbc06b16f218242c785dd0e060062035c06b16b21cce00c83e50bca17e43a0873f21061b0444383271d0d01ae1f285e51f7a01ac39984e70f6d01ae1f285e50bf21d04841801920ee04940358b328f6f138c4f043e5948600643db83e518291ede3db829713511efe1c988d08f6f39143db84e5119d1ede00c85f51ca9009e4c4833503360dbc0c88397070e0d1c01387b70a6e093c0e987be87cb163c5b88a5f064617746df88b30b9a2d545298191243e316c33983e5148523462b99224919f0a5c4d748cd9eee08fc70d48c98b1e09e2391c7231019231e4bb84e1131916b62d6829915e9209e2568826918b412413848c18be6176425282d300ed22fe2c086ff07ce1242438c5fd0e821cac8f0887081bb14ec06e87a68b7316e459f84b511d522ee2c0854c91730e7c1c68c9f060e14ec06e48b38c4a48120ffc6251b7507160e2890a830f3a947208ee31f963ed4022823d030d037606e80a101aa037c88790ed1165043e3d381ff021d114e22984249167027445948ab9156176245bc0a1013a09ba459c0791bfe1e12457c02f006214b2455c1ff03b922a63678274914f0e2c1b148a5a0aa3102399c73313d5226e4c384dd09ca25ba05fc1b1017e06aa352c33908410dde068889b011500a61bb80288cb31964352433180820cc2451cdc11d75226e52782e4865f2d7c26f832e90e3286c58a44c989922c0a05fc05d017d21b61e785188ec71d8c28a40bf817e06c242ccfe51ea2058c78140bf817e036484a4847908e138c8428bc287f7008c01b80a3021e0fea423ced717450dde4238b9b06ee0dec5bd484786f20dec5b148058f7a0914402444da03e113241ecb5d1f9920de5c68ac5062920ce2568b9c905b05b47a84827896a243a3f4cc6f04dd1f5e2c183e68f9f108c7f447458b421d147f446498bde14a42b74633836a06dc319821f0c911eae20c80e519fd1d8e21f84648e773b8c72c8e40806b1ed401a8f7e898b13144d0471f8bde1e2238acd7d158e00e2387c83313e212cc45746d39eae38ac0b08f0c889b2cd42268b48803707fc00d856e8d4b237c22688e28caf166432b4659889e112c47743c38786380a1dfcbe5077d195e7eb86591c350f0e7c983c31f2d0fde1fb8239047a37f21fbc3f71ed518d603083a68c5703b486c400781ea09f414f86b121ba458c0034353a13a0d4a2fbc3cb078a08fc7bd45998b3238641e08e168b330f1432b4589873211822c3d01d0b5640622b2ce1d1fc60f0c7ec44c592ea0f944c543bf877e3f42254d193232a144a242c4230d490efe70d83bf1fad117638a920e869b11c466185eb0f110cb62f9814f0ef90c1e3d38d50860b0e7c09b8cdc85c720fc1cc8d8c858f22ac27088a6855312f44884225986e082e62884f12206144a0afc19b063e28fc29a8106825b11cc112836709b5043669885290f55032e637806e8033006455c80cb003224f2065c0cb025a00642cc815f021a17f20afcd15024a1d048418a19057e03f610086a2819703f409680cb1e261f3c43883e1003204ac2fc87410e5626d4539412d80321664705412b88b23da2086ca9909622a0207ec0191566006406580fd021a04ac54884df154613c44b4806b0a2606c422c8125120a0dec0af412b8b2202f468a81251532057c1bd837304962a02086c0191c1603f66618c37024a0dcc0af40cb821a162400c80cb0bea04ac83d883701fa3c4c5498e5b053226e427189ba825704342c48019019617f43a09083025a04ac158820b0552138c17142a994264674532420b80321624086812d019604ac1588a8d0986))) (q (q (ReplayFast.packedGroup 6 0x18cc0df81a9145918fe31f808a895b18cc25682b306e61d0438d90f90c7912b661b820685d304dc05c42c782261b22159c5fd0bf2179432c42859f421b245a242078c66081c2978d1521c21a8c0f78c82840f0acc31e85f5058e081c3a082e92501081e297871b1d1e0a1410384ad13090b1e28f852f1ade373c163463f820602ca31ec63d14bd0fc62e28eea826304c405c42b3902e18cc15980bd0b221b0c3ab81cd0c7e0ce41f8463f817a1b0c0e68591102e134435242b38c6614bc15987e308b224142588a49246a27ca159c63f0bfa1d0484187370566271c886919c8c7f18cc2978e3714be2924880863e8c67199c31984a08ccf12841008e372062147c52f4661806e3bd232fd1ab0f1e46a22d6c5ad14ad1976135819886d31a543b681aa828f07340a342db85b60da484a4659955a381425b8c1b150118fe72689048c7b48d45064633840208720f4c3e103d116b691a8a028b3322d44484469847a11a20a4c52b029111d623a87ba8a6b15cc684450d8c4a37ea234c42b08d113560d8811316fd128625080270a6a45ac28684d48a6b189429a897709c237ac4c645358942489c312802716fa13846f58bb08a1b489c63844d5a44e25da264c4e112f1131e64687e08943290c60a802714b6290c3128a5f09ce292449085e122321e4c0f1874888530cdc4434403947a139452a42eba13e45a2174c5f9246a38da163c92d133a48d449d42898cce0eba103c285040e0824144410588be021c082404b86464812013c5f5004e012c17482c705d6148c75e8191071a163c45b85c31a6a3a2419284a1145e034a170c32513210b1e17482eb0f7e012c01382e905d610a42fa82ff05c247d425584710806028404e82c71ae61fec27087f8858f1c0425e82c685c3012c2fa82e9004e0bac21482ff0a46468461b82e11d9a2334050809d190e1e12255c5dd0c12206c2398cad12ca36a2214d07b05d7009c15e8b2f16f10ba617582e9064a12ac1c9907101c50ba6175926900960ba421d842889570ba45bc443b852e25ea214c97b0536272a1b6c1530ea90bae1748ba705d2009c1758989098e11cc304806b09250bae2fa82e90096189c175832513222d62175c2b105d621c42fe8747108e139c598863f0b5a1322175c5f509560a643ea42e985d649a42fa802705d641ec02585f3186e369c6618ae1165e0e348eb812f06da425417484290142035406f8c230116119481e807711720b3c16f859913de1e42214c38d0be617742e187a7117d0ba62fa82e886db182c00e8306867704c464042eb804e2cbc15e42e98b020bfc7f241bd845a0baa025c04b24d206f216ac5d315aa125a0dec027037a0cec0258b7903c7205c0f187e2837b221c5bc41878a1a268a087c54f07a6152a06ec4711aee01ae1cf838d060d012e01385dd0bea012c19180dd0b1e09c413c806b014239dc05b80e3071a19442e18527030e44d40de846112ce2d54174810e837b163c19182710142038c5b885dd11a5061e578813316ea0db206ec0dd004e17d421481bd0ed630dc2f98cc3073e0e3409785c30f4e0c1c63f860f030d06f60de82d488530bb40998cb700a20602201c2e10925012e06e80270bea10a42c7832104f2100c5b880b7011a012a214c0dd004e17d42018b3b11c212ac1588a9f00960bb41228051217a35ca201c32307ca16e21b4ccc10c510b6e1918cb4820f0bb439c40dd804e177406e85230be20c8c083858f04e22dc413c8191214e02dc70a82db00d60e3473b85c318fe475c469846105d3154c64f865f0ce619743308677013618cc214863c85b72d9c1d183691fda0962083c3230bea0b6c083923b1f51041e01380dd020e06f415884c705c10b6e01380dd020e06f415885f5098e0b847d4860f0c2a42f419185f10a4617741ab82cb06760b4416d42e1873e0e342f885230b8631fc8eb8c851b5242f40a441bd864617c429185dd0f26205c44382cb066e0cec16890bd037a183c16dc8ab0fe239f429a4107864617d40838fa90c2a0d6c2fa802701ba041c7d482db0c2a25ec176832306ae0b441fb805116250b6e30783230a4617743c9888707ca0b2c19b833b0fe240ac8b889672129041e06e80270be2148c2ee82e105620ba419185f11fee09541ad860d05b606c40838b9485b7411c02e918107460da49164107a0de2d9c19185f103621b0c0988491013e425438e810705b613548c9856e85d3177401380dd20de0c8c29182ed1d9a1b2433c81b10be2411c02e918118720b342b742e1a0de0c8c3c9888707ca45c416586c9219e06c402e8c38837b18942ee861f1166061e5aa8c8482930ab43cb40dd8bea061c19180dd0b1e09c4087c06b0b0238bc12c40dd8cb217d4013818705aa0ac419185dd0b0206f430a860d1f52152c174839f0ba617542e38875021e037409781190355043e1cf83230bba04cc7c3907d02924174170810f14fd06f62fa81870646160401382d5037a131c201843a8cb317d4013818705aa0bb42c084c708760e7c201854b01ba26245d344038c1e0e341cf853f1aa10b5619186250f26205c44382cb066e0b5416890bd0b0206f4201843b9176174c6e884968807183c2ee839f0a7e22aa0dec5dd0a96173430f41878bea061c2c089d2830f17d473386b905620c8c01385f505da11842c090190cb216047c485f3030e) (ReplayFast.packedGroup 6 0xca422885ab06ba10046488f9e816b06147cb842d062203a406d8ce9016a11442d584011f3a3e7c19ad113192216a42af83fa86530c440c28f97085a0eba05acf3b00da06147cb842d06221bdc3799129016a372c03440b581fe380c0c28f9701b60a047cf80b507f20d748cf8724816b09ec7c680ff1c0606147cb80b5082a419c7c889ef01ed0c460c283099f2e3e641e08f92848706142d58f96830b03a408081031d06380c01e8243030a01fc4068b1d05670f147c941858c8e194c0818e0302023a0c01e80e9014e06143a6825b1ece419c7c642438206380c79d81e182da3e620c8c30f1f19059e79d8e030e9e059c5618ec0830f1a1c07a850b053607820a6cc5718aa187a095c12b03222c9414a8c6a82572de4635812b06520aca095c14d030e148c54b85dd066a0c8c0c8825b0256426c32186ac82572a5c0c385231e2616342ee814d066a0acc2a7882b0255053615981a9030e064427e8f13029a297c63d8b3b1fba0814188414d830e3c4c0c8825b05620acc2fa845b0c8205347ee8243040a0c22121c2b30bea061c789864108b60c8c0c885e50bf5061e121819104b60ac4159819104b625fc2f185f90e821cac0c3432989fa489c22d42b388b606441598329052e1ae2194ca970c12177419181910c4618b421d42b3856613f2188c99309c62602184c94f09c6252a159c191041a096c15982b10dda30cc38042b3832208348408bc31d1e1c8435f824320063a2a121c297032106be0d782431f4503f607e821c850b46ac35b914f054a0c9403782430612060c62440e1865203820c8c4ad152e2de4351833500e20c943308dd70322190c01c419183de43820a6ca9909c62ab2098c0b704f104ae1ce86ac81c7170c3a840718bba0c9462480710daa40dc59c825921c101c687080710c1a34541928c490226027c05e85dd0d461fe41c583f518be447c1888fa71a8101c63068d15064a3124089809f0bba17242e585c71d8601c427781910bfe0e443e2858080e3438468a83251892044c04f80bd0ff20e2c1fa8c5f00e23e9c84a40719a2a0c946248113013e1fe46ef85ff017a0fd4870807103260534313407180e222ac2a28c5f0422084c1928d151892044c4ad913d064a163c07182f31f5e188c1a940e3817a01c440b8d15064a312408987f907ea084c10888ab0a8a317c8d6843d0a7a17742c780e3025602cc3b78d15064a312487087cb04aa05c425340e398be0c946248d15022646b421e858121c2038c1a88f1d06221c52071c60b1f4e425a038c8ab102e177405e83250b1e01bc0718d151892044c14281310f4e153c1c8838b12e600e46df8071049e07ec2c08df3212a1eac7d38420850b34541928c49022602f42c782b3050a1d540cd85249157205c6ef83250ed634540898c48914f093c0cb40e19a2a04948d586b7229e03845fd48a38c1232ba44ec57b1fd1226e079889c8e6f17742a7860f0bb119766eb86430cba1cdc10d465d8cba085a39ac5610e69224e26888ac912310fc5a544458bc6111480b400f801e228a441c099184921d63d3925e86073f8c7488f7904c20c0a423c84722b521c63218214908f211c52c91b51361211e4cd8a59140d131625084c4905717d44538026904f221c69186c2903b17746ea414d849e48a419c814c900b080466a8ba88eeb1dd440241bd8bae17240de480592be0a5c4e647fb946a467456747f98426084401c47c98d5a055a1ddc0f301050e0e1dd86550db644a41af82370706154c3e447d782221ffc3ed47d5836206b408990888f7f12942538479192911de3058965045a397205fccd9092a126423b80be8f771634768479d8c4a32ba2acd1fb247e41da136c51d0ab1081e43f820680b7016c740920704da40fa08ac1151a9510de31790e3086e49b44a84797808601fc78280f31e7d00965a98ea70f2e00940b48dcc8f2f3a9c6818db887ef27ec1fb479599161dda225c44b15e91e461cc91e48f1f3e4c21b8f9a8efb201444942e5a1da034487e82e48eeb0a6c14c89248293093c0a4465f8cbe0d1a3b6c3250b2202f436245258b1e3bb21b6c5dd0ba61734292836c8ed738bc01c821309dd0db62f985c306da00e232fc2310cbd1d961cf8fa88eab163c29382110a9d07762e98ebd03b9197e2f9865e81c70e64071474793ae08b42b985dd07ae3fac59e83468e7f2e4c073473b88e618242ef916123dd1ce629d82d48e6f2ce48b84187830e24b2380cba109c62f0235cc99509c6260a333ca5f0412199a352c5d7055a0e3a333ca5f041a24a2007c261001d197e1578dc68cb3447c1fe463f8c2a18741ad438f8c6a0e3a1dac137076a125a31ac1370f3918ce23a8d870ca113662798ff309b104c6191813086fb2e0c1be8ba4895b32e4501445ba49a295a1d3c10308490e3e671879481730e9c31a80b885d3420c363865e858f06a400c42b3817a0c9468a82c70359081e4139222830f267c0c389548167116c05941a9864617d42978633040e177c0d4925d017a1644159870305d20e3c4b984ac856718cc10381a905661d0438d8323102e34541748125025e18fc1b9838921f200e48418a5f231608248d5820100de093c4a9463f8c6606a4159874118be0f8468a81250e56438435182430402323c8c58a5e882f105c70044ad9b7e18fc3eb41a98bea12b431282070bbe)) (q (ReplayFast.packedGroup 6 0x47c983c516da191c32586530d1a076c41881b91f363e3c21f87cb0e9a3e32099cf3b01d2380c01e80eb014a02d428080690002060c47e81ad0d161a2430b90dd0ca62db405483b908021d8c28c411b879a3e62074cf3b01d23e5c05a818500023e6428080691f260f042158105820a03347794105836e1b8c0b3868681d302d40248f91030a0004280806907a2046c1238ef302663cec371868b222a04140744049809206160768f3a80933e6400081851de601240c38f27016a140403483cb16da192c34688fd1e7501260c28ef300023cec7c983bd0092100420684091f2e3e540668e030ace3e6c2688bd480930124034800102fe061e0668e02830b061c37281851f25061e05a850100d21a343718f3a830b0d7c1de83b3075e210c2a984391f2a16a47cf417f96da03ac6164167a1c618bc1d7801522ad056e07d8069007a2db4323864b0ca61a340548d5b11fa100419440b5816a04aa082c061022605fc09c40b580d202d47cb8f9902b6059c082813311c5041605a8f97020a3e620b3c001078e0f347c88e0300c202320adcf9d07723e6405a8f97090601a400084711f26326c61b850f1c06388436c84c1020b142c79d40b5816a0004082843d08cd041608283b9016a00047c98f9909063e540ad8f9b087e119a0adc36500d218dc79d410588c202d67c98c371f3201a420c840f1d063e5408280b5023705bc1234105881e3e5479d8f990802120c0008ef3020a3e7409983c50a1e380a082c36500d218dc42183eb1f361b94261843f09fe41640e680e984e63c9a05ace03078a0d94218919b16d901a60348f3a815b0f547ce406982b200040f08e0300d23bcc0ad87fd1d8102ae206865a80d301a476081691f3101a60f08e03019a00060008e8301fe380c05a8f9b1e7606ec0c28f97085a0c4407480690d161a3486e8bb51f1a3e7405587971ba601fc7c88f67007615141328218815702ac0008e8301fe380c0c28f97016a3e6c2168f3b037601a43468bb51f1a07ec06c815902ce0aac058825680d30004741810501fe02d47cd8f3b037606147cb8507015603a406c88d703b60d2c0ac8f8f05ba059a000c0b51f363cec0c28f970a0e10b418880e9012a046c22886f50de61be4329868d11ae02a40008069051e02b208dc1851f2e10347c8811b030a3e5c06d8401080e44b47ca411b89863cec0c28f97016a3e6c21680ab01d2036428381bb030e3e3c08d8ef309d61b4434781db02c63e620c3c0b51f3606147cb81870696235a0c3c0b51f3606ec0c28f970a0e10b4343870d09d9046e08d81bb05ba055c27581590da21a3c0ed4105830a3e5c05a8f9b1e76141c07f831101d23bcc3a786e30d0e10dc7c940b5830a3e5c05a8f91020a061c7018f050c8a438c0a8c1511f25041608281879f2602d47c880ff1d0601240c28f97081a0544370865306a504160ac80b51f2202ac0c28f971f2610ac3a7811b18523e6416e87111f1e061c74140b5830a3e5c05a8f99020a0a24701824302da3cea144c0ab0b96175c25280ff1d06015c05585cb0bae0c440c28f9701aa0b7408d87b51f2605bc760804518fa3e541b385372145090e08280ab030a3e5c7018f3b04863bcc16e8f931c421a345f581b51e4e0c348514243830a3e5c79d850b062203a439e8f3b036e02ac18881851f2e03a45f0872904e60b040028f271a8e0d2412141059e763e3c19a8e0300ae09547cc834b04fe06e40c38e83012a02ac18881851f2e036406a850b020a05640b481631d823bcc5618f930b8601b41ae8288820b02543158819101604143b343358372061c7418311030a3e5c01e8f990a160cc61ac864b0d1a37d20c3c311030a3e5c07480ff1c063cec1a581b91f32167c1218003030d090e285816d23ee0d62055c1851f2e02ac05ac42b1f2502ae1218e83016a3e4402e8f990662380c79d81851f2e142c055831101d233a4675833506b2193c2d586f11f3e3e742288c070802367c2ad4335816a3e4479d83311c0602ac0c28f9701aa33a4675803f00823b047b38f930dce3bcc24e849b0fad061e0b680670372305c0c340b59f320cc470182431d063cec0b680b484873cec1988e03007a3e640558311030a3e5c285835902da191c32586530d1a23f4793838b1f220cd4200840704850e2e1988e031f3200f418883590c8e194c0c28b971f2d0cc67c980ff1d063e6405581851f2e0cc47c8838b0802101c8438f94871706147cb842b1e763e6418889d90dee1bd4894865317ba0d4e07f8e83066b03a405443319e7603fc74181851f2e10348a389d886533c9c121d1971f2902d607f8e031f260c44074804300fe19140c28f9721c60542055c1851f2e3e6c05585031f3102ae7cd8f93016a3a0c79d809500da06147cb842d062203a406d80ab00d21bcc2288401080e10347ca92031f2102ae12181851f2e10b4188827b1f1a0ca437b86f52252194c05588431f2902ae0c28f9701d20cc40558f6720ce096c05643318802103464883671f210ca618881851f2e03a406d8ce908a210042038f9d066a3e52121c2431f3d02d67c98f9b016a3e6c7ca83651e7606ec03681851f2e10b418880e906523e342cd8d5886533e5407f81851f2e0ca48ea8e0313de0cc47b3432986ca06147cb842d0622466a05ac1851f2e10b418880e9016a191432790e30de2) (q (ReplayFast.packedGroup 6 0x3e62000c09f0002039c2208f9f051a0a1c0c88f8e80af03cc000805701cd019e70180f300923b0403380451f2a005421981bb013601a42668e09106a1a140d086930d0e0a440ec40a9807e0cc200ac0451f2a00542188f92811301247608f99091601147ca80691de605ec084913501123a0a00ac01506123e6400a82b31c0602a484c8f9081533e6400a807d877a3e4a00ac0151f1e06e47cc80451f2a026c0248ec100fa380c01f80f304fe02aa03ec0151f1e01f4054827f002a3e3c0dc80451f2a026c3758687037201a41f440ab80ce42c41ac40a980da3e4a044c409180501f607d80ed1f2e3a0c5608f9c802f019c1e580f32162016200acf991f3601147ca80491d8200040e98015087e0bbc7c6807d1f2201342458361002e380c0c08067079603cc02c86450c8e437436b863907021024741809d05763e7c44183ef036a06dc2618f271de629fc08c833d1851005e0248ec11f3201f47c8848b1f3601147ca80690002005c7cf8c5305763a0c04f84091806042c793401780fa3e6c0e98001002a10fc17780451f2a3e342c28f9100023e741ea86811ece0924353822b129a005a03ec015020a3e6415980491d8200fc7cd81d30002005421f82ef1f1a3e641ac86470ca601f43a68e8280fb000404e8890802b3e6c0008f97002a3a0c04e82bb0b563e7a02ec9510cfa1ba4608404581123e6c7cc8f9300923b0403e8f2702160114741806900b601747c8408981123e4479d80491d823e6403e8f27021606d42b180a91f2d0226022805d1d0501f60228e8301123e6c79d84d1088644bc7c8807d1f2e3e64055840111d20f1c0248ec1091601341ae83811f261b6c37b89d8815701147418f9900fa3e5c0448f9b1e76142c2688443225e3e441e380491d82122c03488ad06ba031c7c9408980fa3e5c7cc80690a063cec0dd80fb03b61a2c38380ab1f2204cc04440ab81f6140c03481bb03b61a2c38383c7011101f60228e8300fa3e6c209843d1f323cec1fc850500923b04034835d06ce3e447c9848b077a031a03ec4d1058501167cc80491d8202940228f3b01da01f400a8f9b01563c9c26890391f22122c0568ef314da14043b740ad89a2046a055cf3b00fa3e6c00a8f99015302b40e880e880fb0f8403e80491f3201a407681bb0a0a00540ed80b50d163e4489488631f2501f670180eb1f323e540248ec11c0600fc034807d1f2e0f3403f864b0db2022628180491d8201a424484c080fb3e647018001087a01f423380491d8200fc03484010826103c7418f91079605fa03ec5011f3201247608e03007e01a4044807d0c961b640548d491f2102a600081c71f39022670180010112071c4f140898a023e640248ec1007e01a47c883cb0916101202bc0491d8200fc034843d1f2a35a47c9401581120f0c0448e03002a0124760805702163c9c7cb804500d205fc20084071f2a0d9c4498f9b02b63cea044c0150112000434c8f9c81133e7408780150002316a02bc01500923b04022806901560d9c09980571c0605fc5b6872f0802191c12d90c10252120c087806301120e8c2a283de80af3e5c00a8f99015604cc0248ec1008a01a4054840100ae04a433886fb210e3e6c28184c080af02ac00a83670152100402b8483027a0e8a054cf97002a02ac07880491d82011403480a90caa19b4094848302ce04f61e98f9c81573e6400a8f9700923b04022806900023e5420380ab1c0604f41dc8fd4827b012476080451f2e3e5463e8f9281570f340bf40159f2e3e4400a83c71f3100567cb8f9100d201247608f99172e195433680f109162f6400a80aa821f380c7b3806913de1dca02ec04919860004024816f00ba10541b383a922063e5c7cc80a3208e060c7cd8503085a04f47cd858f00923b040348ce90986065422a81c50ff21e9c779810f03021f220c1c415210d056e283815a82df330c673416799ce3a0c1b38f9300923b0402b83a308023e6479d885f238e27620a8c3c11f3104ce1dc8367000204cc0a888491f2d054622483b900920c2c1e14133877200042078fd50785046e9428a7e81f301247608daf0cea194c205885e81d300043e140b586ce015c1e8866e815b06d40248ec102163bcc0568e0301e620542ae86831f2206342619038815b01240bd8ef31d82042c03482471f222f645f7866880b7218c4ae8bd880b3010c1ac4049816a0124741806900b63e4402c8f971e76068c79381b50a0203ec0ed868b2252054202cc05b1f2201247418f3b03463c9c0da80b50a0201a402c8e03008603cc0ed868b21ba433403f405980923a0c0d38059016a00046748ceb1f2602b422c841b011640fc0b784a6815b016c7c88f9900923a0c79d81a31e4e06d405a850100d2000407c81db0d1644a44318f9b087e02b4232405b80923a0c79d81a31e4e06d405a80e900b6041684c8e0280b73e4c280806901e6076c345868d21ba016c7b38dd3078a3e6202dc8d9083233a4675826500b63e343c78bb481d301247418f3b03463c9c0da8097016a14040348f9701f6076c34590dd1f2601b42158b2d01d2380c1e18293077503a67cb8f9308563cec05a850100d203ec0008f9907820412024c0b50a0201247c880e91c063cec0998f970236056e075806916da056c3258f9b0d1a1a7a099c1331e4e3cec0748e03016a3e64075850100d2) (ReplayFast.packedGroup 6 0x9e4263826e8023420482682f30e2e0d342bb83b902fa015c008904d05e624445ce81270ab22f2202bd0811566154c840851d1bb21c64384812b0eae13c47268ab915462a2c02b80fa8023088c15185e70a3a08246ec87190e421b0437e869d0d7e0b14164855704da09047c181c3051a167414e815d002100d682690810b8a0c8c179803500ee0da42524183996219e20bec17d14bd06061a6812a82ff0c8c82682f321021f8c0d58c8b171a00920bec5970aa616840be908102fe060c7db417f8c46413417985970aa616840be85eb0c0222f4840817f0fc6322c0c08183844628620c0cf4302da383a0bfc8bd14ae12e425785970a4228d450c8a4908ba306c521417da10208d20bdcdd71a9505be15c8a5e82cf11c43c4415b8dfe12620a8ce3b0dfe3b720a5d19d15d904f67478a5e826b14040954133840204946f8802680673594013401f803e00ca02cc3cb00b104a62958a7880ab01541bb401b8a56006a08ec47903fd046e0ba835a800f08f4003411987721c3a08bc53511a1043e1798792821718940ac91190f262b0c17d85eb2079042618f860b037e32bc5a7405da3560804092805c820b01c401340fb8a423caa07cc387217503c6238838e81d7370c4cf4091a26a024476683a681d303ac69e8b4081a332f401340c78f66463a05fc323093202fc28682b0802b15dc00a40c58c4237aa05dd0a5214209c205ac691067a0062056cde5133a28241028a5a8157211c7bc40a188ea3032044cc8d04e9021e27d8ca280fb37141cc883f05a9005e080801680d344d43ea40678c120aac7ff8d19033e0674127881d0b1a008c1ce80bb1d861dac229820e80bb0c9405e81af00dd015e55b8597157101269208775009248d414c8297125d01269208775008a08744d940459bca1dd2007c015009210d4013800f01420274022858f0735011604e80a100f21ef2007c049001e015c1c9804502e6222c2a586150dba04aa022c00f00ae0e5c02480150bba077c17d82ff0be600cc02286150c3a1b741ab91770f7d015e024854d001e015c0b9888a80af01242a89269086a457c30e80510fa9003e024800f010a015c2a58c130f4d015e00a8049086a009c02e89d7179a00042d0805680bb012421a858f001e021c0428027002a01741e8853f00ce1d6c3a3806905064902034c2bb094e18fc3ac40678092003c042805d07a2163c21a80510c2a021c013801500ce07dc11a8cbb14a21cfc18140678cbe08ca02ec54d11a2149c02e400f8092003c033854d11a2149c1184067801e1b3c0248435004e00541cb805b00ce18fc92040678a9638fc16c805d86da08ca02dc3251191003e3678049086a009c00a89d700b643b40ef854d22be49a40299015113e260c4958939024e1a84007405b979a036c2d18dc28093015402e85470092028440883250269012602e8541070e0e4c1c8805b009203444eb80150bba1fe403483d100aa01f403380d11b8605d4286812a80cf019c35682bc80fb04ac28984f1065d01a6034805d07260f443f1812a80d3034402e805b070e01243fc89d7002a019c6038f5480cf0064920405d81a2275c03385a100b9019e02a80a110220c942c7813480bb016c02480d113ae015400a87a710ea1f4c2a4926907ae1874095909b1fde01548e98051010e034422b805d049a05f202ec05d00320bdc6e18bcc80bb31443ab877f09f20b6a02dc04900aa43b406a87a700b61524934861502061464095405b8092015487680d50f4e1f4c08180d90d9e03444eb80150bba0e4c1c3834703de1b2402d913300ba2f34033850d03650176876913301b203543678dc305f63464356825e80b7005402a90ed01aa012417f83930d920d1c0f781e501b61b3c06889d72266045c7a88ec91d222d444018fbe8093177400a80d113ae012402d80550066168417b8dc280b701540198019179901262ee8055009200cc2a3839307a203444eb801500b643b4899805d179a0bec12a90a30c760a2c2c34067840e161a02ec5410a8e177402e4033805a00cc59e405d80aa43b489980d10d9e2dbc19288a903ae245417d8dc280b7052c7d985c516de1c0c09540579b5a3fa2026cabb1e950126024814b00660472024c6cf16de0c949348198808b15442a5839703be03543d340158bd60ccc685812a80033cec00a80011f2e3e4c0a880451f2a0d9489480010f623e5a00ac001002a3e5c28380fb037601a434581da802f106c0e78cee80033e6402b8f91008a3e540248ec1002a0134793805d013610cc0dd8001002e380c044805b098629fc7ce831f158206c202ec0451f2a015c7c8801500923b04245836100d20ee431b8f9280b73e6402d870500923b0400a80571f22122c282806900fa130202dc0451f2a00543868594809b042c2668697067e20d2000c04d1de60054274804500923b0402d810b1e4e07240008c6314fd016e02b8f91002a012476080691f26016c7cc404d808a3e5402b8f9100923b0400a8daf009a380c07c8e831c2a01247608109008a3e542198069077201747c9404da0b2192c06280491d82015c7c8804d00d201d4869807e80af00540dd80491d8201a402b8ef31b5e445482c868b0c96019c06281d92132380c1488db680cf005402b8ef300923b0408480451f2a10cc04d80690b79015e84c8e0300ce3c9c04f81c900ae))))) (q (q (q (ReplayFast.packedGroup 6 0xe406f806f011e17cc2ef8155019a07f42f983250ea60d0c08f9060819b182c0a88077149e033200dc0eb186e0e142388635198604bc04790630f16055445b8039045a006a06fccc301be038c047810d193e22bc0758c1b0be611c42ef80f103fa045c1b7811f834609ba08bc4710be612942ef810d0be603ac60d808f0cb211c406f80e3193e22bc07881fd1a3207e40378a7f090e03342bd8c1b09420572086c5f308e2183c24a8493025e2dc425280cd02a1037e0758c1b011e11c42ef90630f16054c06f85cd0c12125483588c100ee047c87e80cc81bf11c48318153011e177c06f91f30219037e075847120c605543c580df1036078c27f40eb9986038c04785f308e2177c08b860f193e03ac84581610a5a1ffc61b40eb81d6058608b859101c611c4047860f0bbe34c45a640eb81c6045c2f9806f0b2215e437f8dff0e921684075415d8b422f342118dc31f5a08ec26282fe822f045c2f9903c822f0c9413b80e3011e17cc23885df02a630dc030811702a21ffc1d287f300710546304811f06ce3dfa08fc0d322ee01da071c11f24d2173475e80710c12023c238849323ae038a094c8c1011b034c87e808c81c701dc23885df1b4a038c06990fd0115038e2e688c080df023c23885df186e01bc1cc81290c1a173430480e30d9504a6037811f8b1e30dc0478325193e150413b80dc80df30dc047806f0c1a173430486cb023e02f44b9411f88e2177c071d1d7118101be6618c3708e247cc04785f30bbe1ffc8d188b70ca207f4037918f023e185430083cf0eee023c23885df0be630dc8f98cc30ffe038c8d188b70ca207f403784a50d2a062c64f8f19210e049413789f906e62b4451c91ab0d7a1c2c5a3411f864a177c23885f31986468c61b91f3011e1ffc45b865103fa01bc7ac839b034604b45d340e3811e17cc2ef8c370ffe327c661847123e60c9409780110d960354838861503e607f40fc80e307363dbc0d18155184503ce5d58a56811f30dc15782ad0ba22b8438e808f013a00e40358389070a369489a81510252420433084a108c2160c08f844d059e0b341658e3d201e3fd48058f5f1e363ec4079809b08620584785412982a22b8415682af011e027401c83850712174403585f308e204a466191c5094a068c0aa82df059e04b48c686490afa1812094cae1055a0abc047809d007217440358151070a369489a838905fe047e23085830aca04a408f415b8a362eea0a8cae1055a0abc047809d00720e146d291350712174403585f308e2127c3a484f70162387c23285190cae047c8328128811f0aac238808f0946089488b408f8be611c457082ad055e1ea401c84a5059e0b7c1558151070a11846d2815b0cc2023c4f7865712d5056e15785d1064a163c101806a82a30c942388591014220fc3f58eec825321cc81691931721047e2bc8744822f44d413c40d5a0e200e2007c5f30bba045c2b98f13003e0e1c1cb8129001e415c1a383df01aa119a00dc5ef0042006c8c08648822b3114623861e821717bc54d410983da389a07dc691062902e636787d4815f352c5b780711bad015e1759010806b427c8e64011802200d402b897110fe329a02bd081209a0bcc1a6812b12da21fc2644035815e015c311904d05e6004445090810bb600d405c80fb186e330c1b981250216263c40489930e4e2bb207dc6232102176c095894112fa26043ab82a3243613e43b6891e817300d482683230c4617ac30082f3114242042ed848301721d5c398817f0cba01a427c896b15861db425980ad22f902e6241812a815f413417985012102060202bc011127500d631185eb0c0215dc2b88034802f3b340ad40118022005c05785db209a0c8c2f586230c0215c436682f319620da47d9907121022a6c84e8d0d00ae072c3da84a708e2133c05c810910120ce40f54057a2e210743f040178bd6005c7d986230bd618042b886cd10aa0c8c82682f30bb602bc07d80570562164c0258b7f22e1015e31186cd0bd618042b880af01f6118400b904d05e60c8c42a83a1210232c402b9159004a07ac475405786462ccc6a5805681f74134311885506460bcc84085db0eae1f8c27b887f0cba45c41148465191a1e0c080826f0b2502be311811e802f188c191904d05e60da408f40118022005c840904d05e60d34095887f065d005e00b80358c4617ac30083230afa00d42e78cae802f41341799081069a1cc409540118022154c82682f30c4642042f586010afa02bc01a8789002d00d61918623195e182401a4017a09a17ac1799081002e26243da401782a2005c826908105e60602057c17d0022057407d8553030a060c82686230bd618042be83230b9e32bc23c847d0bae174c84082f3069a176c11a80af0dfe0454248813922b2153c01087e1212a0ac44138c8707ee36ac2fb88ea815f4204311904d0aa617ac300857d0646173c65782f3069a04ac00bc75709ee0c8c3f18f59166611940578016830b188c6de418388fa41341798623210236f40ab41318b1e11ec23e87f9026200e20aec5530c4617ac300857d05c2378c0a8c5cf006903ee07d904d05e622c207dc9dd2102154c82682f3069a27cc03d9081209a0bcc31185eb0c0215f41a683230966049c0c18caf01f61d5c3f184f70f2a221c1b484650202066411a83f681f71184225815080af) (ReplayFast.packedGroup 6 0x8e4108023005e0c8400181a911120094312888109ca01c44274025804a42b2017c74121061f043ee87a523c61fd2011c0031042008c0179235052e1e1a017c7410e5620840118c970f7200bc92a886f09be00c442e402f8e82008c3958c970d8e00bc52f40238e82222401180510e82008c52f40518e8222242ee80510c16014c44287b900ca36fc43d4065800617d404984e509ba2114033886e80a70a5c3cd40518d8e00be6fc880080471cac36390830006024c04d80991ada162c44685b50fba1e946fc91f9100e1f0430582ab1a320cdc12787f103ba219426f881f10ed00367478cf3192d000e44c808b0006003441082990f810036017812a8007176c04580c1001a032404b809b013214043108003064a009481b8f5900a209a40298f2903463b1c7a380231f8e14641dc81690152076c708868b07a219b434b8fc080a700942ed8621206e031403240518bb61884012903700a22bac0a1805302860196310806480a3188428a8095013601440ea8325004a3d641338e7b04b618840658e9303aa073404a809b0a02036c7428e751a5a14643598b17047e040c6d840db8a02026c04a82390d6639d2065c5db099634ac18785ed0fd1014619281ad004a176c310903700a2066c032d06b17aa1442028c05100a7134c2688f0880a33e9c0c7402599122ce430582591912087c04d809918d2345c6498da11a39000e310809b012a02640018c892332308468b8c3d1b42145a001c08b0005008e31087771a5a0192001c777004603c406d845f0c42140428a90f3004a044c0d1800300a60f541e8904b0c0205d42e4913c80070ee400184d120d5000e00180c90136025474f8e75066236c2012c61d0362236490383130b25008e07880db1eb21ddc01181a500a200941ea8d0a80a30c7c4b48a7e80470c7c2ba83b90a0203cc0d3805111b233bc01180cb12d2169a065c0c9012e026c7978eb11e4202a46f0402582f2009406540f3911a025c04a80991cd6075412885a91cd239c42aa8e6c81e3188467b80db8fba18840788f591a16036c6578543018a30dc07984e709c2214206dc621012a026406d840109ce215442b87af10520de435540db8c42036c42a80fa81b718842ed8889037e036a07dc0950132210441d87ad104a0dec35540f38f5a0a6440740f1863e036e3e080970132201c76c820505321e32065c76905321d82063c6bb1bf1022e0088898811300c4095405b8256016c91a8a5701120dcc26e8cad14a5022616392350fbe177c1d68a5d09ba294c304847312ca18ca02dd235183d01362fa8048806311c424a8031064a027483d805b08e20ed4045802f0036022417e801912320d0455d8fcd1c2605b40264089806211c42498325013a41ec02d83b501160224097802f0036177c24380c708ea1ecc1c685ef138215e4208910b06a211840ab8508818f006c018881700b611c42498089025e00bc04e85df01b61f6c06580c7025a36cc0138b7681b717bc238832500b60ed409788170072124c04e802f13b611bc5f4403188e204bc017832500b60ed483d809d003603c42438031102e023a018c471092641ec1da808b025e00c41c687b50b9617bc41b80fb0af2129c21f80da81e30c943da85cb0fa229441a2408b811603fc0d64089a0f6006c23885c50f11016e83d801b08e22e3492483250036330c0d180eb013e04dc097805b0a52022400c80f101e6182c55d8d2481e7027c6618137025e14a42f781a3003611c42ef886901e60ad40f88d3a81e7027c09b85ef20f62a6c29b40f1a30e0d0418688688113095431f808880b730dc66180eb034641ec00d8b8d013e027419280f11116016c108873281e316845c6857910b203c412a80190f9d03c664682750c7e006448c40eba0f6006c17d40db8822270206aceff1c3205947f040cd85f63f8a04ec01b20f638b4017801b013a03340d48c37072641ec21185a105f62272066ccc3019a00bc61b839301b603545d740db813a00bc61b8395070a41ec60d801b064a04b43af81a301a60bec31f40d5986e0e4c00d8aaf019a306c1b985f90e821c6c5a340d3a3b209e2066c09d005e006c72a409d813a00bc83d801b05fa30dc60d84830a020ee400c84850846168425f870521c6082c8eb8fdf10863f6a026c3410099027600d8019013a00bc61b837300360c9460d8bcd01e6306c8e68b770e42330c0ca86bf024a46ac15c907705423944535409d805e30dc1c98c1b003611c40ad8403013a13945578aa505461d2c8a2409d950e1d2c36f402fa0f6006c1a6402d805e00b406a408f807214dc919401b88e2023c00d907b00de306c61b8385019a18241fe80770be6129403185f302a6054416982e480df41ec2ef84710be6023c071801b013a01bc07580da80ab182c02a80d281d715fc06fc44707cd036e33088a4813b0274066c5df0be6006c238905501c62e2410d409d803641ec047806f01c6027401b8c83198502762388b890b9a177c61b809d1636346c094409d8c1217342f980db1afe034c04e82d105ae0d3a04ec5830ad9006e83d80e3011e17cc23885df00360334017809d115e05042ec40cd803603ac61b838508e218d4661812f01be01bc2f985df00720334824908b05fe183c5b580d2819b11c487380df00de023c2f988e501d6306c61b908708e218d41c28cc3025e)) (q (ReplayFast.packedGroup 6 0x154c08983b90b82418c0ac803f0bba085c09682c105ae04a408b8cf0825b096c30d85db0c320bdc1a480bb07c6001c6804129807e0b0416b8129022e3402094c03f0916177c16082ed05ae0b4c08b8b1919da0d2c652412382260ee408385dd0bb62fe45fa8c0b06be15ec602855302462f5c93881278bba177c0b8817a8247177410b861b0bbe18641f183b317a61b940bd8c8320b20564069827303462f6a089cc19005e302c0898d92824317742ef8367081e0ea2083c1071a4e047e03185dd0c36177c30c82170cc231d41d4841901a5041e2ee85db17da010c69b85830af60ee42a98d291a66041c0008d89022b19148718da2820f03d430d86130c321cd40838d39022a10e40b58c72822f08f413e92a11b11044e1e58d5c821b010c0208cd0820f017c93e410583522acc05681039f76296a07fc583230503ee2ef812a81f3165c5e440f389ba0192017c02f002203ca078c19b00c902969088a56805f28d45ab80f116ae00bc51a80a501e72c0414d896a814b189419180a501823eec59f820109be009c4518064814b2a04007896b0e82420c0528201040a009c03889dc814b10a43fd402f811200bc5a78b5701e6003c3a09083014a04ac15880fb107e0e6407c82d509ba32f46cd8aec81f7009c6cd889681f320fc1cc82d5197a08048ce8cad159502965ab80f3001e1d04354812b005e2d3c2ee87c714ae269c52f87ef09ba0ac41cc8a31143a0b541828245197a08043568263014a0fd2079c02f169e04ac5ab8a81146a03067dd81330dbd00be5ab80c1005e0b1a078c8f3169d036e0cd84870f45032e0778261053d02ae10b80aa818f375c25040c58646135436140a98bea2af2045c14b14ad016e5698650804b009429182ab0632182c2ee80cb027d00961088148801f17e42f1800f003630dc012888f1416297491a8bc724d200cc06e8da50a8a037a012c00f186e0dcc6618125003617e42d885af00b6009450485310e421afc00d82b91365009602d800f0bfa009460d907b011648d41548b4e811722f425e8a34804b009402d8e4f00ca293491a84e116f9016e00791bd24d212ac032805b09c22cda02dc00f0bfa12f4270907b11e90096007801b004a016c04580a880b7003c00d85fd097603146d288b100b62442062c025001e022e8de84ab174d009600785fd0bf2178c5df84bb1b4a244a007c5f90bc617f400780c7154d007e2329040801f17e42f085fd003e16e40a783b7018a04ac00785f51b6a3d54904888b09ee13e401280cb0b06022a065c2131d86009a012c5c1064a022c2c1858f040605dc3fc81bd08ee0d0a00fc12b1c9e019426f800f10ce032c2ee858f0a46009400f80f90ff1032e0958e4f001e17e42d885af173a0af42c880bd04960dcc29887210d7e29243fb82b8819326149138a48801f17f42fc85e30bea003c06280c71c9e019426f9214818f17e42f185fd1c8e2e7c19684df00c9003e3208aa72502003c02d8833015103160958b0d0bfa16e472685fd0bf2178c7238e4f0579030602d89dc815316b45de40558ba20154666409b864636fc0d58b3910e1026614b88c68007000c09140978006048204ac0030ddd024e85489d1053624b2045c5f10b4a15a203bc5cd23fe3ff403b4067802215ea032c06501262ee2032ca5300ce019484889fc80cf022c5a1806513fa019c5d8809505ea17e43a09083012e2e3c7dd82bf1546049c4838b0d0c61025e04b8ea3199d02560338bb101162d0c5d684e324d22e3a032c065176201c415e808b013a2d0a032c3ff00ca3eec5c7801b1545022e4c680931772022c5d8922714a5022e0498bb9012a17f43a0908301160264100900314a50266045898d01262ee404a85fd0e82420c0138a5323c602a2045c0931772022c013898d00e20fb2045ca5301322ecc5518093177202542fe8741210608048ce8ae7011634642368bb681332a8c04c8a53131a241c0498bb9012a17f43a09083013608048ce8ae70c160aac3f8887905360a5c58f89fd06360844098409b8a46024c5dc80950bfa1d041dc802701a20d8c5c78373024e123c6a185b681332a8c2f8898d01262ee404a85fd0e82420c04582ed0136294c013807113fa406c04c40a980e227f204dc20101262ee404a85fd0e82420c529919d020e2b9a04cca9d15cd022e045898c812f009c91482e301a1025604a8093177212c41e440938126263204ac98d120e12f45dc80938022022e14d8b1e80cb01945dc8a5300cf489c4c6406594a601944c684830412019c095848d0aea1dc45d9406589062d0c1bd8065040208344fe86a3226d01962ed867b00c9019e2ed8d9900cb2b9c09582bd0c4206fa029ce0d1c6a1554721405184ce0862012c7bb004d008e31286c3028e18a2006c0bd1665000e0118003001a0d2400c8895192e1cb43a187130bf217f487c8373186e04ac43284df096a0bd419687808047225400180230e5a1d0c2fc85fd1112178c4468025109e138443b84e51c9e2202012c0031e2646f441c84b110c9008e001800d01360264444858b0b5e16d42fc874121060a643e087dd056e0804082400d8006008c2fc87dd000617943fa80250006178c4468023104217f4403860b0556041c0068781111212d47448864805f006c0954025818e000c01185fd024a12246618864801b1e9444a82090019) (q (ReplayFast.packedGroup 6 0x85c13a805f1802302c2c1806306e60f62031c3b90bba19842ef8bf5248e49e45fc8c0517fa100489291290dee27645ef405f8c32186c2ee821704ea19842ef823d19fa01640ac817b187e05ac68040598aa601646788f050c8a438c11b8cf480b317742ef80bd24f1013e027804503de31d4031803b0bba085c12d91d50006001c2ed8059047a33f460e8cf11a0e313c206838319e90166003804523aa07bc63a80630076177410b825b0bb60162027c04523aa001c0f78c7500c6017c01d85dd042e096c02180030bb6013c02ccc0117a22fd4627840d18160e0c5fc404f8c3210942ee85df009e30ac6aa866b077203a2027c553009e33c42348d52809f154c07b86450c8e438c3298237189e309a022c5db0006011c0218553000e177430d8619009e01646008be724a2302c34d8583008a1ba41dc827900db2fe4892823724fd016602185db0006011c0278553000e177430d861901ea016467e8d070b0601141dc827919ea310c32290e3031208dc67c924719e101660218003008e013c020855324a243bc32280591b11013e2a98003000e2f8c662804f19ad011e0238be3047a3312023c23f01ad011602185530bba176c2c183b9008a000c2a9804717c63314027c46919a501160018007180233f466b80f5047a094c9284043800e176c2ee857b1b1616ac2d08d9c8007001c2ee861b0bb6186411080030af641246058d8b0086011466f8271047e211c49389250b561112022c5dd0c3618640f680ba8087177412d821719be097468f4003800e011402c8043000e013c0014059800e17742ed83b901fd013e2ee82170aa6013c2b08d8b1ae2337c11f8ac8809f176c2ee80490692085c2a9804f0b56338411f804118f235d2027cd8f1ace335c140823f0082041c322864d21c61ad489280cb1af2491c61540038bb6177402182170aa6001c02c85610b06013c1dc80031acd01668c183db005d013e02785530bba16fc2dd85db0ad2160c1dc85ab1aea35846708237085e041a021c007008601166058561181e16ac6004043800e010c6b38d710ac216ac6ba40438aa6001c30d8619008615846c59183005e0f6c022827919be491c020810700b23602021c25b0aa6001c2ee85bf0b76176c2b48583077201b400185ab1ac2010c11b86e10dd2194c3278c4f020e30c40848ce0800703d42ed8d8f1aaa0a0421c8c730006056469782fb05a20b5c6a281c318ed01b630d8619008a09e4923806d19ae35e40208e49020d01b62d58ce11b0601040838059885e0622023c5dd01590116031927c800f01b400385dd0bb601146c98cdb01a615ea022c09500da001c04b80ef079e013c02283b900fe191487190ef02020ee411f925100b2368c6784045800e01b40238095012e03bc1e7804f077201140fa90fb00fe19148718d291b46349a03fc359020e3282022c3b9008a191403f83b9020f08fc41140458c36186413883cf0772438c08080451a1e368c68941018772334c6d18cd0808b0ee42ee823f01ea09ec12e80810c9a1ad414f8349008903be1dc8cdf07ba35c411f80f50082020432290e3224a440c6c04097812a01b41dc80070c36184c30c809719be0f746b8823f01ea01041f18301029a36040308120812f154c47f4095808e176c2ee8c0b0af6170493990630d2a2fb2036c0070bba176c2c18c0b19be04046c94059a4a233d2023c0590aa6001c02383b900da2f8c66f8cd319b60f3c0278cd1022a01fe07a85db1b1201fc662815902ca332c17d82d718c101b602383b900b2154c04a8c0b17e22fe41e7806d17ea0d7c0778239012e2f9a077c095008e302c1e78bf500b22fe41dc855301de2f9c959925081df2fe41e78bf506be01b45f883b90aa6025e2b08c0f08720ec48948107012e2f7a04ac0470772177430d86130082025469f823f01ea020432686b506ae32cc3cc8044812b011c07783cf012a3532077c04100b2011c1dc855307ba03bc11f80f50102191487190ef24a233c42b092951ac103be1af80410772154c11f80f50102191487183b281a70ee42a98d93180a35ac1e78041047e03d46ab808106be191487190ef076210e46cb85611a02079c89d4047800e17742ed802f01a61fb401780070bba177c0808bf117f209fc03683bd17ea0e84207841908022ff45e88431008e03bc130832b020f06e45ef4101805e177430d85db0bbe18641e583c51aa60e8420c823f080209e461382610e46056408c40d397c6334c1e28cda80b323fc605800719be08fc6a680d31aba177430d86130bb632fc1ab80590c9a1ad4231825b0091016602c8d92809f04345fa804f17c5034e2ee85db01a60f3c2bc40d3800e337c6a68d71012b302c020823f04fe32fc0dc80950862360492386af185d025660580f501a60252003c11f000d034e1e28d92800f044c091800707b902ee5b28216800f17742ed85c10af6001c09d9062800f176c2ee81070af6154c10b825b0fd616fc2dd861b0c26177c30c80bb02f6484c641812702b215bc63280d303de438462e8441000e0404233851506960aec63640bb8bb61774083857b0aa6085c12d81130772186c30c8129189630d4021811705ee0bec1a48159000e02ec61f411785820b5c08b8c3e8253176c2ee81070af6375c30d861302520bfc096917706ad04b62e090628253176c2ee81070af6) (ReplayFast.packedGroup 6 0x3c3a0908300520c8c3128003008a24ec01b80650c12012c3ce84a10402151c8ce8cad17ed00de27084df12ee46f44c24029804600a41928071004e00dc1558039033641848ea81ac807301940148071064a163c0138213042208041018023001e1d0484184e109be24c44b682bf024a016a01bc02900e2009c1008037132e2cbc01140378046003c3a0908300ca1384498919d129100a6821892c804700644cb83230bea18941ad82fb20f624ec0118cf7094208047dd893e8047013c1008fbb128d007e9348058801b0a644964007801a00c4003400d858e032426f8065001e1d0438d800d003e008c298848d000e14cc192837506fe139c395908320e20c9412d8ad91702213452182ab03360ae483082a7049e07a40af402389ce00340078741210616d428f8ad710d61f94092816e803f0034064801f09ce2e0200fc00d001e1d0438d80c9210643e492c848d2356290a006c00701fa0b1c00787410e3604f4100872b14be001c28f88e721f1001e00381a9001e1d0438d863d1bca3a3a005c87d00c900265048297133900160818ab28007000c0048db28007221c0068003002200143c988170fc610fc22f800a801b000c0088005110e1e4c40b8cc908be115c005cacd05f500263c99175110d000e018801100060014191862501ea12841d08cb11232160c01486d31fa60da444340058646043c83d80050012000c005802907ca0032005c009000a41ec00183a10c4a043c0ac850104b60c8c1a485831eae030c345868921ba194c0058b331d3603b4053803d023638aa005cd5f1c2a020c71581451f01002600286250b1e36cc03882e101a6008c44380b1016e00248a5801e80130bb404640058fc6393440b8625064600141b980090b1e36cc17083f10b9e17342e88bd50e6e0dc482287f8801300143ab87e31c9a2c3422b845f20f6043c40b832300120b1c06384a10cc2190c918803903e607b400581c10b8a12a407c8e650ad62f1a005c3230c86205c31280a9010601443bf888710fe0312004c37d179500163128e4d0eae2c343f183b920f60564280825b069203fc061868b0d1244a486e90e900a601d4005872f11360eec6d9803b00120014020806710da0ea401b8661045e3db2033c3b902b20d2407d80670aa602147bd80831d29021689283b1019e02147be80831d2d02165ea8fef09861344330818d1e49014e0ac8501069203fc061868b22521d5c3c98b0d0fc6117c72683b90c4a014c07b808501f636cc03385531c46449457c8e2480a70ee43129099220621b471a8e39224a154c11a85a100a503fe3c987e308be1894280834901fe040484c886d1bdd04060428de881ff189472683b920f6056412d83230692002c39780a91b660404739808304d23cd407f8f448203096c1dc81590e5e0cec43683a91cf219841348f391e9203fe13d8b7281f7096c7ab8e2b0e5e226c74d804101063e02042c15915e602140b98bf31da63c347ab8daf1876030a07bc6651abe02145f9409b8b1e0c741558211049e231453a405d80ba4672000c001013503d6000865c81df000420b404b8002012a074c0011181035e00081be81a7000431d40cb800240da060c00112cd02fe00086ac8177000436240b98002180a05ac00112c902b6000841e8153000438140978002422a04ac00103f9020e000826a810300042ec407f95ee29845e58a0f10a62f3a036c0010be6292c2ec406380c602a42fa800d009e00bc17d84470a8a0efa034c0011b7d018e017804f00b2080425e84b10b323eec461405f8002204c10a858103e21f1202cc03120f601644d982971275016600680c100b200bc02780190402017c09280be80bf2ea425e88ca80b346f4006404f801a009c02780d10f2220fc39c404f801a04ac0008019004e16346df85cf0b8a17342e88737082e1f8a006c019001a0412026cab3015a3eea006c04d035217d400684a1009e0bec4848447006200bc1d084611b09013e83d804d02550036026800d24ba04aa006c04d035217d448485830151000e000862506421644001800d206e02f44ed88b316d22ce410d8eec809b189402681a9156617942fc87412106013c5be80031a0a0032027c1a9156617942fc8741102e18941908887064e0ba457784e100ca066c24384d9016901360d48a5a808f12e40174045866e221c1584043863e3d4a01fc7f7050900861bd802e800f14bc02640038daa000665580030002184c00383d50a3203ea003c0010c36177c05c800102e634da001c0011c2a000400182270002186c2ef8068800703ec00186130a31000e000915307aa34da000c5db008e013c02185530006001c2ee861b0c32011410b8dd704b62d9401081e500be03d40008cfd04fa493c8b190ef0d62191414f834900c60ee42c18d8a800303d430c861b0bba085c5b281e50042096c6eb85530bbe01b4000834900b20204041803f02b204e461f846918990166322864d21de1ad4927829f04f63392000c06d0bb6186430d85dd042e2d940f2802104ea19846eb855300c61914877924f000249dc02c406d8bba176c1dc85832371018e2ef8081010600fc0ac813924e9017e02786190c361774022821716ca079413a85db008e010c2a98003000e30045f3924f18161a6c2c186e9077201b2023c04f0086154c00180070bba186c2ed8619008e)))) (q (q (ReplayFast.packedGroup 6 0x47cc01680dc800b41ec005801b08e201d40138c3707263b34002800b186e0e64013801d0036330c312877b025e205c4b9806a800b0e641c68393015e018c33b8023000a148c05a90bd178a0854029803900ce00f41028f708047018c2c08e3d00f6010c2728022804f002c238839f1951007600e8137001600741cf8498803b330c097907b003a002c00d8471004e20fc56e807d04020bfc02a805e804f006c0058027186e369c1c68047008a0c1a023c60f0c1a18443bd80ba808b016c02c40278036009c2728051053200ea00ed2690017006c00e800b00221dd2005c00b0a3e297c00585b51986049400d82b90d7a1c2c28f8c3706e6199c29c400b8036085c0228cc3186e0dcc2f98471009a369400580470b9a1f341b5852d012e013c37f857d1bfe24ea027c0450016306c60f4047803a30dc23885f3008e306c1c286a50102183403b86cb015203a2023cc371b4a22f452b8cc300c217cc23886ff008e19e404082ad0b8618cc05e80a50e923f82005ccc3186e006c1b980451b4a0494005875d009e03c46c885311ac6246a005c4710036330c61b8061008a085c09285f30eba228402780770016029c2408367246202d404a8c1b082a103c2d0857d00f2161c0238922809f30dc1b9801b1b221374491404d824a027c05180a7009a46ca022c01d186e17cc3108ef11c3e01144368748808b006c00e8621042e330c0978c370be601841b9812508e2306c2d980450fbe013621383f30f0901161c480a10b8602b4116909d00ad00ce01d8d9114ad009e02682990089007600d800300fd001e00e802709be001a00ec007006646f4001401385f6020a001c0030562007400c8012809703640c990f2803b182c034801c8027000c0098593000d004e270804b00260004270801f041a137c8bf804e8033185400180188027000c007400781e2000c18f80070ba617542e380b8800f001c04380a6800f0224003860b00d20c7c001801300ca1de40d680c1063e37dc23582ee802702240038003063e175c045906120d2469c1fc88a708d600040d680130a9d001e04d80068113000c158401d8092000e018800301e2137c01340038062276c00184e1017d001e043806480070c7c0d680890006007405b80b1000e026c04c80e6800f001c032808b011d030618f9061062e074c69040bf89be013a012c025057100ce2708032817b0e141c484608167216c17e40af87261622017c60700ea00bc1238e1d105a3f92017cfe31fca3f641e0802e80f701ec01740ab889e00ba054c4c307f9019626b8064814f136c032409b89e6019204cc4f500c902362788064811711fc032408788f2019203bc60900c901562e2805480af171403b40058a4617c4002403780ae00da012c2a505460092042c03309ce009a000c001179501fe000807e81070004055407580022462039c001179901be000884680cf00043be40638002113202ec0011575016e000886080b30004425405380021f62028c0011645013e0008b62809b00044f2404b80022902022c0011615010e0008994808300044d2403d80021e8201dc001140100e600087bc806f0004555403380022e0a014c00115ed009e0008ba4804b00045354023800225d200fc001179d00660008197170a2f2a007c001141d00260008a60800f115403240058c160aac04040018002008c00280070a460344100801f004a038c2f8800f0e82420c39d80f30115001e011800700ca007c0028023006608040008019001e1d0484180088033008c00f80010bea0ac40758018803f001400f8022804b00941584023800204aa00cc01900020014158809b0462377200cc0010032001404980e30255002626e808a8003009c00080091c9a0062004c005004e163400083911d6a02cc22c80730052024c4438cc908862b32000c027000a00a42c680012452182403480928003009c00291bd005216340118037001e1d0484180011056002403284df13e6292401c8a9d01a62b8a004c7e70756002201cc03900c900060138005237a00a42c680231026426c5b787a7017e0194000803989be27cc14a8b188003000458680ae806f00bc0138005237a00a42c68019009e018c312903500d20c8c000811b2136474c43f875707e2198c33c8f7f038212c43398585174500a601380710009009e0148b2f0052001430480191b66009c84d811d003100a601480370006006201bc0050052038c15e402980ca026427089e68013170c3d380c0800f001c0028009183601642f9873b0065002660d8008800f00149348005000e00260718058800f0014013916110361824003805916de426c18340079e22001601480070012000c5de800501e500260038008800b001c52d80290a02001400792550e822bbc84186c7001201748b540058a02001c52d8029156601348f4874121061b1c00280bd00ba2bbc0cd8043006e3272002c007005212841008004806f021c06d4029800e008c14d8b288047008c01b809d00de0162011c0230a020ac401480230a0204ac934803b004e080401c802300b2003c3a09083233a1eda01dc039004617d42c68c1b073201f4017879f096e201201cc0230bea00dc01c803b00e2163460d839900fa01647d485810be2137439d8064807737b40114039800e24da01bc135004500a6003899c8047001c4ce89970046) (ReplayFast.packedGroup 4 0xc000801308e204940558033005e1c7c2bc40038006006c005801700260014018907b004630dc0778419048e0394191807503622b0c037882e8047002c00b80310091000e00580090016005c61b8373198604940098b4d0002001483d80030216009401a8072803741ec005800505f6006c7f1401d94ae00dc01d401b8016005c0098582802f330c8de8c37001641ec00b8013000a15142a3801b019a02bc01782f901be02ca00dc00b0026001422480630fc60bf401740179aca002c83d80750026006c002801d002e0bf42308d6500c6008a00bc00b00260074002881715ba018c230907b0036005a011ceff1fc2058c7a6401780ea005c17d80d4803b41ec0058005145a002c009801b20f6007403a800506820bf402e86ff1079007601882b10016001c61b8543002641ec00282fb005d006e0058005003646f4018907b000e012c561401b800a007401185ef0035007600e861d0026002c3b240238016001400e861d06aa044400987a70055007661b8399000a007483d8ac2803b03640e4803121e1004e0028e3300160274934857b0016001483d8012803741ec0b3400ba0f617ac7148005986e001400d800b1b9246f42f98471073e0e3429d8aff190a0c1c03690510c2e00b200dc00b000a17cc23886010c2a183430b8b05186e)) (q (ReplayFast.packedGroup 3 0x164400640118002002c00a899c8017002c49d400f8002001c49d82f1128e18844b1800f12aa0384049400f81ae2e144ce400b8006261400784df00ee002a007c997000633ea005c0010c42035c06589551bca0a9415b86bd0e16000c4c2867b1a220084366899e8013000c4c24007802200060018085000e007c005800900e20a940009189040200fa005c041052e003a003c0290032001a002c12b000700c400b82170062002c0098003000a005c224801b0fc60094011800108e200741b98497024a0fcc28f801e804b02ac01d40238156295a00dd07b0062006c661401d8156007200dd1f1000a002c17e8c37002e) (q (ReplayFast.packedGroup 1 0x26004800b18b1003626f808c801700245ad8001000e188400585e9133e0044006800f01221684173867f1eb20c94049400b80162672006c00712c6) (ReplayFast.packedGroup 0 0x480050002000c006800680130a6c00440019e1e0002003c0071631)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32797 : (runProg 6 (evenMask 217) (s32797,get4 s32797 0) p32797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h87 h90 h99 h107 h108 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u14 := (R u78 Z652 78)
  have u88 := (R u24 Z1182 24)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s32797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4407 u117 117),(R Z7808 u108 108),(R u1 Z3 1)⟩,⟨Z864,Z5296,Z864,Z864⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨(R Z3118 u108 108),Z6806,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z164,(R (R Z4671 u63 63) u127 127),Z164,Z164⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R Z5453 u63 63) u127 127),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u121 Z2128 121),(R Z6228 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3443,Z6959,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4867 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1447,(R (R Z5597 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2454,(R Z6434 u108 108),Z2454,Z2454⟩,⟨Z3713,(R (R Z7253 u28 28) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5153 u84 84) u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1734,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1734,Z1734⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6666 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R (R Z4047 u63 63) u127 127),(R Z7544 u52 52),(R (R Z4047 u63 63) u127 127),(R (R Z4047 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4467 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5333 u90 90),Z917,Z917⟩,⟨(R Z1974 u110 110),Z6056,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3302 126),(R Z6852 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4767 u63 63) u84 84) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,Z5486,Z1235,Z1235⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z6294 u80 80),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3519,(R Z7029 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z431 65),(R Z5065 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),Z5632,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),(R Z6488 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3783,(R Z7301 u80 80),Z3783,Z3783⟩⟩,⟨⟨Z651,(R (R Z5188 u84 84) u117 117),Z651,Z651⟩,⟨Z1759,(R Z5784 u117 117),Z1759,Z1759⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6713,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z4184 u84 84),(R Z7605 u99 99),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4531,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5371 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),Z6120,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3337,(R (R Z6879 u52 52) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z302 7),Z4802,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1341,Z5513,Z1341,Z1341⟩,⟨(R Z2264 u43 43),(R (R Z6344 u52 52) u80 80),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3572,(R Z7097 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z515 u43 43),(R Z5092 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5681,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2596,(R Z6576 u99 99),Z2596,Z2596⟩,⟨Z3859,(R (R Z7419 u80 80) u108 108),Z3859,Z3859⟩⟩,⟨⟨(R u7 Z720 7),Z5222,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,(R Z5848 u117 117),Z1823,Z1823⟩,⟨(R u121 Z2952 121),(R Z6741 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4251 u63 63) u127 127),Z7661,(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4584,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1088 24),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2077 u120 120),Z6178,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3385,(R Z6899 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z327 71),Z4839,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1384,Z5549,Z1384,Z1384⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6398,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3644,(R Z7167 u108 108),Z3644,Z3644⟩⟩,⟨⟨Z551,(R (R Z5123 u84 84) u117 117),Z551,Z551⟩,⟨(R u1 Z1666 1),(R Z5713 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,Z6626,Z2646,Z2646⟩,⟨Z3983,(R (R Z7483 u80 80) u108 108),Z3983,Z3983⟩⟩,⟨⟨Z783,Z5261,Z783,Z783⟩,⟨Z1871,(R Z5972 u80 80),Z1871,Z1871⟩,⟨Z3018,Z6773,Z3018,Z3018⟩,⟨Z4324,(R (R Z7759 u28 28) u108 108),Z4324,Z4324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4420 u63 63) u127 127),(R (R Z7823 u99 99) u108 108),(R u1 Z7 1)⟩,⟨Z879,(R (R Z5302 u63 63) u127 127),Z879,Z879⟩,⟨Z1931,Z6020,Z1931,Z1931⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6813,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4691 u63 63) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1146 7),(R Z5460 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2149 46),Z6244,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3470,Z6976,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z389 1),Z4883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5604 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2467 46),Z6448,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3729,(R Z7265 u99 99),Z3729,Z3729⟩⟩,⟨⟨Z618,(R Z5166 u84 84),Z618,Z618⟩,⟨Z1743,Z5763,Z1743,Z1743⟩,⟨(R (R Z2741 u54 54) u61 61),Z6680,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4131 u84 84),(R (R Z7562 u52 52) u108 108),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4475,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,(R Z5346 u90 90),Z942,Z942⟩,⟨(R u7 Z1981 7),(R Z6076 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,(R Z6859 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z269 u14 14),Z4774,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5490 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6304 u80 80),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3528,Z7039,Z3528,Z3528⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5069 u84 84) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1554,(R (R Z5642 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u121 Z2547 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3801,Z7337,Z3801,Z3801⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z5197 u90 90),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1763,(R Z5819 u117 117),Z1763,Z1763⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6718,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4192 u90 90),(R Z7615 u99 99),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4546,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1046,Z1046⟩,⟨Z2030,Z6136,Z2030,Z2030⟩,⟨Z3353,(R Z6886 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z308 7),(R Z4809 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1365 u28 28),Z5522,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2302 46),Z6356,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3593,(R (R Z7135 u28 28) u52 52),Z3593,Z3593⟩⟩,⟨⟨Z522,(R Z5104 u84 84),Z522,Z522⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨Z2607,(R Z6588 u108 108),Z2607,Z2607⟩,⟨Z3863,(R (R Z7432 u52 52) u80 80),Z3863,Z3863⟩⟩,⟨⟨(R u71 Z742 71),Z5237,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1831,Z1831⟩,⟨(R u121 Z2956 121),Z6745,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4274 u90 90),(R Z7680 u52 52),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4624,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,Z5424,Z1112,Z1112⟩,⟨(R Z2081 u120 120),Z6188,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3412,Z6919,Z3412,Z3412⟩⟩,⟨⟨Z334,Z4847,Z334,Z334⟩,⟨Z1391,Z5566,Z1391,Z1391⟩,⟨Z2401,(R Z6410 u28 28),Z2401,Z2401⟩,⟨Z3651,(R (R Z7192 u28 28) u80 80),Z3651,Z3651⟩⟩,⟨⟨Z559,(R Z5132 u84 84),Z559,Z559⟩,⟨(R u65 Z1694 65),Z5726,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u99 99),(R Z6636 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3999,(R Z7494 u99 99),Z3999,Z3999⟩⟩,⟨⟨(R u1 Z817 1),Z5269,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z5980,Z1888,Z1888⟩,⟨(R u121 Z3046 121),(R Z6785 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4340,(R (R Z7768 u28 28) u52 52),Z4340,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4428,(R Z7837 u108 108),(R u1 Z14 1)⟩,⟨Z897,(R Z5316 u90 90),Z897,Z897⟩,⟨Z1953,Z6028,Z1953,Z1953⟩,⟨(R u126 Z3199 126),Z6823,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4714 u117 117),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 Z1187 24),Z5467,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2171,Z6264,Z2171,Z2171⟩,⟨Z3491,(R (R Z6999 u28 28) u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4893 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1490,Z5611,Z1490,Z1490⟩,⟨(R (R Z2501 u108 108) u110 110),Z6464,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3756,(R (R Z7274 u99 99) u108 108),Z3756,Z3756⟩⟩,⟨⟨Z625,(R Z5173 u84 84),Z625,Z625⟩,⟨Z1750,Z5768,Z1750,Z1750⟩,⟨(R u126 Z2818 126),Z6688,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4144 u84 84),(R Z7589 u28 28),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4494,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5355 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1990 7),Z6098,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3321,(R Z6864 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4783 u63 63) u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u121 Z1279 121),(R Z5495 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,(R Z6320 u80 80),Z2256,Z2256⟩,⟨Z3547,Z7062,Z3547,Z3547⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z5077 u84 84) u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1574,Z5653,Z1574,Z1574⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6552 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3827,(R (R Z7393 u52 52) u108 108),Z3827,Z3827⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z5206 u90 90),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1788,(R (R Z5827 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u57 Z2941 57),Z6725,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4221,(R Z7625 u52 52),Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4559,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u87 87),(R Z5395 u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2052,Z6148,Z2052,Z2052⟩,⟨Z3372,(R Z6891 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z316 7),Z4818,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1372,Z5534,Z1372,Z1372⟩,⟨Z2336,Z6370,Z2336,Z2336⟩,⟨Z3613,(R Z7148 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z531,(R Z5110 u84 84),Z531,Z531⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5701 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2612,Z6600,Z2612,Z2612⟩,⟨Z3875,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3875,Z3875⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5246 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1857,Z5954,Z1857,Z1857⟩,⟨(R u121 Z2960 121),Z6751,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4290 u90 90),(R (R Z7744 u28 28) u108 108),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4636 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u88 88),Z5436,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6206 u99 99),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3420,Z6931,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z338 7),Z4853,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1430,(R Z5577 u117 117),Z1430,Z1430⟩,⟨(R u107 Z2428 107),Z6418,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3670,(R Z7211 u108 108),Z3670,Z3670⟩⟩,⟨⟨Z575,(R Z5141 u84 84),Z575,Z575⟩,⟨(R Z1706 u99 99),(R (R Z5731 u63 63) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2694,(R (R Z6646 u52 52) u99 99),Z2694,Z2694⟩,⟨Z4018,Z7507,Z4018,Z4018⟩⟩,⟨⟨(R u65 Z845 65),Z5275,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,Z5994,Z1898,Z1898⟩,⟨(R u121 Z3059 121),Z6794,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4364,(R (R Z7780 u52 52) u99 99),Z4364,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4441,(R (R Z7844 u52 52) u108 108),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1963,Z6046,Z1963,Z1963⟩,⟨(R u126 Z3204 126),(R Z6843 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4731 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R (R Z5472 u63 63) u127 127),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6280 u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3505,(R Z7012 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4903 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1498,(R (R Z5616 u63 63) u127 127),Z1498,Z1498⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6476,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3775,(R Z7283 u108 108),Z3775,Z3775⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5179 u84 84) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1755,(R (R Z5773 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u56 Z2828 56),(R Z6700 u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R Z4171 u84 84),(R (R Z7593 u28 28) u108 108),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4511 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z971 24),(R Z5365 u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u7 Z1996 7),Z6108,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3325,(R Z6872 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z291 78),(R Z4791 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2260,(R Z6332 u80 80),Z2260,Z2260⟩,⟨Z3564,Z7082,Z3564,Z3564⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5086 u84 84) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1582,Z5665,Z1582,Z1582⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6566 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3833,(R (R Z7409 u52 52) u80 80),Z3833,Z3833⟩⟩,⟨⟨(R u7 Z713 7),Z5212,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,(R (R Z5837 u63 63) u127 127),Z1818,Z1818⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6733 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4239 u117 117),(R Z7632 u52 52),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4568,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5406 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2067,Z6168,Z2067,Z2067⟩,⟨Z3378,Z6895,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z320 71),Z4830,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R (R Z5541 u63 63) u127 127),Z1376,Z1376⟩,⟨(R Z2345 u110 110),Z6384,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3633,(R Z7155 u99 99),Z3633,Z3633⟩⟩,⟨⟨Z546,(R Z5117 u84 84),Z546,Z546⟩,⟨(R (R Z1657 u80 80) u88 88),Z5709,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2637 u52 52),(R Z6616 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3923,(R (R (R Z7470 u80 80) u99 99) u108 108),Z3923,Z3923⟩⟩,⟨⟨(R Z779 u14 14),Z5251,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5964,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u121 Z2964 121),Z6759,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4308 u90 90),(R (R (R Z7752 u28 28) u52 52) u99 99),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4648 u63 63) u127 127),Z160,Z160⟩,⟨(R Z1128 u88 88),Z5444,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6216,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3427,(R (R Z6944 u52 52) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z4861,(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R Z1443 u90 90),Z5588,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2434 107),Z6426,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3692,(R Z7236 u52 52),Z3692,Z3692⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5149 u84 84),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1724,(R (R Z5737 u63 63) u127 127),Z1724,Z1724⟩,⟨(R Z2713 u120 120),Z6654,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4034 u117 117),(R (R Z7529 u28 28) u52 52),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5288 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u117 117),(R Z6002 u99 99),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6800,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4380,(R Z7798 u99 99),Z4380,Z4380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4408 u117 117),(R Z7812 u108 108),(R u1 Z4 1)⟩,⟨Z873,(R (R Z5297 u63 63) u127 127),Z873,Z873⟩,⟨Z1925,Z6012,Z1925,Z1925⟩,⟨(R Z3120 u108 108),(R Z6808 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z166,Z4674,Z166,Z166⟩,⟨(R u7 Z1141 7),Z5456,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z6232,Z2136,Z2136⟩,⟨Z3445,(R Z6961 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z367 71),Z4877,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,Z5598,Z1461,Z1461⟩,⟨Z2459,(R Z6436 u108 108),Z2459,Z2459⟩,⟨Z3715,(R (R Z7255 u28 28) u52 52),Z3715,Z3715⟩⟩,⟨⟨Z599,(R Z5155 u84 84),Z599,Z599⟩,⟨Z1735,(R (R Z5752 u63 63) u127 127),Z1735,Z1735⟩,⟨(R (R Z2718 u84 84) u120 120),Z6670,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4122 u84 84),(R (R Z7550 u52 52) u99 99),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R (R (R Z5339 u63 63) u90 90) u127 127),Z926,Z926⟩,⟨(R Z1975 u110 110),Z6068,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3303 126),(R Z6856 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4768 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5487 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6296 u80 80),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3521,(R Z7031 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z436,(R Z5066 u84 84),Z436,Z436⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5636,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2535 121),Z6492,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3784,(R (R Z7305 u52 52) u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1760,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1760,Z1760⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6714,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7608 u108 108),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4534,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z6124,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3341,(R Z6883 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z304 7),Z4803,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,(R Z5517 u117 117),Z1358,Z1358⟩,⟨Z2295,(R Z6348 u80 80),Z2295,Z2295⟩,⟨Z3574,Z7102,Z3574,Z3574⟩⟩,⟨⟨(R Z517 u43 43),(R Z5095 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5686 u63 63) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2598,Z6580,Z2598,Z2598⟩,⟨Z3860,(R Z7422 u80 80),Z3860,Z3860⟩⟩,⟨⟨(R u7 Z722 7),Z5225,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1825,Z1825⟩,⟨(R u121 Z2953 121),Z6742,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4254 u90 90),(R Z7663 u108 108),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4586 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5420,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2078,Z6180,Z2078,Z2078⟩,⟨Z3386,Z6900,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z329 71),Z4842,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1387,(R (R Z5550 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6400,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3645,(R (R Z7168 u52 52) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z553,(R (R (R Z5126 u63 63) u84 84) u127 127),Z553,Z553⟩,⟨(R u1 Z1668 1),Z5715,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2648,Z6628,Z2648,Z2648⟩,⟨Z3984,(R (R (R Z7484 u52 52) u80 80) u108 108),Z3984,Z3984⟩⟩,⟨⟨(R Z784 u14 14),(R Z5264 u117 117),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1873,Z5974,Z1873,Z1873⟩,⟨(R u57 Z3020 57),(R Z6779 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4328,(R (R Z7761 u28 28) u52 52),Z4328,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4421,(R (R Z7825 u52 52) u99 99),(R u1 Z11 1)⟩,⟨Z881,(R (R Z5306 u63 63) u127 127),Z881,Z881⟩,⟨(R u46 Z1933 46),(R Z6022 u52 52),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6814 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z189,Z4702,Z189,Z189⟩,⟨(R u7 Z1148 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6248,Z2151,Z2151⟩,⟨Z3471,(R Z6978 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z392 1),Z4884,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1476,Z5606,Z1476,Z1476⟩,⟨Z2472,(R Z6456 u28 28),Z2472,Z2472⟩,⟨Z3732,(R Z7268 u108 108),Z3732,Z3732⟩⟩,⟨⟨(R Z620 u14 14),(R Z5170 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1744,(R Z5764 u117 117),Z1744,Z1744⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6682 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4138 u84 84),(R Z7566 u52 52),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4482,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R (R (R Z5351 u63 63) u90 90) u127 127),Z943,Z943⟩,⟨(R u7 Z1984 7),Z6082,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,(R Z6861 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z270,Z4776,Z270,Z270⟩,⟨(R u121 Z1274 121),Z5492,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,(R (R Z6310 u28 28) u80 80),Z2253,Z2253⟩,⟨Z3534,Z7040,Z3534,Z3534⟩⟩,⟨⟨(R u78 Z467 78),(R Z5071 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1555,(R (R Z5646 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u121 Z2548 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3803,(R (R Z7358 u28 28) u108 108),Z3803,Z3803⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z5198 u90 90),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1764,Z5821,Z1764,Z1764⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6719,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,⟨Z4194,(R (R Z7616 u52 52) u99 99),Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4548,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1047,(R Z5390 u90 90),Z1047,Z1047⟩,⟨(R u56 Z2042 56),Z6138,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3355,Z6887,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4812 u63 63) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1368,Z5524,Z1368,Z1368⟩,⟨(R u46 Z2304 46),(R Z6362 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3609,(R Z7143 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u107 Z523 107),(R Z5105 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u24 Z1614 24),(R (R Z5692 u63 63) u127 127),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2608,Z6592,Z2608,Z2608⟩,⟨Z3864,(R (R Z7444 u28 28) u80 80),Z3864,Z3864⟩⟩,⟨⟨(R u71 Z745 71),Z5240,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,(R (R Z5862 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u121 Z2957 121),(R Z6746 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4282 u90 90),(R (R Z7683 u52 52) u108 108),(R Z4282 u90 90),(R Z4282 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4626,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,Z5429,Z1119,Z1119⟩,⟨(R Z2082 u120 120),(R Z6196 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3413,Z6920,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4848 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,Z5570,Z1393,Z1393⟩,⟨(R Z2423 u43 43),(R Z6412 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3661,(R (R Z7195 u80 80) u99 99),Z3661,Z3661⟩⟩,⟨⟨Z561,(R (R (R Z5137 u63 63) u84 84) u127 127),Z561,Z561⟩,⟨(R u65 Z1695 65),Z5727,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2661,(R (R Z6638 u99 99) u108 108),Z2661,Z2661⟩,⟨Z4004,(R Z7497 u108 108),Z4004,Z4004⟩⟩,⟨⟨(R u1 Z823 1),Z5270,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z5984,Z1893,Z1893⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6786 u80 80) u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨Z4344,(R Z7769 u99 99),Z4344,Z4344⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4432,(R (R Z7838 u52 52) u108 108),(R u1 Z15 1)⟩,⟨Z909,(R Z5317 u90 90),Z909,Z909⟩,⟨Z1954,Z6030,Z1954,Z1954⟩,⟨(R u126 Z3200 126),(R Z6839 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z194,(R Z4716 u117 117),Z194,Z194⟩,⟨(R u56 (R u24 Z1189 24) 56),Z5468,(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6268 u99 99),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3498,Z7003,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4897 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1495,Z5612,Z1495,Z1495⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6466 u99 99),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3757,(R Z7275 u99 99),Z3757,Z3757⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z5174 u84 84) u117 117),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1752,Z5769,Z1752,Z1752⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6694 u52 52) u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4146 u84 84),(R (R Z7590 u28 28) u99 99),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4498 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z5356 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z6100,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3322,(R (R Z6865 u99 99) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z288 78),(R Z4786 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u121 Z1280 121),(R (R Z5498 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2257,(R (R Z6322 u80 80) u99 99),Z2257,Z2257⟩,⟨Z3548,(R (R Z7075 u80 80) u99 99),Z3548,Z3548⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z5080 u84 84) u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1578 u63 63),Z5656,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6554 u28 28) u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3828,(R Z7398 u80 80),Z3828,Z3828⟩⟩,⟨⟨Z705,(R (R (R Z5207 u63 63) u90 90) u127 127),Z705,Z705⟩,⟨(R Z1789 u43 43),(R (R Z5831 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2945 57),(R Z6727 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4226,(R Z7627 u108 108),Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4562,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2057,Z6152,Z2057,Z2057⟩,⟨Z3373,Z6892,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z317 7),Z4819,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1373,Z5535,Z1373,Z1373⟩,⟨Z2339,(R Z6374 u99 99),Z2339,Z2339⟩,⟨Z3614,(R Z7150 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z5111 u84 84) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1654 u88 88),(R Z5703 u117 117),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2613,(R Z6602 u99 99),Z2613,Z2613⟩,⟨Z3881,(R (R Z7461 u80 80) u99 99),Z3881,Z3881⟩⟩,⟨⟨(R u71 Z751 71),Z5247,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1860,Z5958,Z1860,Z1860⟩,⟨(R u121 Z2961 121),(R Z6754 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4294 u90 90),(R (R Z7746 u28 28) u52 52),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4644,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u88 88),Z5438,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 Z2115 121),(R Z6208 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,(R Z6938 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z339 7),Z4857,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1439,(R (R Z5580 u63 63) u127 127),Z1439,Z1439⟩,⟨Z2429,Z6420,Z2429,Z2429⟩,⟨Z3689,(R Z7217 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z580,(R Z5142 u84 84),Z580,Z580⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨Z2695,(R (R Z6648 u52 52) u99 99),Z2695,Z2695⟩,⟨Z4022,(R Z7508 u108 108),Z4022,Z4022⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5276 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z5996,Z1899,Z1899⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6796 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨(R (R Z4366 u63 63) u127 127),(R Z7787 u108 108),(R (R Z4366 u63 63) u127 127),(R (R Z4366 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4444,(R (R Z7849 u52 52) u108 108),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5327 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1966,Z6048,Z1966,Z1966⟩,⟨(R u126 Z3206 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4754 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 (R u24 Z1200 24) 56),Z5481,(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R u107 Z2228 107),Z6284,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3506,(R Z7014 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z427 65),(R Z5059 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1530 126),Z5625,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2507,(R Z6480 u108 108),Z2507,Z2507⟩,⟨Z3776,(R Z7285 u52 52),Z3776,Z3776⟩⟩,⟨⟨(R u78 Z635 78),(R Z5181 u84 84),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1756,Z5777,Z1756,Z1756⟩,⟨(R u56 Z2829 56),Z6708,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨(R (R Z4175 u84 84) u117 117),(R Z7594 u28 28),(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨Z35,Z4515,Z35,Z35⟩,⟨Z973,(R Z5366 u90 90),Z973,Z973⟩,⟨(R u7 Z1997 7),(R Z6112 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,(R Z6874 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z292,(R Z4792 u90 90),Z292,Z292⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5508 u63 63) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2261,(R (R Z6336 u80 80) u108 108),Z2261,Z2261⟩,⟨Z3566,Z7083,Z3566,Z3566⟩⟩,⟨⟨Z493,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z493,Z493⟩,⟨Z1585,(R Z5668 u117 117),Z1585,Z1585⟩,⟨Z2589,(R Z6568 u28 28),Z2589,Z2589⟩,⟨Z3835,(R (R Z7413 u28 28) u80 80),Z3835,Z3835⟩⟩,⟨⟨(R u7 Z714 7),Z5215,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,Z5841,Z1819,Z1819⟩,⟨(R u121 Z2949 121),Z6734,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4246,(R Z7643 u28 28),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4570,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1076,Z1076⟩,⟨Z2069,Z6172,Z2069,Z2069⟩,⟨Z3380,Z6896,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z322 71),Z4833,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1378,Z5544,Z1378,Z1378⟩,⟨(R Z2346 u110 110),(R Z6386 u108 108),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3635,(R (R Z7156 u52 52) u99 99),Z3635,Z3635⟩⟩,⟨⟨Z547,(R Z5119 u84 84),Z547,Z547⟩,⟨(R (R Z1658 u80 80) u88 88),Z5710,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2640,Z6620,Z2640,Z2640⟩,⟨(R (R Z3971 u63 63) u127 127),(R (R (R Z7472 u52 52) u80 80) u99 99),(R (R Z3971 u63 63) u127 127),(R (R Z3971 u63 63) u127 127)⟩⟩,⟨⟨(R Z780 u14 14),Z5256,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1867 u99 99),Z5966,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6760 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z7753 u28 28) u99 99),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨Z161,(R Z4659 u117 117),Z161,Z161⟩,⟨(R u24 (R u7 Z1132 7) 24),Z5447,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6220 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3428,Z6953,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z343 7),Z4862,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5591,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2438 107),Z6428,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3696,(R Z7248 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5150 u84 84),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1726,Z5741,Z1726,Z1726⟩,⟨(R (R Z2714 u84 84) u120 120),Z6656,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z4036 u117 117),(R Z7539 u99 99),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩,⟨⟨(R u65 Z854 65),Z5290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1921 u117 117),(R Z6004 u99 99),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6801,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4392,(R (R Z7799 u99 99) u108 108),Z4392,Z4392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4416,(R (R Z7813 u52 52) u108 108),(R u1 Z5 1)⟩,⟨Z875,(R Z5299 u117 117),Z875,Z875⟩,⟨(R u46 Z1926 46),(R Z6014 u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z3121 u108 108),Z6810,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z182,(R Z4679 u117 117),Z182,Z182⟩,⟨(R u7 Z1143 7),Z5457,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2141 46),(R Z6236 u80 80),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3446,Z6965,Z3446,Z3446⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R Z4879 u117 117),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5600,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2461,Z6440,Z2461,Z2461⟩,⟨Z3725,(R Z7258 u99 99),Z3725,Z3725⟩⟩,⟨⟨Z612,(R (R (R Z5156 u63 63) u84 84) u127 127),Z612,Z612⟩,⟨Z1740,Z5761,Z1740,Z1740⟩,⟨Z2735,Z6672,Z2735,Z2735⟩,⟨(R Z4124 u84 84),(R Z7557 u108 108),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4471,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z938,(R Z5342 u90 90),Z938,Z938⟩,⟨(R Z1976 u110 110),Z6072,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3306 126),Z6857,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z247,Z4772,Z247,Z247⟩,⟨(R u57 Z1242 57),Z5488,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z6298 u80 80),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3524,(R (R Z7032 u52 52) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z440,(R Z5067 u84 84),Z440,Z440⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5637 u63 63) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2541 121),(R Z6536 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3787,Z7312,Z3787,Z3787⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1761,(R (R Z5788 u63 63) u127 127),Z1761,Z1761⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6716 u80 80),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7613 u99 99),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4539 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R Z5374 u90 90),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R Z6130 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3351,Z6884,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z305 7),Z4805,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1363 u28 28),(R (R Z5520 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2299 46),Z6350,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3589,(R Z7103 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R Z518 u43 43),(R Z5100 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5687,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2602,Z6582,Z2602,Z2602⟩,⟨Z3861,(R Z7426 u80 80),Z3861,Z3861⟩⟩,⟨⟨(R u7 Z723 7),(R Z5231 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,(R (R Z5852 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u121 Z2954 121),Z6743,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4266 u90 90),(R (R Z7671 u52 52) u99 99),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4587 u63 63) u127 127),Z88,Z88⟩,⟨Z1108,Z5421,Z1108,Z1108⟩,⟨(R Z2079 u120 120),Z6182,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3388,(R Z6913 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z331 71),Z4843,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,Z5559,Z1389,Z1389⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6402,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3647,(R Z7181 u99 99),Z3647,Z3647⟩⟩,⟨⟨Z555,(R Z5127 u84 84),Z555,Z555⟩,⟨(R u1 Z1672 1),(R (R Z5716 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R Z6632 u99 99),Z2652,Z2652⟩,⟨Z3990,(R (R Z7488 u52 52) u80 80),Z3990,Z3990⟩⟩,⟨⟨Z811,Z5266,Z811,Z811⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨(R u57 Z3022 57),(R Z6780 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4330,(R (R (R Z7764 u28 28) u52 52) u108 108),Z4330,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4424,(R (R (R Z7828 u52 52) u99 99) u108 108),(R u1 Z12 1)⟩,⟨Z882,(R (R (R Z5309 u63 63) u117 117) u127 127),Z882,Z882⟩,⟨Z1937,(R Z6024 u52 52),Z1937,Z1937⟩,⟨(R u126 Z3195 126),(R Z6816 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4707 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),Z5465,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2154 46),(R Z6256 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3472,(R Z6980 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z396 1),Z4887,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1485,Z5609,Z1485,Z1485⟩,⟨(R Z2479 u64 64),Z6460,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3750,(R Z7270 u52 52),Z3750,Z3750⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5171 u63 63) u84 84) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1746,Z5766,Z1746,Z1746⟩,⟨(R u126 Z2815 126),(R Z6684 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4139 u84 84),(R Z7568 u28 28),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R Z5352 u90 90),Z958,Z958⟩,⟨(R u7 Z1986 7),Z6092,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,Z6862,Z3319,Z3319⟩⟩,⟨⟨(R Z271 u14 14),Z4777,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u121 Z1276 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R (R Z6312 u28 28) u80 80),Z2254,Z2254⟩,⟨Z3545,(R Z7049 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z470,(R (R (R Z5072 u63 63) u84 84) u127 127),Z470,Z470⟩,⟨Z1556,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1556,Z1556⟩,⟨(R Z2556 u117 117),(R Z6548 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3805,(R (R Z7381 u52 52) u99 99),Z3805,Z3805⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z5200 u90 90),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1771,(R (R Z5822 u63 63) u127 127),Z1771,Z1771⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6723,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨Z4211,(R Z7621 u52 52),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4549 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R Z5391 u90 90),Z1049,Z1049⟩,⟨(R u56 Z2044 56),(R Z6142 u99 99),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3357,Z6888,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z314 7),Z4815,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1369,Z5525,Z1369,Z1369⟩,⟨Z2310,(R Z6364 u28 28),Z2310,Z2310⟩,⟨Z3610,(R Z7145 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u107 Z526 107),(R Z5107 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2610,(R Z6594 u52 52),Z2610,Z2610⟩,⟨Z3866,(R (R Z7448 u28 28) u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z746 71),Z5241,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,(R (R Z5868 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u121 Z2958 121),(R Z6749 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4286 u90 90),(R (R Z7737 u28 28) u108 108),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4628,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,Z5431,Z1121,Z1121⟩,⟨Z2083,Z6198,Z2083,Z2083⟩,⟨Z3415,(R Z6925 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z336 7),Z4849,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1426,(R (R Z5571 u63 63) u127 127),Z1426,Z1426⟩,⟨(R Z2425 u63 63),Z6414,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3663,(R (R Z7198 u80 80) u108 108),Z3663,Z3663⟩⟩,⟨⟨Z564,(R Z5138 u84 84),Z564,Z564⟩,⟨(R u65 Z1703 65),(R Z5728 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u99 99),(R (R Z6640 u99 99) u108 108),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z4006,(R Z7499 u52 52),Z4006,Z4006⟩⟩,⟨⟨(R u65 Z840 65),Z5271,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,(R Z5990 u28 28),Z1894,Z1894⟩,⟨(R u121 Z3048 121),(R (R Z6789 u80 80) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4346,(R Z7772 u108 108),Z4346,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4437,(R Z7842 u52 52),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5319 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1957,Z6032,Z1957,Z1957⟩,⟨(R u126 Z3201 126),(R Z6840 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u24 Z1193 24),(R Z5469 u117 117),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6272,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3501,(R Z7009 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z421 65),(R Z4899 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1496,(R Z5613 u117 117),Z1496,Z1496⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6468 u99 99),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3762,(R (R Z7276 u52 52) u99 99),Z3762,Z3762⟩⟩,⟨⟨(R u78 Z629 78),(R Z5176 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1753,(R Z5770 u117 117),Z1753,Z1753⟩,⟨Z2825,(R (R Z6696 u52 52) u108 108),Z2825,Z2825⟩,⟨(R Z4150 u84 84),(R Z7591 u28 28),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4506,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1993 7),Z6102,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3323,(R (R Z6867 u52 52) u99 99),Z3323,Z3323⟩⟩,⟨⟨Z289,(R Z4787 u90 90),Z289,Z289⟩,⟨(R Z1282 u90 90),(R Z5499 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2258,(R (R Z6324 u80 80) u99 99),Z2258,Z2258⟩,⟨Z3550,(R (R Z7078 u80 80) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z481,(R (R Z5081 u84 84) u90 90),Z481,Z481⟩,⟨(R Z1579 u63 63),Z5661,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6560 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3829,(R Z7403 u80 80),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z707 7),Z5209,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1790 u43 43),(R Z5833 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2946 57),Z6731,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4228,(R (R Z7628 u52 52) u108 108),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5397 u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2058,(R Z6162 u52 52),Z2058,Z2058⟩,⟨Z3375,Z6893,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z318 71),Z4826,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1374,Z5536,Z1374,Z1374⟩,⟨(R Z2342 u110 110),Z6380,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3616,(R Z7153 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1655 u80 80),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2632,Z6610,Z2632,Z2632⟩,⟨Z3895,(R (R Z7464 u80 80) u108 108),Z3895,Z3895⟩⟩,⟨⟨Z775,Z5248,Z775,Z775⟩,⟨Z1863,Z5960,Z1863,Z1863⟩,⟨(R u121 Z2962 121),Z6756,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4298 u90 90) u117 117),(R (R Z7749 u28 28) u99 99),(R (R Z4298 u90 90) u117 117),(R (R Z4298 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4646 u63 63) u127 127),Z141,Z141⟩,⟨(R Z1126 u88 88),(R Z5439 u117 117),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 Z2117 121),Z6212,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,(R Z6940 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R (R Z4858 u63 63) u127 127),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2431,(R Z6422 u99 99),Z2431,Z2431⟩,⟨Z3690,(R Z7220 u99 99),Z3690,Z3690⟩⟩,⟨⟨Z586,(R Z5146 u84 84),Z586,Z586⟩,⟨Z1720,(R Z5734 u117 117),Z1720,Z1720⟩,⟨Z2700,(R Z6650 u99 99),Z2700,Z2700⟩,⟨Z4024,(R Z7510 u52 52),Z4024,Z4024⟩⟩,⟨⟨(R u65 Z849 65),Z5285,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z5998,Z1902,Z1902⟩,⟨Z3071,Z6798,Z3071,Z3071⟩,⟨(R (R Z4367 u63 63) u127 127),(R Z7789 u52 52),(R (R Z4367 u63 63) u127 127),(R (R Z4367 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4464,(R (R Z7851 u52 52) u108 108),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R Z5328 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨(R u126 Z3208 126),(R (R Z6846 u28 28) u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4758 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 (R u24 Z1201 24) 56),Z5482,(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R u107 Z2234 107),(R Z6288 u52 52),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3515,(R (R Z7020 u52 52) u99 99),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z428 65),(R Z5062 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1535 126),(R Z5628 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),Z6484,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3778,(R Z7287 u108 108),Z3778,Z3778⟩⟩,⟨⟨Z641,(R (R (R Z5182 u63 63) u84 84) u127 127),Z641,Z641⟩,⟨Z1757,(R (R Z5778 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u56 Z2831 56),(R Z6710 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R (R Z4176 u84 84) u117 117),(R (R Z7595 u28 28) u52 52),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z976 24),(R Z5367 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u71 Z2007 71),Z6116,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3328,(R Z6876 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z4798 u63 63) u90 90) u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5509,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2262,(R Z6340 u80 80),Z2262,Z2262⟩,⟨Z3568,Z7090,Z3568,Z3568⟩⟩,⟨⟨Z499,(R Z5089 u84 84),Z499,Z499⟩,⟨Z1591,Z5670,Z1591,Z1591⟩,⟨Z2590,Z6572,Z2590,Z2590⟩,⟨Z3854,(R (R Z7416 u80 80) u99 99),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z716 7),(R Z5218 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R (R Z5842 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u121 Z2950 121),Z6735,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4248,(R (R Z7648 u28 28) u108 108),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4575 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1077 24),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2071,(R Z6174 u80 80),Z2071,Z2071⟩,⟨Z3382,(R Z6897 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4837 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1379,Z5545,Z1379,Z1379⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6392,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3641,(R Z7163 u108 108),Z3641,Z3641⟩⟩,⟨⟨Z548,(R Z5120 u84 84),Z548,Z548⟩,⟨Z1659,Z5711,Z1659,Z1659⟩,⟨Z2643,(R Z6622 u52 52),Z2643,Z2643⟩,⟨(R Z3978 u84 84),(R (R Z7479 u80 80) u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨(R Z781 u14 14),(R (R Z5257 u63 63) u127 127),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5968,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6762 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R Z7757 u28 28) u52 52),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨Z162,Z4666,Z162,Z162⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5450 u117 117),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6224,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3430,(R Z6955 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z4863,(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R Z1445 u84 84),Z5593,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2440 107),Z6430,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3703,(R (R Z7250 u28 28) u99 99),Z3703,Z3703⟩⟩,⟨⟨(R Z596 u108 108),(R Z5151 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1729,(R (R Z5742 u63 63) u127 127),Z1729,Z1729⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6660 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z4042,Z7540,Z4042,Z4042⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5291 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u117 117),Z6006,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6802 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4393,(R (R Z7801 u52 52) u99 99),Z4393,Z4393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4419 u63 63) u127 127),(R (R Z7821 u52 52) u99 99),(R u1 Z6 1)⟩,⟨Z877,Z5301,Z877,Z877⟩,⟨Z1928,(R Z6016 u108 108),Z1928,Z1928⟩,⟨(R Z3123 u108 108),(R Z6811 u99 99),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z185,(R (R Z4690 u63 63) u127 127),Z185,Z185⟩,⟨(R u7 Z1145 7),Z5458,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2147 46),Z6240,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3469,(R Z6972 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z387,(R (R Z4882 u63 63) u127 127),Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),Z5601,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,(R Z6442 u52 52),Z2463,Z2463⟩,⟨Z3727,(R Z7263 u52 52),Z3727,Z3727⟩⟩,⟨⟨Z615,(R Z5165 u84 84),Z615,Z615⟩,⟨Z1741,Z5762,Z1741,Z1741⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6674 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7561 u108 108),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4474,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R Z5344 u90 90),Z940,Z940⟩,⟨Z1977,(R Z6074 u99 99),Z1977,Z1977⟩,⟨(R (R Z3315 u120 120) u127 127),Z6858,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z268 u14 14),Z4773,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u57 Z1245 57),Z5489,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z6300 u80 80),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3525,(R Z7038 u80 80),Z3525,Z3525⟩⟩,⟨⟨Z456,(R Z5068 u84 84),Z456,Z456⟩,⟨Z1553,(R Z5639 u117 117),Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6538 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3789,(R Z7322 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u78 Z695 78),(R Z5196 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1762,Z5817,Z1762,Z1762⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6717,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨(R Z4190 u90 90),(R (R Z7614 u99 99) u108 108),(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4540 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5375 u90 90),Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R Z6132 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3352,Z6885,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z306 7),Z4806,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1364 u28 28),Z5521,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2300 46),Z6352,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3591,Z7112,Z3591,Z3591⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5689 u117 117),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2605,Z6584,Z2605,Z2605⟩,⟨Z3862,(R Z7428 u80 80),Z3862,Z3862⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5234 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,(R (R Z5856 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u121 Z2955 121),(R Z6744 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4268 u90 90),(R Z7674 u108 108),(R Z4268 u90 90),(R Z4268 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4588 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,Z5423,Z1109,Z1109⟩,⟨(R Z2080 u120 120),Z6184,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3390,(R Z6915 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4845 u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1390,(R (R Z5565 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6404,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3649,(R Z7188 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z557,(R Z5128 u84 84),Z557,Z557⟩,⟨(R u65 Z1692 65),Z5725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,(R Z6634 u99 99),Z2657,Z2657⟩,⟨Z3997,(R Z7491 u28 28),Z3997,Z3997⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5267 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z5978,Z1885,Z1885⟩,⟨(R u57 Z3033 57),(R (R Z6783 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4332,(R (R Z7765 u28 28) u108 108),Z4332,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4427,(R Z7835 u52 52),(R u1 Z13 1)⟩,⟨Z887,(R (R Z5312 u63 63) u127 127),Z887,Z887⟩,⟨Z1951,Z6026,Z1951,Z1951⟩,⟨(R u126 Z3197 126),Z6817,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4708 u63 63) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u24 Z1184 24),Z5466,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2160 u58 58),Z6260,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3475,(R Z6992 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4888 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z5610,Z1487,Z1487⟩,⟨Z2488,Z6462,Z2488,Z2488⟩,⟨Z3754,(R Z7273 u99 99),Z3754,Z3754⟩⟩,⟨⟨(R Z623 u14 14),(R Z5172 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1749,(R (R Z5767 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u126 Z2816 126),Z6686,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4142 u84 84),(R Z7588 u28 28),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4490,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5353 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1987 7),(R Z6094 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3320,(R Z6863 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z284 78),Z4782,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u121 Z1277 121),Z5494,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,(R Z6316 u80 80),Z2255,Z2255⟩,⟨Z3546,(R Z7051 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z5075 u84 84) u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1564,(R (R Z5652 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2560,(R Z6550 u28 28),Z2560,Z2560⟩,⟨Z3823,(R Z7384 u108 108),Z3823,Z3823⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5201 u90 90),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1787 u43 43),Z5826,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2939 57),(R Z6724 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4215,(R Z7623 u108 108),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4551 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,(R (R Z5393 u90 90) u117 117),Z1054,Z1054⟩,⟨(R u56 Z2047 56),(R Z6144 u99 99),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3359,Z6889,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z315 7),Z4816,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1370,(R (R Z5531 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2334,Z6368,Z2334,Z2334⟩,⟨Z3611,Z7147,Z3611,Z3611⟩⟩,⟨⟨(R u107 Z529 107),(R Z5108 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1633,(R (R Z5697 u63 63) u127 127),Z1633,Z1633⟩,⟨Z2611,(R Z6596 u52 52),Z2611,Z2611⟩,⟨Z3868,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z748 71),(R Z5243 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1856,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1856,Z1856⟩,⟨(R u121 Z2959 121),Z6750,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4288 u90 90),(R (R Z7741 u28 28) u99 99),(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4635 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u88 88),Z5433,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2105 u43 43),Z6200,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3417,Z6926,Z3417,Z3417⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z4852,(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1427,(R (R Z5576 u63 63) u127 127),Z1427,Z1427⟩,⟨(R (R Z2427 u43 43) u63 63),Z6416,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3666,(R (R Z7200 u52 52) u80 80),Z3666,Z3666⟩⟩,⟨⟨Z574,(R Z5140 u84 84),Z574,Z574⟩,⟨(R u65 Z1704 65),Z5730,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),(R Z6644 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z4010,(R Z7502 u28 28),Z4010,Z4010⟩⟩,⟨⟨(R u65 Z843 65),(R Z5273 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,(R Z5992 u28 28),Z1897,Z1897⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6791 u52 52) u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨Z4362,(R (R Z7778 u99 99) u108 108),Z4362,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4440,(R Z7843 u108 108),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5320 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1962,Z6036,Z1962,Z1962⟩,⟨(R u126 Z3203 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4730 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 (R u24 Z1195 24) 56),Z5471,(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R Z2187 u110 110),Z6276,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3503,Z7010,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1497,Z5615,Z1497,Z1497⟩,⟨(R (R Z2504 u80 80) u110 110),Z6472,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3763,(R Z7281 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1754,Z5772,Z1754,Z1754⟩,⟨(R u56 Z2826 56),(R Z6698 u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z4162 u84 84),(R Z7592 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4510 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u87 87),(R Z5363 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1995 7),Z6104,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3324,(R Z6870 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z290 78),(R Z4789 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5502 u63 63) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2259,(R Z6328 u80 80),Z2259,Z2259⟩,⟨Z3563,(R (R Z7080 u52 52) u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z5082 u84 84) u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1580,(R (R Z5662 u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6562 u28 28) u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3830,(R (R Z7407 u80 80) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z710 7),Z5211,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1791 u43 43),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2947 57),Z6732,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4230,(R Z7629 u108 108),Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4567,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2061,(R Z6164 u52 52),Z2061,Z2061⟩,⟨Z3376,(R Z6894 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z319 71),Z4828,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,(R Z5538 u117 117),Z1375,Z1375⟩,⟨(R Z2344 u110 110),Z6382,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3620,(R (R Z7154 u99 99) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z540,(R Z5115 u84 84),Z540,Z540⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5707 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2635 u52 52),(R Z6614 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3907,(R (R Z7466 u52 52) u80 80),Z3907,Z3907⟩⟩,⟨⟨Z777,Z5250,Z777,Z777⟩,⟨(R (R Z1865 u99 99) u108 108),Z5962,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u121 Z2963 121),(R Z6757 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4300 u90 90) u117 117),(R (R (R Z7750 u28 28) u99 99) u108 108),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4647 u63 63) u127 127),Z157,Z157⟩,⟨Z1127,(R (R Z5442 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u121 Z2119 121),Z6214,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R (R Z6942 u80 80) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z341 7),Z4860,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5586 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2432 107),(R Z6424 u99 99),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3691,(R Z7223 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R Z593 u80 80),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1723,Z5736,Z1723,Z1723⟩,⟨Z2706,(R Z6652 u99 99),Z2706,Z2706⟩,⟨Z4030,(R (R Z7527 u28 28) u108 108),Z4030,Z4030⟩⟩,⟨⟨(R u65 Z851 65),Z5286,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,Z6000,Z1919,Z1919⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6799 u99 99),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨Z4369,(R (R Z7792 u52 52) u108 108),Z4369,Z4369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4466 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5330 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1971 u110 110),Z6052,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6849 u99 99),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4766 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u24 Z1203 24),(R Z5484 u117 117),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z6292,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3517,(R Z7023 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z430 65),(R Z5063 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5631 u63 63) u127 127),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u57 Z2512 57),(R Z6486 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3780,(R (R Z7288 u52 52) u108 108),Z3780,Z3780⟩⟩,⟨⟨Z644,(R (R (R Z5186 u63 63) u84 84) u127 127),Z644,Z644⟩,⟨Z1758,(R (R Z5782 u63 63) u127 127),Z1758,Z1758⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6712 u52 52),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4182 u84 84),(R Z7596 u28 28),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4528,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z982 24),(R (R Z5369 u90 90) u117 117),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u71 Z2012 71),Z6118,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3335,Z6877,Z3335,Z3335⟩⟩,⟨⟨Z296,Z4801,Z296,Z296⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5511,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2263 u43 43),(R (R Z6342 u52 52) u80 80),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3570,(R Z7091 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z514,(R Z5091 u84 84),Z514,Z514⟩,⟨(R Z1600 u87 87),(R (R Z5671 u63 63) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2592,(R Z6574 u99 99),Z2592,Z2592⟩,⟨Z3858,(R Z7418 u80 80),Z3858,Z3858⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5221 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R (R Z5846 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u121 Z2951 121),Z6740,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4250 u63 63) u127 127),(R (R Z7650 u28 28) u52 52),(R (R Z4250 u63 63) u127 127),(R (R Z4250 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4582,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1079 24),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2074,(R Z6176 u80 80),Z2074,Z2074⟩,⟨Z3384,Z6898,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z326 71),Z4838,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1381,(R Z5547 u117 117),Z1381,Z1381⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6394 u52 52),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3642,(R Z7165 u52 52),Z3642,Z3642⟩⟩,⟨⟨Z550,(R Z5121 u84 84),Z550,Z550⟩,⟨(R u1 Z1663 1),Z5712,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,(R Z6624 u52 52),Z2644,Z2644⟩,⟨Z3982,(R (R Z7481 u52 52) u80 80),Z3982,Z3982⟩⟩,⟨⟨(R Z782 u14 14),Z5258,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5970 u80 80),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6772 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7758 u28 28),(R (R (R Z4312 u63 63) u90 90) u127 127),(R (R (R Z4312 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4670 u63 63) u127 127),Z163,Z163⟩,⟨(R u24 (R u7 Z1137 7) 24),Z5452,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u121 Z2126 121),(R Z6226 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3441,(R Z6957 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z361 71),Z4866,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5596,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2451 u127 127),Z6432,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3712,(R Z7252 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5152 u84 84),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1732,(R Z5748 u117 117),Z1732,Z1732⟩,⟨(R Z2716 u84 84),Z6664,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R (R Z4046 u63 63) u127 127),(R Z7542 u108 108),(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨Z859,Z5292,Z859,Z859⟩,⟨(R Z1923 u117 117),Z6008,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3102,(R Z6804 u52 52),Z3102,Z3102⟩,⟨(R Z4406 u117 117),(R Z7804 u108 108),(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32797 ok32797)
