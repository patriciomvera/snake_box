import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s30608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7114063883) (lf 57349) (lf 57349)) (node (lf 2617548809) (lf 1116992771199942710) (lf 2617548809) (lf 2617548809)) (node (lf 14698569875) (lf 1130522264463933472) (lf 14698569875) (lf 14698569875)) (lf 2039929)) (node (node (lf 1400971) (lf 139646433312779) (lf 1400971) (lf 1400971)) (node (lf 3288719405) (lf 8412697192288196706376) (lf 3288719405) (lf 3288719405)) (node (lf 51133398278171) (lf 16845176912) (lf 51133398278171) (lf 51133398278171)) (lf 3326221)) (node (node (lf 7748434236364146507923) (lf 1026943867054456856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139650795946142) (lf 9150621005030519259220) (lf 139650795946142) (lf 139650795946142)) (node (lf 12986944728738600517712) (lf 7453178237092054122508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961)) (node (node (lf 6375596055) (lf 8486511174787770613804) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745161) (lf 1130488178260787212) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355938164155175485482) (lf 999900283352629284) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3473785))) (node (node (node (lf 1204363) (lf 1144024264971190283) (lf 1204363) (lf 1204363)) (node (lf 94569476931722) (lf 1035940071326974016) (lf 94569476931722) (lf 94569476931722)) (node (lf 117112149942421) (lf 138001058676774) (lf 117112149942421) (lf 117112149942421)) (lf 2056413)) (node (node (lf 253963) (lf 918834384642424856) (lf 253963) (lf 253963)) (node (lf 34638307581975) (lf 9371981927318366765128) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321755) (lf 6493992579054663139336) (lf 6510321755) (lf 6510321755)) (lf 3293463)) (node (node (lf 18143619768341) (lf 7527091331768779194412) (lf 18143619768341) (lf 18143619768341)) (node (lf 1728707) (lf 1117012562409242714) (lf 1728707) (lf 1728707)) (node (lf 7181492323) (lf 972878683977744396) (lf 7181492323) (lf 7181492323)) (lf 3260753)) (node (node (lf 53330676293649) (lf 954863182198341686) (lf 53330676293649) (lf 53330676293649)) (node (lf 927853687049044106) (lf 1130525561656688652) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718415) (lf 999900283486847014) (lf 17114718415) (lf 17114718415)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 1035944469373550603) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 1144034160575987776) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827027) (lf 138000118644778) (lf 1827027) (lf 1827027)) (lf 140204310388927)) (node (node (lf 927837191354318986) (lf 7114063896) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9076653869361651925158) (lf 9371927886321861476428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 101164197412872) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 14698111123) (lf 1144008871808335916) (lf 14698111123) (lf 14698111123)) (node (lf 117111747322053) (lf 1117018059967381604) (lf 117111747322053) (lf 117111747322053)) (node (lf 134155788370084) (lf 828753601236353050) (lf 134155788370084) (lf 134155788370084)) (lf 3318163)) (node (node (lf 11476983971) (lf 9371846809433940754486) (lf 11476983971) (lf 11476983971)) (node (lf 990904631520952460) (lf 1130500273559961622) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 104465953325118) (lf 2007219) (lf 2007219)) (lf 136348770959384))) (node (node (node (lf 1677860873) (lf 1026943869671735392) (lf 1677860873) (lf 1677860873)) (node (lf 4228243499) (lf 7822338331533634011208) (lf 4228243499) (lf 4228243499)) (node (lf 66526426767385) (lf 16845832296) (lf 66526426767385) (lf 66526426767385)) (lf 3318163)) (node (node (lf 11879456905) (lf 112157300195352) (lf 11879456905) (lf 11879456905)) (node (lf 1548461) (lf 8265123246295321624660) (lf 1548461) (lf 1548461)) (node (lf 17114587355) (lf 6272559594774731063308) (lf 17114587355) (lf 17114587355)) (lf 3473717)) (node (node (lf 14832279693) (lf 9150503889449974857772) (lf 14832279693) (lf 14832279693)) (node (lf 1646787) (lf 134702523547656) (lf 1646787) (lf 1646787)) (node (lf 66527500755017) (lf 828753601639006240) (lf 66527500755017) (lf 66527500755017)) (lf 3457387)) (node (node (lf 125355399856260) (lf 8412697182392592056374) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553310987325458780586000) (lf 1130507970409906202) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 122058139566174) (lf 8523817079) (lf 8523817079)) (lf 1144008871808172043)))) (node (node (node (node (lf 548869) (lf 139646432968715) (lf 548869) (lf 548869)) (node (lf 7046750217) (lf 954873077803057216) (lf 7046750217) (lf 7046750217)) (node (lf 46734814781461) (lf 1130496975964553252) (lf 46734814781461) (lf 46734814781461)) (lf 206716307161176)) (node (node (lf 9887797105876965343236) (lf 900814488306286616) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362477585) (lf 9371927884122838220872) (lf 4362477585) (lf 4362477585)) (node (lf 12765570287955624935450) (lf 1130534363252768862) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3260687)) (node (node (lf 14295408787) (lf 1144037459110920216) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028272) (lf 9372062998708729348180) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179297) (lf 7010501415318493364236) (lf 123710025179297) (lf 123710025179297)) (lf 3195205)) (node (node (lf 12819112095) (lf 8486529189186280128556) (lf 12819112095) (lf 12819112095)) (node (lf 14564270217) (lf 1130493675819008012) (lf 14564270217) (lf 14564270217)) (node (lf 7315693645) (lf 90166933454884) (lf 7315693645) (lf 7315693645)) (lf 3219847))) (node (node (node (lf 1597587) (lf 981896878281670732) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 981901273039798336) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406036) (lf 1130522264866586662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105533)) (node (node (lf 647199) (lf 1026920777309929496) (lf 647199) (lf 647199)) (node (lf 105015777091763) (lf 8043735291414593568844) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321741) (lf 8191093033839028895752) (lf 6510321741) (lf 6510321741)) (lf 3162395)) (node (node (lf 48930482233367) (lf 8486322023603420708908) (lf 48930482233367) (lf 48930482233367)) (node (lf 1613893) (lf 1026943867457142880) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 8781559983183671934988) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 87046201075363972919787536) (lf 1035927976698970166) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921925) (lf 1130485979774369812) (lf 44535388921925) (lf 44535388921925)) (node (lf 2097390) (lf 999890383721447462) (lf 2097390) (lf 2097390)) (lf 100064886702104))) (node (node (node (lf 13221568645) (lf 1008926169741606923) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 1117015860944044096) (lf 103915460010125) (lf 103915460010125)) (node (lf 2023575) (lf 138000521101360) (lf 2023575) (lf 2023575)) (lf 9445881521099733975230)) (node (node (lf 3288473613) (lf 954873077803057176) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 9150593979034708475980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756454942) (lf 909801896888844296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195179)) (node (node (lf 10805797005) (lf 8265042159511796252716) (lf 10805797005) (lf 10805797005)) (node (lf 117111478853765) (lf 1144040757645885542) (lf 117111478853765) (lf 117111478853765)) (node (lf 65428391796839) (lf 7453250302382673575962) (lf 65428391796839) (lf 65428391796839)) (lf 3490145)) (node (node (lf 15235113123) (lf 8486421108292781178934) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 1130514567211335702) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 1071961177267748926) (lf 2023603) (lf 2023603)) (lf 900814492802809900))) (node (node (node (lf 9664798852) (lf 1117015862219309152) (lf 9664798852) (lf 9664798852)) (node (lf 7449600047) (lf 8486421118188385828936) (lf 7449600047) (lf 7449600047)) (node (lf 16711885013) (lf 1130522266477199422) (lf 16711885013) (lf 16711885013)) (lf 3547567)) (node (node (lf 1543675923) (lf 1008922871206674456) (lf 1543675923) (lf 1543675923)) (node (lf 8523358271) (lf 9150566961834990714964) (lf 8523358271) (lf 8523358271)) (node (lf 17114587343) (lf 7231790286609372577804) (lf 17114587343) (lf 17114587343)) (lf 3408183)) (node (node (lf 990895282853200012) (lf 8412670155297269645356) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1892547) (lf 1130511267736879112) (lf 1892547) (lf 1892547)) (node (lf 8121032805) (lf 1071957877122252832) (lf 8121032805) (lf 8121032805)) (lf 3309935)) (node (node (lf 3691307043) (lf 8412724203990356328502) (lf 3691307043) (lf 3691307043)) (node (lf 12396644407632368042000) (lf 137999044902938) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800631) (lf 909834883848290372) (lf 8523800631) (lf 8523800631)) (lf 100064887128118)))) (node (node (node (node (lf 286739) (lf 1008916274136809479) (lf 286739) (lf 286739)) (node (lf 7046832137) (lf 1035937872303685696) (lf 7046832137) (lf 7046832137)) (node (lf 51132995510293) (lf 1130514568150859812) (lf 51132995510293) (lf 51132995510293)) (lf 1153058410315284664)) (node (node (lf 13758505101) (lf 1008900880973791256) (lf 13758505101) (lf 13758505101)) (node (lf 12282388643) (lf 9150593976835685220424) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 6272586614173472079880) (lf 122610245001371) (lf 122610245001371)) (lf 3195157)) (node (node (lf 84022336846697872777953286) (lf 1144039658134208536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 9150593986731289870426) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764448) (lf 828755799320117260) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457353)) (node (node (lf 14966579355) (lf 1035922479409578028) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 134702523580428) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 828759099599880230) (lf 69826438324327) (lf 69826438324327)) (lf 3441021))) (node (node (node (lf 1409359877) (lf 112157300195339) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 116555346772032) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967054547) (lf 1130500274902138922) (lf 14967054547) (lf 14967054547)) (lf 1153058959936684220)) (node (node (lf 1433745) (lf 1144014369366392856) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 954875278302806092) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 747672310303211528) (lf 14832853197) (lf 14832853197)) (lf 3326235)) (node (node (lf 48929945329673) (lf 918828887084367916) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042086981) (lf 9150621011627589025888) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 855785094202769428) (lf 57731139018789) (lf 57731139018789)) (lf 3539285)) (node (node (lf 1335331) (lf 7527172402059630149686) (lf 1335331) (lf 1335331)) (node (lf 51132727140421) (lf 1130494775867523092) (lf 51132727140421) (lf 51132727140421)) (node (lf 2097328) (lf 7453340383171314171946) (lf 2097328) (lf 2097328)) (lf 119856096296984))) (node (node (node (lf 11074183301) (lf 1035947767908483083) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 1117018059967332416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526963769429) (lf 134702926594110) (lf 66526963769429) (lf 66526963769429)) (lf 2105599)) (node (node (lf 5435957257) (lf 1035937872303685656) (lf 5435957257) (lf 5435957257)) (node (lf 16644513974) (lf 9150611993433217990732) (lf 16644513974) (lf 16644513974)) (node (lf 140202833862875) (lf 972852293282758664) (lf 140202833862875) (lf 140202833862875)) (lf 3375405)) (node (node (lf 12684845197) (lf 9150485875051465343020) (lf 12684845197) (lf 12684845197)) (node (lf 125907840311429) (lf 1130484879457419272) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007335) (lf 101165405372442) (lf 15504007335) (lf 15504007335)) (lf 3424613)) (node (node (lf 368677) (lf 8043735279319965663286) (lf 368677) (lf 368677)) (node (lf 7449862223) (lf 137998776467478) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 972888582535184458) (lf 1859795) (lf 1859795)) (lf 1008900883859898412))) (node (node (node (lf 13422952585) (lf 1117018061242564708) (lf 13422952585) (lf 13422952585)) (node (lf 16040468655) (lf 8043735289215570313288) (lf 16040468655) (lf 16040468655)) (node (lf 123709622493385) (lf 134703328395332) (lf 123709622493385) (lf 123709622493385)) (lf 3227913)) (node (node (lf 10134659219) (lf 1117009263874179096) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 1008922871877861460) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690051161) (lf 8191020978444014092300) (lf 53332690051161) (lf 53332690051161)) (lf 3391803)) (node (node (lf 2214846491) (lf 9371900847131911159852) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852101) (lf 1130522262853320712) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030211084331) (lf 8191102056431446442020) (lf 61030211084331) (lf 61030211084331)) (lf 3391859)) (node (node (lf 127005875298467) (lf 9371954895824997842998) (lf 127005875298467) (lf 127005875298467)) (node (lf 1745107) (lf 1130494776672829472) (lf 1745107) (lf 1745107)) (node (lf 2040055) (lf 122052770775120) (lf 2040055) (lf 2040055)) (lf 116557561364544)))) (node (node (node (node (lf 1138821) (lf 1035937872303685643) (lf 1138821) (lf 1138821)) (node (lf 7181017131) (lf 954875276826345536) (lf 7181017131) (lf 7181017131)) (node (lf 12544200348022960848916) (lf 1130534359360454692) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2056411)) (node (node (lf 112711552835717) (lf 1116987273641295896) (lf 112711552835717) (lf 112711552835717)) (node (lf 2523156) (lf 9150611991234194735176) (lf 2523156) (lf 2523156)) (node (lf 9224371956933029609626) (lf 6051252706886319079432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162391)) (node (node (lf 10256632915856606773254) (lf 136347495776280) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13624713411) (lf 9150612001129799385178) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214430691488) (lf 855785093665898508) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3457357)) (node (node (lf 8191210140627843104918) (lf 1144008871808679980) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 113813212455107) (lf 1130514566540247052) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584176538181550126) (lf 882806693175001126) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 1144026463994478603) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 1026940568519524416) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16577716441) (lf 1130514568553513002) (lf 16577716441) (lf 16577716441)) (lf 1720444884563640414)) (node (node (lf 1695883) (lf 119852807749656) (lf 1695883) (lf 1695883)) (node (lf 100617327796375) (lf 8412697194487219961932) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843421) (lf 8191147077034557440008) (lf 1843421) (lf 1843421)) (lf 3277089)) (node (node (lf 1269787) (lf 1026915279751872556) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 9372063005305799114848) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568224772871192612) (lf 909828289865531414) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3490139)) (node (node (lf 11208532131) (lf 8412616117599299239990) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 1130491477466808342) (lf 112713566560397) (lf 112713566560397)) (node (lf 203417570787410) (lf 101166881767472) (lf 203417570787410) (lf 203417570787410)) (lf 125353654517784))) (node (node (node (lf 188423) (lf 1117012563684425818) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1144040757645852736) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865689) (lf 16443179088) (lf 66526426865689) (lf 66526426865689)) (lf 2105569)) (node (node (lf 9731940489) (lf 954875276826345496) (lf 9731940489) (lf 9731940489)) (node (lf 21072691242) (lf 9371981929517390020684) (lf 21072691242) (lf 21072691242)) (node (lf 15101321375) (lf 5682263784414951669772) (lf 15101321375) (lf 15101321375)) (lf 3522861)) (node (node (lf 14832378005) (lf 8265060173910305767468) (lf 14832378005) (lf 14832378005)) (node (lf 8412634141899923931268) (lf 1130493675550572552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 6125057710773940551712) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424615)) (node (node (lf 125905692565667) (lf 954863183674900534) (lf 125905692565667) (lf 125905692565667)) (node (lf 1827023) (lf 1130494776270176282) (lf 1827023) (lf 1827023)) (node (lf 2040053) (lf 130854232637520) (lf 2040053) (lf 2040053)) (lf 94565113888779))) (node (node (node (lf 352267) (lf 1117019159478976523) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 954873079279550536) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454554312) (lf 1130525565817438282) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195149)) (node (node (lf 10403111059) (lf 1035947767908483096) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833759) (lf 1026937270387376212) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332689952801) (lf 7453160222693544607756) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 2080595991) (lf 981879283881033772) (lf 2080595991) (lf 2080595991)) (node (lf 57729259970569) (lf 1130534357481406472) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164705535475786) (lf 7969786163542802956324) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3375481)) (node (node (lf 126456052375714) (lf 9371972910223507357750) (lf 126456052375714) (lf 126456052375714)) (node (lf 1794259) (lf 1130507970812559392) (lf 1794259) (lf 1794259)) (lf 17114783927) (lf 123151745286155))))) (node (node (node (node (node (lf 90117) (lf 9329000512) (lf 90117) (lf 90117)) (node (lf 7046750245) (lf 1144014369366818870) (lf 7046750245) (lf 7046750245)) (node (lf 1744981) (lf 1130525562998865952) (lf 1744981) (lf 1744981)) (lf 66528440295513)) (node (node (lf 1663115) (lf 1144050654123114616) (lf 1663115) (lf 1663115)) (node (lf 35737416622125) (lf 8486484168583169130568) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232909905995) (lf 138004682096720) (lf 52232909905995) (lf 52232909905995)) (lf 3162383)) (node (node (lf 1220629) (lf 1035951066443415576) (lf 1220629) (lf 1220629)) (node (lf 1144019320927797406) (lf 9371981933915436531796) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12986944728738600517664) (lf 8191048000041778364428) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522881)) (node (node (lf 6375858207) (lf 1008900881645305900) (lf 6375858207) (lf 6375858207)) (node (lf 99135754527527676485861384) (lf 1103469879031496716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742821) (lf 101166076461092) (lf 7315742821) (lf 7315742821)) (lf 3506553))) (node (node (node (lf 1335435) (lf 954875276826345483) (lf 1335435) (lf 1335435)) (node (lf 95668988559498) (lf 112157300195392) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510599237829) (lf 1130507971215212582) (lf 121510599237829) (lf 121510599237829)) (lf 2056381)) (node (node (lf 385035) (lf 954863182198259736) (lf 385035) (lf 385035)) (node (lf 1396180759832092710) (lf 1117002666804592712) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 6241869909) (lf 828752500516749320) (lf 6241869909) (lf 6241869909)) (lf 3326231)) (node (node (lf 13745439023113) (lf 7822239236948668891180) (lf 13745439023113) (lf 13745439023113)) (node (lf 1859779) (lf 1144034160576118874) (lf 1859779) (lf 1859779)) (node (lf 15504023779) (lf 101164465848332) (lf 15504023779) (lf 15504023779)) (lf 3293521)) (node (node (lf 10625612834976808763408) (lf 981884780365217846) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 981897982156300426) (lf 134699570495500) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17114718383) (lf 101166210678822) (lf 17114718383) (lf 17114718383)) (lf 3539327))) (node (node (node (lf 9463472261) (lf 116555346771979) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 1026943867054456896) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728663) (lf 1130534359763107882) (lf 1728663) (lf 1728663)) (lf 140203773386943)) (node (node (lf 1187857) (lf 136347495432216) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 8412724216084984234060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 7453367386077380771848) (lf 53332690034767) (lf 53332690034767)) (lf 3309863)) (node (node (lf 120407194820755) (lf 7527172396562072010796) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840344261) (lf 1144039658134257764) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099004218327990436) (lf 7453232287984164061210) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375457)) (node (node (lf 12013854883) (lf 7822338321638029361206) (lf 12013854883) (lf 12013854883)) (node (lf 120960037978252) (lf 134702523662358) (lf 120960037978252) (lf 120960037978252)) (node (lf 2056439) (lf 972881985465417790) (lf 2056439) (lf 2056439)) (lf 139646432641035))) (node (node (node (lf 4899151881) (lf 1035951066443415563) (lf 4899151881) (lf 4899151881)) (node (lf 7449468971) (lf 8043699260418551283784) (lf 7449468971) (lf 7449468971)) (node (lf 12691900407449987383320) (lf 138004682702958) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3416479)) (node (node (lf 11879587985) (lf 1117004865827602456) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 8412697198885266473044) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 6493920523659648335884) (lf 14967070879) (lf 14967070879)) (lf 3506485)) (node (node (lf 846764701211852940) (lf 9371864818334892130348) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1695945) (lf 138001058430984) (lf 1695945) (lf 1695945)) (node (lf 8121032807) (lf 747685506053357600) (lf 8121032807) (lf 8121032807)) (lf 3506539)) (node (node (lf 1026915284114751620) (lf 8486484158687564480566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396576851988690042896) (lf 1130514567479771162) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 1071978769453793374) (lf 8121147495) (lf 8121147495)) (lf 100059853537291)))) (node (node (node (node (lf 155655) (lf 918844284475113544) (lf 155655) (lf 155655)) (node (lf 3288637449) (lf 981894675969933376) (lf 3288637449) (lf 3288637449)) (node (lf 51133264076869) (lf 1130500274499485732) (lf 51133264076869) (lf 51133264076869)) (lf 206716307046488)) (node (node (lf 81000834017446539126980612) (lf 918828887084204056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 8412724213885960978504) (lf 11879702701) (lf 11879702701)) (node (lf 12765561280206010400794) (lf 138004682096744) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3293455)) (node (node (lf 14295408773) (lf 1035953265466703896) (lf 14295408773) (lf 14295408773)) (node (lf 175926223028256) (lf 8412724223781565628506) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890961569) (lf 7969732107153134878732) (lf 123709890961569) (lf 123709890961569)) (lf 3227973)) (node (node (lf 14966595743) (lf 1026915280154820652) (lf 14966595743) (lf 14966595743)) (node (lf 119310502109321) (lf 1103473177566429196) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693613) (lf 972867686445547556) (lf 7315693613) (lf 7315693613)) (lf 3375485))) (node (node (node (lf 1597603) (lf 1008918476045942860) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 1008922871206674496) (lf 24741897609229) (lf 24741897609229)) (node (lf 9002984002601856041108) (lf 1130525563401519142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007261)) (node (node (lf 81605370723245044590002182) (lf 1035927976698888216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 8265096220299510841420) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 738665112659066888) (lf 6241820749) (lf 6241820749)) (lf 3195163)) (node (node (lf 48929945346057) (lf 819749697295401004) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734412161093) (lf 9150612004428334268512) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 972854492306014220) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 15100813471) (lf 100062672191542) (lf 15100813471) (lf 15100813471)) (node (lf 59928820162635) (lf 1130488178797658132) (lf 59928820162635) (lf 59928820162635)) (node (lf 17181819056) (lf 7969786166841337839658) (lf 17181819056) (lf 17181819056)) (lf 4295163911))) (node (node (node (lf 10000375941) (lf 1008926172627337306) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580123812) (lf 1144037459110920256) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1108007568621060246) (lf 1130522265537675312) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 9445881521099197104318)) (node (node (lf 5435957261) (lf 981894675969933336) (lf 5435957261) (lf 5435957261)) (node (lf 1515702) (lf 9371954907919625748556) (lf 1515702) (lf 1515702)) (node (lf 105785658228184424664121374) (lf 909801898499457032) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244331)) (node (node (lf 12684894363) (lf 8412616112101741101100) (lf 12684894363) (lf 12684894363)) (node (lf 125907571875973) (lf 9372063008604333998182) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 765696606027989018) (lf 61029942616103) (lf 61029942616103)) (lf 3514795)) (node (node (lf 8338730055520019054755) (lf 918834386655871030) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 137998776270870) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 909834889216999492) (lf 2056419) (lf 2056419)) (lf 918828891312324652))) (node (node (node (lf 109960827576452) (lf 1035953265466703883) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702699) (lf 918844282260521032) (lf 11879702699) (lf 11879702699)) (node (lf 15101272265) (lf 1130525565012131902) (lf 15101272265) (lf 15101272265)) (lf 3383707)) (node (node (lf 1812111379) (lf 1026937269984591896) (lf 1812111379) (lf 1812111379)) (node (lf 35738356211759) (lf 9371927890719907987540) (lf 35738356211759) (lf 35738356211759)) (node (lf 17114587295) (lf 7453151215494289850380) (lf 17114587295) (lf 17114587295)) (lf 3424567)) (node (node (lf 990895282450497676) (lf 8486457131592242069548) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1892559) (lf 1130514566271811592) (lf 1892559) (lf 1892559)) (node (lf 7047258185) (lf 6494001601647080685604) (lf 7047258185) (lf 7047258185)) (lf 3342703)) (node (node (lf 3691372583) (lf 8486511180285328752694) (lf 3691372583) (lf 3691372583)) (node (lf 1728595) (lf 1130534358689366042) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 999906875724660804) (lf 7986798647) (lf 7986798647)) (lf 1116992772475125814)))) (node (node (node (node (lf 548883) (lf 1008916274136809483) (lf 548883) (lf 548883)) (node (lf 1333122667527847972) (lf 109958276907072) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12544200349672429731908) (lf 1130525563267301412) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 9445854497302812229816)) (node (node (lf 112711552868493) (lf 1026915279751708696) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 9371954905720602493000) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 7231817306008113594376) (lf 120410684874907) (lf 120410684874907)) (lf 3227925)) (node (node (lf 10256524826167014998022) (lf 126450951569432) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033730115) (lf 9371954915616207143002) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005191840) (lf 7453250294686092181516) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162443)) (node (node (lf 12819095703) (lf 9150620983040286703660) (lf 12819095703) (lf 12819095703)) (node (lf 58829979639883) (lf 1130507969470382092) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833871) (lf 8191147093527231856678) (lf 61030076833871) (lf 61030076833871)) (lf 3473789))) (node (node (node (lf 2483101701) (lf 112159515033676) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 1117009263874179136) (lf 59926672416781) (lf 59926672416781)) (node (lf 1777875) (lf 138001058709546) (lf 1777875) (lf 1777875)) (lf 2089087)) (node (node (lf 1695889) (lf 109955995140120) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 9150539935839179931724) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810651) (lf 8191102041038283653128) (lf 1810651) (lf 1810651)) (lf 3178785)) (node (node (lf 48930482233353) (lf 954857684640202796) (lf 48930482233353) (lf 48930482233353)) (node (lf 97926090784102505085681668) (lf 9371981940512506298464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134568226422340206660) (lf 909808493958610964) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3342681)) (node (node (lf 2617548835) (lf 7822320307239519846454) (lf 2617548835) (lf 2617548835)) (node (lf 59928820162629) (lf 134702523645972) (lf 59928820162629) (lf 59928820162629)) (node (lf 974947) (lf 909820590197129258) (lf 974947) (lf 974947)) (lf 123151744958471))) (node (node (node (lf 13221666949) (lf 1035947770391609434) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580074636) (lf 1144039658134208576) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53332287332377) (lf 138001461477438) (lf 53332287332377) (lf 53332287332377)) (lf 17249067233)) (node (node (lf 3288604689) (lf 109958276907032) (lf 3288604689) (lf 3288604689)) (node (lf 16644513974) (lf 9371972922318135263308) (lf 16644513974) (lf 16644513974)) (node (lf 123710025195679) (lf 999873891047030792) (lf 123710025195679) (lf 123710025195679)) (lf 3391789)) (node (node (lf 14832328845) (lf 9371846803936382615596) (lf 14832328845) (lf 14832328845)) (node (lf 125908377182341) (lf 1130485978969063432) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577847527) (lf 882790194729222170) (lf 16577847527) (lf 16577847527)) (lf 3457381)) (node (node (lf 6778363941) (lf 8265096208204882935862) (lf 6778363941) (lf 6778363941)) (node (lf 1695947) (lf 1130534358420930582) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 111063023288394) (lf 1859763) (lf 1859763)) (lf 1026915279751708679))) (node (node (node (lf 1138699) (lf 1144039658134208523) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 8265096218100487585864) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930389) (lf 134703328591940) (lf 136904298930389) (lf 136904298930389)) (lf 3260681)) (node (node (lf 10403094675) (lf 1144030862041055256) (lf 10403094675) (lf 10403094675)) (node (lf 4228309039) (lf 9150593983432754987092) (lf 4228309039) (lf 4228309039)) (node (lf 53332690051105) (lf 666609717644263436) (lf 53332690051105) (lf 53332690051105)) (lf 3440955)) (node (node (lf 2214846487) (lf 8265123224305089069100) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874309) (lf 1130525561388253192) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930564976683) (lf 747687705076613156) (lf 59930564976683) (lf 59930564976683)) (lf 3424627)) (node (node (lf 127005875364007) (lf 8486529194683838267446) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698586323) (lf 1130496975696117792) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 999917871512141912) (lf 16712130743) (lf 16712130743)) (lf 119852807749643)))) (node (node (node (node (lf 1204357) (lf 1117002666804314119) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 981896874993221696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544200349672429617172) (lf 1130496976098770982) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 893021)) (node (node (lf 13758734477) (lf 1144008871808172056) (lf 13758734477) (lf 13758734477)) (node (lf 20669825044) (lf 9371972920119112007752) (lf 20669825044) (lf 20669825044)) (node (lf 9224362949183415074970) (lf 6125039683181291503624) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211543)) (node (node (lf 12282159251) (lf 139646433312792) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 9371972930014716657754) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 882806691430170636) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 1318945) (lf 9372062976718496792620) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 134699570298892) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718439) (lf 909828290939273254) (lf 17114718439) (lf 17114718439)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 981901276328181844) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 1035947767908483136) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14967054487) (lf 138000118448170) (lf 14967054487) (lf 14967054487)) (lf 1720444884563640382)) (node (node (lf 1433759) (lf 123151745286168) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 8486484170782192386124) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 792708308187611144) (lf 14832804045) (lf 14832804045)) (lf 3326241)) (node (node (lf 10404368998033136959498) (lf 1035922479140831276) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111747289283) (lf 1035953265735155812) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134568226422339960868) (lf 101165136936982) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3539291)) (node (node (lf 11476967587) (lf 8486403093894271664182) (lf 11476967587) (lf 11476967587)) (node (lf 120960038027460) (lf 1130493676490096662) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023669) (lf 972874283515314224) (lf 2023669) (lf 2023669)) (lf 126450682494987))) (node (node (node (lf 319495) (lf 1144034160575987719) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 136347495776320) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769417) (lf 134704671424600) (lf 66526963769417) (lf 66526963769417)) (lf 3195139)) (node (node (lf 10805715085) (lf 981896874993221656) (lf 10805715085) (lf 10805715085)) (node (lf 21072691226) (lf 1117004865827848268) (lf 21072691226) (lf 21072691226)) (node (lf 140202833862863) (lf 5903624713299868942348) (lf 140202833862863) (lf 140202833862863)) (lf 3375413)) (node (node (lf 12684894349) (lf 8412634126500250615852) (lf 12684894349) (lf 12684894349)) (node (lf 8412670170696942895236) (lf 1130494775062216712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 828752502127362080) (lf 66527500755045) (lf 66527500755045)) (lf 3359083)) (node (node (lf 125905692565637) (lf 9150539923744552026166) (lf 125905692565637) (lf 125905692565637)) (node (lf 1958095) (lf 1130496975293464602) (lf 1958095) (lf 1958095)) (node (lf 2007269) (lf 999917876880851032) (lf 2007269) (lf 2007269)) (lf 94567328989228))) (node (node (node (lf 614411) (lf 1144040757645852683) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 9150539933640156676168) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 138002266128458) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 12013723795) (lf 119853881704472) (lf 12013723795) (lf 12013723795)) (node (lf 105015575691422) (lf 9150611997831264501844) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332555800609) (lf 5903651734897633214476) (lf 53332555800609) (lf 53332555800609)) (lf 3350935)) (node (node (lf 4228112411) (lf 9150566939844758159404) (lf 4228112411) (lf 4228112411)) (node (lf 57730333810761) (lf 1103463281961631756) (lf 57730333810761) (lf 57730333810761)) (node (lf 13355938164705535475754) (lf 792723701350400036) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3408249)) (node (node (lf 126456052433063) (lf 1035927976967716918) (lf 126456052433063) (lf 126456052433063)) (node (lf 1728707) (lf 1103489671583268896) (lf 1728707) (lf 1728707)) (lf 2023655) (lf 125351036977163))))) (node (node (node (node (node (lf 155653) (lf 136347495432203) (lf 155653) (lf 155653)) (node (lf 3288653833) (lf 9372062982216054931510) (lf 3288653833) (lf 3288653833)) (node (lf 51132995625029) (lf 137999447556128) (lf 51132995625029) (lf 51132995625029)) (lf 1693419988264484952)) (node (node (lf 1155085) (lf 819749693805658136) (lf 1155085) (lf 1155085)) (node (lf 4362477615) (lf 981894677043822664) (lf 4362477615) (lf 4362477615)) (node (lf 52232909840411) (lf 1130534362850115672) (lf 52232909840411) (lf 52232909840411)) (lf 3211535)) (node (node (lf 5704458261) (lf 123152416636952) (lf 5704458261) (lf 5704458261)) (node (lf 1144019320927797406) (lf 1117009263874359380) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12986944727638820388896) (lf 8781343810401557757964) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3547567)) (node (node (lf 10805829787) (lf 9150593961442522431532) (lf 10805829787) (lf 10805829787)) (node (lf 14564270277) (lf 1130491476795719692) (lf 14564270277) (lf 14564270277)) (node (lf 7315742797) (lf 1071957877390688292) (lf 7315742797) (lf 7315742797)) (lf 3539321))) (node (node (node (lf 1597579) (lf 954875280517398604) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 1117004865827602496) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 1130514568285077542) (lf 119311307415701) (lf 119311307415701)) (lf 2105589)) (node (node (lf 647179) (lf 981884780365135896) (lf 647179) (lf 647179)) (node (lf 1396180759832092694) (lf 1144024264971468872) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 6241869901) (lf 738665111048454152) (lf 6241869901) (lf 6241869901)) (lf 3408153)) (node (node (lf 48929945346069) (lf 8264961094718503436332) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161633475) (lf 9372063002007264231514) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 7453340366678639755276) (lf 15369789635) (lf 15369789635)) (lf 3342673)) (node (node (lf 10625756950164884619280) (lf 1008906378532094006) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 981897982089117834) (lf 137998105378828) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1144045712428351662) (lf 1071957877524906022) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 94560952975371))) (node (node (node (lf 10000343173) (lf 1117009263874179083) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 1035951066443415616) (lf 97318390243469) (lf 97318390243469)) (node (lf 2023647) (lf 1130507971886301232) (lf 2023647) (lf 2023647)) (lf 9445881521099734106334)) (node (node (lf 1140957193) (lf 139646432968728) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 8486511192379956658252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 8191237149027105013768) (lf 69825498701915) (lf 69825498701915)) (lf 3408169)) (node (node (lf 981871590588432522) (lf 7822320301741961707564) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713432342661) (lf 9372063007504822370404) (lf 112713432342661) (lf 112713432342661)) (node (lf 134155788124324) (lf 6494019610548032061466) (lf 134155788124324) (lf 134155788124324)) (lf 3408225)) (node (node (lf 15235080355) (lf 8265060179407863906358) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 138001058545686) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 999903583229689918) (lf 2023651) (lf 2023651)) (lf 94562295316491))) (node (node (node (lf 79791760533807327459983364) (lf 123152416636939) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 8265060189303468556360) (lf 4228243495) (lf 4228243495)) (node (lf 15101272277) (lf 1130514569895690302) (lf 15101272277) (lf 15101272277)) (lf 3449251)) (node (node (lf 792721505079361672) (lf 1144026463994478616) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4362592311) (lf 8486484175180238897236) (lf 4362592311) (lf 4362592311)) (node (lf 140202699612367) (lf 828743704692031500) (lf 140202699612367) (lf 140202699612367)) (lf 3522869)) (node (node (lf 990879889287708812) (lf 8043735273822407524396) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 15503843529) (lf 1130507969201946632) (lf 15503843529) (lf 15503843529)) (node (lf 7047274569) (lf 855785095008075808) (lf 7047274569) (lf 7047274569)) (lf 3539307)) (node (node (lf 125355869642884) (lf 9150566945342316298294) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396644407632502292496) (lf 137999044706330) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147447) (lf 130854232637544) (lf 8121147447) (lf 8121147447)) (lf 918834388870463542)))) (node (node (node (node (lf 155659) (lf 981894675969933319) (lf 155659) (lf 155659)) (node (lf 7046832165) (lf 1008916274136809536) (lf 7046832165) (lf 7046832165)) (node (lf 51133264076821) (lf 134702523777060) (lf 51133264076821) (lf 51133264076821)) (lf 141303956054201)) (node (node (lf 9887797121270329483274) (lf 954857684640038936) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879686289) (lf 8486511190180933402696) (lf 11879686289) (lf 11879686289)) (node (lf 122610379350219) (lf 5460866824533992112136) (lf 122610379350219) (lf 122610379350219)) (lf 3326223)) (node (node (lf 116558232961156) (lf 125351439925272) (lf 116558232961156) (lf 116558232961156)) (node (lf 1441187619047604256) (lf 8486511200076538052698) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345441441) (lf 828753600296828940) (lf 141302345441441) (lf 141302345441441)) (lf 3260741)) (node (node (lf 10671579287) (lf 9150611975841031946284) (lf 10671579287) (lf 10671579287)) (node (lf 118760746287240) (lf 1130494775330652172) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315497005) (lf 999889284209819684) (lf 7315497005) (lf 7315497005)) (lf 3391869))) (node (node (node (lf 873787397950750852) (lf 1035940071326973963) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 59926403964965) (lf 1026937269984591936) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002017000365523092) (lf 137999850209318) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007229)) (node (node (lf 1187979) (lf 100062672109592) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 8412670172889455689804) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 6494001586253917896712) (lf 15101305051) (lf 15101305051)) (lf 3244315)) (node (node (lf 18143619751945) (lf 9150404810258172526636) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530505183301) (lf 9371972933313251541088) (lf 55530505183301) (lf 55530505183301)) (node (lf 1035953273856082082) (lf 7969732111551181389844) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473749)) (node (node (lf 15100813457) (lf 1116992771199598646) (lf 15100813457) (lf 15100813457)) (node (lf 44535388921869) (lf 1130491477332590612) (lf 44535388921869) (lf 44535388921869)) (node (lf 1949872) (lf 972878685991010346) (lf 1949872) (lf 1949872)) (lf 4295163915))) (node (node (node (lf 11074117765) (lf 1026940568519524363) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 1035953265466703936) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777753) (lf 1130525564072607792) (lf 1777753) (lf 1777753)) (lf 9408965512754617893054)) (node (node (lf 2214731785) (lf 1008916274136809496) (lf 2214731785) (lf 2214731785)) (node (lf 16644513974) (lf 8486529206778466173004) (lf 16644513974) (lf 16644513974)) (node (lf 12913288357382577569822) (lf 999873890375827464) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309867)) (node (node (lf 10403094669) (lf 8486403088396713525292) (lf 10403094669) (lf 10403094669)) (node (lf 125908377247941) (lf 1144050653250650218) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 7453277323980437848090) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375461)) (node (node (lf 1351717) (lf 9150503894947532996662) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1130522263792844822) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 107764488208452) (lf 2056403) (lf 2056403)) (lf 954857684640038923))) (node (node (node (lf 109960827576452) (lf 1035953267949748324) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702695) (lf 9150503904843137646664) (lf 11879702695) (lf 11879702695)) (node (lf 16711950553) (lf 138001460822078) (lf 16711950553) (lf 16711950553)) (lf 3178761)) (node (node (lf 5570207763) (lf 1035944469373550616) (lf 5570207763) (lf 5570207763)) (node (lf 69823350956087) (lf 8412724220483030745172) (lf 69823350956087) (lf 69823350956087)) (node (lf 9371954918371161129118) (lf 666609716033650700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522871)) (node (node (lf 990895282853150860) (lf 954857686116761644) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 126457663258818) (lf 134699301863432) (lf 126457663258818) (lf 126457663258818)) (node (lf 8121032777) (lf 828753601907441700) (lf 8121032777) (lf 8121032777)) (lf 3482023)) (node (node (lf 6912663591) (lf 1008906379203444790) (lf 6912663591) (lf 6912663591)) (node (lf 6107603027) (lf 1103472079396962336) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 999906876395864132) (lf 17114800375) (lf 17114800375)) (lf 112159514787904)))) (node (node (node (node (lf 548899) (lf 1008916277022687304) (lf 548899) (lf 548899)) (node (lf 1333122667527831560) (lf 1117002666804314176) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 12544200349672429731860) (lf 134701181108260) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1121531563521802424)) (node (node (lf 11610988677) (lf 1035922479140667416) (lf 11610988677) (lf 11610988677)) (node (lf 100067571941522) (lf 8486529204579442917448) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956933029675210) (lf 693629114774667272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277077)) (node (node (lf 10256632912558071889926) (lf 1117019159478976536) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5570601027) (lf 8486529214475047567450) (lf 5570601027) (lf 5570601027)) (node (lf 1153045214564941984) (lf 7969759128750899150860) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195211)) (node (node (lf 14966579351) (lf 9371981911925203976236) (lf 14966579351) (lf 14966579351)) (node (lf 99739700883462732043010058) (lf 1103489670241091596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503516619794991923246) (lf 792724800862027814) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506557))) (node (node (node (lf 4630585349) (lf 1117004865827602443) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 1144030862041055296) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564352151) (lf 1130507971483648042) (lf 14564352151) (lf 14564352151)) (lf 69826975096895)) (node (node (lf 1302667) (lf 112155286831128) (lf 1302667) (lf 1302667)) (node (lf 105015642841255) (lf 9371900864724097204300) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 747672311913824264) (lf 15101305045) (lf 15101305045)) (lf 3211553)) (node (node (lf 10330573015638421454868) (lf 981879282807078956) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 97926681115943860034904068) (lf 1117015860944126048) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134568226422340206628) (lf 828753600967917590) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3359067)) (node (node (lf 2885984291) (lf 8043681236124437119030) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 1130525562193559572) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 972870984980430890) (lf 974931) (lf 974931)) (lf 123154631229464))) (node (node (node (lf 13221798021) (lf 119853881704459) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 126450951569472) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 134703329247300) (lf 66526426865737) (lf 66526426865737)) (lf 2105593)) (node (node (lf 5436088337) (lf 1117002666804314136) (lf 5436088337) (lf 5436088337)) (node (lf 2031801) (lf 1035940071595622476) (lf 2031801) (lf 2031801)) (node (lf 15101321423) (lf 1071931485487693832) (lf 15101321423) (lf 15101321423)) (lf 3440941)) (node (node (lf 10805747853) (lf 7822338316140471222316) (lf 10805747853) (lf 10805747853)) (node (lf 8412670172896167502018) (lf 1130488177992351752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 882790196339834906) (lf 16040911015) (lf 16040911015)) (lf 3506533)) (node (node (lf 827429) (lf 8412670160794827784246) (lf 827429) (lf 827429)) (node (lf 14966972619) (lf 1130491477735243802) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 118759604551760) (lf 1728691) (lf 1728691)) (lf 1026915282369413164))) (node (node (node (lf 106507) (lf 1144039659006836836) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 8412670170690432434248) (lf 12819226795) (lf 12819226795)) (node (lf 136903762026697) (lf 138002265931850) (lf 136903762026697) (lf 136903762026697)) (lf 3326217)) (node (node (lf 12013707411) (lf 1008926169741606936) (lf 12013707411) (lf 12013707411)) (node (lf 8523341879) (lf 9371954912317672259668) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018385) (lf 8781316788803793485836) (lf 53332690018385) (lf 53332690018385)) (lf 3473723)) (node (node (lf 4228128799) (lf 8412697176895033917484) (lf 4228128799) (lf 4228128799)) (node (lf 44535120437257) (lf 134699302060040) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 7969759141945038684196) (lf 61030076604459) (lf 61030076604459)) (lf 3473779)) (node (node (lf 100067236438178) (lf 1026920777712959542) (lf 100067236438178) (lf 100067236438178)) (node (lf 14295916739) (lf 1130500274231050272) (lf 14295916739) (lf 14295916739)) (lf 17114783975) (lf 119856096297024)))) (node (node (node (node (lf 1335429) (lf 1117002666804314123) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 1008918473160097856) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307530437) (lf 1130500274633703462) (lf 119311307530437) (lf 119311307530437)) (lf 25502253148)) (node (node (lf 7527046280383705464964) (lf 100059853537304) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 20669825044) (lf 1035937872572366920) (lf 20669825044) (lf 20669825044)) (node (lf 9224371956382669815962) (lf 720650714149552136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227927)) (node (node (lf 12282224791) (lf 1144050653250650136) (lf 12282224791) (lf 12282224791)) (node (lf 15235326147) (lf 1035947768177016922) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 909828289194442764) (lf 6913040483) (lf 6913040483)) (lf 3211601)) (node (node (lf 35736342700049) (lf 900819985864589366) (lf 35736342700049) (lf 35736342700049)) (node (lf 120410282221763) (lf 137998105182220) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 101166210482214) (lf 16040911055) (lf 16040911055)) (lf 3408255))) (node (node (node (lf 2483200005) (lf 1008922874092453972) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 119853881704512) (lf 97318390292645) (lf 97318390292645)) (node (lf 2023641) (lf 1130522265135022122) (lf 2023641) (lf 2023641)) (lf 1720444884563509310)) (node (node (lf 1695903) (lf 125351036977176) (lf 1695903) (lf 1695903)) (node (lf 135802505322647) (lf 981896876067078220) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810645) (lf 855785093397463048) (lf 1810645) (lf 1810645)) (lf 3211559)) (node (node (lf 10671579283) (lf 94565114052652) (lf 10671579283) (lf 10671579283)) (node (lf 125907840311491) (lf 9150621013826612281444) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 7453223280784909303834) (lf 125909316706469) (lf 125909316706469)) (lf 3162463)) (node (node (lf 12013838499) (lf 900819988146356278) (lf 12013838499) (lf 12013838499)) (node (lf 112713499443340) (lf 1130494776001740822) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056437) (lf 882809992917844030) (lf 2056437) (lf 2056437)) (lf 7113736203))) (node (node (node (lf 1122313) (lf 1144034160575987723) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 139646433312832) (lf 7449485359) (lf 7449485359)) (node (lf 53332287234073) (lf 138003206307928) (lf 53332287234073) (lf 53332287234073)) (lf 3252619)) (node (node (lf 11879456909) (lf 1026932871938015256) (lf 11879456909) (lf 11879456909)) (node (lf 172627486654490) (lf 1144026463994724428) (lf 172627486654490) (lf 172627486654490)) (node (lf 140202833862815) (lf 6051198665889813790732) (lf 140202833862815) (lf 140202833862815)) (lf 3391797)) (node (node (lf 14832377997) (lf 8486421102795223040044) (lf 14832377997) (lf 14832377997)) (node (lf 8412670172895966150788) (lf 1130496974085505032) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498697) (lf 7969732118148251156512) (lf 57731273498697) (lf 57731273498697)) (lf 3391851)) (node (node (lf 94569074278532) (lf 9371900852629469298742) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 1130500273828397082) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 118759604682840) (lf 2007253) (lf 2007253)) (lf 1116987273641295883))) (node (node (node (lf 1155211) (lf 136347495776267) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 9371900862525073948744) (lf 16040583343) (lf 16040583343)) (node (lf 52233044189259) (lf 1130534361910591562) (lf 52233044189259) (lf 52233044189259)) (lf 3260685)) (node (node (lf 12013756563) (lf 1117012562409111576) (lf 12013756563) (lf 12013756563)) (node (lf 139650796011694) (lf 9371972926716181774420) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332555735073) (lf 6272586616372495335436) (lf 53332555735073) (lf 53332555735073)) (lf 3375425)) (node (node (lf 6375596059) (lf 9371927868729675431980) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852041) (lf 1130484879725854732) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355938164705535279146) (lf 855785095276511268) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3424633)) (node (node (lf 1035927981531652258) (lf 9150620988537844842550) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728659) (lf 1130514567882424352) (lf 1728659) (lf 1728659)) (lf 16577781943) (lf 125353654517824))))) (node (node (node (node (node (lf 286725) (lf 136348770959424) (lf 286725) (lf 286725)) (node (lf 7046832167) (lf 918844280247222336) (lf 7046832167) (lf 7046832167)) (node (lf 51132995624981) (lf 1130494776941264932) (lf 51132995624981) (lf 51132995624981)) (lf 206716307161192)) (node (node (lf 9887652990688889487364) (lf 94562295316504) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477613) (lf 9150566955237920948296) (lf 4362477613) (lf 4362477613)) (node (lf 12765570287955625001034) (lf 138003608305758) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3244303)) (node (node (lf 10182981044251920580612) (lf 1117015860944044056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356162593) (lf 1144030862041235540) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212065) (lf 6272613637970259607564) (lf 123710025212065) (lf 123710025212065)) (lf 3178821)) (node (node (lf 10805829783) (lf 9371954890327439704108) (lf 10805829783) (lf 10805829783)) (node (lf 13490495625) (lf 1103472078054785036) (lf 13490495625) (lf 13490495625)) (node (lf 7315742765) (lf 882795693897973796) (lf 7315742765) (lf 7315742765)) (lf 3187075))) (node (node (node (lf 1335443) (lf 981896874993221643) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 1144026463994478656) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406084) (lf 137999850012710) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105565)) (node (node (lf 385055) (lf 1008906378532012056) (lf 385055) (lf 385055)) (node (lf 1396180759362191382) (lf 9372062992111659581512) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6510321749) (lf 7969732104954111623176) (lf 6510321749) (lf 6510321749)) (lf 3424537)) (node (node (lf 18143619768329) (lf 8412535047308448284716) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235375299) (lf 8486529217773582450784) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 8191264172823892541452) (lf 15369789603) (lf 15369789603)) (lf 3277139)) (node (node (lf 10625756967207516225552) (lf 1026920777310011446) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1679437) (lf 1103512759985618956) (lf 1679437) (lf 1679437)) (node (lf 17248936113) (lf 91266445082662) (lf 17248936113) (lf 17248936113)) (lf 94567328481304))) (node (node (node (lf 11074084997) (lf 1144030862041055243) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 123152416636992) (lf 103915728511117) (lf 103915728511117)) (node (lf 1826967) (lf 1130514568956166192) (lf 1826967) (lf 1826967)) (lf 9445881521099734106302)) (node (node (lf 2214731789) (lf 918844280247222296) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 1008918473831350348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701855) (lf 882780300735184904) (lf 69825498701855) (lf 69825498701855)) (lf 3457321)) (node (node (lf 10805797013) (lf 8043681230626878980140) (lf 10805797013) (lf 10805797013)) (node (lf 125908377215173) (lf 1117019159479009382) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 828755800259641370) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 12013887651) (lf 8412634131997808754742) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 1130507970141470742) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 104465953521726) (lf 2023635) (lf 2023635)) (lf 94567328645164))) (node (node (node (lf 110510650499205) (lf 1117015860944044043) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449468967) (lf 8412634141893413404744) (lf 7449468967) (lf 7449468967)) (node (lf 14564368585) (lf 138001460625470) (lf 14564368585) (lf 14564368585)) (lf 3514795)) (node (node (lf 1204243) (lf 981901273039798296) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 981901274113589332) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612319) (lf 7010429357724455305228) (lf 140202699612319) (lf 140202699612319)) (lf 3359031)) (node (node (lf 990895282853200020) (lf 8265096202707324796972) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1892553) (lf 1103489669972656136) (lf 1892553) (lf 1892553)) (node (lf 66527500738633) (lf 101165808025632) (lf 66527500738633) (lf 66527500738633)) (lf 3285391)) (node (node (lf 1368103) (lf 9371927874227233570870) (lf 1368103) (lf 1368103)) (node (lf 12396644407632502259728) (lf 1130525562596212762) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 909834882237677636) (lf 8523800679) (lf 8523800679)) (lf 981884783653765174)))) (node (node (node (node (lf 286731) (lf 981894679258415176) (lf 286731) (lf 286731)) (node (lf 7046733833) (lf 1026930672914726976) (lf 7046733833) (lf 7046733833)) (node (lf 48933972254741) (lf 1130507971080994852) (lf 48933972254741) (lf 48933972254741)) (lf 1153058410315284696)) (node (node (lf 11611021453) (lf 981879282806915096) (lf 11611021453) (lf 11611021453)) (node (lf 97318457409680) (lf 1008916274808094792) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066955) (lf 7969660047360073564168) (lf 122610245066955) (lf 122610245066955)) (lf 3178773)) (node (node (lf 1237015) (lf 1117018059967332376) (lf 1237015) (lf 1237015)) (node (lf 175926222913568) (lf 1008926170412744794) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564942040) (lf 7453232280287582666764) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342661)) (node (node (lf 12819095707) (lf 9371972904725949218860) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1130496974353940492) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 828755801064947750) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 872488965) (lf 1035940073810214988) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 1035944469373550656) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834291348) (lf 1130534359494672422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1810621)) (node (node (lf 1302673) (lf 1116992771199516696) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 8486457149184428113996) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 828753600028393480) (lf 14832853205) (lf 14832853205)) (lf 3277083)) (node (node (lf 48930482233365) (lf 900814488306450476) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042054213) (lf 1035951066711900256) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 828753600833699860) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 123156108132496) (lf 1144014369366474806) (lf 123156108132496) (lf 123156108132496)) (node (lf 42336231399437) (lf 1130493676355878932) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181819056) (lf 101166479114282) (lf 17181819056) (lf 17181819056)) (lf 109960491499544))) (node (node (node (lf 13221601413) (lf 1026940571136852058) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580123788) (lf 125351439925312) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53332287332425) (lf 138000521297968) (lf 53332287332425) (lf 53332287332425)) (lf 17249067257)) (node (node (lf 3288473609) (lf 1026930672914726936) (lf 3288473609) (lf 3288473609)) (node (lf 16644513974) (lf 1026932872340865100) (lf 16644513974) (lf 16644513974)) (node (lf 15101321435) (lf 74773770665992) (lf 15101321435) (lf 15101321435)) (lf 3326251)) (node (node (lf 12684845205) (lf 900814490588217388) (lf 12684845205) (lf 12684845205)) (node (lf 117111747289221) (lf 1130480481410842632) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911075) (lf 855785094605422618) (lf 16040911075) (lf 16040911075)) (lf 3391845)) (node (node (lf 6778298403) (lf 9371864823832450269238) (lf 6778298403) (lf 6778298403)) (node (lf 7449731147) (lf 1130525562327777302) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 111063023091786) (lf 2056371) (lf 2056371)) (lf 1008900880973791243))) (node (node (node (lf 13422895236) (lf 1117018059967332363) (lf 13422895236) (lf 13422895236)) (node (lf 12819243183) (lf 9371864833728054919240) (lf 12819243183) (lf 12819243183)) (node (lf 16711885001) (lf 1130534361105285182) (lf 16711885001) (lf 16711885001)) (lf 3211529)) (node (node (lf 1812127763) (lf 116555346771992) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956079) (lf 8486511196778003169364) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843297) (lf 7969660049559096819724) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 1302559) (lf 9150539918246993887276) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 137997836746760) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 747687703466000420) (lf 61030211084363) (lf 61030211084363)) (lf 3359091)) (node (node (lf 88859811120685952352403462) (lf 9150593966940080570422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12470404363979179180050) (lf 1130493677161185312) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 16712130791) (lf 111057654382666) (lf 16712130791) (lf 16712130791)) (lf 116553870213131)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026930675532202056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1144024264971190336) (lf 1400875) (lf 1400875)) (node (lf 12544182333624451366932) (lf 137999715991588) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2089211)) (node (node (lf 13758472325) (lf 94565113888792) (lf 13758472325) (lf 13758472325)) (node (lf 2523172) (lf 1026930673317609544) (lf 2523172) (lf 2523172)) (node (lf 9224371956933029675162) (lf 693629116385280008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326229)) (node (node (lf 10256632915856673923078) (lf 1144040757645852696) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1614019) (lf 1026940568922259546) (lf 1614019) (lf 1614019)) (node (lf 1153045214564909216) (lf 7969786150348663422988) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3342667)) (node (node (lf 14966841503) (lf 1116987273641803820) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 1103492968776024076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538449985582) (lf 855785095410728998) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 1117004867103031372) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 1008926169741606976) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1827033) (lf 1130511270018580522) (lf 1827033) (lf 1827033)) (lf 69826438225983)) (node (node (lf 1433739) (lf 116553870213144) (lf 1433739) (lf 1433739)) (node (lf 105015642841239) (lf 8265123241897275113548) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 828759097586614280) (lf 15101305037) (lf 15101305037)) (lf 3244321)) (node (node (lf 10330573015638421438472) (lf 1008900880973955116) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 117111478853827) (lf 1144037459111002208) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134550210374361710628) (lf 855785094336987158) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3440987)) (node (node (lf 2886000675) (lf 8265042165009354391606) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114947140) (lf 1130488178931875862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811091) (lf 855785096081817648) (lf 811091) (lf 811091)) (lf 125351036649483))) (node (node (node (lf 73735) (lf 119856096428122) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1117019159478976576) (lf 3288719403) (lf 3288719403)) (node (lf 48933972287513) (lf 138002266783818) (lf 48933972287513) (lf 48933972287513)) (lf 17249018081)) (node (node (lf 5436219409) (lf 1144024264971190296) (lf 5436219409) (lf 5436219409)) (node (lf 4228210715) (lf 9150621000632472748108) (lf 4228210715) (lf 4228210715)) (node (lf 17114603743) (lf 5534689831825006821388) (lf 17114603743) (lf 17114603743)) (lf 3457325)) (node (node (lf 12684894357) (lf 8043699245025388494892) (lf 12684894357) (lf 12684894357)) (node (lf 7822338331541218279556) (lf 1130491476527284232) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 84669375315994) (lf 16577781927) (lf 16577781927)) (lf 3539301)) (node (node (lf 6778363941) (lf 8486457137089800208438) (lf 6778363941) (lf 6778363941)) (node (lf 16040714443) (lf 1130493676758532122) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 12348883024) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035922479140667403))) (node (node (node (lf 221195) (lf 126450951569419) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 8486457146985404858440) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930377) (lf 1130522267282505802) (lf 136904298930377) (lf 136904298930377)) (lf 3178765)) (node (node (lf 14161191059) (lf 1026940568519524376) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833775) (lf 8486529211176512684116) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018337) (lf 6272568601973985820684) (lf 53332690018337) (lf 53332690018337)) (lf 3506491)) (node (node (lf 6375612447) (lf 8486484153190006341676) (lf 6375612447) (lf 6375612447)) (node (lf 48933166948361) (lf 137997836943368) (lf 48933166948361) (lf 48933166948361)) (node (lf 58830516477995) (lf 828759099465662500) (lf 58830516477995) (lf 58830516477995)) (lf 3252619)) (node (node (lf 126455515504802) (lf 9150611981338590085174) (lf 126455515504802) (lf 126455515504802)) (node (lf 14295916691) (lf 134702523744288) (lf 14295916691) (lf 14295916691)) (lf 2089207) (lf 123151745286151)))) (node (node (node (node (lf 1597573) (lf 1117002668079775816) (lf 1597573) (lf 1597573)) (node (lf 95669055742090) (lf 1026932871938015296) (lf 95669055742090) (lf 95669055742090)) (node (lf 119311307530389) (lf 134702523793446) (lf 119311307530389) (lf 119311307530389)) (lf 2105595)) (node (node (lf 139275) (lf 900819985864507416) (lf 139275) (lf 139275)) (node (lf 1499191) (lf 9150620998433449492552) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 6125057697579801018376) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 100066162565266) (lf 819749694476828716) (lf 100066162565266) (lf 100066162565266)) (node (lf 1663171) (lf 9371981937213971415130) (lf 1663171) (lf 1663171)) (node (lf 7181475939) (lf 101164465651724) (lf 7181475939) (lf 7181475939)) (lf 3244369)) (node (node (lf 53330676293657) (lf 918834384642506806) (lf 53330676293657) (lf 53330676293657)) (node (lf 8043708269824413548682) (lf 1103503963892465676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 972878685722574886) (lf 16040911023) (lf 16040911023)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 1026937269984591883) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 1117012562409111616) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777815) (lf 1130525563669954602) (lf 1777815) (lf 1777815)) (lf 1720444884026638398)) (node (node (lf 1695919) (lf 126450682822680) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 9150566957436944203852) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810637) (lf 972878683709308936) (lf 1810637) (lf 1810637)) (lf 3227943)) (node (node (lf 14698143899) (lf 1116987273641459756) (lf 14698143899) (lf 14698143899)) (node (lf 125908377182403) (lf 9371981942711529554020) (lf 125908377182403) (lf 125908377182403)) (node (lf 134155788370116) (lf 6272640667264605274138) (lf 134155788370116) (lf 134155788370116)) (lf 3277151)) (node (node (lf 15235063971) (lf 9150485880549023481910) (lf 15235063971) (lf 15235063971)) (node (lf 120960038027404) (lf 1130496975025029142) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007267) (lf 909831590682116158) (lf 2007267) (lf 2007267)) (lf 9329000472))) (node (node (node (lf 1677795333) (lf 1144034161448697946) (lf 1677795333) (lf 1677795333)) (node (lf 3154468903) (lf 1144050653250650176) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 16443179112) (lf 66526963769369) (lf 66526963769369)) (lf 3260675)) (node (node (lf 10805715081) (lf 1035940071326973976) (lf 10805715081) (lf 10805715081)) (node (lf 21072527386) (lf 9372062994310682837068) (lf 21072527386) (lf 21072527386)) (node (lf 14967070927) (lf 6124985642184786214924) (lf 14967070927) (lf 14967070927)) (lf 3424565)) (node (node (lf 12684796045) (lf 918828889097732140) (lf 12684796045) (lf 12684796045)) (node (lf 8412670172896167501956) (lf 1130500272620437512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7047274597) (lf 738678306798600224) (lf 7047274597) (lf 7047274597)) (lf 3441003)) (node (node (lf 125355869642914) (lf 8265123229802647207990) (lf 125355869642914) (lf 125355869642914)) (node (lf 53331750395977) (lf 138001058578458) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 1071975470918910040) (lf 2023543) (lf 2023543)) (lf 1116987274916986924))) (node (node (node (lf 1269899) (lf 136348770959466) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 8265123239698251857992) (lf 1450033) (lf 1450033)) (node (lf 52233044189211) (lf 16442523728) (lf 52233044189211) (lf 52233044189211)) (lf 3293453)) (node (node (lf 14161240211) (lf 1144034160575987736) (lf 14161240211) (lf 14161240211)) (node (lf 139650796011678) (lf 1035944469642133588) (lf 139650796011678) (lf 139650796011678)) (node (lf 53332287299617) (lf 7010456379322219577356) (lf 53332287299617) (lf 53332287299617)) (lf 3408193)) (node (node (lf 4228112407) (lf 8412724198492798189612) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874249) (lf 1130485979237498892) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355929156955920744490) (lf 101166076264484) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3449251)) (node (node (lf 3288653861) (lf 9371981917422762115126) (lf 3288653861) (lf 3288653861)) (node (lf 14698569923) (lf 137999447359520) (lf 14698569923) (lf 14698569923)) (lf 2023607) (lf 126450682822667))))))
set_option maxRecDepth 524288 in
private def p30608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f541808f5d019a05bc0c98bb7024e019433687870d32045a7a0c61700c63d3c13783010326065c5f38bdf1e820b527a7cbe10d9b185c7a7467f8d9a1d0433f4f5d805e00cc5c08f5b97ae3d6606e8245051d183e2de85c30c3e183c16a8bde9ea31df43804f4d97be3d447a68b549ea33d441688f5502462edc1588f5797b208245f44f558c2e246c4608f5385d23c2a7a8c2d10c2e2f7c7a68b5504022f6476f82b117c22edc0918f4f92360ba44604f4d8206188c310816b1dea3c827a5c1c104e6088a7a4c26d03e93d1e3038f458c3a1dec3c7878c9e7f068c760cec10d6d1b1e3b686c69803010c0b64bcd979a2ee40998b52979b04ac0948b5696e32f34600812716e10b4650182d09d4b02bc777466787da116425186669d3309b475046638c46188405d80af030a198c14746ef8c2e0bf2168c2d10b7a172c16d86ef0f361b6c14b81cd03aa15044fa46eb8bc2181a168c2d1039a3c2a365cec10d95198e122816c85a33d142f4866305b61bbc37986f90f361dfc38286db0dd61e8c14b82a505460754100810f1e7e2d041688c5316c63a9474c80689e7f39cc2de85cb0a82130430c85c30b9a2c5c2628f3f1651198e2f486629e8b0b6c377879b0db616f42e58617052e07340ea854116853d0e2f286070546081c1844f41898218642e186170b9a246c47d84c5120a3cfe236844a9e7b09fc2c785aa9cdf39bc377477d8efe1df276bced31dad3cee790816c9e732edc7948ba88e531e3c3944f3781c23bba79ac61713320ba449e4f3397c2173c2e182c91407185c50182e505ea2972501c61714060ba44d546fd86121bf43774f3180fe088410f802701763a2a797c55b1c193abe0c68eae8f331e6c3cc8e7e9e5b2f6c2ba8be29d3702bc74d4e1d9c3a2d52795c3cd1e1d3ca60798ebe9e4f09fc792c61f0b613c8e0c982af023d3b8e13f8ee29e4303640344f1f8c323c767238c389e371ddc35f4f19819e03245a74f178d6e19c63bb86709e2b18647238b6a9e2701640894f11824e068a787ce471849197602c865c9e0f039c0778f069e1b035c0554f0b852e399416d4f098f361bba783cebf17b13c1630c8e469e07034c0678b569e030a5c73ece7d0c0d390e0228e428dbb1b7414b4eff8f1219e2708c5b90c3a38443b74efd9d1a18f2335c66b0f3218f277dc7890d913be605580891def1a0c3c386769deb188c3108043008a05aa779c68701553bc601382229d5f01fc7574eef808a01a2775ceeb01553bb63bb869c9dd71a2472081108cbb02ac343865d0d3a0462774c07700f22f6a773c7870d313b1602c8ec49d5b02ac756866c9dcb09e415681f48d5f1d9c3574ee38c3e16ba770c1c104453b7e30b82ad05f93b760bc81109db709e41624ed9831e05a276bc623049e094c04082751dab06ec1114ed383123b4630b8ecf84de0c0274dc6171d353b3675686b29d9702bc1474ec98c2e3b1e0c483009d8b03bc761c0ab0d0e3b0632e869d02253afe0c78e8a9d7b03c408f4ebb8d3e1d9c3604eb98d321e1c3364eb78d6a1a463c4869083cb02040f24e35810638d2330c6610d853ad602180689d671e743aec78f0eb93abe30c8eae83cb09d410f41df83be00740f24eb180fe3abe07c81449d5b1e1c3414eab8c320f34754ce4718f93a9e13785aa9d4b185c182c0af01620c12751c2791d4306e40fa4e9f84f23a760dc81f69d3702c41804e998b9616f402380490a853a5e2f0863b1d2b37fc3024e93803e3a4601581dc9d1f179c31d8e8d8f3219ac3c5c78b0c393a2e30c8e8980fe0512701c5e11c050bfe30f85a885fb0bfc05d82fc9d0f185c13e85a5017a0c02742c6510b36191a376c5dd068212ec21346698cd21bb2331c2db0dde1bc433586630db61de437482970c0e080c1514e659cca1bba741c5dd08d2184a0e1c1c3038a175a333c4150e5e182433387829d0302441e14e7f8bc218f272dce5b0ddd39f63bd8e7b8f1e1b72332c77d0cca1c041844e798bfe39de2ec86550c1d39d60df802c8dfb19ac37e4e738bd218f2738c19f061539be33586fd061539b618582a50dfa1b9e3cd86e69cd71404734c7290f1e1d1236fc6df061619943804e678f3239963cd86da9cc712f43184e61853238ee30e8e3b0dbd1dce3b985b88e571dfc3954e5f8c2e17b43234e5d8e721d2c37b47358f361cd272dc79b0ef13966071828e9caf17643074e558efe1b7a729c5db0a7d394632786109c9f006c01483569c9b02040dd82750439392e07080689c930c7c70f4e4781060f4c18f83a48c2b17c430a4e458bf60db2721c0df00d539063b3869e9c7f02e40164e3d8c3a1d4471dc77f0f2106fe0de81bf0bad38e62fd83d306d938de0418b731c6b0f541d24e338be2183a718c5a90b6209c4717c3dd018138b625b83be9c5717142e8844a9c530f1c1f24e2781be01a2712c0df071601aa39ec7870e79388e25b83c29c4303840364e1f81060f4c1cf4e1d96d612145b94e1b8c3a0c243c6878f0dfd38662f2845f0c11385e25f82e10c61385625283910b0a384e243861d0e6a38463cd878a9c1f09dc10f4e0d8c0e14d4705c77b0e9f1e3c3a74e09894a163411b861d0dae1db43c94e07896e18c2702c4a50722122a701c6071c0318ec6ffc7791bfb1e6c3cc4dfb8ada116c3054df98bca18226fbc3f507ee00b26fac2e505b1) (ReplayFast.packedGroup 6 0x5a405d820504023c146088f59188d0b9e2c98127019a043c0b780570c322f6403b80ef179a1a7c34e87670eee1a24356813b1e1e01dc0b785cf0b86121461581970592308c50182e7072602aa2c9c16f017a02ec05a8619031e06440c285930cc61a2c2de8f63184630ac5f88f2b1ee2306c7988223044a00ac1d28c2500f62eb41838c1d1f023da43b38b8d0cfa021a5d6c1271e563d8c0d1860f0d723d843b38bb10cfa05345d4c087171916f605e80bb0c2e3d545da8b85179616f25c2c61900f201ec78e45bd9eaa06140c7816f00ae16f461a8bf3019a2ea45c280aa97533d5405e80bb0c2e09a43668c42970b198c0c28f5517e6049c5d645bd8cc606140c78eaf02de015c5dd8bb90b7a049c5fc8b8504c200bc05586830f0e19dc043822504562ea45f74bb9831e05bc05e80bb00ae185c5dd8bad0156098413186cd18dd2eb6345866302de015c5dc8686970b2e140a68bac977706145dd4ba983722ea40ee4bb98eee1a7408b4bb59eaa1a2c33181850322063c0b780af0176015c6358c03187e0334093807904c22ee405586830d0e1e1c3bb86770d661a747888111060e00140748c4d176a0a3c0a68225010e2e825dcc1910c322ee4644ce4718f12ee605e80bb0c2e0f3c3668c888d171a2c0c8829f0b2630ac5dc8c13041e321a345c6630b2606140c7816f017a02ec05a80570c321a2c7b18c2317e2049c6458f2b1ee2306c7988223044a00ac0dd83a5180e309403d8f790f1219e40438b8d1ed2082c60e4f798d0a1ad405582eb03453dc62c98f2b1916198c0c28bf1024e063c6118f6302de015c03c826101561a0c3c3866d185a01941bf8c269e5700bc0188b8d029a2ec2755c057006a0de40324c8b8c323caa5e5c3d10d9a3aaa5ddc0cd01a22ffa345c29f01761a2c5dd8ea10c32391c6084bbb8d160a7c05e80bb016a18640fa802b074a083c63d468b9eaa0a7c09c80610d1615d45dc8c09041e31025dcc0bb1d411a2e14f80bb03ea07ec0dc85551832083c64546639d5e06445e78f71031e2f1c2c98bbd1eaa2efc1308185177203340b7805700f202ac34587410ed202ec3318bbb037207dc2a38bcb0aaa2f4a7b9c4f907cd2f2e31b85988cc73abc3314b7f81360942331c20f17a1164e09c8061030a06440c78eaf02de02ec02b859317722f1c5e780cd04ca3dc45e58f730cc602ac5bf8683005e1e1c33b820117763d045df8219010d2f2e7578593040a2f022c9c18500ba3de42c980cd1e062fd22c9cf79179604e40308185032205bc05e80bb00ae08141008bf51816164c3b38f809ef302ec0c2820104123de45e5813900c206440b780bd00ae3df42c98767030a3e046024f838c32185c17489e69f031a7c0b78f7f80ae049c08b4f7d982e3d046204f7b97e63d045f74f79819a3012788c16f1e213dde2c987670d72068a5e5c18f17960a847bac20918d93b360558ecd03512f2e0c78eaf179608146184bcb9d5e06445e78f71031e2f1c1328185177203340b780bd017602d402b86191ee602ac34187870cee198c5bf802f01120e9c1d18bc9075a2f2a331c14d0402198a7b9c07900ea2efc7b48b7e9ee318641e68e47179130c662282a11781198e75786631775164e12f81b700f2185c34486c1015607bc2a385930b4a3aac6444c0b981630c476ac0811da93dbe13885a49e8306ec7a0470b8eee1c2a7b6c1df03c23dae0dd824e9ed301f411f821e9def3bdc0554f678d0a02aa7b2c2710b513d8e06680c517e205245c64f6181d603a45ec8eaf17793d7661882d718893d560408f4a9e9f3d441874f4d81ba0a3a7a0c081047a08822dec1230b793b960dc8ee49e7303bc79bc1270c1d3cce02b80c5010e0194770c6710cf52f3607781108de3038c37846fd8c2e063c76746f1830a3a2c0138eaf00fe173c2e18ed31dc20b22030c2d100be1bc437e8bcd00c23abc03f86230b9e170c0c281491dae0b247a5824f01c63b8613680c103ee2f7e2ce82fe8dfb1bc402f807f00c206147458149004e1bf236ec78f0db92ebe311862104da0a3c05780dd1d1603cc0b646f180be3abc3788bdf177601840a38baf02463d525efc05f05a22ea40ee8bcd9d5e173c2e1802703723afc1644bab850e0c3a5d4c07f0c46188430c801b00a201340a2818502d92dc617483088de3073402f807f0c2e01840c28e8b0292009c0e886fd13321bc449e46fd8c46094c128826b04451bc61748f0b05b6082c37e46cd8aaa169234cc78f0de1183e02b80cd02e6068c0888eed0d6d16f60968bb880c3017c16880610d9a230429f830904163d5229fc6ff0f1e1bc416d406180ba3abc03f86230b7a18642e785cb0b862f345b880610c1e04b40938ba91e7214fc5e0460f9d5e01745e68b7100fe188c2de86190b9e172c2e18bf51772048c5d68f290a7f053407982c9028a09b40578ee1051e09440dc805103c20434212853e80c30844602812717a1017e7928f4d17563cdc5aa805f1eae0b441588bde80bf183c34c8f4f00be01845f08f4100ae3d345d58bb71e66049c1368bd501c60a3c1128f5d035e13bc284815517ca2f9c5c083c907ce01d40438f5f8e4a1bec3404f5d976e05fc05a818b1dc22f9c5ed8ee904c20b4414f86191c8e2f8c1e680ab0d0a1a1c3c487770d921a7410d801102311a667a0805705a20a7c30b8ed304de)) (q (ReplayFast.packedGroup 6 0x5ec02b80ab0d0e1ddc35f81170c32185c188801506da151c0f782f500c623fa261c4c305ae186472386890ece1cfc34287890e2a05ec08b807705ce185c1c9868b0c6e132c54484f5182e3c7c61e8395070a0ea461b4c1784d631124d7c2e70c3209c47238c45135e0b5c60d49af82f601dc1328ba506fe26ba5d2c05701561a0c3c3871b07c608241008c7b182e0eb47ac8ba4988b020410f8c29851a03025d0c3db05fd1aae31086190c2e1a2c31b84cb07be0e545608f1f17de0efa345cc79187e0e545f783ad1741130e34287890d5605ec08b80770d15045e7928c4b0c32130c30b82e7185213b408b8c45189f188430f84370a31312e62582fe989b111c21b8bc718d203bc0bc812b1d85312e261811718523c94623c6190c2e0b9c27686210c3e09c472384371712169428c807d06ce3b4c5c983bf18da31941d6837f101531167698c66986318641d2c083074930b638d83e69853130c60ec3dd05fd045e08b80cf018a03446248c1985ae3022605c26d018130265ce8bef18752fd61ba83e0822f0b5c08b4bd384e22e225e0cf170351044e02b8bc1086e03bc089812b19092f062238bd2977b05ec03b8bf48cc7082464041179e0a302408b83cb079e31d208bcc0904d205ec261807700ae02ac34387770d3a045c7aa8447177e03bc21b8113025630f208bcc0904d205ec2618c070cc6130c0bd826900ee015c05586870eee1a7408b8ba980ae111c5de80ef086e044c0958c28822f09a402b80ab0d0e1ddc34e82e3088e10dc10280571862312c5e0812b022d198e040826b1e822fbc10f82250cc52e2631086190c2e187c1ec84ed018210dc07185188cc701dc02b80ab0d061e1c33b8663006608045d446638d061e1c33b80770cc62e22603c26900ee05ec60d8447180d30262618c0918fa302c1e38c829817310c0408f4b185e0b8c133817b00ee111c5fa8bd28727310c0408f4b185e08041c94c0987ba3024307c27b0c1d30261738c031e49301e5fa8bbe9807186430b83dd09da05ec03b86210c3e09c422384370a32038c06080811872306c61d8bbf04ca0f1c5fac0ef054219725f7c26b1ed12fae017808a8987130c17f4bd1811e094a5e6c7870e360f8a261cbcd17a209f42618c6a97a30b9c30b84c3060231aa5e6cbcd17a209f45d64bd197d6020c30c83d7074618841d2831917a20f0a5f5cbcd090a0b9c30b8c6517bb09f418044c385ae30fc0408f4b04ee088c2618c2a97a30b9c04880c0979b121416b8b8d01023d2c13b822303762f340408277044600ac30c83d707492f36612820118212f2e16b8bc697771a243b3873f186a2fcc61f8c430c6e132c27c8c3a8d1b1a340554bb985ae2e32173c2e705fd2ed616b8bac9763186475442e785ce02f405d860e975b18646358e47090a31925c6cf1f090a30fa501cf2d17d51dc6311862102d11bbe14f81f48d9b19c438f460f8c2e1b322c9c68301550b9e17381870ee22fc4066859317b201dc377816f00ae183c6158c8b01561a0c3c3871b185a309c27c837f07cd1dc63b88593040a08041048be9189e305c7a089af85ae31023b8c2e703263dd2377c0bb05ce061c0c985930c4618843b8826504b2097c61a86ef18891dc605d82e7030e064c2c986230c42308c130825b18363074377cf6902d1099e377826704d2308a377cc2f04ca31ba261c1bb0402304a173c2e709851a2e009813a8c1f0b9c0ca84c3977a08245e842e785ce183c26186ef021e173c2e182e30592164c1048be9040208143458bf505ae3dea345c2a103161a2c30b869f135e13140d589a48987130c377c60f05ce02ec1048c6d1d923012361c78f0ee216e22dec6c30e821a8408c44c38c1e0b9c08785cf0b860b8c16484c30b7a1a2e1048c868b7b062c1048c048987280c1508f8304ca130c17486170b26188430c8e4717c60e444e785bd077d130e171810f0b2613040cc8f8302de186430b807701de121417481ab13e2130c32e80d11c8e31d2307c2e7021e164c05d86190b9e170c5ec8bf11d92062c1648c2318561a2c30786ad85ca3e0a345c2e717e2062c61580bb021e3b2461185cf0b860b242c98bd9017a02d430c868b1836088c01583a5184a121434fc6190c2e268c17a8a408d170b9c5f880bb1d92308c2c982d717b1183e2428f0e85cf183c34f82e70c1e1a2c7838f368d171a2c34fc29f0ddd1a2e0cb8127019a164c0b780bd0176015c1028f3900c208045ee8bd71e823ddc5ed460f8d161a7c17381270412183c2c98be88c1f03bc307468b85ce1a2c34fcc230d3e2e342c98bd9017602d416b8c1b04463da40dd8c1d0416301a34fc59317b201dc1738127019a05bc05d80b503461ae416b8767183619f410f82250cc51a2e2c98127019a05bc02b82a117c203bc79f42e785ce1a2c2c98617053e0bf41508be101de049c066816f00ae1a7c76081a48d3f066c2c98617053e0bf4150810f03321a7c21b8c688d3f13fc633468b8c2e0b9c14f82fd05ca308a331c02f010d0e4e6218f4118310b9e0cd85930c4618840b482e70b7a01dc31186210336164c0b48057024e05bc2de8bcd0402081434e87770d5a03bc05d8393027612143318c0b189a085c0cb8f5c8cc702ec7b48f59182630240cb82d7181d16f62c980bb040a08042de439383360e4a2decf5b17b90e4e31186210b26) (ReplayFast.packedGroup 6 0x1a143c486c90e2a2ebc112821b002a06d41cb8b59075a3d645a741838c32017c03f8183030a051400d80e31d5e173c2e182c900c216f40348b648b7b186403f8185028a006c0a4813905a23abc2de469f8dde1a7a35fc6bf178926be0308b628b7b038c034869f00c218845ad8b6b16a60a841c883bf0b79060e0c1899f80c21a1c5b247e7986615d463147e5808a188c3108c008307017c75785cf0b860b240c146ef872216f235fc2a1184116f62de899e83071a1c0c1469583aa3832343c0e10c4618840348eb5008a05b20c1c13905a23abc03f80610c32185c5ad8b6b16ae2d4c02d826500f605d4150868716f20f3c2ba8b5d1e623d045f7826b044608945ac8b4f004e031c01c81831d160e440c889e70c6e2dca343c07b00b601841388b6f0d3a0f1c05586870eee1afc34a81ef036206dc1118b5c8d2b09c430b854707b61692344c1870562047a341c18701810bfe05586890ece1cfc264405f85fe017c307c3db0c1d198e0408e0e8c6b09dc2d245bd8c2e0ba44e744838d1202aa02fc05f1e490e4e1e38f0c8227011c713405f80be2fa45ec806116aa080c5eb806b808e392a02fc2ff00d6017c05d80bd0c2e16946368c2300c22d941018c0f008e0d9c710406b85fe01dc02f816f017a02ec30b85a50a8e120c6128c7b00b609941c98bc900d6080c089406b854203bc132805b036e01aa1c9cc7502de061c0ca8bfd0dde31e41c980ab0d061e1c38d8f7306f610fc63b448380be188c31085cf0b8616f416484831e822fbc34f8635031605a231ac485182630ac1018c86890716f402f84830c6a0b5c0c58c3b17e6306c5df83c701aa2ef231ac5cf0b8616f41648bb90d3d16f602f86230c42061c2de805f032a061c31a82d70c3e188428a86190c2e30ec5f98b8d187e13e44ef82f5162518d608e805e8b7b2fbc0b4405f85fe017c1ed8c168997007403441839dee022a02fc05f09962f840bf8183088e2eda265c17b02f2132a02fc05f05fd01ae2de81ee80bf173c2e1806b0592018431082710cc6017c5f08be316aa2f645db8be501c20a841ed80c100fa1a545c040cf8c6a033a331c27100d6188430b87e507b616943318b8900fa10dc1b383bf05ae31946338c6d172631a41d6837b1015198e13886210c322e7407080c100fa0efc16b8c65175a319c3318b928fcb09c42e785c305920184310861916ba30d461c8c1b177e038415083db018201f43f487e70d2b0efc1c887e480d71a5403589af173a038477a8068935f280c02f406b8d2a018430b8271135e038c1ed85a5018200640358b9d16a901ae071806a973b018416b8b64935f09c403086210c3e26bc02f8be316aa2f945ea80e107b60304223807d170214545f383bf072213e441549af84e21a5403083db088e26bc5b980e101820064030806916e526be2238bb50c3e1884223851504e2018430c82d716ca319c5fc80e109f2212c06046ef98ea03545fe469d80c22d5c06a8b6e8d2b1a540308b5d1dea389a34acc390d2a310c1e78c1b00b601845ae80e117b6120c7748bf30d3a02ac0638eb5171d1a762238c43079e30fc2428bba8d2b01845ae80e10c2e09c41ed85a501820064035c36700d5120e241826104be308a241cb9d1869099e3b3869480c33c94133806085cf015c05580570d0e1ddc34e86ef0221068e18381a2819f120c23e8e1080c33c9417f80cf05ce188c310861904e226bc1ed860f00c2033c2e785c30d3e0b247578f569703188430c807f00fa020c5c083bf0cc62f8a5cec2651835018613880cf05ce188c310861900c226be5f0807f028a03cc1ed89ae80c309c406782e70c46188430c83db00c22f9403f814501e626be5d080c080c30f6c30780cf00c201fc7ab40618c322e741ed8e4704e226bc1308079019e0b9c02b8bd30182060c1c980e301561a0c3c3871b00c2309463d837f174901865ce80cf00c20e4471483e306fe321c27c8c04973b033c06680c501a22ffc5ce814917c926be06782e70c46188430c89af1eaa2f6c03f814501e60f6c6058ba181ba038c0b646ad80fe1ab24d7c9af04e2033c173861907b6391c6228f1f18762f6c60d8c4100f60f1c03f826506fe2e240c18ba4935f03140688c088d5b3bc40a2418382fe060c5e78eaf17cd1aae0558bcd0d05044e61c8f411821033e08980cf01a23124133811301a203140678c491832319a34fc6ad0d3d044e0898f248997132c2238bc682270bfc5d0860f0225198e1d68828899705ec0be8c6a82270b9c30b8ecf0225099e1738ed0822f04cc0d241138226198c6134113822e044c13383c507960f1c6238bb084cf044c08b807700ae307462382671899130e3c487148227045c173811307960f1c2658bb0822705ec08b807705ce015c31086190c2e187c26184ed0996099c05586870eee1a740898ba9088e10dc5de8bcb0a32301c071868b810209ac06043a381060e8a265c6191c8e0b5c60144c387b2045e03b861917420e4c08b8c6b184605f472382ff05ce09c46228c6d186a0dfc12f8ba4872718641e483c71911045e0bd8ba1022e01dc17380570c32185c4d7826701561a243b3873f072630ac617863710be132c16b84f918362fc413580e301810e4e30c8e4700ee05ec02b80ab09861a2c16b86890ece1cfc34287890e2a05ec08b80770d560e4a345c36f00ee))) (q (q (ReplayFast.packedGroup 6 0x1d843b74c3f80ee01ec24f84ad096a3112416cc43187e12fc416858510ed3116428848b1081310e61f8c4310d6160c43b4c43987e185c2ed863105c21f5c620c58710ed30fe30b807700ea01e4620849f094e21042ee863105c21f5c16f8c3f0de9310603b8079187930fe30781d1047130f63c58f0905bd30ee2708648986f3d143024c3588ea39da619c277043b06ec10e4c2f80f601e46124c2b9e8a1822613c77d0c11309628f857e89170fb42454c238bee193260ec07b079e164a60dc07d01b6030260cc01b03b9305e258849a98270e8c1d283191c4530462ed81e089bf137c607c3f90929145e2fb86468a23145c313851098130fe425684cf092905660ac81570a19301e0ad86308aa7153c2a985d6980b14b42eb4c038bf219125ffc4d70a1d0c8e1918bfd8642175a5fcc4b7077505160a28dbe97eb043425e816897e70fc42134bf19cee0b525f7c5a10c892fae1f6848697d30e2403646798cf208da5f3c3c90b252f9671d829a97c3064c0604bdb8bee194c26b864897b300bc1ba83b500ca2f5e770808897ab0df40328bd38cea1c941f34bcf832a047a5e6c5a70c612f2e0c9826f055e0bea5e4c4a10e4d2f1e138828e978b12ec3184bbf832e2ed2376c46707e21bb25dec2e104a12eee2a3836c97731c641db4bb78956187215ec2bd056e175a5dac27d1c5d2ec6349867a85a30b4410d4087805e03140434baf9cca0b625d6c3b501112ea61c5806e974b3b9c5b24ba1852e39ec37f8308973b13fc0d24b93849218c25c6c31706ad2e260158358970309f42d54b79881e041a5bbc6290b61165e3a0859696d72dac17d450d8a1a18c25b9c65f0db52dbe023806896d709f43224b698bee19125b2c17901de3c4a5b1c7030c392d7e1a18e5296bb190c13e830296b738f429c4b598e6a121a33fc31706b5021e043867f04352d5e30e870306150c7618e831b0bad1e6e32985f709ae19123cbcee71e251e5637386da8f27037c77746c18d82390408c47918bfe0b02163ceed02310afe15f85c9058d1e3e01780868f1303bc08c478782fa3b123bfce3908951dde0688bf48eeb0f247b9477380ea3cca3b6c5d91c6518562ec86148ed701d45f5476980c238723b3c6191c6d019602b8064811701d4045421b80f2086a09dc0770275021e03a8086872f01ec1cb41ef80b607ba08cc0590231045602c811482230164088439580f60e52044c0750111023603a808c8aef17642bb47598efe1dca3a8c77f0eb11a9e3bf86a68e971dfc3a847138f1e1dd2369c78f0da51a4e3bb86928b271e1c2c947058f0e1c4a381c7050e051be638286f88dcb1c1437246d98e0a1b623a4c74b0e911ce63a587388e5f1d2c39747618eda1d8238cc76d0e311c463b687108ea71db43a9465f8f36197a3adc79b0eb51bee37d876a8e671bec39947258df61c92387c6fb0e1d1d063a0876887df1d9c1f7473f8ece1cfa35cc7670d71196e3c4865a8e131e24384461d8f2e18723c6c7950c391dd63c6861c8edf1e4c30e47278f2218722dcc7750b71197e3b785b887df1c9c1f740178cbe005a32dc65b002d2d5613a822296a703bc02c8edc96a317c47414b4f8c2e3a12501c5d91ca10e7e041839e813b01f404e45418bb615021d0c0830741088e0408222843b020410e421f8102087a110c0810441193630b864c8c97185c32546478c2e191a322c6170c89192630b86488853177421444978c32125a24cc6190931126e30c849a892b186424a45458bb615122a1c5db0a8510be2ee842e8857177421544278bba109a216c5dd085918462ec86108c271764309449d8c321272055c38f0155277e0308f14939f17bc73b499f808e38823f3c0491c491f960308b788ee301845b9471780c22daa38ac06116d11bf60308b5e8de301845ae46ef80c22d6a36bc06116b11b2e0308b568d9301845a946bf80c22d52354c06116c91a7e0308b768d3b194c31846878086389a342c1871d7919e6370860f8eda1b5a2dec6590b6105960c3811e82c7059431781628aef11bc71941a381a6068a1c9c0431e410b4607780590d95060e27683f9093505166cd82a11a7102ae00a86fd0155033e37d8716815700541378617060202bc0558eb5002a3b4c3b840ab802a09bc769806116b61dc40308f5916b2080c5bb405f8f0e1aa200ac01518ae017c00a8c5280bf017c75780150156061409c85cf0b860b0c16880cf1eaa186403f8145004e07d413d87e6819f017c09c85cf0b863abc00a82c305a202ac0a486210d7e0efc34f40ab80be005405589ae802b005402f807f00c218640678185028a006c7138b6b16ca01ec0a381491d5e01845af8b531e322d3c5a8825b00b205fc01b8183010e19e43c4868507262dba0c1c061044a08a47988b5c819f017c030860f00be01842de801503063d5402f80ab1d5e01845af8f0316a62d5c0bf8307019e2d44074812100c23abc5a980591e7d033e0308b5d16be188c30c8617029a03cc5a7824f1d1608a479a8935032225042b98577019e2dca307c0ab16c916f60558b6a8307017c75785cf0b860b2416540ab81561f9431186211e7502ae0798ea51d1500560c1805f00fe186400a8185028a009c3788f48802b267c343818300be01845b5860f16f201847aa8b5d0aea0f3c1308eaf16a601645ab817500f609b45b7869d0156) (ReplayFast.packedGroup 6 0x40e67d7829690f317c473b46c18d8207ba3a1c8790e8540de36e879ca06b0bb47399033861240c638187a2997707fc65d4c4185c23102650c207194140be32785769adf12cc3184ca59ade08246524a038bda280a816c205040235da815c201199d30463168c10a05301a400e81f49cdb05e40bd8e6ca04f12cc0b6502598fa0432809c04320252ea60248ba8a04738fc1b6502187b60db280fc65117dd407618c839ea03717e43235019838607d23c4c1790f11405e1fd83270bad405612f81ee89bf12c41cd84dea027036403646cf84361b3c37d8594a0233124305500f88d6143a806c3d7064e0e82805c4d70ca611942875009988e3faa803c76f0ec215e2802c75b0db5400e0fb8023018140063bd874f0a653ffe2cd85f50c893ff62c683b69ff70fc47fcc5ff0bad3fde022806e9feb0cbc7f884170b6e14e47f9cfaf05313fc63988fef8dca0a6a7f6c51f0a653e562da8f949fd712e428a4fe987f23ba424a4fe783123c3a759c5791d6618e27f2c5e10c0910262db84090a713f8e2918e529d6b150472980551d693f8625084c5090d3f7e170809b049d3f7619c834b00593f6e2c581d3050e08ea7ecc2ed06153f5e6c78d9b0aea36927eac1ed1b453f4e2908e10969f17d45a74fd185c6191a7e7c5f10c213f3628e8e109f97020c03f84b309313e062598f809f933c542814fc7896e3e827e2c72f08253f0e25f83be9f830a64372861d1f3716347cd4f9d895a3e727dfc77b1f7b39ec14c4fbb85c62f6a7dcc2990dca1e143044fb78b0a1f6a7dac07d003202040118fb383c209427d8c471084d3ebe3a986e09f5b040c0b54c75896a31d27d5ce55052d3ea617a8e0290db158c2b4886c9f4f07447d2ce3b052d3e8e36e877a9f43020c03e83be9f3f147c29a4f9d810601fc26884989f37161c4194f9988a63e5e1f684149f23020c03f84af1f213e5620a8f9385321b943984bf580fa008400c807f17ea058a7c8c3f309353e3e03e808104a13e3600c802303b9304660882509f171dbc3a985329f13148c2eb4f878032008c0f04c43988615ea7c2c08300fe0fe4270849c9f0717947c146698cd20a927c1c2a50c1219a633487849f03020c03f83f909353b8601780651dc21daa7bec5e505321e541524f7b8dba1bfa7bcc10305313dde74184129eeb09cc0e081f69ee73aac75c81109ee309b474e4f69809e027211ace7b0e2608d414e4e8f8b0e16447474f638b0e08643c58f0905b1071e0e381c90bad3d861d083a50962315a7aec2111b453d6e06e823f01393d5e2f3863a9e97038c79fc18901813cee071818b01811e663cc87789c17382c3034f398a3e14e2799cf3305a53cde7a28df89e6717c40c48f329e6b33bc0958cd69e6706bc796c46d0cae184e16586129e5700bc1d680889e4b12141ca4f2180a2043278fc55503f93c76137828e9e333bfc0444f158e921e32788c0d1078e3b0a5bcc03f16f13c3e040827501813c363498106980f05746034f0781fa3a2427082fc9e0b03f47444ec380b23b0a781c05500593bde29485fd0bad3ba61e98ee89deb063c13a82fa9de3119423583569d5339543804c7985ea37e46ff863c988312fc04d816c90f337f431c48778336140a431c51d0a69214625a8630908312d421347bb8be6195430846418f76190443c86551d511f5e21385d11ca51eee3eb88510c8221e4420886310ee11342508c79020a1eea420c64110f21f5c428844d08e61eec42084a3020a31e243bc469108121ae1f984268faf1f5c25986191de11f5e03b807b00ea01e417087d705be1bd43078761188208e40e681d710d6150443b851b0afd3bc632088791da317647684ee9863e0db276ec74b0ebd0d7e04d825286ab0d5400f835e9da319543184ec1809e0ee475ac31906ad3abe72b85c50a813aa6320876d10f13a1637282969d071cbc3c6487b898a128428147ff895e0fcc21446419d061dec320887b0dd61ffc2b4886a9d071ffc435875d10ee30be2c18c2e9ca31ca43a785330b6e104a63ac3f108ca10a240cc3f308590b7617482dc8fff38843ff88190c8221ec2f08c7510c6116c304457d8b0e1e2c3ad857c9c1b17fc16147ff8c8221ec2f087ff18ea218c706864110f617843048451108238be1a383f1085531d67068e2f09723944741884118ea11643dd4e83868e10ba728c64110f617843ff4e398cb2146271bc2ed054938be320887b0bc2206471786089c671dbc3b0857e863717442a08e5300aa0c6c1ab4e2f9c1a113422a8841096a38a61f884289c4b1d6c3684e218ef6387634c882c9c1f0d342a14e0d820634e641686f31caa0a62645c6590c6132261948426990f0d1c7294c858a4e00b2641c6290b5132061f88c7d897a109a63dc4c5091131e603b807b09160fb463bc7370e56105263ac64110f631be2f0860898db0d0c1e14c6b84ea0c02634c77b0c111906328864098cf042c2164c658a4e14940164c6387e6125262bc3f9092d30a61458c288c83190439dc73b187f1be4416c07700f20b7a325cc4d0c891906416886309ae30fc0398641189a192a245c4a309151906171882d10c6135c61f807300ee01e462686450c820b72626c5a30b42311c28a4c4b8b460302624cf510615311e0d681ab01811ffe22686088c831a6437f82e30c8216ac13f83090ffd31162fb86489887)) (q (ReplayFast.packedGroup 6 0x3fb28c4c27f23113f163a990cc8eab3f143aa4e81897e3a028dcc15304a146de25184ab157146d671e8fec882b041420a51b38946129c58751b18b120cc47bb51af894612ac56051ad8a3e075429a51ab8972143a8d4c5e31855469e2c885e70c7131a61f68f768d871b0c63451a58662394255bc4a30956129c55b51a38946129c5894f95820a3e528d0c5871271457e7b2915ea33f0f5c2d4519d896e143a814c0e12051106e7c9841a8eb302cc14785ac880f15e43af87611caa1d643b784070531466e22690609e5f14742f18f2e8bd717ac32f4c858a8a15041a88c84a333163c8bd4f659eca16c27b7cf6f0b61465e2fe82c4a32b1c0c5d551938a3607342a051918ba6394a7c4c5ff1f11463e28f85e9052e1b8436d87530cbe101479c518d83ae462e7d18df8882318243bd874f1cf63ce4208829ca313066c18751878bda1912803c58f200d461613f85aaa30717ac2ad8f46a2fb3fbc8be51818b1e16a28bfc4771ced45962f19164a2fb42441d0517b84fe16b28bcc1d7052d45de3b78761159d45d632a85a8a2e7075c14e51718b0645c27f7c02b003e3fba848c0bf01664242567c5210b2215e24afcacf0b1616244af4acf9316163456751718b0e16144ad5091851e459a7f7c327063242423abcfef0ead45be13f824a9f2b3e547dc516d83fe0c228b5c5850b062b0a8b4c5850b062b428b3c3d70b5d45962ad8606a2c7162480051158b0a4452741ce830835458618f83d30741457e1eb85a4a2bb160c389515b93a20bb457551598a3e160c8abce3d0a69455628f8583200d454e29185fb0bad452e30b914aa2a30424016514fa29a2a2c2308900a29b116c22f88cea29717dc2eb514980520e92633c4bb069e319a644c44d191131163288c44a1f70b9487d51478c9e438a8a2c2ed21f5450e0138029044602fc1d25123817602f48914fad9d123eb28a0c18f060144fe09c82dea27b0d0c824513b820a0a62333c1050ccd30962c18c24a2730b5460651378bd20bb431d5135820604e40b55133864e0e92898c6590b51415629085e320a944be22a8a88a1ef14842f390f6a25b0ba43758e5b05b1397672e848aa2571cbc3aa512987ae09dc8915127874a449619383191ca507260e481bb0a81433e2c790cea247088c01583a4a1f343e43cf51219cce18ea88fc3431fc544767d1860aa1a71784869875ea2371dec305511987ae445e80b83a4a22b14847195051a0a21dea7f0c3ed1fc1444e1fe85d6a223046c1fe8100a21f1314832510d80aa0782885cea9061d442606b86aa8d2b15a434a5107803e0782882c6590a29440e2dd8630a20302ec0d74e6585be399414b50f7a1ee16023ccc7990c11160629085910b0143fe02a83c2868b0d141e14c27984e1c0287ecfbf1bf143ee6248df8a1f31df437550f78eb21d7a87ac185018143ce1a883c2a1e31c4c3bd86eaa1df1c4c3bd8fe4a1db113c2288a98a1d73b5412950e98ef61812873cff10835439613b85aaa1c717b432450e18b06147c71950df8bc230aa86ecf450c15422e0cd908a98f317a463c50b381a242ca800c55b20013f562b18fd4822f033408b4f07832e3c1a85ec58321792ed603e8bb4811700e4045502984da40a27ccc4a31f313fee2ee8ffa975b032c5d64f4b84de3d2a63dc4a118f52f660658bd88eeb03543ba4773805e1dca7d8c4b51f6142a60c890a8a09312fc8244f398b063ce278fc27b1e3d436e1768e7296bb065c5ae476b818a1daa3b3c0610ecd2f8e03b861900f6391c5f150618c9e41827dbc58d1f6d3ffe3288ffe9cbf193c72f50d988ce2fca86bc3dd04ee030211cc1d704714356238850ea1a71df430350d1899e403a867c2e3203543362af81d30b16218a865c26d03f54326013801b03c1431e0dc81f8a18b17541625015836e4052861c4e118ad43063298648a17f374c6f285751b5d42f61988f38a17712d421450b981c6144285bc5ff088e0b1285acb0106622b5a5dac0d9176942ce1be84ff07cd42c61f98496a15f175c18e90ad8a5600b274ac5e11d2a18e2855c0ff09263a22601c30118060bea854c3d5092213b2853c0f91e45429607181af051e428e25c82e11915428613681f68a67162429950018bc614748008606a0ab4154303509f897e05b284ed07308f1426e25e842ca133128c1f68412a12f150484ac1cd052d423625183ed2119424e31c8dff0c113c5678a8504a12307742a1508f897e0f02846c7290825422e0818162a1131944318508781d23c4a842c1770349420e3ff8356a0e712f48395081897a0d5a83fc4b1077d41f61749064a0f700dc0638088a0f312f47144bb1806e031c5d850778ba210b283ac4bb20e70fc42165071897e10b2045c231011541be3c0860aa0db0b84826506b8d1a1c941f25069843237d2764cec90029419e7d7853aa0cb1e64375506387e22102830c5ed1cad06a609481730351417e73e82988e2f02ac38b4f9789463e5a82ec4bb17e5416e7df86eaa0b31dec394841aa0af17c423686571cad415632f8778a0a7147c2c185349977148c2a04cb5997632d2828ce7b0539413e24883b902c541362ed8630a097178431c504981360f0a73fc2e91cfd3b160bc8ec4a08f075414b50459f7e182a5d8c0891762041a821c4a70a05410632a8fcea07f128477e503d820a106a81dcb73052d) (ReplayFast.packedGroup 6 0x4c724d1d32d1fca1dec39490991f52268a999c2e905b132de6c8902d196d4cc6029810ca65f0bd44d0532d9f522682995ca3f098a2922994c0f501ee175a993c0b3017a06ba636c4bf18d94c4e9898d91041232da992ce8902c54c8e2598494a64328144e0856113fd4c7e14b82e9175d40de81b9136a63b289451f8a3324fe285298dc5e314b14c660f68b30991712e464553178802125a98ac2e517414c4e1039311842232ba87cd0f9209544be8978aeaa61f023c12751c391fe115c54451afa35e470a205c5e11c16102c8784399873238b2986c3bf0733304c1cc8e34a617254c230889aa6134c2422a845911114c264a2846111194c1e983845508b2234a983ca7908c223ba644c5e519114c16514845514154c0e19791b4a60317ec2ac5067a0ce0a5a97fc1d723f14bf610b838f0afd4bee16a82c4a5f3143c28c84db188d4bde28f8578a5670f5c95952f5894a30aa979c26f06054bc61768308a5df0ca480052ed89ae3ffa975c46b0a314ba6165861097ff194c5ff52e7820a3fd25accb5921314b9625c8ed0a5c717cc8bf52e19dfe023296fd0310c754b7696e84a3094a2aca96ecae909562afa96dc331065e298a325c6530972192a96cc4bd08514b5e2628502a5a74b4c79b52d5820610a2969c44d259e10a2968c4a5158d48962529224a59f040c7304535a07214d2856c5fb0bae14a629490aca59b0d041dd52cb8e4a1aea3ccc5e10f3140ee83785349913075c2c5903b07d6075c2f282970dc21b943a987850a72322430452c9a0723ce2963c44d1c51463e8c78fa48da71b4c37f52c58b16160c4cb52c3898a23f2960c451094e3e943898c690a62446a95fc6510c914af6328859b0b514aee3288646a0df1d4c83752b98ca2406a361c5e50d854ade2c1897888231044205840d239944ae2c5858312d92d668958f388e9b2d643a652b58caa4aa28d1d1a315e94ace04180c0a563040c25e92aaa55f129c2508aeaa55b04e40b352ab88d238a2704c1d1050e3822954c5f108d2395a953c4a7020a2f923a1c7430a054a9625391bea54740dc86d52a18b2224ea94fc51f0af54a760ea8f9ea537129c2508a70a533075c7cfd0391f3d4a5e06f816ca52b39c4949cea90531397e3278e5f07ba438a431c55d10c50ede1c883b6a523075c7fa528f820a3982946c19f112542f606f807092bf45c44af4e3d9c7a42f2945c16702d2012c08652899ca601540ee4e019c021822943c45d14f54a160cf888ea32b067c8ca861ca50719542bb520f87aa0e8a869d20f21a54a060cf8fc8a4ff0cac1ef844f24fb39ac84c47378e6e1cac84c527b85c6451a7ccc04f02d538160828f931f3112261c88e05091216dc26085790b1e461a93cc4b31da149de7ee8e52a4eb0154939ce9106ad49c625f8ed0a4df1c4c3ce8638a4db1c4c3ce863ea4d70fe42eb526987aa0e82933c1d1223949960828f98a4c716842d45213a426437a930c4591f29497e2608648956f067c1874aa9956e2aa292ed25d0b1a16144b6525d9562161c4aa525b82ce05ac06d809ca4b3254c2b0899495c30074015835695570cac5504aa9955612a42508aa895572aac2528ae0a11b42349094f898bb63e22909d2130b0a161c4ab5257a4ae16142c38958a4af2b1c2c68982a49b158c9265255955616145785253898a24d2922d24524694946228845508b22332927c4131d0b3a14398524d8ada29da925c5e50bc6275a924c52703b9491e028816aa1e712fc04b90f2a48b114c22b8a90a4872bd422d8a7ca4832bd422f88f2a47f1794151523d894e128c5885237a46e28aa91dc287061148e658883ed15e548de22d8a089fab26947ea8a44946f129c2518a36a46b241c46a844f11e148ce2f085e50bc627fa918c3a3245f0f541eb9186a45b02b405a81af17e93c4603d8f10a45706bc0b45229894a2562913c1071d6e0692912c78b0e6a3812911c5db2111488637284a90c39487e1a6921d86320e8290dc5e11f7126664cc85850b0e258a4ccc9990b1a2b7290cce1514dd485e22f845b11ad485690a85850b0e258290ac9970b1a2b6a909c9790b1a2af2906c3eb241940ce819863aa42312f48f6c3f123d9483e2b086eb21e21de46fe847d234d48367bc842ca41706fc0ee520983a20a5a903c6ff061d48162918542a407129c2508ae6a40308c414e51ff8632387a8c3c64f230d47f60819074a3f7178c61b51f99f461baa828d0510c1547de25484a1157947d67d78862a3e7162c8f351f18952128455c51ef88d2273a8f6c469084d47ae13685aaa3d347a425284a1159147a658884a9157d479e0eb8fa4a3cb17f429585d6a3c7018c09b51e18976025c1a783c2a3bf477c25084a91581477e56584a5162547768ee8a1d094a28da8eec4a10952286a8edcac3094a2c2a8ecc58712e9475e2268bf2a39739543a5829b239614e28eac3291c15434e2b090d3159d474e0e88986a3a3178c59951cf8bc2178c56c51cd8eae3ce2857c5fb215d46862c191a08eb302fc3ac51cb8652040c21651c987ae16b227dc2ed239213ec278830b206239ca8e4c2ed1bf245143bc84f31bfa39ca8e3cb2d09522b4a8e2c05500a210b2572cae5094a2aba8e1caeb094a2ad28e0c5850b062ab28dfc9650942259a8d6c583235946f60e882368ccb199430351bb8b3e311a705c5831c16)))) (q (q (q (ReplayFast.packedGroup 6 0x1dec30385b5239e178c70a8b48a65f25e42c88976a627133c882530b84f207da957c27d0b493a3674683aaa4a70f641b64e8d9d1a4d7c10c8a5a9d834d544974cb9a6a6266a0a2cec1009a32e40a281dd0a4e394a8fdd2af12dd38de2f48e36940b0b945024e09a486382221cd237087247ec0e883aaa3f7074492989369c13468c9a4899921ba38227bdc2e906153da67bd923a9e9b0e741dd494194ba250452f8a590b0e47ea65cccb9028a3f8c760824526153b060a285449d2312cc7484e979b86376e6ed86371bbd3a4620081411be638fe934849a9be712cc99184970742050471f4cb9828a14947294795852e1e5471b413f827e125a21cd1f91f5110762b1894c828b051465d841d0cb23d3412285b0883b051465d804f00fa176c65c8225083a10e40278e9106ae024465c8225028a32ec0e685db03ba009c0de81b91be60a3c2d685b10b1e187c760804f0652404c03e85fb215e0fac22183f91d2e3da4957923526cd4abe5198b0524b7086498f4f69a4862c248d193649d2f3da44d18e9725f60b3498949a38bc231bc3bc8dfd0c760b8c164933913453da692192af05aa4c4a748ccb9044a051465d804f1d2132e60a28cbb009e01f42ed841d265e32e421cc4bd069a0cfc7b480af0166037499585b1004e06f430f8629243e10e4744925b084242ba65cc41d265e051465d804f0bb607740158357012237cc1478cb89be732ec0dc85230b3e4c0265cc04f03ba06e40e68329202616b42d8858f0c3e4dcc1f5844107f24dd49a1907d263632e46f95343a63a178430485010ef61de43948dfd26864d1c31d537592e2490c8d1924ea6e7013c0ee81bd004e01f4857532f828a32ec027807d03b24cbc19f932aa65f026c0278b8c883b051465d804f00fa176c23c834d083a4cbc7b480dd0b62187c0ee8027037a42ba997c479083a0cfc0a28cbb009e091499785aca6e317f484985d6935b0ba44d6532f997609142d8861f0b3e148c0ec85db202601f42fd802d0bae0b5414981f51c013d362d88f651e99268e2f086090a021dec3bc84c10e5237f499b863b13464cbc84c856d14154ce62f086090ef237f499c536f85d22e829b4ca7d154a2a8454984a70b0e46a4553502d83a2399274bd369246d268e74b89a2996f32dc651902d1ad94db61748f629c134d4c56f8a5f1c122c929b5c3f326454cd60e893348427074410953698bc21bac3bd8e7b05d244b414b82270cc94d9e91e936588261cc43729208a6c30ba451952afa3464abc5a6936116114abe30593650ef5468e95791a2a6cb1ca420987130b0e2c1a9b1c0b1015e0c029b0c5871eed4d7e375935d8ef639ec904535384322d320a2c04f028a4d4c06e809d051e0cf405f836ca6ab15b49aa535b85d219929acc5ff22254d5e4a893558aca264a92cd25913354d4e0a285ad009e4cfc04e833d261740842d64e959d2a1402950d2331855424e1489092a0fb25444c2844f12dd3a5683e8e949d674c2c4cd43aba6920eac74a907d132e16444c94e95a54224f21d5ce95132e25844c98639130a485429085e707563aca9a4c987133626544cc934123f54d1e1748936a6874a94262841312c94cfe05880b30b494cde1fc9322a63b4c2491a531b930a13144bd4cb7a67e32da849c293005905160a2824503b2424a6c9c5a50b5932e665c8d93042232ca65cc207041232e2849c2d5202616b4700908184f607da700d313266d378e74380149bb33764464845f14e5376622c845111991e862f08e008c7318e431f85e705d2295a280c5e121250eae3d087491bfa12a428083ab0f15289e513931b14bd36162da8412828b026c027807d028a3b0418c84bd243e387c1ea83f3092e05040168d698a4e15020a2c2e12026176c0a28c8b13e30b544d74439897a0fcc24d814d0ffd05169a4828b268e0cfc027809b2102404c03e83f126861134212843905aa15042e985c50a4e07dc9a8836d087e02f499382c5060205144f88d850c6e4c724f8cda1040636020a2d323028a27c46f18dd909f235a29a1c5412643149c9954439a68e0fc49a4828b067e013c04d9081202601f42268425087610e416a85410ba6149c0fb82c505fa4d446c28145263a0ba49a1531d9afa080c6cb52458bc218243bc8dfd1cfd15be0cf84a92489051601681010282477c9908145263a48cc615856f0ac62d226c2cda5040636129a8cda3198208046c15349809e026c84085ac935b0bd44d6528788ba24724f8c9f126920512922c3df0a0948d69229235250e2bca9a7ca470b222912513ca5f144e292c52e84a9269b1614615534b83260c029a4cb3715960e445895347809e026c9a2c3570a4a15029a1c2f5135616444d44e8da686296c5248a57144a469c25485851d194d0e375877b0d320b7a9a0c4a709522ad299fc20b03fe32ba840c2e10bb64cfc12585a70a82172c29290810c614cfe13b81c98392088a99ec5ff07fa0a4c2eb533b94b2159450b533985d218ea99bccc11b7208146d1532b897a37dc016810908513ea65548fa914913a16742931d954e15945a54e85a49a3a1484c8563163d416630490592499490e995931d24854cd688e8adea65b026c7e15237a46e2854519844f149148de91b845508a22832995caa71612113c59c531d88aa11445494fe594be285c22a8a349d2f0ba474b4fa9a656) (ReplayFast.packedGroup 6 0x21dc90a898512a2265c4b0876f07be0e445dc4407845e4e140a284070c730d341e14407845e4e1420386390a9a1e7c5b183f3085a040c9498d8a8c73101c637877b1cf618e2203c22f270a101c2a6879f16c60fcc1748d8b0dfe1a643ac849b02720b6a5b1d21523d221de5b18d8a880f08bc1a9833f06524e1443b84071f220fcc24d8141005a149c637877b1cf6425a203cc6f0f0a1c0c3bd86991cf6101c68482e91b6b0c2414b8d2b844e0b62684c41d1d2a0ba43d0932f098a48a49b3440798de1e0438891dd080e437c4a0c58d0b0e288a203c41d080d21de1178759a43e0f5c3ac463f8b1e130431f479f927e2924512875183a20a5c2c692208db3085c16c4407926224bc49b83df0706018c44343ab8bf6444a18dc18926c606ba117c3ab045e2d344cd8b091672161c2538fa6845f0c6c1d581450bb608bc7f18cbb06520d440e68c19251207748fd8023080e250436c4407930a24fc1748f0b094e439c68b86de845f0c6c1d59385028a15341178545078207341c78406845f074419e83510652176c8fd86d9080e34241c78877045e129c29e81dd26ca008c1f5932309820a1c81a8d0b1f4a161c500454da6ae1532203d1fb080e0ba47b4454d927e264c4cb82e90bce14842c8863b0f3a1e7c3d18e7b0ea21c0c14b916d0a9908be8fd8d0910ee129c11782969a13296c5248587052e129c71d422f8dca39ec30e86ff045e0b8c91d4877a4b62cd2117d31f05d208bc684440794b6295c2c385e70a42164420346d9a3f648f49b283ed268e28fa18dc3ab242a35d430e86d90636297c4cd8cb9050e46f218dc3ab242a35d43938e55063618e684a854486370c6c69583ab242a35d4389879d27124e140a292750a8214941ab80531b6a4c8c26086390b1e21da6ddc62902d921de90a8d750e261d147d28c8326e621dc0b64db5a42a35d438986ff1c123ea49ab8d8b85d248ea6bacd7515e612a45594d75894e12ac5644d2b9fde387c9c592692702362a68bc1392115345605680b524552b2e9a08af509562b2a4d1c08324710eae1d59385028a268c9c48d17077d289e2b689529347268c51383ab13460514305877b1cf6345423c8d2a93470eac2ed8d751fc632ec291938906a2306494481dd004606e468b93010b1e1e841718015065217ec85784431345345e65d93891fc60d440ee8023251230642ed8d17128318644a04d8b86364c8c8e4938a9aeb0eac6ba84c10a02163c2d64d759aea4cdc9c28d751ff23f2c7f78d8b190a07346d5cfa318dd362e7f78e97087135d62f083ab270a051468b83bf1ae935e631485aa9a5736ec69582310452362c9be8db49aeb0eac9c281450b622aa43148e091aea02ec05e8d929aeb35d42a28e531832149c744924703b935d61948e4f1f5a416220ed3550839345e7f791c90749342e30c938c8457342c6d58d17045635e268ac9710532041444d4d0b9a16089c1188d149a17342c1148d74a3a30ba416d509f9266129c49b4e97817e02f418083d724d211e416a8e968a0b129c2824f79a3a60a5a760c4a709522862746c0ad016e0a3a21cc3a10a4a3ad21d5d381270a05142ed83ab08723f8c65d833d06a2306494481dd00463a341df443987564e140a28439077d305e0a08c1688733de421c86090c16178c2b68aa088734e047f783a5270610e41d5827f270a05143bd87851cf61c0c187819b212a3b027bcd3811fde0e949c18439075609fc9c2814518de1e14381830f03363b040e68c6f0ef639ec641909f02060a727a7c2d505813b060418c850282320c0b4443987564e140a28439077e32ec7f1835103ba008c9448c19067a4e042ed8e8d874a30c44a0c3f9215d10e621c8a4b267628d4253894088733b2c21c870181c606ba21cd3830756320c637877b1cf605147bc909e87574e04765827f270a05149c4938b270610e418d8c830756066c7468999061e1c04381877d0c3a18249a091d09d1b3d3c63743ab82d205b407981031d124c8c26092450756289e92c856d26d10eae1d581d120a110e69c4938327024e2c9c28145144e31bc3c187490636320c9c7819b08724c8c24d84c102721404746934f2086493221cca2718de1dec73d843924123b029c7ca2718de1dec73d8f7902d94e3684984989ff3050498b449987f23fe20c1c18309314e2e7f783a0a70302fc9c0537b84320b6287bd24324264dec87b53899fc649d465d50ef809201ba704ce0921de10e29c2d385271143be17490eea713189c2d853878ac62a32765c0bb1d954e1625f84bd0c4e4e142d4938324ea3f8a9c2c627197616a49c1d33f178d4e06059828ea6ff3fbc1d24bad80762eb29bec1bb04414a262e981bd25114de60c78e889833009c60c531b80aa394a93fc16902da01fc75f80f31e52014c00a9239863200b2909d251249943de92b90f0a1df484c92b90ef166a43dc4c25213a42649fc98d9378a1ef48e45648b311622086487b537b88a249748785213a0ca131490953799ec62c829bbcf1326eb00342c950f7872243da98dd21524fe131477e85e71ec62d1a93fc96112f625bc98d927ea6e707444c25367a4ae437a793cf270df9086e2ba821a9d7f00ac01386191d123afc05e935f986200529a9c325073d4d2672985d10a4a4544216534792f6496c590527fa4fe254236fc6df052d4d0e8d7912f0e26)) (q (ReplayFast.packedGroup 6 0xb845b1873703b2021c91681db097a4d225b1c087097a08bc17081450bb60cfc5b18cb99916186493f8ed71c3e00525b1cb63045e0b84043922d028a12f419f8bb906a600b4084816b01f20b5465c80bf0516093c31a85ac997345040fb82be96c708bc1708087245a0b34117814505c22ee487789af1972093c5b18252997312f42ed822f05c20cfc1a98145177200b4084816b02da061414590a49773149c0ec85408eb33d545558558810f08bc1708145010e32ec29181d90eb2093c5558f5526012aae2cf82228eb3021c55584bf197608bc17081450bb60a2c4cf82d50f3e26bc3ac80bd21492aae11780871976076c5c68fe2810f08bc17081450bb60b5404384bf1556076c3cf806f135e322c0ec82e1264e2ee43acc1d903b612fc2ed828b214a062c996904913460cf47fc83a4810f0b5411782e1028a176c3ac8aab03b607643cf806f135e322c3189327010e2ee6127822310ef02c48804439830a3a22043c22f05c2176c0ed806f135e322c1128145047a3dc42d38439010d1e7e0b6816901e63c82043c479010e48d49839213217d1d6616a822f05c2051431384b3097211e45dc81cd03b60764037879f04fe3dc465c923510ee17843ac921326b532e66cf8cbf04123772043cdad1ba2367c6908cbf1bbe097c0db8575010d2ff61498e8894bf01fc0b14a05940a297a5dcc2e115552d8e7a0822304ee16b2555cd69080d21de92186dd0ef6182430591cf0bc63a14555924c8f3f093c87282228eb348dc6d5473784a2094c2a1828b0a4e088a2bec5ff17f9101e12882530516088a1c1c7371fc108be1c18fe3045e32ec02a85db1832077494480230afa2ee2117c3831fc632ec291822f270a05142ed8055039a113493a81dd0372101c91b92430f3e1d62203c659080e14642d88f650c4606ac852479fa46e490c98085e10b1e19e61749121052d101e32c8c8b0c324c34287438387061964117844d270a2d8c3cf840715be266c2c68678880f176c1c18659045e11349c28877080e1e7e1c18659045e11349c2879f16c73f1c56cc5190a1e06b40d58e308f3f08bc3cf85db07064e142268b6315b2055c7144ad9845e4e142268e3907051e7e3cf83830cb208bc9c28fe522fa30244cc844d235e1c4c37f8ad90982144c0cd830f050e4c2256cd12f2686493422a83ed24322a923cfc5db07061964117844d270a05143cf8e231c5a146419e9091035630c47b290a50b611e7e2ed822f089a0e0c3cf8b630cb22b625f9c219046d2d8e645857d0b9a210243bc6191916133c5b1893a8f3f0e0c32c88770f3d2d8e0a585129277133c62b479f845e1e7c39493088f3f4c1449d89410a9a3e9a3a8ce552411153625184a514310e0e11783830a9a2ce49438aa687070e0c117844d270a1d440a29385045e0e0c3cf8759246d1e7e2268b630ea30d345f94383845e0e0c75987510a9b485c5498b331ef215b42f18e7c870708bc2269385028a0e0c2a6886b246e2d8c3acc72920f915363ac879f0e5215323acc383045e4e140a28b631f220fcc19f83530eb2126c09c8cb9089a4c8265cc2d50c32176c2a081cd251207740dc84991ea63f5422d845f11652d8e91b92130dd61dec3c286990e0634221c1c22f089a4e145b18bf307052d8e5b1862915b12d8e1179385028a0e0c1a9833f089a32e403f932116c532e60b4932706d92d8e2a08c191d1202ec05e8ecb1b2515f687789f0870748dc55490f716c61532117d385028a08bc32c83831f8e38b47b29091188e4c4c6094383870632ec7f180550a46176c1179385028a49d460c81dd2512008c0dc857d0c462ee61f890ae8afb322c2e18bdf24fe46ec2ac43838bb608bc32c9385028a0e0c7118e2d067a42446098c311916133c2be4ad992c6320a2bed10502963d821c1c22f0706266432c917d0cf230242be4963a70616c233cca5f133632e414381d10cf248222bec57d15b23e9c252896295b32b6453785612669258e58f8a890ac2499a2bec963132a25f42f192f4880f101c2a64383845e19648be83830a9a3024203441d84324824802857a880f1ca452d8a57144a28fc10c8591072212942be4383845e19648be8407028a0e0c63787850e061dec34c841d1d2a13049b58d09127724bc49d8935127a24c42c290d2880f08bc32c840710ef45f4604472985d21c42203c729028a21dc2038bb890ef0e0c43b4d179e7a0c2243bc5e10c121e14381877b0d3210746848933125e0cac49847298e521534203d2dd242a21dc2034a278e06362a394c22f028a1ca41c1841c8e5319648be8c090706178430487850e061dec3948699144e342682d8f7b1a2e47425dcc96f12c20cac4a84a279266426449a471183a23da2203ca33144a07442c684ab1f490e0e9ae8c6e845f101c1179385028a0e0c1e18999144e1c444cd4a279332289c5dc83f3085a394c2a2810b2491289e4b18a27130e12a486e4383880e08bc9c28329069a0e0c4cc8d090e232ce456f81d10e2134261a6899906a60cfc2ed8bb90c323e441f987590936050401685270a8207340df85df1f4618225dcd1df1f4d1d4659c875115bd1c462548fa48707266c4b18a27130e254c30583df0f021c441c180631135101e11785db080e3f8c65d8329069a0d4c0e68c19251207740118bb90c320fcc8574bb99b5648543cf934723d2) (ReplayFast.packedGroup 6 0x8ce126876d0466297c42c539780fa01fc9cac16319f73e4401080190219297e7c880b5015a008400c81af021a21a603e8a5e84671db4126886909421f0403e807f272a058c9c781030fbe201c0cf9295046633ea9cac24d016a02b40d75023868e43626d8c08300fa0d0c1de41838c3202e405a808300fe060a3b6c24d015a006405a81af00fa01fc0b180211b621db4234810c9b63189c3148d14849b415c811824d0fbe3f1c41b887f04324e5442c839125da201c05b80b501060204441830105d236c29cac07f127509367e38837204621fc03f92ed1276220c403858510b21294174824ca04702e401280190046008481186591d2e4e4e25c935a99f701f4040807f19f60b5c683424d80fa020470d8fa504fe07341264d31824634c29c8c2cb208135ae1048211041e35aa36ac58717e63eac36a538f85c22fd29c6c6551d2d4e2666e853119d1328632885a8993f328464f5385816e02e42d25373986a0d729b4c02b00520a5283bc4bb069a41dc70753678b064a727f9cff31fd94b4630d8f698ad23da234ec6170d3947de8fb92d1161d2da62708b68a5bf0ba496f8f7aa6cb0e3c81a534986f20dfc9a48c70a6b711ac5ff4f018bca3c029abc1d503a225fa5b0c5d905aa2d829aac5e31e014c1698285d905aa317a9a7cf4522c914d62c58534a693015433f53479dfe41ea9a2c17f210d4d0e28e8f8aa683038c129533b81a23f528dac58323694cde625879a98931794624533589d2407a997ca8b21da29d233fc5db0bba19fa991caef08be23b2990c1d7121d4c4e228845912054c366b985a8a60b4c14986855f0ad215ac9898367263f17640828914a627176408288d4a61b4c142ed85d9261a115c22a890ea61b4c142ed85d9261a0414487530da60a176c22c88cf260a11642b185db06ce242a982c5db0bb217749868afb0ac615b4982530d8bb217742af85690ad62c041b38a7aa60b176c2ee8a7506ce2bda97bc44b08ce408216fc21905bd4bd60ea91f8a2df487c86585aaa1d30b946fa8309042e45ba731c5dd05c2398a192c325091e0e927e8c58f1fa114d60eb85349ca339448744b89803a2e22943d2871c513da60ea85349c7712ec1a684269b2b38ec0164d7387ba3da265ac5f709d61922655cd73196a32aa6b9cd73040a08046bd4d739ae6082c6ca460d8c1a0b520d3c4f9034d4b362ee8619095e18c2913c0e902e6489a8e9c4bd23a5364e0218d92a53f4d7c18c80148e9b128c1f6851f066214cc1c8874ca52731d425a8465250f014c213527b85ea0b6207bc0f301ee125a6a5c07900ee352a52cca5905ea26a213bc277044535de6bb8d831b7207fc6d14d779aee08341018d909aef35dc1038d6ca4f30cb429944738cae11cc72b525f83aa07444935259808e482a923c03300c940761ea84912039490e0178064a40f0154016833f240d33f603c807719f948f63878680a473011c72981e0973b195c28c427381aa2e720e0c1c104e607d2752c0f11d4a047a91bc045021948ae5938af708a22cf2914d1fb0936125c2a19223863249a2153c05900b60a9a910c89b169e225290fc27b03f5486625790c28a6b3c042d98534a42f0f1c1f1520780aa078a900d20112c2158c2b6895d06ce250a900d2b52506250c2b2856b12ba4e244ad51fb8ba2125c24d832724d1477630c927891230f541cf488da3ba2244228888ca3bf25bc4c284531131477622f845912cd474e6fb8426a39301544d151bd89c24cda830d061089a1c4c7e486ff098249ec18547958bd21e528ddd169168245f62c48adaa2db070c0fc512f8302421a890c4f702ee045a889c40f066542c625790b0a2170b8c92f51018ce60192733ce67053140c686d90311ef543de17282da861f035c18750e5810e0d62871c5d30b8a0b12869ce7b0cbe1c4c24f920ca15f0b941515091a0ee150a847c3471fc542360e38222a117155484050598136423a81ac58325ed402e2c1929ea00b12ec9664ff98c2e488a7f7c6550b613fb62c18fec976b065c5da408b8192022a7d1c64f1f4524ee256893a9fcb12cc7fc486b895e21aa7f0ce47002931363288c4c9dd701647754e6d82e239b23c3c0770f0d3f561ba803500c93b1603b8ec4846708cc7ea4235a2160a62119c233046a481a7eac7130e4e1bfc72a9201061d3f2e32984d70a293eb625287269f5312d48054ed98ca612b476c4fa38bda191413e90e29ef301140364f6f89ba1452624cc490c0d312e2d08c4a892b0e6c24a44db89b6407a7b4c2711e753b6626885149d674a4c7bd4e979ede16a268ac07f00fa345274ac07d01060f02742c07f0106126a73ec11b24a6112a727c11b058938ee84993589c130ba436f4dd18b3e16b26c9c0d901393486292833f1ca515362a68a1b095628a265fc4a3095620a265cd3450a8931a62518c68991728442c88a1296c702dc01647b58f6a116c22f87ae8f6b1ed423088148e6f3b4c00a46398ba6171416145138982144a117c77b211a49720a2c1970601021e0a28087097a18e404387371fc60cfc25e822f05c205142ed8cb9045e1cdc65d81d9010e3f8c1a9833f097a0b840a2922d16c610949954b6385c205ac0b68185035e0a342d68aab049d0fde1f983f71d111cde11782e1028a176c5b1873703b60b5465f8c8b00de26ba684cc6b03123b6265fc22f028a))) (q (q (ReplayFast.packedGroup 6 0x38cc6468bfb01de01dc0b780bb05cd38ce646826304ba33846718f41041e33720d4c0e104da07dc0348cd717e2336c7198cf3008e01249c4920519ca0ab46738bf101c209b4038838919da336c67981e319de13fc094855506ca24043db8cf5018214441e5819103523362341c0e30d052fc65d38cf301be3394089807119ba0e241068ce320520acc5f84ba799be33cc60a8ba719c53ae6191836c8d8305fc02c82a1001e3bcc32e8f1b002207ba007c00d001e1b0272dc1ef1d761e22719c17302ea335c15d8ce6993733cc05980af016202b47068c8d1a66326a706c20f19e537d675c8f7e9bb333947728cdc9ab31c7c38d8eed26ed34ce07080c099f705d412d8592997f01e41308ef2995b33941588cde99570c747814c9b841a338a64cc189214931fe06b83e698e30ac467246cf84c61b3a62fc3d5064931661568ce498ab0e1c3e34c15840e33ca608c1e319e530062488e4697f70f2c6764bed8e821c8a5d9ccf3174f080c0358cdc97470b84047816c91d348d46ec925108c2116c4744b9f91262e6e2c688dc911716244454b9787e24bda5cac45908be2bb252cc2e914a127fe52c82e513fd2e464fc82e514a52e2e17482f5134d2db61748a58887b10f421985d696cf110422281c2940b21d417288c490eb21d445849ad935a28125a9c4e3027d223627a803107922f523f3c88d23bd1dce8498e0c8c5b04742dfc5ff089504fe259813e8aeb194465a44c3897e0eea175c2eb1a660ebc67642eb876a0ea467541a981aa016409484ff06f60f9c38f871b0e423bb42c986b916a60bac0d4435d86ba2d842ec82d50aea130c31585db0bba2fdc5d9806b181a16fc62d87e707262d9c3b98c5f18b20f0c29883b5155a041446e45bf98fe15d663885dd246d130e1ae8b6118e2177491b819b06ba18ac316828d18022db21aec35d0bb20b5464d435d8b7e130c1ae8b66873f0f5c1d0435d8aea130c5c3823d1822176c7c3839f18e20a34145822506ba2e2c1da87738bb21dca5c5c0d10bb21774770876b0d020b547908b8a86bb03442ed85d90bba01541ae83a71dc21dac34082d526622e2e64c872502460f8c5e183c50d052e0e0628ee096cf176416a8b908ee70b5462a45758bb20b5462c44c3848a2d9c60a4397875235ac2ba871d09860e5a1cfc28b073e03340628bed1eb22e0a1cfc5bf073e31c41128b97170e1dcc5fd8cfb17291dce2ec8cab0bb601540f081b918e232fc1128773171608245d1439f873e2e5e1228b878bb244e21cfccad006a0ca4638862b0c5a0f0c6ac8b9b170e0dd411e8cbf1822019433a87250eea2e7c5d383dd1ad62e5c1cf849102d135ae1d49216974f2e9c1e5926907c60ea45cb4d5998e208942df85d9227233ee3b98cbf8bba04b47908c98995b1764655c2d517ed327e31b8a6e98e331c42ec82d50bb643246068c9b841e317a64cc5d905aa2eca5eac0d117a931fe9828bb298e30a3400d8b6c96eb1ae48424b6d80d22d825b3c5d9041e44e233fcf5f07c516fe33f8b7518fe2d9c1b7862d0c4a16a45b68c712692326c2df825098e70b54706467f98fe0dbc316828b18e619fc64d801d00aa088c1284c7f96ce32641bc8c7e99332d9c5ba8b6c982300ac00f8c1096eb0dbc3dc4b6786de2d9c1b983750f722dd25b3c36f1932404c64d8c7306fe2d9a64dc04f0cfd32661b7862b0bb618b42ee828b19360d5464c83bf04a20c641ad801d044516fe2df85bb062e19fc810801d0eb1326e1b78c7306fe1ee45b34c998c56176c2ee835500aa0efc63bc31906b5297e9a88a5f0412080c6514a5f9ada083c657487585d22272436d28903bd21a66ac82091931218610782031935121e1f68c77090d2106082858b25212056276818301811f4665587d11ad6327a3edc1f705911f46655820d041e080c65647c981c21f1e024806c8f73038403847a78b0a489211ac5830b161f6a119cdf91cb637d20f1c7c7010601f4010801900fe078c24f8233272e058c0869005046a205a119c1e30f8e01f403f82330eda4e54407476d894a12844058fc7102908ce0f187c70466180401280210032159c434810d19f608ac40b83f108ca3ea4872884084573f1c41588610942213a0f1c86d0f8e01f403f8163271e040c0f187a71cc2162c3b6882b0f71078e119886d0f8e078c03e807f02c6040c9c784bd089a020c22f8e390f6a1f448028fc083c71f1c03e807f02c621b40f1882b0f8e040c9c78a5e83c721b43e3823300fa01fc0b184bd271e040c0f1827f0f9208aa11ac4711c7108ae3dc87fd046a067c90d88611f5221d20f1c0190046078c081807d010232fc3ea822b1cc2109474a876c997f040c11987c98ace1f242c58e608f93020c3e4900514bf1db4730486d8f8e01f4010801900fe04340b1482b89760d3474a482589721a723e3c0b5015a1f1c0d74817902e20ac2508828902f1294254884a8feb01f40408bbc8fdb11c485d47c78f8e08cc3f6856d046615a440b47ed8f8e0d9c43682328f8f3f1c25c85db104a1a74170876d02ae3e040cd8cbf0dfe297c3f693990fea200c3e3839104323e948c98e32a7333eec18547ed8eda1fb47dd8b56997f3f1c25c85db104a1a74170876d02ae3e043898a5f98ea0932412c5db016a02e405b802506024d7c85285bc8edb3e6c7db9200849b32fc41d84a51049) (ReplayFast.packedGroup 6 0x33c40cc854717a503e607f80b116fa2dec2219018800f03fc0078199191a2df45bd80e519be04442fd800719de10d40e18f4901ca32b2003c0ff0332323400780e519be04442fd866d01c6336c67680c3015a001c5be8b7b06fa04cc07c8fd519ba33a474c81b9057232aa072c1990479003e671800f01fe06640038ce50d12039207fc0ff03df066471940ff99c603fc67941a983823a6412840fd81fa336a07fc1e30332323400380ff16fa2dec0f78209041e06a466f8cdd19ca302c74c81b905663b941558cab19d20de46748ce719ea0f641e9836519e219341de82eb193d07f60e181f683df078c07f827107b603020d4c199191a08241078cdf1ee233720ccccf3033233d46088ce30352083466e41a983fa33cc0cc8cf51822338c0f780b11d3a06a20feccf3033233d46088ce30aaa06a20f7c19919ea0f6c67981e301fe03040cc8cf51822338c679827b0353081c66f419997e2163c64185a90c4e05b208ac0ff07b2133413690030223432c0718cdb19da03f6672829f05620ab466b8df519cd03e6019826319b6082c0718ce2801f305466f400781fa337c07c8cd7000e0a84673800f191a044414f80ff05f50446137820519c503f60078c8d000e0a7c0138f490999003e0078367003601ba007cced01fa03e466b8021022a003c0b9817f19b6339c7a58e3319c5003e07e811119e210dc07c8115191a3cd40d48cd70332039c0078f1119d60c941734115805203f40888cf1086e33bc1b6836f01f2335c0738bf1070e0b1c66d8ce902e613fc78986a30e4a0fa2088c1a9005203f41b6836f01f2335c02c819903020f240078c8d17e20b1c66d8d590ee9003e01480fd06da0dbc07c8cd70332039c0078f131d8639040019100801f00a407e836d000e0a7c07c8111001e337a088c02703f103f6003829f01f2335c0cc80e70036009c05f80b3078a0f641e981fd19e233ac6768cdf030201ec0d482a119ce3394761800f00da3ccc646812719b5003e66b82c70479001e07c8cd70332039c00383c507b20f4c6788ceb19da060403d81a90cb9001e67680290df60db42a380f919ae06640d4800f19e210dc67780fd191a084408a8f3506fa338c3508e41022219843398cdf00ca001c0f740fd97e22e9c0948cda801f06a401486fb06da151c1fe80f919ae06640738b7d16f606041e4865d00ee003c66c8cdf01fa155a37dc6fb191a1cfc66f8111099b0844671432581f2009c1e583c919ea33c478f829318020c940804111804e044413684cc8e7f08f437dc6fb0d461c941b78bf1070e0e2466d8ced19d233bc27f83e987d2383237dc0f919ae1bec0c0817319e2336c5f88c8d022b03e466b80e7086e3cd408a46fb81f2335c0738118858f2fc41c486fb19b5044607c8cd700b20664073811104de09ac6738ce102fe01e41638ee11de5044607c8cd70332039c01080ff018234cc06180e319da323466d812702e604447758e41000619cc5b344cd97f633d42aa81f681f303e42668ce304da337c5d9823c899b38cc07c80b1003601a2241c4830e7e13325e5cf1b19bd03e607c8ce71936337c60a8ce31796339207cc0f919b2009c6ec4f1b99e603fc103820919c634cc6464dd985ae3762781c3a5074212c424b4ee1835233b26ecc22319c1326e6388c9a8aaf15442ab85d69937009c0fa41999dc2095401381f51dc2326c67a82690331326e1ed8ee104aa008401380ff0182088c670826119ce326c6ec4ee199be097c67082551d77009c1114eab8e4a31fa5e9cc8d06fa13d47198ce319e606a45e9924719ba08247b88cde97a70f240d48bd29c673234108c21119e537d60bf81271c6637d4750c1a916cf2d9c0324e3382fe01640d48003000a00cc0888cdd1dda3dc42aa8cf5079609a477944c987c20e9c2648e4887d30dbc27f81a907d20e9c8b04e0d835233ac17583c707c130461ed80ff04e2304469944c988f61322131c0cd0266019210dc26304352e9e6798ba7063e0c5c6748ced077a0bac1b988c6974f0f645f88cdb24a610dc2238cef19ae2e9c66f855519ea33cc0f18e0d19da0f2c7194e0d81fe095412e8e0c9c6705cc02c81a909fe0dec6ac83e69c1b34cc6714ba799e6080c1038cdd133e338a5b3c37f19e51b0613286c08df704a467740ff81fe132e66f8ba7047b08f464641a981a203540d442e799be08f61048cf28353336c5f88c8c8333316467340ff81fe335c05780bb03323234034801d18e207d20ccc0ff19ae02ec672868d05623a8207fc1a90332323407f82e719ea1a340dc908a835302bc05d81f5003a06e4034868d191906660cc80af03e2043c67981a919c608345b78cdc833302bc05d84cb03ed03fe6798c8d0176083c1088cdd19ca338c75082b1055a335c67380ff19b6061472c8cd9047a0662346ce0d19b90b9e679868d19b6061c1738f348d1b04cc67782e78412337c173843f19ad0b9e0938cdb00b20b9c0688cec85cf06246738269031633c431b83d1030a336403b816f0d1a1bec2cc85471eea066616b8ce081ff323407f8cf5041e0b9c66e40ff991a03fc1088ce281ff3234066819919b2064467883d11c6605bc05d80b500ae2df45bd820f19ba33940dc8ea11ee20a7c15982ab0aa2175c07f8cab19d23aac7b993750cd90b9e05d85551d3906660cd810f027206645be8b7b16ce)) (q (ReplayFast.packedGroup 6 0x11c425a842e9b2b37dc216457d8afa3652814c387037242140dc902887ff18642eb840107fe00b2842c04703c2148c91c502ba5c21c72814d0a1210216b2813c3cb07cd407e2c48c3c9a6334c465e4e2b9c564c0280cc08121ad2f162ee8bc49bff37e46ff9136a02311542288948a00b191c6b98648a003058c813818c9e2f3c5c5dc8fdc9fab06441ea8e8b005230c27e0c5c90ba615627dfcfbf15a216344c64fbf8b1616244b04f9fa58a26342c38b409f2707547c0d0470abe47d27bfc6291976090c2d84f73898238527afc1390a7d3d7672b844d1a893d4e23482509cdf0b9473790f69ea311748f14dfb9f7e37ea5f7c5f7062e2fbc1b64f4d831232d27a4c56723693d0e2f185630c0d3d061748f1e8a071d1437f819f1ce2442c281453f8a7e0c2a79fd2bd14ed0aae1eb82aa9e6b0b9414c86db0dca39ec37387850dfe3d0a799c18910a13c9626c862c97030c041378b809e3f0c2c7a886ea9e2f3c5c7294f1b8ad215b45074f1798ca076c2a24f11977249da76dcedb0d6d1dce05b90930ee53bae03b8485079a0bfa76dceed16c91dce2ff8edb0ee519761e7865c8a27066c2894d459f263e5a69fc1d5145932462e98bfa840b351469f820519213b86467858311a53ade5178591146132ae6558c6e9d63133c67a4ea399da2932132c4e1243217dc324818f10a1098613282611b1d3a8616a8bfa9ccf399c73f4b91839a3d4a5c5cb8b17213a662e485c10b9e17548464bef89d22fba3acc5d30b92173c2ea81c70eb10ad62e985c90ab20ad43234d7182e235c266bc58919ad33b60cf8cec8e8700d43a14e9182e63dfa243c4a3090d2fce2c38bf29ceb15a497a4e0d804e3832728c2051eb90a8627782a09c7b03149214e2f88ce38ba67ec07519f938ee1f89292831b0634758440b8b06102a244c4a50911313625c8c4c8c2719543094e338b1238f2706c01b1d21381e311927e9beb161c94c4dd98b063e7a11cc58b047136ee2588f4c8933186424c4da9896e4baa6d3c4ef2549363632892629b130a448f24321862e0c842164d8580a239d26b8c0c703491e3e114878e9adf013c18c83b906b1358e0c78f0e9abf171c8624d598216042429443bb86860eea67ac659233933ce13c81fa99e312a419884511ca133be2ad8a9c99db3dec7a88ba699d71384631c4af22c2318a674c4e11fd1339e1a68d211ca61744293909b18ce4542672c1f71ee235a2671c1bb04ed3386272901e99bf12f486c4cdd85c23b421afc2e106bd336e0f881ca99b3040c9564cd789564692659cbdb03124cda658c5f70c9532b632c91aa869f17741a74cab9ea23dea654c659096e1452652c34d1fc5327e800832922ca1dec86987789937160c2c5893c991b4c342d84c718976109a62cc6191add30de0cf8eb2982b12e428c4c1187964422605c15f07852fee16182c504f207f25f8cd611a6a049c65743258a3a0c925f4c3f11c52109c029831706b12f9e0ea8fa497a7419427884f320212f2e01d8333247a02225d9c1d70db92df617490df18de1e643c284f316f92e9e22f8c6e96fb1c0c7bd4b7b894e4a3a5b5c64307ba4aba5b3c17303492d462e98293052249da586c58326052af61a18544940b156c9aa4875804e00ac5708c8506b521a66c2860890c30f0c25883a5077921465b5864890270b9417a8a168e870ddc39fd1211e2e098a37dc12f04e63adc5bc46b1879a3c92357c65516a11a362c4858516851a262b48a9a8cc34d7c2eb464d8bee4aea266c4c50e85132e55f858d12f50ace0ea82b3053910d62288c3687d3011c03743958cb2381a1a7c65910a108262c485831579080e1a7820310d2082427c8ca4841335c41048ca8840721841078203196613e4658434f869e357c6c684f91b110d3e1a783650402358c27c8da886cb327427c8cd2869f40ac6d34325866214ca175c34f20e10b9e15082e70bc64af458642a185ce0a843cd416785c2059a173c2a10bc244c458942b39f5e14da150c2a10bc2163c2f18b1f16460acc65d8fe300aa073429185db10be17944f385b306ce2a242b682970dc21d841b4909305ce00b40ec897d0b0e08642bd42e7a6b201bc34f42c79b8e36bc16b8d508567178458d82b18b0615a494e42a18b360a82155c31907490a862f18b0d0bc6135c42985df0c9509ee989932284a30fc471d423d8b8a321a108c21924f508368bd830883df0ca482441c18676426a0ccce8123920efa08ac5d30b8a0b02088c27d1e7d03fe1c5932a81fb21d417a8a04819f01145f440098792032c1d6848502761ac435780cf0cfa0e54004808881cb189c6dd403381aa2f9a007c3bd1c8e12c41e14007800e03fc05980b1015a2f2c6768199191a0f241e58cf119ea155408a4007800e039466f8c5903323234751868c800f066464682e703de338c0078ce70332323474c8cdd006603fc0038cd701c6336c0938ced02fe030c02b81c119c232fc3388ea0801f039466f8199191a33b400784cc81f306e4655400f81fe066464680e301f9001e07f8199191a003c0718cdb000e04cc21f8cee800f132c638800f01fe0664646800719be04442fd80f8800f03fc00780e319b6111c678817719da0f2421f8cef09fe0664646837d2172001c0618057041a08f41b389b71026084211ec9eb0c8208460f58592841b33b421f8cef088e) (q (ReplayFast.packedGroup 6 0x356c44f478785ea37f47848e7309821e1c16d49b9898a40fa409d0311cde13043c3c13921611ba606987868547099455385e9153229ec1f684a31c22147c55141e79366116444f410f8bd21c4c77e86e90f3a130415182a50c76079c087858f1c55104620888131339104617282e9138108860e3822084cb0994208880f8ca24aa2132c80f04ca23524dac51d0bc6327a4a4c6170ca2398a407c2650ca2104430b88cf101e22247b48589118e0b845e2480f919e162c8908f2f257a23423b6c56315291cae2fb8c3a84cb2ffc39584111372185c3288e6304ca28544a88b9d15220a5c0cf86e10dbe1d841718d1d20362a8c2c782b58432402a132c6170ca2398c24f880f04ca4634644845f0a3e2a3a132c6510c2e398c40783f1093e186c0eb82971e5e3eac37086e50ebe1d4c3c282651c5210b422683290c1216cc29c426587e21db432885dd0212042c4a48265237a2da415a838f0b1e40d454e494992922a0c15ac6510c2e166c15a90ac929326dc25089b4901f17dc4978949033e12844078946937310445ff872b0ca2283c5458d1f033e12845408dcf137217e4407c4e1243232cc324476d9f221db4407472b97fe194420886171cc6372c3958dcd1a3e162c4a8845f129137366e7858b125e25446e689489b9f283c54c8a8b1b9b067c87d472b9b96185c20886511cc6373c68f8dcd08be1caa6e7c617082219447318dcf0c3a1c4c372877b1bf245e44a84dcf9e6e2a626e5c617082219447318dcb10171cd4405894a9b97104425e8dcb089a4b3c7144dcda3e625426e5c4111b96185c3288e630bee373c8f98dcc9b9f47cc4974dcd99ae25226e5c651141e26e454585f919ad347e54c914d1515309610c8c249a3b285417289be89d313a40604d1b9a3e34741d683a91a3534766e583b51a39347e68f8dcf075e37326c0cd8102d5384e5ce8f0a9bdb0a5c14c81cd19e3040c6584cef865248343614cd78e26140a659c13905c614fa658cc4123120d7a541ca8d09422a0a5bfc2e116fd31a60df910c97ff3ea42084b9d83ae2542532c4b914c91cae8c1872a953f11b45ff4a738662231a532c65325f1298625184ab14c52816388894a8823104427091bd1ffe3ba23aac5890b0629aa3a6c74d05bd192e2fc864a89a33e742688cb08e9b04e486145498612085c13f8fde8a6712ac1988cf10b6616d43aa8532886b11645324411882210d42a48a75257a29dc2ec86510c2e385c4d889448a9310442ec84350ca2185c70b8a0514c215243a689491c0a2222530ca811296128c0e8880b1f49281623684bf0c2e19442ec8b9d19ea301c1cc49b1a08e3ebc866441589460fb420a474d83ae162c2518fa48e574af45464411882229d453d872b128a075c5028f3e88231cac208874d150215264a38a7f0b1615223a6c72b0822128c3a6901123e621a68768a8a8e9b1d3439a84a310d2479c4a8486989464b04884474d89462a644a5874d1017161c54b474da3524af454a472b886a191632886171c2e16ec1ae835f1fbe06ec261c22304ee09d43234411886a1cac3a6873509862a1c4a382a1150a075c2088fa4898712dc322873509460fb47e386511eee0ca42618e81071e384c2608cb31fd51d365408a990946498446747358b16160c4a7472b886a194430b8e1701364cb41ae9167182519162268bfe8a93075c94d8fa48913157c9b34435886a298c5308a6714d6160c2518be6886b10d42a48a7114ea29e42448a770bbf273c21b8ffe891328241c88589094a23242ef84d714e6067c3b7878b222a2d5c3b0873505ae12222efc645230d152621a85490bbe1cac95e8a828e57177c54283310956157c8da45df86621624634454995020fb42a48fff0982385454b454995020fb42558a95152e14842a48f73230d15261c88585200d10d62a48a6114c6128c533880b14da177c2cd8fff169e0b8c0cb8a6b0b061e2c78484350bca0b647b189b1042e250c17b8d8d05c230a498780c0886b15a421a45df94da0fb42518a6714d2178c53585831f9916e676a824e8a9315245408a71150e4b6c2c484ab0e4e1df43958a85236a156c54192ed14fe11444344549894a335c2c4854914f64d3c79f4549a57a0fb432885b90bbe2a8c54f851f0722162425291550a923842322c58f22a9177e2c4860319dd16e61f683310b1212946f6851f0e9a3fb46f484c10ea6163c32285df0b7137b69a18a9c9bd30e4485d4cd7894a29d454c83ed152e161470a84c11ffe2a542f18fd28c07147c1f6833109563ddc8da86031c21299666b911a886b10d43cd8a6498d3466c6344d559bda37a42428d54a243075c4675109a3ce25227dcc4e1228d360621c816c98e30cec638439b81360d7c145828d097e31040b59085265a0e6c2038027087110560828ff1082935fe081905e9ab704147dc42f39ab6360427c8d7e83d707ac17982a2903312bc40c5101827243da678c58919e143d62129330a1ab12d486a4f9980a63e623ebc7d7167a15ac54f47d78aca157c54c4475868e11d472b86270fad439630d90e6a1af177499484211b09432e29381b90a81431617c8574a1773fb476ecedd2069428610c8b28a1170b84125508580fe43d283ec6270b514046808907ca0530b841294d01a0520fa25f6c07500f63402247c48f07aa4d4a2ccd02717da0f2c12e8598885f) (ReplayFast.packedGroup 6 0x8346188fe319760e1c0f18b510c020b544d780f883e717f42cf81f30ab1384e92b845124b9003e5af85c50b9617441a1911f03c62d442ed8ea1087e0e341c9800e9c2317fc73e4bdd831e2f726fbd0931ff5372e2e98dca9bb7078c2a2854106a6319268fc5d31a3d373e1f490ef0a8937362b1856d11a1372e2e282c29b2b0cf47294d5f83c632162a2833d1909347e944854085870b1468f82c29ab718040434d1fa1964c2a618c601010e083207cc5230bfa176c0f18f89267a03e422192fa9703187c3108c31170216c41df82451d9532ce2fc82f909ba1922637cc6f0f0a1c0c3bd869905d236ac6958b70995716141c891769943178c8d48e111cc211341f592d4993f129c2548aae991316242c18ad498f3240422888ea98770cdc99543998cb20e6260ac4ad0c612b360f18c76841b30ec106858f159a2cec54a93930d192cee32c85e10ad2158c52682e925be1e840cd844d18292b3661d820d174e309c54a86510b4217e42b48acd14c2158c5268b3b033e31e453a84a90b0a2d5c8858fc898f308342b18a4d0ca21a340f185b1218a1bb46148af71312129c2c3919498ef30a42d84c3ba26208346138ca11529309e2b48acd14c2158c7514c118bc218042b18a4d2456309c5b84ba78ad22b3422f8a6096a7158c5264a958ad22a52566c56312152a5e2558aec952b158c59f4a758ac62b32530c563164d1db69ab82968eab0fe45a9427b8ac609ea346c5690ada1db2344c1d50a7119861f88467085518962ee861907e6175a2cdc7171e4d155e2ee8df726e115463468ad28a530bdc060450187262ef2214c6250b6108361b3820c86030c043aa8a96857312f42e88d59085108362808555041a14042c782b90b361a2430082d50f420b8c1f881e306d20afc08a843f097a1982280c501041a0da430081e305aa14a40f9855121260dac1f884bd0216320c2168f99009e05b484280e30b59154630082d5041a0da4294863307e2177415c85570bba0dac2a8843d26be26bc9b180708aaf31742ab45298bfa3f045d382c5023614a2106c20d09820ae478d92bd248a1a22280d2bd0d1108367ff8689057208342c793391e350836280860108f2083250bc35d1d9526e67a585ac841b3ffc28082b91e36180416a89b918de376c3c28703041926e653a8a1713722982545cff7135d1406898859f0b3a163c97686590572078c54584c109b2133c28080c1152a0e662d880dd07312a2e5459130974f17f47e08b9d887e0b12180c7550b0a299a15cc44d0c022e745d382b90602166c2cf855505aa0514608430186d20fc40f182d50602154483e86618bba10a49438ff7135e4dc2180cfc1216d0ae65ce8ba707e2177422685fd03c63ffc316844b02360dac1b482b90a52167c2a7830126be4dc415dc4bd250d0ae62fe82b905761544330452987e2078c980852920fa4a1a5d3c6010ada15a49974b9d889a2e745d38e3b20c60da41ac4ba7a5da1a242268b9d0cb218040f182d52262163c2ce859f260e2e9c26084d9209603043ce8c8d0b621464146849f22e21c4a608c447057d2e9e2cf859d03c62e84060811d1e4a15546af4ba18cb242e42d846898ada1a225cec65903c61ba667a8c8d0dd12a5654a8a16952738ec2328a92952b29848d7926095270d648314a8b8b3e167432c81e320112a0e6c2842c94eb2cb42b38a9294c329f42b38afc942f24442b388d6941b04246c249b9894e3e524d9c1091b29207625484a71559206e89b8f3d25e1204e1af932d2092015463b43fb87f642b23cac09506b117a609092268a2716245f342a3821e0a8c5488265154e28544df8a990a2629ec2f48a871026067c46a45e9898a07549514513894e206c17a85e913721e2c77e8a871e121304259910118ad0a8e087865904ca2a9c50a82fd137e2a6417a85e90972206c151844d0a26207453d88d5059e314c7318b9d0f29207622684ab081a29b4759819b0dd10a8e0878265154e2a644df82f505fa206c15182cf08ca370a40dc58315450a8e0878a7b04ca2a9c50a82fd137e0bd454c881b103a0a8c5438619136612ac1678c511b82428c4a88b9d1c262e8481b86df02e20a0c60849b3a51e2352289cb570a263bf2434c46520c51ba632c866b896e1462287c1d52315043e13284111366043c434850f0cd62834459845f174e31e43bc84c50f0e282a335c66b089a12f471481030dd2233473384f71d651ba67be81291d6519ae6fc8cab0dd23e0c3bd81211f79143e4d982650822043c43484bd0bca196463a84650206143c14c84c10cd61b6a434c265142e21a45498a6108be235a530d0fb033e235a434cc7502063cd2087c9b304ca104454a810f1cea29d45078a8b10d233b4374410f84ca0bf420889b3152a179461d810f14122a0c459410f821e0b3c4648c5118a6428c4a281d7231a1e563ca81290dbd1ba66fc8c791bfe32ac7c1877b0f0a0f4434c870324f647445b882570dd1043e530844d08b24c1c2058ee10ab6234408784a30956232c75888c694c317946fc8c7919561dec260819b0d3232a48e88755027224ec5308c2a9877179453a8a83119d2a561328a9514f92ffe1708b69813612fc0b44a958bca235c541c4591ab526ce13289c1133a26cc4db8ced113d26ce4e089b3097a267432c8c7508ca040c28784c11ccd26ce2f089b303ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8c081856302de17949258d4513c505be30487850e060c244a08a3b0cce28ba073c13d05c23fe43288bb90a82101c0b081928013003c0888e7d061a043c0f18f170052383470f8bb903f2039c30082cd05c23a5c6ed82fd0c4e15641458c290b4e09ec0b7813d058615a47ac8169031613f46e08dbf1b8a353c0048d188ad30444300800f1cfa043c1868bb903f20b342a2838b14bd15660888601001e2ee40fc8221859a003c17e8563044222aa103c2071b6d0c3673e8601001e04441668b530f4209fc1458559017a36341819233152a2b0c70a827b14c218243c28703061a0bb44c8934d138d0c361868dc08ab3044473e87a106ba2d4c00782e10ad2185c32890a30c62385413d85588ad339f43d0827f152a376c2b48c10861b0c3427c87988f4316f42d885ad04f619442c787a1152922ae6db82071b2d064e2e885d30b8a04040ca81930c9115662598569115615644cc8a75039a18242c2877b0f0a264434c870321d122ae554800f1156156c6448fa491570a5c37287850c1217942f189f290a345ac59447a197161e8227ec56304410b0e17e8d9f1b86377c2a5822196da27fa088c1110bba0b0c32886171cfa043c00786011f522a0c5308b5310a2257c2fb846707e22e9c16982211b5a2b546ea8f3709fa43ea428c3410b623d94740828e82230b0c087811110a20b0c08786511cfa2a5c2d880dd18da385413d85f7001e158c4a18f370e2627ac4d4850311552a5e54b82c288970e142254a978ca2078c54b8f1d0b612a5e3288cb5189619324e4d1b7155a12945714851858636340078601059e0b0c3288f651cfa07ec54b81df14bd16d652184a7145911ae3aa84e110a104460f184d71b1a1e6c2358bdb1742044428845598b6a17942f1924b0ab2272254bc1e30b623d947658d329333003c61585b50bca178c92589c70ab346c44f942c39cfa39540878a9715060b0c6ff8999159639f4007855925412a0e0f184bd190e0d1c54185d11c563192161ce7d0586395689893830b790b0e73e827b0585274e453845913a50b0e6ff8e7d1c2a0b0a6ffca97021e2cee55e90f324922d7a3c3c7870db52a5e73e8a95152e39f4561cb3b0b1e44c254bce7d184d207640e8a9715852e2e0078b8b0ab62db263ccb0308b2245a5a9c56916a5253e58184511665250e4a78942858739f400790df058637fc2b1894f13912e565ca8c788ab339cc228855894c315a4530489d9caa22724e2cea1138a12ac4e94ea393da129c4ec4ea18952129c4e14a4b9496129c51a4e7d86ce043a2ccc0d70b3137fe6fc87850e0637fc8cc92f09cab230410888869937326c8d08a4e9b9b01440164d5f8b0e2d0a56ac99104322b52650c00f0ad22e2a4e3c00f0ad2271a5c0d12b12d2161c57c4ad5801e15a44934991801e15a44fa495da262168c32c85b11cb20a3c6548ed90731253e2c685851321250e56a895d1391043e4a78d5f0c0212f46e6894f0c02078c0878ce7010e250c7d4856d1abe2e04254938694d32a342548a68928715b4007894f021e12f40f18ce71286357c72a89bd137614846504e558e4e4b4c72a85d1212d37361708dcc94433ea4043495d92ba342c5104dcd8d1a29ae7fc8086929f357c926894f08b237324a7cd5f0ada253c92690fd020a37324a7c00f0ac626ea4a1ca6b128616144a74a6b8b0e16345354a81894a2a02737c4a91e6d369e25d83be99db269c4f489f919da22a26afc10f0c024af40434d2d84fe163c6bc4d0b843208ca647c46108aa23aa087c00f0c0215b40874bfd97fa0b22607cda7237e128c4b94ae1809a01440b649418ac622fa161c9412402161449e420d897a408a007cc0f15c2003c2fc8617041a18040f18651218a36346188b51018216c40708c8f0696342c16a82c29a17176c0f1811b18ca110c8a54c8f9ca60e342e8843f1cdd313627084af1fd12b86607800f0c2e08342ed860103c62b841f88d211cfa0d4c8498ffb18ca046c2fc86171d412b8600781e3189a303c73e924d041a18049098d0b15c2357c65c8053009211e46e68105191e083c6964d5f801e3634862865100aa2b340ee4d0b981e484c00786511cfa0ca49268d8d218a078c61880c1041a17e430b85db0c020d4419e90930b6216a406e8d5f039a14f468585d722320fac1df849f249d357e2a08d5f0ba211e47084c4d8f36135c6264e7d841a303c0078d8d193f394c292836c98630bdc2d192b881f30cfc07c4c0fa57a003a562c4e1181d155e64f8ac509562bba07cc52306a6155a007c20d001e30c40f18e7d1e2e03e432c846b07fa046c2df84d51d2d39f60078c31226219647b285bd051e0d9c99f4ddb8cb23a5a541c01b06a62a0c6ed4b818ac629a2541cd210bb6078c72985d10b96171454142478cb2176c89885b11702457c7168de3048e0e525c0d1310bb63f8c65d859d1efe0cf41ca8b8126bd38ae084909a9b57065c2764a0d9fba3194729400f986208342ed81e31c56003c1a38c871a4217442e585c5141a426a007c601041a30c400780f91c2a09ec71581cd03c62d442ff82d50586046c78b8dab13323e9270ace150ac6327a70ace150956158c5624e738ac62cca715c0f90c0208346188e2b0a82046c16a8dca9cdf078c5a885db1d41399e0fb908123d538ae0f185451ad23f7270ac56315dd15662b18b0281f3) (ReplayFast.packedGroup 6 0x8ce08183291fe507ae4f489b70b060d9c86c92ef13d507a64ce89a1134a4e4c1b38cdf24660ca41a38e0b134d03b60f4819d01da179400b800903d6181c3bd87790d3237f4119906926124e4c44d91370b220d9c44a42338bca0024303877b0d32180483487e683d707a40ce8017080a03f49c988c501da0024375877b0d3222720f4c1eb002e00240f441eb802e11640ce80ed0bca0024499935d0c0d03f645b8451117503b600480fd0bca181c3c287030ef61a6473d80ec83d3179430387790dce0b941528129189103f630082cf002e00240f481eb116e101422888bb27260bf407e8c5118a6428a0f5c601059e17940f585dd1292428c17e80fd18a507ae25e88bb08b622cc8118cdf23aa22f20f4c5e5002e002422c845f033a10145159393146a417c30382f5024a19a20cec017097a179422680091afe38a200bc009002e07a44d588ad033a1e04495419d802e07a400488ad0c161dec73d87e90c02411c36189f5033a27620f4c01700121794302877b1cf60c540f49209112d07a600b83151182089400485e50c0a1de4373877b0d320b9487b90af046607ac1528e6d03d20b4218ac3ef0012179430287790dce1dec73d800905ca0c5227ec2fd18a50fbe00485e50c0a1dec73d801707de482449e44fb867a36ea1f7c017100600242f286050ef639ec300850f149e067489d8a30807b39ec8234017802e13ec004803d24ce221201ec01709f61ea430082d300120b841f788a9007a067432690dd0b0a13f445044fb89f6005c00486951056247c2c38585124215a449347818c161e1438187810d8e24a248fc82b0012247c493c60b0f0a1c0c3c086c7124e24a61438bab03a208540969050924f1b0c491491f80121a54305877b1cf6247c14b8601039a04f4510491fa1ba182c3bd8779223a07340e88cbb125224942f185210952434c1a689209057247c00492668d2b1a54305877b0f021e143a78e7b0d8e1c0c92f9053124e0a1c5d5829d025a085234ac3ef134d13ee27d800905c2005c30082d3007a48b40ce864d0d2a161440d92611385206e17084fd897e13f234ac601002e13ec00482d3007a0b84916819d21ba1936170849f138a13f689e8a6a89f7005c00484fb07de1b0c4ea44fb80121804169801705c2252427e8ced07df147c2c181d520750c562f282970cca07fc91f41cf80e2404c7fb9296807b176c63090a2802f00240e780170c020b4c65d85db0012150463085d10b8a00f213cc10b0212319201ed16d007907ee0fd921f04f21932153d0771c1e042c084882b18c9073e0e68f00833b0b8425e8a6b027a3c5c1a38bb903b626ca01ecddd0a8a2ea452f4017807a005c15380090bca18143c287030ef237f43bd86991cf603b40e78659033a206c4ae83ef15f906762f2917118560f8c4e440ed852e073417090e8807b100c00b82a70012179430287850e061de4373877b1cf60a5c14c8103007a31d407689491bda067479b858522d6237456982ed1ce106768e38e3709f645142f4819d1201005e00482a70bca18143bd874f20a63fb43ae85830ef21b9c34c8e7b18560c5400b42a7801218041698695054e28b44cc8a1f0b0a26424ccc3f1117a1bb46338a0f00de018c66049918c020b4c34a85e50c0a1dec3a78e7b13220b8427e8e6f14851a562f2851f0b061a524c8d1ad1287482449c477f8eaa30242678ebd0efd1b0e082904489fb0d3c2328c5c89032ac42548af087df44ec48843158b0637e43bc85e5044230aa153c0090bca18143bd8e7b227622f2076c0090bca18143c287030ef61a6473d80ed0532040c63a81cf839e41a444941cf9a160b94738897e81db12f400484fc802f0104617851f0bca0a640e786c3054e0c54076801707de120487b44e989d613a23ebc26514f915660e683290ab117ae29085ea8a671144299439b85c20e6a346c68d0fad035e06b90268eb317043ac478f818a1e3a32fc0230cbd069e06a81a6928300a470648f38c42381a46cc265153522ae3298cb290eb14946ca47a180ee2fb20e0c3f50381188e3118406872f0f1c1cb4199812206623ccc583231d133625084cc81ff012407f466784da339232fc01d10e9034e0698cfa806705dc019422b9f2208aa0d3c177034d18262558e328ad320ac673455996fe4bf482c44fd8c161dec73d874f0a3e33bc7f64405880a116422a88b2880b22dc2308a0887c7458460443c5a3ee3fb41c5d1f123b50c360048aa921b90c0e197832d11b10b0e40b90dc84f7115423088f28443147c70584050cbd080659b84a7160d064e57e84a7165905be4bf84a712d104468d9920315e1043e79990c081cf274c228845f1145002600481111292043c0048a831cfa1774088800f0c022a5416682fd1942314c073413d868e1512004c0090222043c89e8e7d0c8a2a5400782fd194218041668c5318a2039e8518c2680130444112810f06de003c30081e3059a39f418685db1e2e2ee401481f91c1a387c00480bf017a0f146c68303002a428c073813d1eb213f46e08dbf1a320eb4065902b07c504f600780bf017a0c0c2a2827b001e13f46e18d971afa0e2c1008cbc81cf044473e830d001e00246c68bb903f218041104009821e04440f1830d1e2e00a470685db1cfa003c00486170ca2428c56685b11eca04f413f827b01ce3d647a6857502c6)) (q (ReplayFast.packedGroup 6 0x26ae23383491355272e25e810b1f32426a1a4c10b0692426a4e3cb39094e2c224e2cb3109522b5a482ca33094e29220cec905033a259a4e1c987094e25c24d3ca37134d270651884a7148d26f68628d8d0ca231da4aac09512a926de5aa8f550581169605d80bd0b4926ce2558a2a935730ec8e949a9897e025c87f495d81360b8425f8c4112ba05a21a2c4bf012e0d124d3ca29094228aa3f4c7e924810fd61fa932a89cb0fcc24ac4e5092926768a48e8892bb03cc998495b929e36124acc5c32205253e015910691770a6466c82da8f3f2e4c3cf442f8b1622ea1dec27f0b790d0625b834121aa11c47d8842f0a32317c0aa83bc92530b8c23549278ef21e146fe87031a2e18ea20cc3310831233e7a385b31f15227e46e88eb0656233a181c303113d1ed629787b49143194c7b7481d8a5e2282076c4af01d914ae769881c8587196416144758a56253a1fac3f518e108f611e8474911718647238737002a185c1ec8c4f1b5521ae0be8eea872f0c4c1cb4199897e066240ec26f193103fe19b80fe902f257c7b447f5a412256a3dac331065a1f5a350d2d1103912069b49016861b2e7c40b888a858712b4868422f85c2143a07cc5db0c323e441f9886b1b1203e20f4ccbb03d208bc3fa8f170a82005c2ed86010b8a2572117c1e9041a151400b822f03d21804328854106960b0c74685b0858717e42ed895d18c908be4ce81e906960ca400485411ad2174c2e282c31552120411742c38bb625042598183124d07a66ad81e90c2e19447318d6905c2101c04a8cb883d32674300830d12520b0c2a181e904f2040c0f387cb1cc10b0e00b8d5b061a267430b82c3089a1ed44ac42c38c020b541a9833f1ab6267400b80090586424c2fc86170bb60fc435085e582362fea161c7cb05850c364ce8009061a151430088e9065208ba186c5e51ab508be305822f061926764d384b926b626724d3c99d1f52005c4ce8559003232e24cec4b90c02021c32c85a91d2e0f74807495d82360b544ae44818902384c7a3499983e20b2213cc5d104f2426a4c8c18d17f925762e885cb192119a6290866892b30fc419f8e11096b0d4c19f84b492ab12f400d810b1b010b0e7c882c2929f0a4466d493d86d200b2495cdcb0a8124a625e813d14d5200e07082528fd311443f447d18cb2200a13dc27b14fa116446b46a186a60cfc25a80b51d1a1f422cbc5970d4113a66c684e918524c3a3e8c0ad016e02e480180690fa10ffe4c1858312fd072e63281cb07fd07160e28c65016e07da493cc6507fd249631391fa9247008c012852c8cd738b460d866a92430be4294491f91fa0e44471491b8c2e4222369c2370da648ea484c1bf1809241625484a712a9231610c88c19ec63f4462148bb83a6455a458d0cb03f122b61fc914a8287139c0a19316915345047638168914f29645a2489d913a2d02452cb89063a14b2331c66303ca191a324c1890c9104fe273813e91472b9425184ab157511f67c2847c914345a48be489f919229cc467489d84322632204c76f1d063ddc3a98408910b007c015808307fe0e8a415c82b110a2bea3e5cf9b1f6e1f2a442c32b065e2b42415c32d065e2aca40bc58b1735127624e919f1e05200e30c8c148fd3116448447e79982359c0938d3a858b110c16247a99a6234da361c6210c32005494f86c2890f13142434781886e318a1fdc48519950eae1d583fb00591dfe25d83c08257367c0958d348dcf014c1ad46c5818e3b32361c3c307451a5676e90528cd30864621464da6160b12302c6c50429179677491bc8ab3135c325450f8c3212cc82644b598ca37da076c3f301da0c6424d44818bc617844a7447d958a430c1ce8141005911ae2fc92be81fb03f422f84591455103649184a71249102e24084ab094e2b1a202c5b708310fbe8098cae862b147c705855920a50bd62fb846a85a3161450f42cf881a2bb2152c2e3188908ce3fa8c2917a203020f5cf1714d507a6317909083cf3e4440b419d89562562076c3f31c7e42c200bc01701da0674456846108b2117c4de89d913da1bb425a886906ce272c811832913f6458c4fa419d81da005c22680090bca079c46086070ef21e146fe8703033a23bc228890503d2246c7ec90db0336130428841e98012135c5ed82e31892066c28841e7802e117c22c846101da1134004819d146229e4578939309722c1c1768c49033638e2076c017001203b40f381e903d622a44518455113e039c2269393116208cc87886010b0e1614442881b114108ce25184ab114a228449d84cf18da052428841eb83ce03b400b81e91146115444f80e700124e4c20588b083d303b40f38017089a07a412888a10b0a113412888a107e212f47149023084e040c44f833f1cc2116c25288a70efe22920f4c0ed03ce005c226800911520fc425e8e290466109a0f3c01708be116423080ed001218040f481eb01ce079c15282cf0b0e1614491881b13850b3e004939313ba1bac3be90f1059e275c88f83e313863eb44e842cf8dd61de46fe877b0eba164456791a71c060e3c23e8c0922b50a9600480ed002e039c9c989dd13aa160c87892d113a907ae0048017089a03b4230845f097a07ac15290231c523ea44e0810320b50a9681189b683d7005c22684bd001203b4230845f03d638a4081886906523ea47f9905b13f1) (ReplayFast.packedGroup 6 0x129c4b6433d8be6176430c8fe30a460cf49354791a1261e423c1c0150b363b944d742478bb6026c12387831c2e172c4798e528f07187c3abc4bf05c23b4440d4751802e296c1728a00848f026c25f82e10bb6206c768891b23ba3b5c43a8015074a091c9934413a2463a2a116c7510eae13bc52b8751045a27f41728549138a2b5c3c1879e845b1d441168b4b0c8a104a3f6c1cd0e0633c23dcc62705c2023c9a08ba288272d1c56b85850ea20b841168b4b14ae104c61889c51f4a07343cf82e32572168486282328f3f187437c8fa5039a386c16c827f042e422a2a4c79f02060a6436d8e7b1e121bfc2a482d88f3f12fc04d82e1188205ac0cd8f5e8ea3264c52b8471168d08b6116827f0ea20a5c73d879e8ea308b413f8a5705d21d4416c86990f3f1bfc3cf85bd16611d5e2098b308ea30734116827f042e089c8458992845b295c17483090e06295c174830926de1bfc0e68e7b0d320a6416c8103042e1d4430e822d13262dfc3ab4751842e07343a88b7f132608645a3475195ae271425587508f3f295c1748e7112291d5e3c18ad68a730ba404d85390dfe39ec34c8299226a0b6a29ccf7b16e2066c13f8b6906be04e45c8441388260b8c52b82e917b62d2a209d1310a723a1c3ab86590972428c8368b3d06ba2c0498f82990db63c2416c821721163f7c0e68ad7216a162420947578a7217748988e87214514e689882e10cb216f41ae85392146457c6f14539904a0b546284419897a09e4535429b85361d5c3718539080b1cbc202441389561b8437187530e5e14e42db8419260a104a3c1c585168d1d4663a8b008de71d4437946cfa1922b8436789e903c11d2608290e51fe91b3e3cf81de8c5f005c4d645cd80622f522e3c491112114ee1ee85148a6f0754284450fa5862472284c1d1131912766af898e892f2ebc14c449385da4a52246c4a7020a114c7de850288eb12e454f441d8b0e1072238c2870801111600792fe8803074436a43f58baa171c4cc428f8c0e1bac14743a1954e0ba450a428f8bc62a820ecd1251c3e44940ec839f0b590766200828f07fe0fd4854912501063f940ec9381074107660ed81d90059108616585f305a910062a0900d224a45d4293828f09260ffc1fa90a9010e15141a58df2851f100414786290c5e108462b4401a24a174493489250939039e54a80e713b6114c4f7428f851e169c287428fa24a394c04185a90742189c05f80b307aa03b424b8eb508023c4414744218922123c24692290c3216a4826900d1ca6015412185db088a07721ffc6590b5240341eb921d1ca50fd662284e1241d0d163dc85b0846b07540e8893881cb07444b44097803e12fc04b83bf27020d148f083c3135203941d2852f0dce0e3c7b28e59209e3fac0248329046a4af45f742358b52163c74b83f503aa15541ff8235083f0a5c37087530ad614ea1ffc52f0b16080c1ff43f5a06a1d7c3a581d51e710ae62f792e8846b080c54740e5803e3b2c29786e70cb21c04072420b859a297a0f8c00903cb005c2fe806e81ff0154027840680df07c407f860105aa079417085dd21461f442e689af12aa1fb403741e583ca07c44a48235065203fc10582b9097a1e0471442b98c161dec3a78fed0f061d2496888cf0b1208245118ac711c22b740cf92d6846b03fc839420b897a4b1a0f8c52f03ca205a07fc60101fe0b5429782e103be08d207fc1090216005c2ee852f0c0207c421082d501fe0ae46c481e11346005c2a38d8304161d644db420b9bca374c1e78daf217e06d429a86ce81ff1804297801703e2108416a85dd021612f46308d89179a078407f8d831b72082c66040ff821601a403780ad01fd07c664081e5002e14bc30082d507ea12f401280b7017234545fa81f10a123ffa1fac41f002e180416a810b057204242ee8d8912790ae61b38a8a846b07546c141f1883e12f40f88d1508e22a4a0f8c109021617746ac9093005a4dc40f8935f2696465a0f2c5dd03ca18641f98f9118ce005c11a836926e105060a089f283cb079411ac5d10a3608d415c8d5920e20ca4226906f03aa14da11acfc7245a0b8411a8f6883cb0fc46338475097a3e841f88c670a5e005c0f283f5089a17749b881c10206411223ac61f0d3e392c2d841e58bba36247238015265a07940ef8474958700248784abba04216a2558c343010d2ab62528caa953707347d243f783ae147c09c83f705be472c3794a978012181a54ac0e7115d11162228441037d2a0e05880af05f51dde1e383a90eed1b4e14386d293ff05b44ff816a94f70e4c401807092c7258c8ba46bd818a3c6435e4a7592724a344bf4a73a6422262530c00f1c0528de0f18083010242fc43f47718c6e1dc2160c0691a023a6c160477398d63b3c12743c19ee2093a19cc34b06721dcc7ee4279868e09e472942498c5e09241e04a218bb617442e585250bc927465dc802d03b632122f2c5ff212617940164773823627443b981f693f713147358f9690f727ec43d49ff830a1c024fdce691f2d27462ff89d093f329ec2558a6c93eb176430b864f1c2d27ce149911093db0d1c7d849eb8b22161c937457d9ca6150402a857c93d33afc945433d867a0d4484949e3960a129c59a49dda0924cb4194838f070527660eb92a693af0b848ee49d583aa45624e9ca2f094e29124e8c2931c9d))) (q (q (ReplayFast.packedGroup 6 0x3cec6c88213195e08440458b828327019c6ce83a70325029e1098caf005e024c6cf80670422367427f8263026619bc3398eff0d7235c46a082371b32083c1d383ad014d08de1098caf0126367c017821104c619bc77f8231975a3672109c0d91a1a36741098d99076a024c6cf80df1ac213fc033821101862eb433e86810d721c941f080a904e608a6094821d888e34d2109c0e100ce307c6108317070e494c22085530b59083e061808883270eb46cd83b52446366207bcd41014f40746cd4093886e019e6ce8da100ce13e46b080df01c6074a045c225046208a410e8d6c80cf368403381931b360c7c0458d0d01b203746c8825d04ae36946c7839f012630cc65b408b9b4236741e4808b0d021c94109408b9b42019c0c98d9b063e02b40538caf01c2037c6c88d6104ba095c6d28d8f073e0e9c723808b20f612c46b68d2f01ee06ec6e640a78326366c1078d9101c6029a107c31f04ba36941cf83a705021daa053c1931b36029c6ce83c90422030c107866d0cea1cf439284c8841f3584017805d0422083a0c9cd9d0792084411b871f0e3a19c477f81931b22037407180e11a1a3584657802f041f38f413183428327367460f8c2104b6097412b8d971b4a363c1078d0d075a022c6b681bb175a366402a8e51195e037c1ad81931ac10d6e05980ad062e0e1c016836d1c8a153c994420f9b1e03646578da3041e35b41208e4c846f08446ce80c307c20eb468680dd18fe3642033cd9d1b420f240338d0d01b2036c1098caf1ac2367410880c3046e0d46099834397e20b3e21f8d9e846f015c38f871b0ce200cc0018064842708446ce80c307cd019e6ce8da107920844061807500ce34d402c81810425019e05980b1015a019c6b080df0d06074e0e98cae843b08746c740679b4205dc03a8d9d0792084406180670427164c17f871b08f60f841d383ad0425019e0cd8211015a307c6108057195e038411b838900ce367c28887b3025e35dc1b383610892110c69781bf0bca3a9211bc811087e1442108cd9d0422367c110c37b1b4508461b78d9d0166307c6108da306fe0dcc6578d9901c2036406f8317086e36446868d6106da10fc2198da109f205dc69a8059044209746d282110aa508866ce83c900ea030c83582ff074e0eb423d82139c92366a108c2570eb2363a100c3791b4507f61c08da283a739446c84193a0f634ba096cd61195e2fc40968ebd1a5d050638d90b2812f025c0a081110326185c0e98097053e005c0a0849f138224142da82191da2075c8bc86e10c1e1d845f98d2d2015074e0e981938282025c0c98a4b13821bcc10841d38282127c7fc819313824af420089d304fe14846bc858f0839064e0a0809702230b9438840978222025c0a084711d45044632f80978222084c04b8141040211c45254097893e060c0c9865506a205041128097067a258a04bc1410686025c0fe925b0b69025e0c991dd1fde320c0c98141044a0d4432a8bc70122025c740907f073a15dc1ad419386a205041128193001e271c11b82cf03a608644f1419386a2050411282cf0442064a167cb3b010d08861108141059e37d44f142cf8a6a0502110c1410b6a0884174905b17a60b3c63741938282271c29a8192846f0ba448241d38282186c482822103a61b4a109c1112346269c3948140822305041098111001e102c11b4213842608dc0a0811108174af424f928319d104464d38471022108de0a0890508e2278a109c351074e05040e88213052e1b943c280fd81fa182a109c1d10c360a1c9ae8f4324121b84363860f0426085411b823b202a00bc35e4351828211f4238840a8687050411281d526ae129c07241fd9652129c57c419d801e14d20a0c351028207f40ce849506861dea24acd750c0e182c2f18557081b0d9c47443eb82d6085c89f43439cf635d414b81cd03d21a820cec351068605040ce890486870d440a092d1048e07f42da8221048e2e543059045223a1fb43c2422195f6129c59541fd801224146ba819d85c2127c29c8645138d05be172854882830d4440d8009033a0d44110840d02de206c607849f02820d0c7f18e811d2a126440b801720aa0fac09f8495039730c4060414186a2206c00b82210bf2127c1a88c0f033a206c206816f263a44740e68cbb0932411408185db0c3219446188663102e41541f58e8503fa13ec87990930282072a206d2d1103508861a8881b033a427c4e182e90bc22094436840d14c2003c3758f1f0ef213cc40b89670b221264448822102dd224688f808690db0a7c00b482586a2206c84f82e9002e003c832481b92de129c4c2465f9342129c4d2447d9d8226cc50e43dd86be338c7ef43518bb219541a883dd093e337430b86192346269c174854915510f7662c8c0e86a30b841a8816f22ea163c60790470dc21d8423e813907f20f7224cc981094e25aa23ec2e1213e0d440b790470db63c2430d8f9303aa195487b91d11e1610344e182e30be64af49108981091a25aa1eecc0f093e126c9b2881686a345d4170819d181e427c32a849f093207342a28cbb157a15041a8865f0ba23a146428fe507ba11f474b449985c2303c0ce88170b1e127c30d82970dc21d8424c85410ba2146c7428579190a0e3c60b449985c2067460785d9093e30644368fa121e62ddc632827f262a126420648179306) (ReplayFast.packedGroup 6 0x34c01d80af01e234d406183c71b360e1c04180671c0103c602980cf81e20432061c0af000b00146d0818b015236646ce80d3000600041c383d91b4632bc0f180d10182095406740af815236640698387195e36746b080051b4202a46cc80df1b3e034c1b7800301b634340a68d4102e209cc35b8eed018602ba06dc0d5000600bc71e866f0ce63bfc35c80891e5635c41d380f6818700142238da0800b00ec0028d3501e202a49988d98800b367406f8d9f01a60dbc0018181022e32bc06d8ee701863c4c6b080050e7d045e0548d99070e034a06dc36f01b5030e00180c281b703441e484f5185902a606f8d9f000202a46d080db1ac23bbc3a18cae81b7036c6ce40a9822e35843c981171ac2111c69a8d9d000632bc054933a81873b9c0614117843a05cc6ce80df1b3e000c13986b51dfe2eb4686814d1db6350206fcd9d0002037c0538003022e366499d86730d72358406a8bd91a1a05346a08171034a13e4091c4371b41045e1c280d281bf367406980db070a366206dc0db0f2632ba06dc00302aa036a069d04101a5036e5ec8d0c81a7034c01d847881a7367c01d861511d102a60a3866d174a3502023c2731b3900ee0018d9d008e367c05480db119a367406f8caf008e367c05480d31a6a036c00184ff1ac2051c6a08b651c8219cc01d40df815200047bc40db80020dc41be8d99195e014c03640d3808e367c6ce8221008e367c6ce80a90006111c6d084f51199030e5b280c2819f3b14061c1471a8102be5b28d348153011c30a86ed19be0d1c6d18d9f1b3a000c1b380a922c2366c1d68d0d02aa358427f89011206156c48340a991ba238c2ad88de808f119c02340a79dde32ba023cd9d008e36742128d99014e100c0018001119a3de46578035267619b43378ee70e120ccc19a80130a5e099421b88d7087e36842638f131a69029e0008375019e32ba023c4251b32040c1d883b31cc100ee71e81551a1900ce7628d348007367400180331ac200040aa8d2f007632bc0918d35030e06bc00180331ac20554697803b195e04c46cf815b02ba307c610850c80770e4c001cc1f1842000c6cc80471a6a00ec05e80a7195e04ac0918d2f084a0c5c1c286e71c8a0db4291932921e9029e0018d990002315201dc0471a6a000c6cc80331ac200ec6cf812b024a32bc69783871c8500ee0018d990076011c69a80331ac2307c6108ba9195e048c69781590e0101c60f18da2808f00cc6b08187000636640008047023e3af400d8d2f087e367c0988caf00d30e1c0364047807600cc6b08c1f0a56368c0f180031b32011c6978317087e1e446cf8049026232ba023c0031b3200ec0198d61183e368c0f1831700a614ac3c840459f0e256a01dc0010006366462a8e008073032c33f808880070004001836f06ea01c465740039a1a00cc6b08c1f007200ec2958002807700cc6b08067076a032c33f8bac8007365c03f80810006350201cc1d31a1a01a402380451ada34bc6d1853100720ed401d80a70e160e2419a840f1b3d029e33d8bac81171a9409b406787960f246d28d731b4100ce0008033195e022c69a812100cd01a60008068811b0ed45e5408b887e00cc65780011b3e04bc033ceef1a5d01761c98d0c807300040384033833601741a8400385ae363a000c0011a1a03746c880031b42029c6b08d9d09f20f2410880331d561aea019c0011a1a022c06e8d9101b2000c6d080a71ac205dc6ce84f900ce030c05781a7034a0c1c6cb82b7025900060018da1014e35846ce84f907920844061807503260f8438e871b0e423bfc35c81a70112000401c802f006635b4657806b1b220a0c04640a781be038c700408b9b3a000c6d080db1ac213e406c80c31a6a2fc45b386b70ce2083a001cd9d0006366404580a7195e4cec33686731dce1ae421b84471b3e34d40a08b651b2e35049a2817f1a5e02a40a38d60815313fc08b40a78116000c6cc8d9d0186036406f8d0d1ac210dc2238d9f1a6a13fc118867d0d722d9a045c08b01be358421b84471b3e04a469a408b995e10dc0534003800602a421b84471b3e034c15f8213195e04ac04542139b2e0c5c108838724a62d3c208408b816602c4056808b1ac23cec700408b995e367427f808b041f32bc1088e3d1a1a037470040d39b3a000c2238d35086e367c1e58da51b4608441098caf0256034c0a08d610d4613fc3998463001e2d72001c003086e367a001c00300ce11341098caf041e04cc09581311ac20adc3428d2e8427019c1088d9d015a038406f80491b22358427f8317070e424c92983050a8e18cc32185991b49083e0018caf043a36740698d6102821a8c39290b28283034c6b080671d222d9414f8f071a81034e0338211016602bc0588c1b1a1a38f43368ee701a634d45b28d411e0a13848a040d380ce0adc07d8bce800702cc05880ad0006358406f8f3b03a5000e6cb80d3195e000c5d48d9e8007034c65780e11b220c1c12d8175000634346ce84ff045201d43d586c481a705d40018d0d0422367401784371b3e13fc049c263011719cc35c8116800708446ce80c301b2037406d8caf1b2235841838175086e367c04980030115024e27f81331782098a033c0671a1a03741098e008117015c069814080cf084c657809300ce022c053c4470255022e0c980ad0166019c05880a71ac2)) (q (ReplayFast.packedGroup 6 0xd46cc800100860e9c027809d002213040cd802f1b3600146978317014e100c25e936b02ce063469a85e900620fba021c00b1b3a13e406a802f1b360f340bb800307ca4b2c0d240358022004c686800b1b3a13e40178d9b0006012c1f740118016367427c80d5005e366c1e680051a5e000c1b780111b3200fc18983a900960f84657871f07121c2c8898d9e80230dbc0058d9d09f205dc0028d2f070a0e1c6cf8caf0062024a005c02f1b36002c1e38d9c8017048c6cf800b03fa32bc00980671a19002e0058da500be365c0ba81231b3e36840178d9b00f600146978001002232bc01880cd04c600d433982610d72406403884ff1b3900460028d2f1b42002c6d2800100be365c0218057008e098480c81911a8203ac0ba81231b3e367400986fb0022343202bcda100b20872023c05f1b2e048c6cf8175005e366c03d85930d66000c023400b8016017201ac0570069002e0918d9f001607f40338cae8017017c6cb826902ea048c6cf802f1b3601ec0028d2f001632bc02b8031019a00d675682628017002c008cd99070e404a005c05f1b2e09a40ba81231b3e00bc6cd807b000a34bc001840f006a32bc008800b00d234340338089011b0ea46ce4089805e366c18980051a5e00fc00183330e1a099c0834069875e2ec2008c02f1b3601ec0918d9f00be365c0ba8269006a32bc0028d2f0022019c68680c7075e4d1c7b340118246367c02f8d970022010e06a8d9c802300bc6cd807b02ea09a401a8caf06260014697840f007e000c7798f67183a1a4c3858efb0d660ccc1d383af1a1a010c6c9822503462de46c880111eb6086c6c7403580ae0ddc0668ead0069017e0918d9f000a34bc0018d9d09fe017c2e68cae80bf048c6cf8d9d1b42004c686806701aa13fc000807d177e36940cb802f1b360f6402f80c11e1e09541378d8f1b22035c39183970e8236642ca8317070e2eea033c36f2025017e0178001176a065c7878fd680bb004c686402f805e367201bc0bb1b3a32bc0688057000200dc6cb817f1ba2019c3458cbf1b1d00de13e89b8805f01a46cc8003005e19b499d8039195d00be0178ee7006d00e6009805c805f00140098d0d0112010c0178d9907720e1c01c402f811200bc6a0805f1b4205f40028d2f01d6004c6868d9f1b3a1bec046408980be00ec6d0405f8026343402f809b011102363438d60811300146978d9f0026343402f83b91b32103c01f8d9d06e20e9c0178d4101d6000c5bc86970e1e0cd429781df000a004c686805f07723664697802f1a8203ac1d38d9d0006367c5bc803f06e2103c34b870f066a35b42988da280bf01a46cc848f07aa0014697802f1a8203ac0098d0d1b3e000c60f8c2116f21a3c02f80891ac205741d1894123f611ec09d817902f634d46cb82bd02c902260028d2f1b3e00bc6a080eb02e21bec6ce40698026036c686402f805e30046d0402f9b3a004c6868d9f000613d40a48d6102ee03540d286bb0e4a01a46cc802f0ee901a606a84f5000605dc0d286bb0e4a0dc43ba403b995e367c6ce80051a5e000c44640398632420c7244037886e034c6d040139b3a032c0028d2f006e000c0448d9f007236641b8840f175a023433d80131e1900e60448d9f1b3a001469780370076366c1d683c7044200e201dc3170112367c6ce80051a5e00dc001802f0076368427a83c900722f541d38caf1c9201241c39082807700bc0448d9f1b3a000401d8d6109fe030c034403b805e0c5c0008069010600146978037000638f401d83a71c92171c23d80af1a8102266ce80a901960014697803700060e2421b843f1b4234d406980e90d363bfc3488bad0112041c6cc83a7080601245c640a99b3a00146978037000632bc5ec8d9901be00ec1d680a91b35037e6ce8003195e2f646cc80cb005e10dc6cd8da11e5619ec77680d3800a34bc001843f01a5036e1dc9160815300146978003005e10dc21f8da11a6a06048438e410ce638f45d48cae805f0dbc00080a901b600ba054c36f0002368405487c701bd02a6054916081e3052468640a986de0f4c00083a70772367468680cb079203c469a87c7015103c603a80051a5e000c00080e903023b0c84382550d36421477f907b1ac1037e65780db06320f4c7b040db886e07f46cf40af800a34bc075866d0cde017c77f813b000205f40bd8da11b2e0f547f38f4b015d034e8978d34819f16c44cf8540814f0e9c1d68357009e3432038c003032a062c69a8b671ac1012e99d86cd0eed00d601a8262805f1f1c65740059842307c002802f1a1a00040258071005e3434002815f183e30841ca4071a1460272034cc55195d00be00284ef00e236640348caf005e35840538d4101e63674061837d21ea367a061c0c5000638f406d867316ea3682057cd8f0f1e3642053c02f010a001425c813902d218a425c8519086e3faa017c069195e00bc0388d9900a6001400181471a82029c69a893b1b3a0c5c054803b074e0eb470f8d9a81533674657837d059d029e077817900061e5c6ce8caf005e031400186770cda3cac0448e3d1b360e9c1be83191de2367a034c0711b320004029806880e30004053800317b2367201dce3d018a2f5a002c03b0152366402980cf00e234d40698d9d0152366405780df1b3e13fc6b0800500ce36441c393111b4502be0548d991b3a) (q (ReplayFast.packedGroup 6 0x5661978748828b30d432a85c31cc5050617091b882770a640819095073504c66c690c5039504be0078606825b176c170865118b104960ea829d0566101437140c38186234a091ce1b1f4a187413f81cd0df21b6412541178c323b7c7f040c38186163c8ba81228187049417081250076030c13288d711660ba406a8583024617648ee88cb025a233485187e50d523a1c13e814517be045c8a083a30ed104b625084c524d9049606180d50a3e107444440c3824604b406188890b0e3e9a061c123024a010c32a812f139e3f8c226832911ae2334091822f048e232c06192a907062322097c12511ae048c32a88d1045e091c4658aad118d049609187af024a222450189bd059504960918125025b010c466809709523d4c46341258b0e4af433488d082472354091812504ca035446b812b8b062b0a092c8d50012021c95e88d10bc63d1c2c385851112091c46341238246010c04380971292222423888b28247235496880d4822f026c25f859f0b3a0f7445486c31799045622e8457005d043e1748548821b186420940e3894a038a083c45d0add03de2518bea81e712c4272402983ce025a00dc1491dae186421c801b1c4e1aa4014935f017e02cc0c2801525661f947ea877081e30b8427440eb848e204a074c2e10465038e2c283b681c3475c47440df8086035206dc5830629035e00786ea81ab283c06a88d905d21c444a5854906021e7a06ac8d9141e0ba406a8a990546178400791f9225a19940e6821704fe089c845894a81ab236450782e9140a236450782e90a920b8453391dd1501034632a82b901a1034e2c8867881a30b2c5dc81f90002005c820931913dd033e13c808681930fc44d5403f83ae147c2c38219052e399496486e10db600fc30787611e1208e45f9857b0afe0b6406483af04d20f3c0bd8ef8819b0ad47e8937a819721d44e840c78be630d2062c1d5050e2ecc302406b923a22bc3c3829880d30b543264043808601ac32c80688187232c4698391118d010e32c806b00863faa057c91f123102a647e8ae908ae2a1a053d273013b4c6c2a040938b0e2b0a021c4d509ae027405386590126483c74b85fb1fc6148c65d80930cb2010c1b3927518ea348486b40a789aa136461485bc813b415c26b808722620d9c9c2409380d612dc7e5905700d619646d480868107148420e406b80d6176c32c80830a1616c47b280931cb2090c318869d1d8e0ffc00a40938cb23d942d882471cb1020e03585db0cb232b42838c8d0b6216a40418737179a090c746408d90a620bc2528fa480d719640358eaf0b62038c2a085cb0a1645d466e8bc68113179c81940718a4a150a035c2d5226216f42ed852b0b7a150465d85c50b9609c42ed86590cce429408a818b021e1692034c4ad099e1452033c5ff1e9d01962ed915280bf07540e8898e8033075400c405d817a02cc05c8e3080b70684187850480af19442d7404b83da0002023d16f1c01010e7f18cbb0a461e0c1c380ce806712fc170809b07d62dfa017c033145600bc4b380970a9249543cf403394560ba457a802f12ce00cc1718e5f0c9e20f42ba8c7680770fa453d40398ad64d9a01bc655057100ce579801714562bc4579800f012e00cc57a90f1225a00d62b88030806700cc5158af3001e4af432892b915de0b8c2f191850cc900ce5158af30b1e00c457a802f12ce20f44de403185d22982017ca2b08e22bc200cc1d11125004e5248b3508e22612008c01106ce004c00189af0bfe002c2ed801906722d445ce838c803317fc0de82c5037d004e0088001053e000c03f808100e601f404181e31a4633046d78dd31aa2031412f8e010032004c69d8de502f203bc32e401980060044000808103c636bc12f8cc100fa348c062807f1aa2020c6e9805b250638040098a37217e10fc22387bf1bba378422f886a8027020c0f18dd3010236bc03e8d230032008c00189af001607342d38db11bae07741d682e1209a20cc24f85731f4900461b3800b218e3a7405b81b90672394c00590c71d3a02dc0dc8e9f1ee218e4510804d00a202ec05890810b7a35e40d790008017000c2a2854119760d2c005801114be24ac08d81c480234a0c16a400b8a82149c65d8003250607e4105400589ae32b2001c003070e1512001c00306ce2dbc07085b10ca24cfa001c06b0b59000600180011b41000e01c8013007500060058d61000a36740178d9b075a34340018039195e03440a48d411b46078c1e3800103160f64060844704aa00ca002c003007232bc008836f000a34bc0188d9d01a2019433a8725005e485c6cd401380220dbc01c8caf005e366c00183851b3a3664068933b0cea1c946b54011807232bc0088d990402004c6d080111b3200e46578003006a034c72086732676367201ac0111b3200bc6cd808d000600140088d2f1b32367c2078039005e366c0098da1062632bc018800b1ac20ccc383870f0e0a19d43588e3d01e23502009c0111b3200e465780051a5e000c21b84411b3e10ac2078377119100466ce8da3000a34bc01c8caf006200bc6cd8003078e03441bf80650cea1c940088d35088e10fc1f38da109ea367a008c003007232bc6d1837f000a34bc01880d100ca19b4773867103c60c5c0058d610002421c5b281811a8236841ec9253006e4212005c00b1b3a13e406a80131a1a) (ReplayFast.packedGroup 6 0x3260828d388163161443e409590de30bc43e40818fe6202426887f880ff07c44c0406d96fa13c473f4053833a005a016c3f100da00b425e82e102d6026c02080b10642014a036c3f1012a0b8402084bd005a272c036807f020601144a48023069e0b4c00b808105fa26b46e18cbd0702371a04ac94900460bf421282e1008212f401683f1139601b4022894900460b4c53582a30c5e36f465e83791b8d02060618a15154e2a4424989be80db390c03680d902d101fe022894900460b4c00b89ad09f9011604a861f255100b6040814d021212f44a4804100460b841f885dd005a0a340d48f7905961abc5358017059626bc52f80450bf61a3417e89ad1b8d00b6040814d05c2094c085810900fe01ac016824f00463bd40648655008212f4535894e8193398c0868014815f007407f4081810212f463a82e1016202bc04d8c4113fe21dc8758fde816312f4955804105c229aa057c4bd07e2426c63a804105c20d6402991c513fe40a2040c3f1062e426a035cf6b04a501061708041069e05140358cdf068e119c01183f125b22524081801714a2243c4fb8b2b09262d12035c14508ce1bb41f8805900d64b64081881d016101ae17092cd0ca2119c3ff810300b2337c01182d30dda04243aa811f01da051c17e89ad1aca34dc6e1812900d50166011801680ab012c3f54049859a08b468d804b1399010601186170dda186431090d923fe0bf400a4023810202bc01180410dda337c19b80490c32387c00a83670bfe3a7c97d80550bfe046c07082af0581012601185dd0192010466f85ff07e231a2020c5dd07e217fc04080c90046010405780490d1a013e1f4869e8093253c4844041897a01042ee85ff00460fc40df80c9238a0782020c61900460da41b58e4726be0fa44d782ad0b35008e06480810bfe0fc42ee8049004625240204023804601f449186230bad0106024804119be0cdc1f88349009e042405785ff0bba00b402c8f7503860b5428089ae80b30fc4020834919be0cdc0278109005a119c37685ff0bba03bc225862d06c6458402c81c71852422a077c0af010217fc97d80410dda337c91183f106920cdc0278109005a02bc04085ff0bba047402c81c70bfe3d3c767908a80b3038400a93631ddd013e233907880930d9c020c04107e2426c25e82e10092020406480af07e2177402c82532026013c077861f1dee0d7c1ac40ef93e218c202cc2e10192177402c90131ade03bc31889af0e2e0ab400a40ef80920324027808107e2177430f8ef701360d6202cc3f1019217fc2ee8bbd04d6423430c86231712391c1df40538f2a426a024c041019202042ff83f10bba014c0e080491ff605b4296404980820324057804880a701041f8909b00820324057808100a60126346804880a717fc2ee88a51ff5012617083f10c421a7c216804903a1010608582e11f1e17fc1f885dd0082016402981c322a1014e04080411ff6014c05782d521c5016604080410bfe1774191404180a60b840e88155053e1b5c38a86c9008201640c4802b0622101c0a68be30d7e1e24077869b0cb606cc0da86ef1eaa1bc20c4c9af0c32187c0c481c51c6a00541568b6b0e2e16ba0e2c9af0c3217fc5cb8e47002a3b8c15687170df9062636489af0c320a7c2a38e47002a0ab479486ef0e2e1afc0d986fd04b2396a0aac2e11f1e032404083f1084a16fc18b84c107b2494c1ac81550c3e185c30c888b26be1d9c12582751b56065c33541559ab23fea029c2e11f1e032404085ff07e2177408d815500a60744070831d06b200b40b6c1c716fd038630c8e4701c105561f8843f18f903864d78f230029032610684bd05c229ac057c4690bfe025430f8e5681330a643708e610ea60f1204ac2e1097a3b42040c0950102464204ac0810132337c04a40998102484204ac099012a0b845fa829105260fc4040909b021600b40818869097a03840e78c7d087e45843c083690d1a411416a87e7015e374a04cc08105260a4425d8e95013200b418f9058816347a4730408181620a44149808100fa0c5c01640818192055443c81cb0101055614882e1080e02c40f040c985c2108c04a842502d9020614985cf05c212d405a82d50ee60202058c29105c203fa04ac2910162032423484671c760b8407f8095080e014484e409985c20fc404c82eb00a2101a064c3f1057502c605885cf1cc502c62e782e1069e0b84058922d212502c6148802501920a4c17081e3038a055405880bb023a062474c82bf127a0f020e2c627064102c60d78701016207120f1c62705220b840f140c985260a44170922d019200b20f1c40702aa0c82064c62701924aac16a40c98522009431380c90526173c0f1833b096a10945f441e38c4e47b416a41dd833e1b7a0e9c5890f3d0746809880300d901a608d8293004e17fc0348c7283974af46c68651034e2fbc64f41c59d32093a0dec7cb05c248b2046c02903c607a40e68f470bc60232040c1e3010201fc16341b9801e182a0d3d02f05aa00420d2c51d0abe10ba0d1cf211832091c86441a1894e2c320c9c4ab03aa1624198829a830f43247904181893e109c04b417d820a3fc20bdcf4b200905e6428916b0b122b1a0bac3f3103235bc24d417389a20e620b8c65309ba1924450416798960304753864682cb498c75c415d8c9e056e14585a30b55))))) (q (q (q (ReplayFast.packedGroup 6 0x1e62598027123a01dc48788e3123201e4096889880f3009c48e84d1012e161430e86f90e9901de013891d0a5e01dc268800c80ef009c48e807700f247cc03d4079804e247403b83f30962186c09f8079216224641fb807b9292226203cc02709c2247203bc919004e247426880970a5e160c30e86e50df23e9414c81cd14e601d60818032804f0ba43888899004e15244714027804e161448c402785d21c4444c80450956009c2ee88f0808b0ba43cf40278952241c17087d0801b238c4878919004e00344784027921e24642c1890711c612a430e86e50a3e00b4539829d16b6040c194832d0cc22352006c1d50c11001e6c58a14800b38840028075000e011400b4005801a001403a8831000e005c004805310ca1f64299802680eb046c0064005801a001c00b800900ea30bc3af877d0e96035c3058fed089a0ca482e8077000a211c22c87c280ef01ec03c809721c101d6003800d00ea014c3ec8865001201dc710860a80ef001c00b8451004d01d600380171c3a1dec022c0d7000a2202013c02310850036003800d002e011403b8079004e02044404045804e001c00b8009008a1d7c3be80d7025e182c43985e30c8202542268007223e09444108455108d0116003800d002e009c022864100ee01e403a809510e6020606b80810ef5025600380170a4632ec0f98007001201ec03c8ed51b66352c8a081d880eb001c00b8027008a190403a8873012a1dec06b4095801a01dc03c80818d320b7203ac0070c022242022c07b00f214842c0857f10e6161c2c287e1048e20e2013ce21000e005c004812f0c16178c3208005004e11343008367081a03e48a74027808a001c00b85f91eaa01d401380bb05ee2642013c18d1eaa088c74c802726f20b2203acf5500ea020410f8e4700ee01ec3d08d3d1a8608fc0ff8d4c810301dc03d826b1c8e34f46a681ff1a8501d600380170bf201140dd8f5526fa3b545aa82410176264472387a0808b001c004807b00f2391c6d94005800e0024305844d000900360038017001a010c3fd865909de001c03b807b100203fc61787c50ebe1d8c0868e630efa1ce43f780d709160202006c7f91c421eb4003845f1c32182c00787e2800f001c00680450da21d6c0218094808b001c02287dd001a201403a80431fb621ba022c007105a1bd43b08045106a091c04a4045800e00344168f09005a2114255878b0b120422006c007100a01143ee886700ee01e44168d391cca1a6408181cd0dfe32c40064073928207aa006c835095202c461e40078192027c003800d00ee01e405082dd05d21a6437f83091ef60a1c03987ce814301dc03c902d0fc1027e00680450f8901ce0cf87a4808b01dc03c902c800f00342ec86170bda193c022922f000e027c8a38fa30cc601cc2408f6080e70be403980c100ee01e467e8d4701b203741568204813f027c0228fb91c8d027e003800d008a027c67e922f0bda185c2ec8073032e138491891171c6a02442949368813f193c2f68662800f193c2f6800d0cc6011404f922f001a001c24881911339001e917864f0bda185c2ec807500f2451c8c38fa3031e163c17d90ab1a22429c1548cf70bae146c4ce8c59029e052c0038d0702421e9420e87bc808b003432785ed00ee01ec03c80450cc63522022c00d008a027e32786170bb205440a98630808b193c2f6807b00ea01e43318d12801b01ec03a807901da275c07780e11a261e8400691471f463aec9bc400d817e03b407087a100ea01ec03c8d13001a34949b18d62801b01ec070807501da027c694811f13ae1e840c68cf901de349c00680a50142028c03b8637008a202442e8839108e0b941f681190f4e165a04fc0bf13ae03b407087a100f601d45ee8d2500f601d43d0818d19f201e46898635013e029403d80750a8e15543608d0e823f01ec070807501da2e6409440bf93ae03b407087a100f601d403c8d13017e02f435640e181c2047a094c2e124e1047e03a80ed00f22e3c4eb82e124e23922070c0ef13ae44a48c3812918d6047c077918713ae03b403b807b00ea340c6828cff0c6e0114070412993ae448a077c9d701da03bc0c8818b0f422ffc72440ef93ae03b4077920f0be201ec03a80791a261e84744802707b213b432784c281df27d427683d51f8503b60948be301da12cc66e40ed81de193c0948be301360514731809700ee01e40a380ed203e209a0a3c07700f2407c411414581de193c0948be300ee01ec0a2884d105a1bdc7318739091620fa0a2c0ef0252026c5dc864f0bda01dc03d80792462130c6a440ef85c247740948be30caa398c03b807b01de038642e80e1108d03be17091dd02522f8c32a8e63012e026c0a3814501de209c3c5858510a9051e03b807b00f21fe4424802f1cba0b720a2cf09105904a60a98128819312e40648129821a337208fd12322863a22086c07b00ea01e430c8be3023e2e3c0868b98823f2f8c75f861901362e145aa8223002a02fc1d140c98cae01ec03a807901922f8c7988b8f187205247ea8fea823b11dc32b8ad8819311b4972811d019201dc03c811f205a1f3208fc4b90cae4aac0ab8518823b01d403c87a5105a1bd4307823900861eda086d1430219046e6178c3f0ec90426021886e81ff01d403c8c2f1c4a08e2077c07700f61cec63d40ed80f601dc070c73b0915) (ReplayFast.packedGroup 6 0x1c2084d2bd021236341b6405187e217dc30b85db037e30640289207213504261f885f70bb638bc028813c820f005c0244099994a185c3288bc5069a363483a86ed189a4dfc0af877e80a3014430b920a80ff3d1403cc07f0cb2003c305844d00f23f1c37440798212043404c800f0dd6041c03f80430c160f8c03c8117235e04645378301154a180c3eb411988aa2ad458387b51e91045e00781e4821b026403f8043001e182c37580d508c22442084c367020f026403f80430cb204bc2f185b3001e182c3758b3f1692160c083836f0586003463c886906820ca48e784a51f15041e09785e3001e182c3758aa108aa14d458180231329026603f8043001e182c226812f0bc616cc26892ed2726135c7d4826519ea323c23088a3060632247c5407f80fe04bc2f1800f0c161bac04c8b3308be245a04cc07f0132180407ec367010d026604c8023001e182c09785e30dd603f422d810706ce26540298b3e820f0354029895281fb2cb402989868133003c30586eb0fd101fe007860b025e178c0e5807f012e0264017845504ca0d9c59389d5165d026604b81cb001e182c09785e30dd61804228845b0fae0d9c91589d515fd01fe0e5800f0c1611341f8802300fe116c22f82650dda337c96c830d0652040c675809880ff008c0e5812f01fa178c03f897f164e2d3c171871080ff014c03f40fd8396003c305812f0bc603f401181071486014c49b410788be22fc0f888bc81fb003c07e4005800a0bfa07fc0050d55035e56d821912c101be0ea852f04ca003c36e806f0ef60a3a037c5fd0a5e099400786dd0ef6035c0dc806f04f503de5b181f68157151c14f89df022e4d7c05586ef055e1bf4364825901ee1afc72d8ee3036206dc55586f081ef2f7477140ef87f2019206cc935250a25ca051c52f01b2077c2ef81d501de0364319800d0ad609fc1b7864f17de4aa46c3832f014503be319800d01ee15742ef80d903aa40e407740f98c9e17b430b85d902c903de2ef80f701b214bc51d897703ae077c1438d7a81ef18cc2b5800c81df414c58e90cd12f1036682b815d0c660b844a48d8d01de431406c40ef8a5e3ed432785ed02ce30a4070c0e9011e16e206cc0a10bda184c04b844d0c9e036401788e7145200f428140d9801a036405085ed0c26113406440d9814217b432788f501b2028400681a10aba4af447c40c983aa056204fc1d708110036050809f001a09949418b19257a08b42448b20801b194430b8043001a2a1c5058a7f22ea168454291270192232c0cf80e120c212a42b48a6281c316142c38a63128e2f14153834d0491032653f85ed0ca229c424680c2801b17dc0649283147e038400640ed8b0e2312070c04316221944246827915d103665878a3d15ce123447d40c9808636c442c8857109620a42f68c350b0a1ec45bd883a818f19440ad40bf9772072413b828b0b55028e4b2840115cd027e051809f04ca298c0f48043039a29fc2548fa50b0a2a1204fc0bf018e0a84021884f1572002400b8b17186216147a3809f1391031e05f80c7039a07a455c8b0b23e2002458b85851e8e178c1b38b14818f0a5c3728785018e0b9c54b40c7817e002400b911d08be069c47b40bf84123da2051c0a304ca1bb432280170012031c04b80bf0192114486e80d912ea161c58b40d980a64ada064c96500a62b8a063cc310bf212fc7d088ab0c96136c0b980c0817f2c2c0298972814712fc0518b5f0776363489940a3848e282c4a384711509027e2338a6480f3290403c8b2501462a2405f809f163502fe0028079164a17cc0518a8910b608f447f917f15d62c4c0828453033e029435286ff0e8a04d455b830b00b61414821817f04b60f2424140a180f22c9405192831511027e04f80c715d501e603c8b1b0c02217c02180cf012e0284575407980f2014c4be4079801202fc58d8247017e2c6c0f481cd019246bc5608079164503260518041151102fe0ea809f1e022bac01189e68147028c05f8b250ada182c3bd874f01922c6c0ea80d8819302fc1b78086817f032457580bf01c1032652080c901c223fc03185ef014632942398ac11626041c0cf87470d4e4ac409b40e19636032404f91ef15d503260648b1b03aa032458d8b1f0aca0a5c370875301b3414c59140c991fe018c58f856501460dbc6e78cd108d22bac05fc043162623fc52080b1833e041405286a51ea102960828fbc814723fc230845d164a415c589409f83aa100c42f80a3013e186c24f8097023a23fc8e192e71511028e59292d10143498447f409fa5062a24197856b024a041447f4081968a1344595407b808646ea03cc5851f4901de00688c2807f001401f40278b123e92006c07b00ee0b8403c800d097e009c3288080804f01dc013807900f6003404ad049265a0aac2d4407980f60b8401386590972256403c88e301364cb460984db010314e448e4079923201dc487802711fa12941c8918122a901de03d8077048e238a03bc02711fa010c48384a100f624643e0858507221e343c5873905c2106447883ed01ee143c95e81cb045a17ac457402780ee243c013891d00f2020408182990db63c2448c9219129204e416f88988103134448384af10320ca41a3834d0186238c562894907be12a41c788991ffa163438c876e80f301dc4878079048e01ee44c84711231)) (q (ReplayFast.packedGroup 6 0x1e6454e405380b202740298547000e0b8400a80d50156322c5f38301015b12fc29c40ab800e005406a855f00b2179c02981d513aa19e45094059800e01640378aa500a6037204ec007002a01bc02980d5013a06944a985e703aa02b40558678815b07549b789528157163c003865523090276029892f011e069406a408f802a001a037c007002a0992029c00700a6016600a80d480a7186c7c94007800e014c06f852f00de005a029c05301aa023c00b800680a7001c00b80790efa02ac02987270e6a005c03c877b1cf604ea029c00700a614bc04e809700b2001a055c007002e01e43bd852f00120c04389809703ca26d453440719e82066c038409d81aa09940038e7512a501c617488ba80df01bc06a40119f520092003c07112a2001c00082a2800f001c543809d00862a44250807112a20b840438247002224a4083409d84ca01c44a88a15074202742a48a6c813b09941d08a1501aa01c44a88007150e12940e9408f8396021a038ca1500e20994047407180e228540e5808f87421c42038c007150e0a8c68e8043152212847b18aa2800f023c4a8807101aa075c14b8e7b0dfe09940038aa680e3023c4a88043010e4af43288051045a2a8c2fb809700e1023e0478a6d0c3212cc1708a6b013a144c06a409d94da27e4254834f1521023e04782a3103e137c0118755185203aa047c81f010e12c413286510002032c2fc814319c231da03ec065004a11d457d4065809e23ac017819f00ca25a4073920880cb23ac017819f00ca00bc04b802515f62be48e0906080cb00944fa8afa80bb072c00b4025804a005a02ac2d1149d009603c877b004a01540e580970e262e04930805d00a6160c44b405d9126161c486405598620094170922d02623634862828d01c101262a68712804b005c03c877b004a30c445585f709b6010c25c861705c203a48518fb506ba311c0608ae1011e3db2012c4d10ab23f1c12687cb0e25007e25b84d11f96306c6098e2c802b00540238fef0caa4e049c885f30f76395c68f846f1b9e007c74b85db0a4602ac21e401f803e3a4c69088751971005600a92b5048e394c32a809d0aee2e32010c043256a025c01780150a82394c0e6832901a20a5c2f986e31cee1cbc226903d2132275c47a40158a46149432a8577157500065dc8003002a0004166801703f208b402a82fd0bee2a0c084818f1b1a031c5f0894905c23fe430b80210bb60c8c1b68f611e2e002c1fe81010896068c0b0804880030b340fc8001002e08b402a8c45135a371c032854b1b920f6c614820680430b845dc85d50b92174c9b482951ca603ec2258abb0c4e29aa00ac0031ffe03f2001cbb90bb6000c0088021016a02ec05e8195032e138c8938015004a017400b89ad059a07d40008dc700ca148c04e83aa80cb1694116854b1b9101762ed857d00ce148c0fb40258caa17c443c8fcf08620b2c03287da80430044001804300420dac276861901dd008601085410a4a002c929402180220b840018bb9039a076c02e80ad0042009403e811701ee1dcc0338016815b00440218003177201741ec807309d9017632a85f110f21844733843b05960b247678b6b0b5500465dc8651018e02fc0e584eb002e0b2c0fa82fb14062d3c116805501e1000e00186510022172499a84eb18ed00460018bb90042072c14a40038086000c05680b5016e02e427684b31029000e02e82d5010e3c5c008800301ea03ec00b82fd135a1ea403b405d8ba602742e486550c220b2c849836900b904662c28e60822f08b4441887f100e034e2f380d2821b139c235410794da28545518585024501ce30c84b30eae0b8403940ed92920142073cea91755017632a805d2719013e0768107145a039c08689a1020e28b40278a2f059a22c4025410d81da041c0e58a2c81db045c499810d146628d40768097012628c208bc10d146628d40278a2f022e07342b191f8822f03b40178a35022e13145148619021a28cc08c8a2d0eae07a208cc04f1462043451980ed012e28bc8b2915d0ef5045e0868a33146a013c51785631d6e43e2086c10d145a041e0ea8106821b28d4076802f009e28bc75b810d09824a0c50488b71b9e15940318cd5267e16940d78365199d04360278a2f146228d475b85e701da025c4f5926f126616141238a18820f013c517855f1bb228c2076d057020e28ca027c04f146603b4083c043145a0ac4518404f81da17bc8bf8a09008628b4796856b03aa013a076ca31012e03b449981071f4a16142c18a19048e28b2083c1cd197634fa076c5871f4a07340eb8cbb1459013e51889cf0bb21fc40278dd91459013e2918cbb013a013c1b49093087900ee170803a81cf072c04c40dd8abe275204cc2cb140501c629080ec808f039c0e580170bee1944165861100e24af411680550002363402181070652026468f8051012e176c0238a5f03da3b2c0bd81cd183214f44ed810921ce22b406e81032649039e0e580170bee1944165861100e24af41168043000201440f680e6820f15147c68e531832319402685c5266a01c495e81cb0ca20b2c17a861126fe43cc0834109a66a19440b340998ca217dc00180990f9216c204cc6170bb6151472985d124b101c68658651257a399a028c0991b1a4e2c8de80430396005c04c92b5242a47a40288fa70fbd01460288109067e) (ReplayFast.packedGroup 6 0x2d1402480a6816b386c7d2878b0c3a2d5c78486e503360b6445d822705c22632058c02d15f502b65a28afb09de020400684a31f76185c024898d1ec62d02051ca5101562cac4c68ad11f7e296405180ad15f62edc70d86f91a563e92051cb2b15a21294255800d15f6119405140ada59e31d2055cfbf15a212a42848fa4814f0ba4170802d012e043c8dd812281472cac04087ff0206028c36d829881473c2449d813923a22942050c619009102562a4807a812712cc0ba8162811f324c2428cc280eb0a5c14c81cd00e90236229810513f5006600c86ce80df006448d405b8032221202cc01918b1012600c90a2808b006484640398032385a019c019180d003e00c8d88801b003c00680950066003c00380391479003e00787290091003e022800d00b60164016800f00de00bc9418007022a0322037c045033e01240ea8e0880b301644ba8045001a01bc226846f08d2001c064896480df016c06c897300b2011400689752506001c0ea81df08ba018c6ae90bd194d016e82b800c80b314bc0074049801a0284051800e808b00340248045111e23ec02c81d724b5016602c800c808b0894170805b008a02b446d4045911e0e9c47d802d0089016e024800c808b236c0068045009302840518058808b239c2558585008900861748122801f003400a8021001e25d447b8b170092016c55c8585005a2b8c4e4928e80b70b8425c85388093003423a80a08043003c010804900b625d40168ae3016223da02dc08f0019012600a800c804300344b98021161500ce941800c801f003400a8471162d00360538033001e028401280ed001a278403c877b0eba1a644a489750092194458b82190b0e148416c90cf0af50036024800f001a029c2b080a1004a252407685350169012600780a1014e00944a4800d0092159c0f8853512ed0126019800f0142029c012894901da28e44f08975162a01e45a7877b0f0a0b8c73d86990e0636d2019c86d014d003e0538017014e00cc22280490066161c31980a70126003c0218087012e033c84785690119003e01980490432029c007912d147100ce037805b05c2029c03c877b0d3239ec007829705320734081839b03d228e401984b900e101be02d82e10092029c03c877b0eba1d3c00785e101b6012405380790ef61d3c0078fed0652160c28f86991cf61de42f0871321a6127c03880aa80b724d402480a700f21de46fe800f0c663d040188e7f0b2225dc03784f716fa03f402d406f814e25cc021806f12e9012602480a700f21e143818a3d1b1625e2024c02d01760b8405380790ef61a6473d800f052e0a640e68103073602f403f8049093e01c205ec0a7017a28e42c48a1a817b01e43bd86991cf6003c2f082e900e2189c49340bb814e02e603c877b048e07a405bc1cd0db902d64bc80a7002e01e43bd874f001225d47f683290a3e39ec3198025001a49e44ab91fd053102ae05388b9009e10d450d406f80f21dec3a7800f0a5e0754829806e8067029c0048b170dd6416c8fc877b0206073434c803315720e2c054c5850e25029e0538b1903aa2c840538b19015602a455f8609005a2ba2055c0a7163225ec0eb80ab001a0a5c73d86ff1b1628fa055c0a7163225ec0eb80a9157e1624196841e814f02a455f80a70b0a2c82053c0a70152010c001800123d228fc3cf82e305d211ac05040a78152010c8f484cb014e08b454d8cba814f28fc05580a10396029a055c97b0152010c8f482e91d1e2c82054c0a9147e0ba4055854912f502ae0548729147d02a605480a1001a1944076894901562c644bd861b03ae0a5c37086db0ea61d847848863045a17d40668b2081530064050800d06de185c5748077015202d43298e1712f6010c4208b18816b025c055c0a10c8a25ec51f80a7039647cc58c40a792f604444f2409d865e001a04ac0151471023e941800680df25e42228b1680b7186c09591d880b3005447b4019885200641ae8a170bb20b342ed85dd03be303429b823524be0094979805f05da314200cca170b7617042ec801904de09b47a7401986ba4e0472c8e8d1a66176c0ef862b0bb20b545b08b8717ee08d400c81270266067c5e18c5b26ae10ec88240538c32187c04a403785d22d5a003c00720ae014c02c8a11006e47bc003405980b200dc0298007002a099406a9047018639ec0cf86ff1ef647bc5504059806e014c00391ef151900de01b802f011e035404b80c3020a2a3c2c18e60806f023c06a8265006e29f455280c30b062dea01bc059011e00dc04b805b14e2131406a804f000e273c53c80c3089a160c940405b80b2023c06a8037012e001c037880d1416273c54280c3089a07542c1805a80df01bc02c808f01aa001c4e780c3089a0414243887b03260e3c0cf932d140d01be0478037012e035403791f3128901be06a80c3020a114c037894710f6067c497406f8b16276202cc0c3011e099402c403780de02d40558007006e12cc0c1809d1fc632ec291833d014d027606a81d5012e02747d240b593ae001a055c0c300b3014c5508a8d14ee28440828c36806f001c01b805880b7067c3898b571e2a4a0430486ff0e8a0bc417783c900b603fa04ec007002a202a02cc06f00a62a844dd8a8d011e03545088059005a0bb4029894d03ae0774061405980a626ec04780d500de2a8453b805303aa))) (q (q (ReplayFast.packedGroup 6 0x2e22000c099257a1944000921f19e6145a000c01f0c8a000200fc011257a02e400f804b0069007e2c392bd01723e4c023800480034af405c80010126007c025c2cd0095007e95e81fa8003007c0008046803f00140ea80050b124af47c080b8802f007c00b404d83ae160c8e6917306521b84711860f010a0ef411d40179f5211d426880ab0bee010c002804d002e0244008851f0b06194405d88c0809b11d4268800d00220e4423a8011008600149c992ed0f36001c02680b90b1e157434a404d8022001c29784d10f364bb47d4800d0b1e02e42ae8017003e02c46f481d70121007e3cd85a30bee363425b8171003d00de1ef8006806301440c9803c802301bc016801100e200c40338037001a01b40398055016602a425882e9010e22445588b5f157a02e41e18527009a179c5068fe5098218f451387a280e701b401b800d00e20044018806709660b840398539016901fe050800c80db01b4037c05500e2004401882e90e2201c2036c06f002200c403882e90a9201fc255879e806f00dc036806f00b3381403b4037806e016402180b280b301bc251803700aa010c8f38004806f01bc251801100e200c417482e1097201643c5861d006e3c24372819b11750166008803100e20ba42a4807a800b001402c407b800a01ea05dc00501ad01de00280768027001400940b9800a08b205bc0050a6d02d600291ba816700147cf40b1800a20aa056c00526c102ae00292dc8153001490a40a7800a20da051c0051565024e00289cc812300144b0407f800a2b6a03cc005144901d60028ac880e3001452d406f800a2c12036c0051669019e002887e80bb00144b74057800a24fa02ac005132d014e002899a80a3001456f403d800a2c2201ac005125900c60028b4c805312847d24011800a21fc0088029039601648f989bd132d00a60028a5b0ea200a40008030805300140088a5b00b247cc4cb864523761e7a008c00514b60044014875100631c444cb4029800a00a452d8b35002212a4500816f15b500a625c8031005206ac4504031897206b47e54029800a21fc99b40178c2e0122008c005002e2cd400884a10145005e002887f0ab100460028b350022001443f8017137a009600281cb1f3d005e002879f1f4a265c0e581d700b10046002849f0942003403b90c3033e3d7a004cfe50019001600880050c02021c012801700f21dec73d8009005200d401880bb157900d600280b9002d00c684a81e8805318040438db10379009600b860100220024002808700fe025c05a86ed005100260218005802e009400880310092014c01e8011004a005c002803105c201e43bd86991cf612e400480350aa201c402a4035807a004400680790ef237f43bd86990efa1c4c7d680a7143e02ac5694031807a01e43bd8e7b00a202c401a4005807a004401286190092014423d801700f21e1438187791bfa1dec73d84ef007a00d45b880311ef639fc6c5828505120f440bb87d3000901465a1898f08e2294a01ac03d1285009601a82e10022002401e801700f21dec73d8699004a2cb403a8057093e01c45214025802e014400b80790ef237f43bd8035002200f4033802500b9019e00b803505c20044300809b16fe12fc2038f551a120a44033405d80ba293c0548a1e80bb01e43bd803d0e26154403c877b0d3239ec170800905d2443c00684b300e1009601e861b0049015e008803d165a178400481791e8d014603c80b70ef500d60088051012e005c03c877b006a1c4a028c01700f21dec73d876d0ef237f400880510dda001c22d8057006b326c03c877b0d3239ec01e9209131e262c01a933280af00f4008800900ae294c11a91f880af00f45be8b4308e2263a028c03d12be1c4c012c4a9238e01b450f4011804a005c03c877b1cf6014402e894900221db2028c0251292005c03c877b1cf6482402880571936009405e86ed000e005c01e87d51bf6040c0e08093015a02cc04883a500de2182056c03d0faa04c2049c7d5015a04c2037c0250dda194403c87850e061dec34c806f05c611ac646904e80df0b6c18581390336024a02bc025017a1bb400380171862194403c877b0eba1df42fc803d17921c4c006822b07e604fc079806f18ce030419d90930122369c312838f0a3602fc4c585791bf6163c08180572572300c0bd904e817f005c9ae8078817b005c03c877b1cf600f44af871309521fd2028c051004902ee5af8c1921e6319205ac0ed019d02c632c80790f0a1c0c5b88f3d006102ae8e88e7f0272130423f90b1001900f601e80aa815b02446d3406f897a01bc605881881571dec03c8016814f01fc96889c8812b0cac00340818c42101c75f816880b329440408059114e2d1405380aa80b302044538059001a12e404a80b5094a128c5688afb0a9231d4081889d092d025604088a7012a020445380ab8e222632051c00d05c619443954081810218cc7d480ac8103020403b8059001a2cac70280b081032d045288471131901662598a5100b202ec5688081168a229c05180b5005a12ac57d408181762b4402c875514a212cc438863309c2430c0408139095202ac05e8e611f4a0b8c08181cd0e56308c3dc8c4a8177294425980bb0c661384861808102720a9405ec53f033e243a05dca51168a229c2a4898d0e52294202ccf9f14a2186417080590ca2) (ReplayFast.packedGroup 6 0x11c529805f020a0a1c14e86e11cf61b1c37f8ab7165a015404c800480530044035801b00520ba401285e7011218ec143879d014a224a035c011003624e40128083149d00a601480230036004407240298046013c01285e70cf1006e011801b009e00a42f3802503aa19e2014c01b005201ac0008023136225c2014c01b004600040148ab480d7008c322855f26ce2c1a00dc0430a5e01ec0008103020a006c4d8889b05c200a447284bf00d600e404d839b188205ac03690c9035601c200dc01b004a179c03d810503aa0a5c33c86e11f8a221a00dc04300f6040c170807f097e00e404d8c41003605aa03fc0250bce01ec08281d50abe0a5c33c86e1116a1d4c192407b8016157c28e809d056501e6021834480ef131493e406980da01a2039c0430b6101be8f3888680d7026c17084bf18820e6c0b589ff10ee4c9c864806b0332421200ec023009e00ec34f8cc700720072019c09326cd00c6011896c805316247c9402580864602010c0230026025a007c4210049000e0128053003e21dc0018e590c1a16c2001c02500a6007c993860d00020c6c0019049253e00e2001c025003e014c000831b264e21dc306804d000600cc2e780291d91000e012804d00a61834008801f10ee4c9c16580010636000c170922d0b621a0c361802100de00c420383f5001d00c60128053003e4c9c039860d0b621c040c28c8d022600c4003400385c2000c94f80af044600cc7d9402980524d7a00fc01f00a500d6082803480eb075c833406980de016a032c58b013d01760118354803b027404a8a1e80070074001405b99ba000a02cd2e30005015e7ae800280ab45fc0014053939e000a028c5f3000501362f780028087195400140318aee000a00ac00300da00540188968807b113473b8002806301bc66e402b85960096820800280433b44001401f88da000a009d0570005004600a800280174a0c0014007800e002c0088013010a01a464a40139bce12146a940118142021c047400b801602840438cc4801733340428dea800f02cc6aa80070175002608280a50115001603182148007008c00580110006001400f805c800b0004001803d002202b438840038022002400180130db61b9473d8dfd0dfe010c0028bb70c3a128c036804900420ba47bd8b71033609fc0638091195218fc02a40218086001400080c700a5004e14c810500ed004602780090016010c0028011094601b402480c700ad004600580030c3a1b9402180108017000c04b861d0dca002c008d0470009002e00180970c3a1b940058296801300240088057009e000c00981ef012e008403c40118012013c194800324121b843728761176e187403c809717f2010c1c78005184a0042004c001001200f4174801f0e22017200fc001007a0ba4001810f0f3e028c04b84a500fd0026000800300120b84009809703de007c010c3290662001454d8544803f00840284013809201b403b84a3251d002619480010006007c0048013000a009403b8105002200ac02983bd26dd00ae000804d24b600c2012c003012e00aa009c0430025007e5bd8076801307342a280b680070094054802500b2004405a8585014e000c0048f17003d016602c80250182028a02cc02500b2030403d8074804b0094002858300210096032805b048e0004012805280cb091c012805680b7016c03280110a8a02e40e680d28157008c04b404181621cb2016c09500fa4262011c02d0082077c01192b505a60104000862f05fa02ac6be40bb9aae37c42428dee8083010495a801e80834ad41f886ed0082119c05d89ed068e38bc09e8181020607340548be481774ad402080b7256a001423383f119be4b641948103239a0042034ccc9090a3332011c023002a01a4085806900460d4c83940698046007c1f8802308ce0d9c717834700d24092011c4bd004611a473c40238186008c08180bb19be0ca40088005016e473205dc0c300460b5403b80b703be3fdc05d40c783ae4b2400840c3a5560fc42168329000a00440ea92c881831614008400b839a002c00f40bf80fa277205ec3d700e500d601a889e8177018c65140b399a60fec64b40b18e32038a055c02d016d001e1ba800681430dfc003406380c6001a04cc565000d024e2b58006810f0dcc003408586f2001a040c457000d01f6227800680e711ec1d1407188f63a22006c4d3001901be259800c80db1864006401d802a0072033c2e101010196000889080b7000455840558cb216ba023c07d15f900d6297830280530c9c02d40258b0e004200fc001010d005e526936714a9000632885b10002072c00f800d000217e495e80170ca200a401a80251cae11340238065009601540828f5c80ab224c23888bc809724347028b28808f012c0ea809700aa0a5c3708753008e25b47028896808f162c86680471225015659789b11305012e04b81d50b063e92023ccd7009e05f49324025806a005c01480970002009405b8fa4806b000414682e11f6a04c2014c9490002203c012801f001a005c05b80290025007e270801e80574d5c7d2401f8ca200042fc8ce10b623e140bd801f0396005c61892bd08d60be46998035055a0aa4015928301f100d60ef8611002602dc179402b8002072c0ef80170406004a00fc6510b6200047c2828d0bf23384490810d18510076015801d26e6)) (q (ReplayFast.packedGroup 5 0x12c3d3841511b9003e006809d000a014c226800f00d2426439886e5208d003e006809d000a014c226800f00420192007c021000a014c226800d013a106c0828033112d00360008013001a00cc00740138012005400e8013006e010c14386d480270014004801300d20074029844d000602ac01784c500f200a40cf92810d9600e402040158012001400180150126018c0628033006200ec34f8c9d0092067c017401581264d9c0154005800a009c0168009000a009c0008015002e024c03180c5003600d44ea8024806b01a400284a5021e00f2013c001000a00d404e8051122e0754049805500262254055890300d2009c03e89dd11bd01562c5807480a300d404e8081020a0a6420d86e10dc6186c3a9872f082e16dc3444035800a242c0408105006a35140344035800a2cfc00487291311008e0118034809f008c0c3402f804600ba021c02301c9006602180230031011e02180568073010c01c40418046470201fc0430b5100f60118aae806f008c4b4402d804623b2015c02311dd00a601188ea804b008c57f401d80462be200dc02312d5005e0118af6802b008c581400f80462c1a006c023008d0026005802300120754027809d0126003464d9066801b008c02180090126003c006800300722574030801c801f0014004800b0126005a006c00b0026008c004804f013a025c006800f00fa00dc5118583002a479c49840158046013c03481d516b1003e0118043009e02740028a45143a014c2268a47001e16a4034858f012637a2006c0230012013c04e8005001a291450e8053089a291c007806900824262007c023148e1fdc04b804f126e075c01f90e6801b00240068023012e013c5118583251e22d2006c00900020034011804f013a01a4011804f00fa025c016872d0e32038c03b8a5c801b008c0048589012e008c027928f00dd0026004800114a5002645e80230086013c0828005149a000c02687fd0012003c00a84b70b7a44c4654853b1852015c00640158046290c004800f009e002c05f8068801f008c02781051936003c04b8e60801f001400f8a4c8013008c527804f020a287c2558118800b008c021801b000a00240278011000222f452981050bce003c01c8a1f095601a40248a43011a002c01b400f8046013c0368a4f07da0a642908b728013008c002801b001e00040088051005600540238b2d033e114c0148008802b008c11285e7004a0154017819f007a133400a4055804a02943ce82e91ead00ae01580050092016404c803b0d3d01460088001000a006c488890d00d22ab408788dc8053002c03140058046006c014802b00a20004008898f1222) (q (ReplayFast.packedGroup 2 0x1e488890d26da224a002c01f0009000e002800d00060134034801300ba001c024803b0e2a008c023401385c212fc01c809b0032019a003c05d00d20014029804d007600fc2cf80bd002601cc21b85550866001c38b805b008a0502009c04f039a0014029800d00d20fb4007844d000601cc12281630272) (ReplayFast.packedGroup 1 0x5801100120034000800f000600140558007020a398424e82e91d66125c94a90a114e9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30608 : (runProg 6 (evenMask 217) (s30608,get4 s30608 0) p30608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h64 h76 h78 h84 h90 h93 h96 h99 h104 h107 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s30608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4455 u96 96) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z973 20),(R Z5504 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2128 121),Z6336,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3071⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4719 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1183 20),Z5681,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2302,(R (R Z6684 u104 104) u116 116),Z2302,Z2302⟩,Z3380⟩,⟨⟨Z436,(R Z4883 u76 76),Z436,Z436⟩,⟨(R (R Z1603 u93 93) u96 96),Z5781,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R Z2475 u64 64),Z6926,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3616⟩,⟨⟨(R u7 Z723 7),Z5293,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1838,Z6040,Z1838,Z1838⟩,⟨(R Z2745 u61 61),(R Z7528 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4511,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5603 u96 96),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2171,(R Z6412 u28 28),Z2171,Z2171⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z308 7),(R Z4802 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1358,Z5701,Z1358,Z1358⟩,⟨(R u62 Z2351 62),Z6795,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3428⟩,⟨⟨Z547,Z5211,Z547,Z547⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5833 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2518 57),(R Z6997 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3692⟩,⟨⟨Z778,(R Z5433 u96 96),Z778,Z778⟩,⟨(R Z1920 u117 117),Z6092,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2859 120),(R Z7594 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4571,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R Z5631 u96 96),Z1108,Z1108⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z6488 u116 116),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3255⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4834 u76 76) u96 96) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1389,Z5731,Z1389,Z1389⟩,⟨Z2401,(R (R Z6846 u28 28) u116 116),Z2401,Z2401⟩,Z3503⟩,⟨⟨(R u78 Z632 78),(R Z5246 u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1749,(R Z5858 u117 117),Z1749,Z1749⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7322 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3756⟩,⟨⟨(R u65 Z849 65),Z5453,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1975 u118 118),Z6192,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2953 121),(R (R Z7736 u28 28) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4652,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1143 7),Z5653,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2262,(R (R Z6564 u28 28) u116 116),Z2262,Z2262⟩,Z3326⟩,⟨⟨(R u71 Z366 71),(R (R Z4855 u76 76) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5761,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u107 Z2439 107),Z6889,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3568⟩,⟨⟨(R u78 Z696 78),Z5266,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5990 u28 28),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2674,(R Z7413 u28 28),Z2674,Z2674⟩,Z3806⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5482,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2052,Z6260,Z2052,Z2052⟩,⟨(R u57 Z3019 57),(R (R Z7766 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4467 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z980 20),(R Z5588 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2145,Z6356,Z2145,Z2145⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z269 u14 14),(R Z4772 u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u20 Z1199 20),Z5686,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2319 u61 61),Z6708,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3386⟩,⟨⟨(R u78 Z473 78),(R Z4888 u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5788,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2487,Z6950,Z2487,Z2487⟩,Z3633⟩,⟨⟨(R u71 Z739 71),Z5298,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 Z1853 99),Z6048,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u62 Z2789 62),(R (R Z7559 u104 104) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z5609 u96 96),Z1079,Z1079⟩,⟨Z2185,Z6436,Z2185,Z2185⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z315 7),(R Z4807 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1368,Z5709,Z1368,Z1368⟩,⟨(R u62 Z2362 62),Z6803,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3441⟩,⟨⟨Z553,Z5217,Z553,Z553⟩,⟨Z1712,(R Z5839 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z7026,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨Z783,(R Z5438 u96 96),Z783,Z783⟩,⟨Z1925,Z6104,Z1925,Z1925⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z7630 u116 116),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4623,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,(R Z5636 u96 96),Z1119,Z1119⟩,⟨(R u107 (R u99 Z2235 99) 107),(R Z6516 u104 104),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,Z3260⟩,⟨⟨(R u7 Z337 7),(R Z4839 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,Z5736,Z1393,Z1393⟩,⟨(R Z2423 u43 43),(R Z6869 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3519⟩,⟨⟨(R u78 Z680 78),Z5251,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1753,(R Z5865 u117 117),Z1753,Z1753⟩,⟨Z2618,Z7337,Z2618,Z2618⟩,Z3762⟩,⟨⟨(R u65 Z856 65),Z5459,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),Z6212,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z7740 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4208⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4668,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z5658,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2271 107),Z6588,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3339⟩,⟨⟨(R u1 Z389 1),(R Z4861 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u29 Z1557 29),Z5766,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u107 Z2444 107),Z6893,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3574⟩,⟨⟨(R u78 Z702 78),Z5271,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6000,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u20 Z2681 20),(R Z7452 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3824⟩,⟨⟨(R u20 Z919 20),Z5488,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z2056 u56 56),(R Z6288 u116 116),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3031 57),(R Z7806 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4485,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z989 20),(R Z5593 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2154,Z6380,Z2154,Z2154⟩,(R Z3119 u116 116)⟩,⟨⟨(R u78 Z288 78),(R Z4777 u76 76),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u121 Z1276 121),Z5691,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,Z6767,Z2336,Z2336⟩,Z3413⟩,⟨⟨Z514,(R Z4893 u76 76),Z514,Z514⟩,⟨Z1659,Z5821,Z1659,Z1659⟩,⟨(R Z2502 u104 104),(R Z6972 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3656⟩,⟨⟨(R u71 Z746 71),(R Z5303 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,(R Z6062 u28 28),Z1879,Z1879⟩,⟨Z2836,(R Z7578 u28 28),Z2836,Z2836⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4539 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R (R Z5613 u96 96) u117 117),Z1088,Z1088⟩,⟨(R u107 Z2216 107),Z6452,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨(R u71 Z321 71),(R Z4812 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,(R Z5713 u117 117),Z1375,Z1375⟩,⟨(R u126 Z2382 126),(R Z6813 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3449⟩,⟨⟨Z561,(R Z5236 u96 96),Z561,Z561⟩,⟨Z1729,Z5845,Z1729,Z1729⟩,⟨Z2576,(R Z7128 u28 28),Z2576,Z2576⟩,Z3715⟩,⟨⟨Z811,Z5443,Z811,Z811⟩,⟨Z1935,Z6120,Z1935,Z1935⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z7654,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4631,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u118 118),(R Z5641 u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2254,(R Z6534 u28 28),Z2254,Z2254⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u7 Z341 7),(R Z4844 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5741,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2430,(R Z6879 u116 116),Z2430,Z2430⟩,Z3527⟩,⟨⟨(R u78 Z686 78),Z5256,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1757,Z5960,Z1757,Z1757⟩,⟨(R u99 Z2655 99),(R (R Z7360 u28 28) u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3778⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5465,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u7 Z1997 7),(R Z6228 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z7755 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4228⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4688,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z5664,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2279,(R Z6610 u104 104),Z2279,Z2279⟩,Z3353⟩,⟨⟨(R u65 Z415 65),(R Z4866 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1563,(R Z5770 u117 117),Z1563,Z1563⟩,⟨Z2455,Z6898,Z2455,Z2455⟩,Z3591⟩,⟨⟨(R u7 Z707 7),Z5276,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1829,Z6016,Z1829,Z1829⟩,⟨Z2723,Z7498,Z2723,Z2723⟩,Z3835⟩,⟨⟨Z958,Z5493,Z958,Z958⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6300,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7846 u104 104) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4432 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1032 29),(R Z5598 u96 96),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z2161 u58 58),Z6400,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z292,(R Z4782 u76 76),Z292,Z292⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5696,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2345,Z6779,Z2345,Z2345⟩,Z3422⟩,⟨⟨(R Z519 u43 43),(R (R Z4899 u76 76) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1692 65),Z5826,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u104 104),(R Z6992 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3675⟩,⟨⟨Z754,(R Z5309 u117 117),Z754,Z754⟩,⟨Z1898,Z6080,Z1898,Z1898⟩,⟨(R Z2850 u56 56),(R Z7589 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4551,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),(R Z5626 u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 Z2221 107),Z6472,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z4830 u76 76) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1381,Z5726,Z1381,Z1381⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6836,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3472⟩,⟨⟨Z599,(R Z5241 u96 96),Z599,Z599⟩,⟨Z1741,Z5852,Z1741,Z1741⟩,⟨(R Z2585 u58 58),(R Z7251 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3739⟩,⟨⟨(R u65 Z840 65),Z5448,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z6176,Z1957,Z1957⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z7695 u28 28) u116 116),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5646 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2258,(R (R Z6550 u28 28) u104 104),Z2258,Z2258⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u71 Z361 71),(R Z4849 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5746,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u107 Z2434 107),Z6885,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3534⟩,⟨⟨(R u78 Z691 78),Z5261,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1761,Z5976,Z1761,Z1761⟩,⟨(R Z2661 u116 116),Z7398,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3787⟩,⟨⟨Z897,(R Z5469 u117 117),Z897,Z897⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6244,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7762 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4703,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5668 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2294 u76 76),Z6664,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3373⟩,⟨⟨(R u65 Z424 65),(R Z4878 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1598,(R Z5775 u117 117),Z1598,Z1598⟩,⟨Z2463,Z6911,Z2463,Z2463⟩,Z3596⟩,⟨⟨(R u7 Z716 7),(R Z5288 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1834,Z6028,Z1834,Z1834⟩,⟨(R Z2740 u61 61),Z7518,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3858⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5498,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6316,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 Z3057 121),(R Z4443 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4456 u96 96) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z974 20),(R Z5505 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2136,Z6340,Z2136,Z2136⟩,Z3079⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4732,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1184,Z5682,Z1184,Z1184⟩,⟨Z2306,(R Z6688 u104 104),Z2306,Z2306⟩,Z3382⟩,⟨⟨Z440,(R Z4884 u76 76),Z440,Z440⟩,⟨(R Z1604 u96 96),Z5782,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2477 u64 64),Z6929,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3619⟩,⟨⟨(R u7 Z725 7),(R Z5294 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1844,Z6042,Z1844,Z1844⟩,⟨(R u62 Z2777 62),(R (R Z7529 u28 28) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4515,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5604 u96 96) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2173,Z6416,Z2173,Z2173⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z309 7),(R Z4803 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5703 u117 117),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u62 Z2354 62),(R Z6796 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3430⟩,⟨⟨Z548,Z5212,Z548,Z548⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5834 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2535 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3694⟩,⟨⟨(R Z779 u14 14),(R Z5435 u96 96),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1921 u117 117),(R Z6094 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 Z2860 120),(R (R Z7595 u28 28) u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4575 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,(R Z5632 u96 96),Z1113,Z1113⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6492,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,Z3257⟩,⟨⟨Z334,(R (R Z4836 u76 76) u96 96),Z334,Z334⟩,⟨Z1390,Z5732,Z1390,Z1390⟩,⟨Z2403,Z6857,Z2403,Z2403⟩,Z3505⟩,⟨⟨Z638,Z5247,Z638,Z638⟩,⟨Z1750,(R Z5859 u117 117),Z1750,Z1750⟩,⟨(R Z2611 u118 118),Z7326,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3758⟩,⟨⟨(R u65 Z851 65),Z5454,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6194 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2954 121),(R Z7737 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4047 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4655,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1145 7),Z5655,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2267 u43 43),(R Z6568 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3331⟩,⟨⟨(R u71 Z368 71),(R Z4857 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1553,Z5762,Z1553,Z1553⟩,⟨(R u107 Z2440 107),Z6890,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3569⟩,⟨⟨(R u78 Z699 78),Z5267,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5992 u28 28),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u20 Z2675 20),(R Z7421 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3808⟩,⟨⟨(R Z915 u90 90),Z5483,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2053 u56 56),Z6272,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),(R Z7767 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4319 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4472,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z982 20),(R Z5590 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2147,Z6360,Z2147,Z2147⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z270,(R Z4773 u76 76),Z270,Z270⟩,⟨(R u120 Z1212 120),Z5687,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2320 u61 61),(R Z6712 u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3388⟩,⟨⟨(R u78 Z484 78),(R Z4889 u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5817,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2493,Z6955,Z2493,Z2493⟩,Z3635⟩,⟨⟨(R u71 Z740 71),(R Z5299 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1859,Z6050,Z1859,Z1859⟩,⟨(R u62 Z2790 62),(R Z7562 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4528,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z5610 u96 96),Z1082,Z1082⟩,⟨Z2186,Z6440,Z2186,Z2186⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z317 7),(R Z4808 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,Z5710,Z1369,Z1369⟩,⟨(R u62 Z2365 62),(R Z6804 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3443⟩,⟨⟨Z555,(R Z5218 u117 117),Z555,Z555⟩,⟨Z1723,Z5841,Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R Z7032 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨(R u78 Z788 78),(R (R Z5439 u96 96) u117 117),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1927,Z6108,Z1927,Z1927⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7639,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R (R Z3997 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4624,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u118 118),(R Z5637 u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u107 Z2238 107),Z6520,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3261⟩,⟨⟨(R u7 Z338 7),(R Z4841 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z5737,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2425,(R Z6872 u116 116),Z2425,Z2425⟩,Z3521⟩,⟨⟨(R u78 Z681 78),Z5252,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1754,Z5868,Z1754,Z1754⟩,⟨Z2620,(R Z7341 u116 116),Z2620,Z2620⟩,Z3763⟩,⟨⟨Z859,(R Z5460 u117 117),Z859,Z859⟩,⟨(R u7 Z1987 7),(R Z6216 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),(R Z7742 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4212⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4675,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1158 71),(R Z5659 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2273 107),Z6592,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3341⟩,⟨⟨(R u1 Z392 1),(R Z4862 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1558,Z5767,Z1558,Z1558⟩,⟨(R u107 Z2446 107),Z6895,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3575⟩,⟨⟨(R u78 Z703 78),Z5272,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z6008,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u20 Z2682 20),Z7490,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3825⟩,⟨⟨(R u20 Z922 20),Z5489,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z7809 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4487,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5594 u96 96) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z2157 u58 58),Z6392,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3120⟩,⟨⟨Z289,(R Z4778 u76 76),Z289,Z289⟩,⟨(R u121 Z1277 121),Z5692,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,Z6771,Z2339,Z2339⟩,Z3415⟩,⟨⟨(R Z515 u43 43),(R (R Z4894 u76 76) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1666 1),Z5822,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2503,Z6976,Z2503,Z2503⟩,Z3661⟩,⟨⟨(R u71 Z748 71),Z5305,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1885,Z6068,Z1885,Z1885⟩,⟨Z2837,Z7585,Z2837,Z2837⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4540 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1092,(R Z5615 u96 96),Z1092,Z1092⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z6456 u28 28),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,Z3211⟩,⟨⟨(R u71 Z322 71),(R (R Z4826 u76 76) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,Z5715,Z1376,Z1376⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6815,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3469⟩,⟨⟨Z564,(R Z5237 u96 96),Z564,Z564⟩,⟨Z1734,Z5846,Z1734,Z1734⟩,⟨(R Z2581 u58 58),(R Z7158 u104 104),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3732⟩,⟨⟨(R u1 Z814 1),Z5444,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1936,(R Z6130 u28 28),Z1936,Z1936⟩,⟨(R u57 Z2939 57),(R Z7676 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4021 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u118 118),(R Z5642 u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2255,(R Z6536 u28 28),Z2255,Z2255⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z4845 u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5742,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2431,(R Z6881 u116 116),Z2431,Z2431⟩,Z3528⟩,⟨⟨(R u78 Z687 78),Z5257,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1758,Z5964,Z1758,Z1758⟩,⟨(R u99 Z2656 99),(R Z7372 u104 104),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3780⟩,⟨⟨(R u20 Z877 20),Z5466,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6232,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2962 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4229⟩⟩,⟨⟨⟨Z194,Z4691,Z194,Z194⟩,⟨(R u71 Z1167 71),Z5665,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2280,(R Z6622 u116 116),Z2280,Z2280⟩,Z3355⟩,⟨⟨(R u65 Z418 65),(R Z4867 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1564 29),Z5772,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2458,(R Z6899 u116 116),Z2458,Z2458⟩,Z3593⟩,⟨⟨(R u7 Z710 7),Z5285,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1830,Z6020,Z1830,Z1830⟩,⟨Z2729,(R Z7499 u116 116),Z2729,Z2729⟩,Z3837⟩,⟨⟨Z961,Z5494,Z961,Z961⟩,⟨(R u121 Z2115 121),Z6304,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R Z7849 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4439 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5600 u96 96),Z1046,Z1046⟩,⟨(R Z2162 u58 58),Z6404,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u78 Z293 78),(R Z4783 u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5697,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2346,Z6780,Z2346,Z2346⟩,Z3424⟩,⟨⟨(R u107 Z535 107),(R (R Z4900 u76 76) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1694 65),Z5827,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z6993 u28 28),Z2507,Z2507⟩,Z3689⟩,⟨⟨Z758,Z5312,Z758,Z758⟩,⟨Z1899,(R Z6082 u104 104),Z1899,Z1899⟩,⟨(R u120 Z2856 120),(R Z7591 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4560,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1102 u30 30),(R Z5627 u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u107 Z2222 107),(R Z6476 u104 104),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z330 71),(R (R Z4831 u76 76) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,Z5727,Z1384,Z1384⟩,⟨(R u126 Z2391 126),(R Z6837 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3475⟩,⟨⟨(R Z621 u14 14),(R Z5242 u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1743,(R Z5853 u117 117),Z1743,Z1743⟩,⟨(R Z2586 u58 58),(R (R Z7255 u28 28) u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3741⟩,⟨⟨(R u65 Z843 65),Z5449,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6180,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2949 121),(R Z7728 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5648 u96 96) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2259,(R Z6554 u28 28),Z2259,Z2259⟩,Z3319⟩,⟨⟨(R u71 Z362 71),(R Z4851 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5748 u117 117),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2435,Z6886,Z2435,Z2435⟩,Z3563⟩,⟨⟨(R u78 Z692 78),Z5262,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1762,Z5980,Z1762,Z1762⟩,⟨Z2668,(R Z7401 u28 28),Z2668,Z2668⟩,Z3801⟩,⟨⟨Z909,Z5471,Z909,Z909⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6248,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7763 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4707,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z5670,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R Z6668 u116 116),Z2295,Z2295⟩,Z3375⟩,⟨⟨(R u65 Z427 65),(R (R Z4879 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5777,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2467,Z6917,Z2467,Z2467⟩,Z3613⟩,⟨⟨(R u7 Z719 7),Z5290,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1835,Z6030,Z1835,Z1835⟩,⟨(R Z2741 u61 61),(R Z7520 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3859⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5499 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6318,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4447 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4463 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z976 20),Z5508,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2141,(R Z6344 u116 116),Z2141,Z2141⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z247,(R Z4769 u76 76),Z247,Z247⟩,⟨(R u20 Z1187 20),(R Z5683 u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2310,Z6700,Z2310,Z2310⟩,Z3384⟩,⟨⟨(R u26 Z456 26),(R (R Z4885 u76 76) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1605 u93 93),(R Z5784 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2480 u64 64),Z6931,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3620⟩,⟨⟨(R u71 Z733 71),Z5296,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 Z1846 99),Z6044,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u62 Z2780 62),(R Z7530 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4516,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z5606 u96 96),Z1076,Z1076⟩,⟨Z2177,Z6428,Z2177,Z2177⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z310 7),(R Z4805 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5704 u117 117),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u62 Z2356 62),(R Z6801 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3433⟩,⟨⟨Z550,Z5215,Z550,Z550⟩,⟨(R u65 Z1703 65),Z5837,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z7003,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩,⟨⟨(R Z780 u14 14),(R Z5436 u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1923 u117 117),(R Z6096 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2877 u117 117),(R Z7596 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4583,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z5633 u96 96),Z1114,Z1114⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6500,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,Z3258⟩,⟨⟨(R u7 Z335 7),(R (R Z4837 u76 76) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,Z5733,Z1391,Z1391⟩,⟨Z2404,Z6860,Z2404,Z2404⟩,Z3509⟩,⟨⟨(R Z651 u93 93),Z5248,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1751,Z5862,Z1751,Z1751⟩,⟨(R (R Z2612 u116 116) u118 118),Z7332,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3759⟩,⟨⟨(R u65 Z853 65),Z5457,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,(R Z6196 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z7738 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z4659 u117 117),Z163,Z163⟩,⟨(R u7 Z1146 7),Z5656,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2269 107),Z6580,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3333⟩,⟨⟨(R Z386 u104 104),(R Z4858 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u29 Z1554 29),Z5763,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2441,(R Z6891 u28 28),Z2441,Z2441⟩,Z3570⟩,⟨⟨(R u78 Z700 78),Z5269,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u99 Z1797 99),Z5996,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u20 Z2676 20),(R Z7444 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3809⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5486,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2054 u56 56),(R Z6276 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3022 57),(R (R Z7768 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4481,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z983 20),(R Z5591 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2149,(R Z6362 u28 28),Z2149,Z2149⟩,Z3116⟩,⟨⟨(R Z271 u14 14),(R Z4774 u76 76),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u120 Z1224 120),Z5688,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2323,Z6713,Z2323,Z2323⟩,Z3390⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4890 u76 76) u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5818,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2499,(R Z6961 u28 28),Z2499,Z2499⟩,Z3637⟩,⟨⟨(R u71 Z742 71),Z5301,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6052,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u62 Z2792 62),(R Z7564 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3874⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4535,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1083,(R Z5611 u96 96),Z1083,Z1083⟩,⟨Z2187,(R Z6444 u116 116),Z2187,Z2187⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z318 71),(R (R Z4809 u76 76) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,Z5711,Z1372,Z1372⟩,⟨(R u126 Z2377 126),Z6807,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3445⟩,⟨⟨Z557,Z5220,Z557,Z557⟩,⟨Z1724,Z5842,Z1724,Z1724⟩,⟨(R Z2556 u117 117),Z7091,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3712⟩,⟨⟨(R u78 Z799 78),(R Z5441 u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1928,Z6112,Z1928,Z1928⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z7648 u28 28),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,(R (R Z3999 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4627,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1125 u118 118),(R Z5638 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,Z3263⟩,⟨⟨(R u7 Z339 7),(R Z4842 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5738,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2427 u43 43),(R Z6875 u104 104),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3524⟩,⟨⟨(R u78 Z683 78),Z5253,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1755,(R Z5871 u117 117),Z1755,Z1755⟩,⟨Z2635,Z7347,Z2635,Z2635⟩,Z3775⟩,⟨⟨Z864,Z5462,Z864,Z864⟩,⟨(R u7 Z1992 7),Z6220,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4215⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4676,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1161 71),Z5661,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2274 107),(R Z6596 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3351⟩,⟨⟨(R u1 Z396 1),(R Z4863 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1560,Z5768,Z1560,Z1560⟩,⟨Z2451,(R Z6896 u104 104),Z2451,Z2451⟩,Z3579⟩,⟨⟨(R u78 Z704 78),(R Z5273 u117 117),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6010 u104 104),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u20 Z2686 20),(R Z7491 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3830⟩,⟨⟨(R u20 Z926 20),(R Z5490 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u57 Z2089 57),Z6294,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),(R Z7815 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4488,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5596 u96 96),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z2159 u58 58),(R Z6394 u116 116),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u78 Z290 78),(R Z4779 u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5693,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2342,(R Z6774 u104 104),Z2342,Z2342⟩,Z3417⟩,⟨⟨(R Z517 u43 43),(R Z4896 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u1 Z1668 1),Z5823,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2504 u104 104),Z6978,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3663⟩,⟨⟨(R u71 Z749 71),Z5306,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1893,Z6070,Z1893,Z1893⟩,⟨(R Z2848 u56 56),(R Z7586 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R Z5616 u96 96),Z1095,Z1095⟩,⟨(R u107 Z2219 107),Z6460,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3230⟩,⟨⟨(R u71 Z324 71),(R (R Z4827 u76 76) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1378,Z5716,Z1378,Z1378⟩,⟨(R u126 Z2386 126),(R Z6816 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3470⟩,⟨⟨(R Z569 u28 28),(R Z5239 u96 96),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1738,(R Z5848 u117 117),Z1738,Z1738⟩,⟨(R Z2582 u58 58),(R Z7217 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3733⟩,⟨⟨(R u1 Z817 1),Z5446,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,Z6160,Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R Z7683 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4635 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R (R Z5643 u96 96) u117 117),Z1129,Z1129⟩,⟨Z2256,(R Z6538 u28 28),Z2256,Z2256⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u7 Z343 7),(R Z4847 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z5743 u117 117),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2432 107),(R Z6883 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3530⟩,⟨⟨(R u78 Z689 78),Z5258,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1759,Z5968,Z1759,Z1759⟩,⟨(R u99 Z2658 99),(R Z7375 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3782⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5467,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u71 Z2018 71),Z6236,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R (R Z7759 u28 28) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4232⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4692,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z5666,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2282,(R Z6656 u104 104),Z2282,Z2282⟩,Z3359⟩,⟨⟨(R u65 Z421 65),(R Z4876 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1566 29),Z5773,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2459,Z6900,Z2459,Z2459⟩,Z3594⟩,⟨⟨(R u7 Z713 7),Z5286,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1831,(R Z6022 u116 116),Z1831,Z1831⟩,⟨Z2735,Z7508,Z2735,Z2735⟩,Z3839⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5495 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u121 Z2117 121),Z6308,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3055 121),(R Z4440 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4507,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R Z5601 u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2164,Z6408,Z2164,Z2164⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z296,(R (R Z4800 u76 76) u96 96),Z296,Z296⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5698 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2347,(R Z6791 u116 116),Z2347,Z2347⟩,Z3425⟩,⟨⟨(R u107 Z538 107),(R Z4903 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1695 65),(R Z5828 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z6995 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩,⟨⟨Z775,(R Z5431 u96 96),Z775,Z775⟩,⟨Z1902,(R Z6084 u104 104),Z1902,Z1902⟩,⟨(R u120 Z2857 120),(R (R Z7592 u28 28) u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4564,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R (R Z5628 u96 96) u117 117),Z1103,Z1103⟩,⟨(R u107 (R u99 Z2223 99) 107),Z6480,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z331 71),(R (R Z4832 u76 76) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1386,(R Z5728 u117 117),Z1386,Z1386⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6839 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3500⟩,⟨⟨(R u78 Z626 78),(R (R Z5243 u96 96) u117 117),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1744,Z5855,Z1744,Z1744⟩,⟨Z2596,Z7314,Z2596,Z2596⟩,Z3750⟩,⟨⟨(R u65 Z845 65),(R Z5450 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6184,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2950 121),(R Z7733 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨Z141,Z4647,Z141,Z141⟩,⟨(R u7 Z1139 7),(R (R Z5649 u96 96) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2260,(R Z6556 u28 28),Z2260,Z2260⟩,Z3322⟩,⟨⟨(R u71 Z363 71),(R Z4853 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5749 u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2437,Z6887,Z2437,Z2437⟩,Z3564⟩,⟨⟨(R u78 Z693 78),Z5263,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1763,Z5984,Z1763,Z1763⟩,⟨Z2669,Z7407,Z2669,Z2669⟩,Z3803⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5472,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6252,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7764 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z5671,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2297,Z6672,Z2297,Z2297⟩,Z3376⟩,⟨⟨(R u65 Z430 65),(R Z4881 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1601 u93 93) u96 96),Z5778,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2469,Z6920,Z2469,Z2469⟩,Z3614⟩,⟨⟨(R u7 Z720 7),Z5291,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1836,Z6032,Z1836,Z1836⟩,⟨(R Z2743 u61 61),(R Z7522 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3860⟩,⟨⟨(R Z969 u67 67),Z5501,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6328,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 Z3059 121),(R Z4448 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4464 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z977 20),(R Z5587 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2143,Z6352,Z2143,Z2143⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z268 u14 14),(R (R Z4771 u76 76) u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u20 Z1193 20),Z5685,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2316 u61 61),(R Z6704 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3385⟩,⟨⟨(R Z462 u14 14),(R Z4887 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1614,(R Z5785 u117 117),Z1614,Z1614⟩,⟨Z2484,Z6934,Z2484,Z2484⟩,Z3632⟩,⟨⟨(R u71 Z736 71),Z5297,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1848 99),Z6046,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u62 Z2781 62),(R Z7544 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4523,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z5607 u96 96),Z1077,Z1077⟩,⟨Z2183,(R Z6432 u104 104),Z2183,Z2183⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z314 7),(R Z4806 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5707,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u62 Z2360 62),Z6802,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3434⟩,⟨⟨Z551,Z5216,Z551,Z551⟩,⟨(R u65 Z1704 65),Z5838,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z7024,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3703⟩,⟨⟨(R Z782 u14 14),(R Z5437 u96 96),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1924,Z6098,Z1924,Z1924⟩,⟨(R u120 Z2913 120),(R (R Z7625 u104 104) u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4587,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,(R (R Z5634 u96 96) u117 117),Z1116,Z1116⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6512,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3259⟩,⟨⟨(R u7 Z336 7),(R Z4838 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1392,(R Z5734 u117 117),Z1392,Z1392⟩,⟨Z2411,(R Z6861 u116 116),Z2411,Z2411⟩,Z3512⟩,⟨⟨(R u78 Z679 78),Z5250,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1752,(R Z5864 u117 117),Z1752,Z1752⟩,⟨Z2613,(R Z7333 u28 28),Z2613,Z2613⟩,Z3760⟩,⟨⟨(R u65 Z854 65),Z5458,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),Z6200,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4204 u96 96)⟩⟩,⟨⟨⟨Z180,Z4667,Z180,Z180⟩,⟨(R u7 Z1148 7),Z5657,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2270 107),(R Z6584 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3337⟩,⟨⟨Z387,(R Z4860 u76 76),Z387,Z387⟩,⟨(R u29 Z1555 29),(R Z5764 u117 117),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2443,Z6892,Z2443,Z2443⟩,Z3572⟩,⟨⟨(R u78 Z701 78),Z5270,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5998,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2680,(R (R Z7451 u28 28) u116 116),Z2680,Z2680⟩,Z3823⟩,⟨⟨Z917,Z5487,Z917,Z917⟩,⟨(R Z2055 u56 56),Z6284,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),(R Z7803 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4484,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z986 20),(R Z5592 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2151,Z6368,Z2151,Z2151⟩,(R Z3118 u116 116)⟩,⟨⟨(R u78 Z287 78),(R Z4776 u76 76),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5689 u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2332,Z6744,Z2332,Z2332⟩,Z3412⟩,⟨⟨Z493,(R Z4892 u76 76),Z493,Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5819 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u104 104),Z6965,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3641⟩,⟨⟨(R u71 Z745 71),Z5302,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,⟨Z2825,(R Z7568 u28 28),Z2825,Z2825⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4536,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1086,(R Z5612 u96 96),Z1086,Z1086⟩,⟨Z2188,Z6448,Z2188,Z2188⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z320 71),(R Z4811 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1373,Z5712,Z1373,Z1373⟩,⟨(R u126 Z2380 126),(R Z6808 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3446⟩,⟨⟨Z559,(R Z5235 u96 96),Z559,Z559⟩,⟨Z1726,(R Z5843 u117 117),Z1726,Z1726⟩,⟨Z2560,(R Z7097 u28 28),Z2560,Z2560⟩,Z3713⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5442 u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1931,Z6116,Z1931,Z1931⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R (R Z7650 u28 28) u116 116),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4628,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u118 118),(R (R Z5639 u96 96) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2253,(R Z6528 u116 116),Z2253,Z2253⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z340 7),(R Z4843 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5739 u117 117),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u107 Z2428 107),(R (R Z6876 u104 104) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3525⟩,⟨⟨(R u78 Z684 78),(R Z5254 u117 117),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1756,Z5956,Z1756,Z1756⟩,⟨(R u99 Z2651 99),(R Z7353 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3776⟩,⟨⟨(R u26 Z873 26),Z5463,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1993 7),Z6224,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4227⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4687,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5662,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2276 107),Z6600,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3352⟩,⟨⟨(R u1 Z398 1),(R (R Z4864 u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1562,Z5769,Z1562,Z1562⟩,⟨Z2454,Z6897,Z2454,Z2454⟩,Z3589⟩,⟨⟨Z705,Z5275,Z705,Z705⟩,⟨Z1818,(R Z6012 u104 104),Z1818,Z1818⟩,⟨Z2722,(R Z7496 u104 104),Z2722,Z2722⟩,Z3833⟩,⟨⟨Z943,Z5492,Z943,Z943⟩,⟨(R Z2105 u43 43),Z6296,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z3046 121),(R (R Z7835 u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4431 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4492,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5597 u96 96),Z1023,Z1023⟩,⟨(R Z2160 u58 58),(R Z6396 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u78 Z291 78),(R (R Z4780 u76 76) u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5694 u117 117),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2344,(R Z6777 u116 116),Z2344,Z2344⟩,Z3420⟩,⟨⟨(R Z518 u43 43),(R Z4897 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5824 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2505 u104 104),Z6988,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3670⟩,⟨⟨(R u71 Z751 71),(R Z5308 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,Z6078,Z1894,Z1894⟩,⟨(R Z2849 u56 56),(R Z7588 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4548,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),(R Z5625 u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z6464,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,Z3231⟩,⟨⟨(R u71 Z325 71),(R (R Z4828 u76 76) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1379,Z5725,Z1379,Z1379⟩,⟨(R u126 Z2388 126),(R Z6829 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3471⟩,⟨⟨(R Z572 u28 28),(R Z5240 u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1740,(R Z5849 u117 117),Z1740,Z1740⟩,⟨(R Z2584 u58 58),(R Z7248 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3737⟩,⟨⟨(R u1 Z823 1),Z5447,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1945,Z6172,Z1945,Z1945⟩,⟨(R u57 Z2945 57),(R Z7688 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4636 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5645 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2257,(R Z6548 u28 28),Z2257,Z2257⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z344 7),(R Z4848 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u29 Z1461 29),Z5745,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u107 Z2433 107),Z6884,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3531⟩,⟨⟨(R u78 Z690 78),Z5260,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1760,Z5972,Z1760,Z1760⟩,⟨(R u99 Z2659 99),(R (R Z7390 u104 104) u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3783⟩,⟨⟨(R u26 Z882 26),Z5468,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2019 71),Z6240,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4695 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z5667,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2285,Z6660,Z2285,Z2285⟩,Z3372⟩,⟨⟨(R u65 Z422 65),(R Z4877 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1597,Z5774,Z1597,Z1597⟩,⟨Z2461,Z6905,Z2461,Z2461⟩,Z3595⟩,⟨⟨(R u7 Z714 7),Z5287,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1833,(R Z6024 u116 116),Z1833,Z1833⟩,⟨Z2738,(R Z7512 u28 28),Z2738,Z2738⟩,Z3854⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5497,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z2119 121),(R Z6310 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u107 Z3056 107) 121),(R Z4441 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5602 u96 96),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2166,(R Z6410 u28 28),Z2166,Z2166⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z302 7),(R Z4801 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1341,Z5700,Z1341,Z1341⟩,⟨Z2348,Z6793,Z2348,Z2348⟩,Z3427⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5209 u96 96),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5831,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2512 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩,⟨⟨Z777,(R Z5432 u96 96),Z777,Z777⟩,⟨Z1919,Z6090,Z1919,Z1919⟩,⟨(R u120 Z2858 120),(R Z7593 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4567,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R Z5630 u96 96),Z1105,Z1105⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6484,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R Z4833 u76 76) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,Z5730,Z1388,Z1388⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6844 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3501⟩,⟨⟨(R u78 Z629 78),(R Z5245 u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1746,Z5856,Z1746,Z1746⟩,⟨(R (R Z2607 u116 116) u118 118),Z7320,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3754⟩,⟨⟨(R u65 Z847 65),Z5452,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6188,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2951 121),(R Z7735 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4648,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1141 7),(R Z5652 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,(R (R Z6562 u28 28) u116 116),Z2261,Z2261⟩,Z3323⟩,⟨⟨(R u71 Z365 71),(R Z4854 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5752,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u107 Z2438 107),Z6888,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3566⟩,⟨⟨(R u78 Z695 78),(R Z5264 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1764,Z5988,Z1764,Z1764⟩,⟨(R u20 Z2670 20),(R Z7409 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3805⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5481,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2041,(R Z6256 u28 28),Z2041,Z2041⟩,⟨Z3018,(R Z7765 u28 28),Z3018,Z3018⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z5680,Z1182,Z1182⟩,⟨Z2299,(R (R Z6682 u104 104) u116 116),Z2299,Z2299⟩,Z3378⟩,⟨⟨(R u65 Z431 65),(R Z4882 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5779 u117 117),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2472,Z6923,Z2472,Z2472⟩,Z3615⟩,⟨⟨(R u7 Z722 7),Z5292,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1837,Z6036,Z1837,Z1837⟩,⟨(R Z2744 u61 61),(R (R Z7526 u28 28) u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3861⟩,⟨⟨(R u20 Z971 20),Z5502,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u121 Z2126 121),(R Z6332 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4451 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30608 ok30608)
