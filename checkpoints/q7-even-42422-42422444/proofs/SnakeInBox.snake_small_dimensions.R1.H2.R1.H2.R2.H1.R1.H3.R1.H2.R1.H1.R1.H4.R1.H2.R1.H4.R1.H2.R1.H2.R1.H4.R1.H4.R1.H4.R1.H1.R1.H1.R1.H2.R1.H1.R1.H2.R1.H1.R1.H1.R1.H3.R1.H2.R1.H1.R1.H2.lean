import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33903 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864776894657298443) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 8264916049926136627228) (lf 11611185285) (lf 11611185285)) (node (lf 112163810721930) (lf 105559156588602) (lf 112163810721930) (lf 112163810721930)) (node (lf 1657386792527921232) (lf 138003608961118) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 109960827576454) (lf 1116987274916986924) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819243183) (lf 9150593952646429409308) (lf 12819243183) (lf 12819243183)) (node (lf 941365585509941392) (lf 963880277460566088) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941725) (lf 999900281473581064) (lf 1941725) (lf 1941725))) (node (node (lf 1712273) (lf 7114276875) (lf 1712273) (lf 1712273)) (node (lf 34638710399027) (lf 14362034262) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101305037) (lf 136347495776346) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 999900281742016524) (lf 3244331) (lf 3244331))) (node (node (lf 33537050976269) (lf 117653516009496) (lf 33537050976269) (lf 33537050976269)) (node (lf 112713432342723) (lf 8486529189186280128556) (lf 112713432342723) (lf 112713432342723)) (node (lf 56631493189671) (lf 138001058545686) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359083) (lf 909828290939273254) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1138823) (lf 12214919222) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 900805692213379100) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 1026932871938015290) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023603) (lf 16846274630) (lf 2023603) (lf 2023603))) (node (node (lf 112710479093893) (lf 9060433978) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544912) (lf 125355869110316) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14094467220) (lf 1117002666804641864) (lf 14094467220) (lf 14094467220)) (node (lf 3482023) (lf 8560226073697495678984) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 136348770959472) (lf 14161240211) (lf 14161240211)) (node (lf 4362575901) (lf 136354475212896) (lf 4362575901) (lf 4362575901)) (node (lf 1008928926440472734) (lf 16846274677) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 7010456384819777716246) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 109958679560216) (lf 6375596059) (lf 6375596059)) (node (lf 56630151028807) (lf 1116992771199549494) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 1130514567479771162) (lf 66527500755045) (lf 66527500755045)) (node (lf 3252619) (lf 855785096081817648) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 1138778) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 864776897476165660) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1117019159478976570) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974935) (lf 7674476113383164837896) (lf 974935) (lf 974935))) (node (node (lf 647215) (lf 963880280480464968) (lf 647215) (lf 647215)) (node (lf 12349489316) (lf 13690830906) (lf 12349489316) (lf 12349489316)) (node (lf 135254830145686) (lf 9150611993433217990732) (lf 135254830145686) (lf 135254830145686)) (node (lf 3260687) (lf 8559955859918876213260) (lf 3260687) (lf 3260687))) (node (node (lf 84023517438318590189256710) (lf 475160) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864796144030826654) (lf 1026915279751823404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821457) (lf 1130531058946473992) (lf 17248821457) (lf 17248821457)) (node (lf 3342663) (lf 999881586957139990) (lf 3342663) (lf 3342663))) (node (node (lf 15101075615) (lf 7114276888) (lf 15101075615) (lf 15101075615)) (node (lf 4899528713) (lf 9150485880549023481910) (lf 4899528713) (lf 4899528713)) (node (lf 1117020816129425608) (lf 138001058676774) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359103) (lf 936856486981271620) (lf 3359103) (lf 3359103)))) (node (node (node (lf 73735) (lf 819749693805658123) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 963856088204754972) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 963875880890449984) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456441) (lf 6493992579054663139336) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7600842271574581133446) (lf 117656804606038) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669463) (lf 112163608428616) (lf 135802102669463) (lf 135802102669463)) (node (lf 52233044189211) (lf 1026938370301657174) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277083) (lf 8560027917512914272268) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 94564040146968) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 8412634126500250615852) (lf 1597507) (lf 1597507)) (node (lf 107598678058756990325784612) (lf 138004682342412) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490139) (lf 1044936278955327514) (lf 3490139) (lf 3490139))) (node (node (lf 11208532131) (lf 109961632350236) (lf 11208532131) (lf 11208532131)) (node (lf 127557309112516) (lf 100063075057718) (lf 127557309112516) (lf 127557309112516)) (node (lf 7584194637) (lf 1130531061228175402) (lf 7584194637) (lf 7584194637)) (node (lf 109960491499544) (lf 8560199081786545356862) (lf 109960491499544) (lf 109960491499544))))) (node (node (node (node (lf 155659) (lf 963856087935844363) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 9150359765465805717532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140427) (lf 105560230330426) (lf 51132727140427) (lf 51132727140427)) (node (lf 958547) (lf 1130514569895690302) (lf 958547) (lf 958547))) (node (node (lf 352267) (lf 963870384875814966) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1035913683316555804) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 9150548940839411433544) (lf 1728595) (lf 1728595)) (node (lf 25636552766) (lf 855758700689211400) (lf 25636552766) (lf 25636552766))) (node (node (lf 1812111379) (lf 123154631311456) (lf 1812111379) (lf 1812111379)) (node (lf 34638576115755) (lf 14362214486) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832738461) (lf 1035953266137808996) (lf 14832738461) (lf 14832738461)) (node (lf 3391789) (lf 1071967771384430604) (lf 3391789) (lf 3391789))) (node (node (lf 10478164998020038557708) (lf 7516667928) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 125907840311491) (lf 1035922479812231212) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777123) (lf 1130517865746268182) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506539) (lf 130854233096230) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1204363) (lf 475147) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 1008892084880883740) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510062301381) (lf 1008923970718318650) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859795) (lf 1130525566220091472) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 9329000506) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 136350985551916) (lf 105564995944592) (lf 105564995944592)) (node (lf 6376054855) (lf 963882477557563468) (lf 6376054855) (lf 6376054855)) (node (lf 3227913) (lf 5682263784414951669772) (lf 3227913) (lf 3227913))) (node (node (lf 1243006692703223812) (lf 85765799510040) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4362592315) (lf 15435956326) (lf 4362592315) (lf 4362592315)) (node (lf 122609909481630) (lf 1130488177992351752) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473729) (lf 828753600967917590) (lf 3473729) (lf 3473729))) (node (node (lf 1302683) (lf 1008918473160097816) (lf 1302683) (lf 1302683)) (node (lf 98531217821732469624815622) (lf 864791190053584950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 138004682457114) (lf 66527500755017) (lf 66527500755017)) (node (lf 3449251) (lf 8191210149419573297200) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 15436144742) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898341) (lf 7896107269240841109532) (lf 33538124898341) (lf 33538124898341)) (node (lf 6376005711) (lf 8265042170506912530496) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 7674512142180183867400) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 1008916277022687304) (lf 1302673) (lf 1302673)) (node (lf 12349374612) (lf 868410) (lf 12349374612) (lf 12349374612)) (node (lf 6510272537) (lf 1117004865827848268) (lf 6510272537) (lf 6510272537)) (node (lf 3195157) (lf 6272568601973985820684) (lf 3195157) (lf 3195157))) (node (node (lf 118209782210711) (lf 14362001432) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702576) (lf 7379562415175108132908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7181475939) (lf 1130485979237498892) (lf 7181475939) (lf 7181475939)) (node (lf 3375437) (lf 1071984264730181654) (lf 3375437) (lf 3375437))) (node (node (lf 15101075601) (lf 123152819290136) (lf 15101075601) (lf 15101075601)) (node (lf 44535120437257) (lf 8486421108292781178934) (lf 44535120437257) (lf 44535120437257)) (node (lf 58830516477995) (lf 1130514568285077542) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473791) (lf 127555697705030) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122439) (lf 864785690750451723) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 963856089681149980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750363153) (lf 1116998268757950528) (lf 53331750363153) (lf 53331750363153)) (node (lf 140754200477880) (lf 747672309632122888) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5435957261) (lf 1008923970718318603) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 125357748158536) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955625000986) (lf 117655261233238) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3440925) (lf 7231889365801174908940) (lf 3440925) (lf 3440925))) (node (node (lf 85231410240267290920763402) (lf 1116987273641295896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 963864884297777196) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1130500273425743892) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293535) (lf 7453367395972985421850) (lf 3293535) (lf 3293535))) (node (node (lf 11476983971) (lf 125354795368476) (lf 11476983971) (lf 11476983971)) (node (lf 127557309112456) (lf 1008906379203444790) (lf 127557309112456) (lf 127557309112456)) (node (lf 7315497005) (lf 1130507971886301232) (lf 7315497005) (lf 7315497005)) (node (lf 9328869400) (lf 936856480001867844) (lf 9328869400) (lf 9328869400))))) (node (node (node (node (lf 548883) (lf 1026906483658555403) (lf 548883) (lf 548883)) (node (lf 10847144912192639614982) (lf 7896026204447548293148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 963880277192015930) (lf 59928820162629) (lf 59928820162629)) (node (lf 974899) (lf 138004682752062) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 100064887128118) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 1116978477548830748) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 9150593976835685220424) (lf 1728659) (lf 1728659)) (node (lf 17248821441) (lf 7674728314962298044424) (lf 17248821441) (lf 17248821441))) (node (node (lf 10134659219) (lf 125353654567012) (lf 10134659219) (lf 10134659219)) (node (lf 11584834534455804051482) (lf 15435874394) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510338135) (lf 1117018059967430756) (lf 6510338135) (lf 6510338135)) (node (lf 3359031) (lf 828753600833699860) (lf 3359031) (lf 3359031))) (node (node (lf 121506572230797) (lf 105560230330392) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369576645) (lf 1116987273641852972) (lf 15369576645) (lf 15369576645)) (node (lf 1108016365787996386) (lf 1130494776270176282) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3408241) (lf 1071984265803923494) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597587) (lf 12886040640) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 85769423634460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 7114276922) (lf 130306155323533) (lf 130306155323533)) (node (lf 991349) (lf 138004683014238) (lf 991349) (lf 991349))) (node (node (lf 253969) (lf 963875882433953856) (lf 253969) (lf 253969)) (node (lf 1466531) (lf 12214550582) (lf 1466531) (lf 1466531)) (node (lf 65427317907527) (lf 1117004865827717196) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178765) (lf 6493920523659648335884) (lf 3178765) (lf 3178765))) (node (node (lf 10537312389) (lf 963856087935844376) (lf 10537312389) (lf 10537312389)) (node (lf 4228341807) (lf 16643981424) (lf 4228341807) (lf 4228341807)) (node (lf 6510338129) (lf 1130500272620437512) (lf 6510338129) (lf 6510338129)) (node (lf 3178821) (lf 936849887629803542) (lf 3178821) (lf 3178821))) (node (node (lf 10671579287) (lf 1008923970718318616) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 9150449851752004452406) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 1130507971080994852) (lf 66528037642313) (lf 66528037642313)) (node (lf 3219847) (lf 1071984266475012144) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 868363) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 900805694495195164) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 918839883140268096) (lf 14027448523) (lf 14027448523)) (node (lf 16577781975) (lf 675614715594063880) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433739) (lf 112159514902604) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 112163071557696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967241) (lf 117654858448982) (lf 8120967241) (lf 8120967241)) (node (lf 3162391) (lf 7453160222693544607756) (lf 3162391) (lf 3162391))) (node (node (lf 963870386419851398) (lf 15435874328) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575609) (lf 9150449846254446313516) (lf 12953575609) (lf 12953575609)) (node (lf 15369789603) (lf 1130496974353940492) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 7010528444612839030810) (lf 3244369) (lf 3244369))) (node (node (lf 1008911880251736208) (lf 125351842578456) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 7047094345) (lf 8265105215404137693238) (lf 7047094345) (lf 7047094345)) (node (lf 13355929156955920744490) (lf 1130500274902138922) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 85770966892568) (lf 1044949475108126800) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 40133852209157) (lf 963864887586111532) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288719403) (lf 1035913683048022044) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 9150611986836148224064) (lf 123709085573325) (lf 123709085573325)) (node (lf 892989) (lf 792708305905909768) (lf 892989) (lf 892989))) (node (node (lf 9731940489) (lf 117655261069323) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 136352864600136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 123152819290202) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 8560054939110678544396) (lf 3162407) (lf 3162407))) (node (node (lf 711654513434574986) (lf 918834384642424856) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 963864885774172204) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 1130514567077117972) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375461) (lf 7010555471708161441828) (lf 3375461) (lf 3375461))) (node (node (lf 15235113123) (lf 136349911810076) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 9150611981338590085174) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307430383788) (lf 1130525564072607792) (lf 130307430383788) (lf 130307430383788)) (node (lf 9329000472) (lf 130855440302150) (lf 9329000472) (lf 9329000472))))) (node (node (node (node (lf 1138821) (lf 1116978478823964700) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 8486322014807327686684) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947084) (lf 109958276907066) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13651122103079349665842) (lf 138004682801220) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 80999653353768227677749252) (lf 109960491499578) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124835161333678096) (lf 112161729380396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14161584277) (lf 1035937872975020104) (lf 14161584277) (lf 14161584277)) (node (lf 3195139) (lf 936823494653034504) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 126453166194790) (lf 10403111059) (lf 10403111059)) (node (lf 4362575931) (lf 125359358771296) (lf 4362575931) (lf 4362575931)) (node (lf 105784551419033653416149022) (lf 137998105485324) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473723) (lf 999880487445512212) (lf 3473723) (lf 3473723))) (node (node (lf 990878240020267148) (lf 1008916274136809496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13758931077) (lf 963870381587251254) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365787996326) (lf 138001058578458) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539313) (lf 936849888971980842) (lf 3539313) (lf 3539313)))) (node (node (node (lf 872488965) (lf 13691347020) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 7896071240443822080028) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8117504253868195217548) (lf 123152819290170) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147495) (lf 6051162634893771505672) (lf 8121147495) (lf 8121147495))) (node (node (lf 647179) (lf 1026926274868150283) (lf 647179) (lf 647179)) (node (lf 12416606373) (lf 12214730806) (lf 12416606373) (lf 12416606373)) (node (lf 135254830145746) (lf 9150593979034708475980) (lf 135254830145746) (lf 135254830145746)) (node (lf 3326221) (lf 666609715362562060) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 85769020735512) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 918828887084318764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490641) (lf 137997836664840) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211591) (lf 7453340372176197894166) (lf 3211591) (lf 3211591))) (node (node (lf 14966579351) (lf 117655261069336) (lf 14966579351) (lf 14966579351)) (node (lf 5436416071) (lf 8265042165009354391606) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899593) (lf 138004682539044) (lf 136904835899593) (lf 136904835899593)) (node (lf 3441021) (lf 1044939579503476798) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074183301) (lf 16643981319) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 8486421093999130017820) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 963875879414054976) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 828747002958528520) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 112159246647372) (lf 1695879) (lf 1695879)) (node (lf 105015777091735) (lf 126456722931776) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054145536024) (lf 1008923971389489238) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3293463) (lf 693631313126834188) (lf 3293463) (lf 3293463))) (node (node (lf 1677910025) (lf 94561892663320) (lf 1677910025) (lf 1677910025)) (node (lf 12953526449) (lf 900814490588217388) (lf 12953526449) (lf 12953526449)) (node (lf 1876069) (lf 1130514566540247052) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 828759098794573850) (lf 3277145) (lf 3277145))) (node (node (lf 2617548835) (lf 94568469331996) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035269) (lf 9150548930943806783542) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742821) (lf 138000118366250) (lf 7315742821) (lf 7315742821)) (node (lf 94567060045848) (lf 882809985267433534) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 9740205143287027277830) (lf 94565113888779) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243499) (lf 8412724189696705167388) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 918844281186779208) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056429) (lf 855785093397463048) (lf 2056429) (lf 2056429))) (node (node (lf 1187977) (lf 123154631229530) (lf 1187977) (lf 1187977)) (node (lf 16711622839) (lf 126457528238156) (lf 16711622839) (lf 16711622839)) (node (lf 6510321741) (lf 1117018059967332442) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 855785093665898508) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 100062672109592) (lf 1286173) (lf 1286173)) (node (lf 11953832472922519257092) (lf 94565516918828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1062975421309026468) (lf 1130488178931875862) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3506533) (lf 828759099599880230) (lf 3506533) (lf 3506533))) (node (node (lf 10773348923200854310916) (lf 7379472334386467536924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113813212455107) (lf 1116992771199942710) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040706222) (lf 138002266783818) (lf 16040706222) (lf 16040706222)) (node (lf 10470121500) (lf 1071978770661621834) (lf 10470121500) (lf 10470121500)))))) (node (node (node (node (node (lf 155653) (lf 900805696709787676) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 8412490002516081475612) (lf 15369347237) (lf 15369347237)) (node (lf 113263322349706) (lf 1008911876090232890) (lf 113263322349706) (lf 113263322349706)) (node (lf 1657386792527921200) (lf 16846274744) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1138699) (lf 100059450884107) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 8486529180390187106332) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 8265105225299742343240) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140754267504860) (lf 1044936277747367944) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14027202705) (lf 9329000538) (lf 14027202705) (lf 14027202705)) (node (lf 34638710399019) (lf 123159664394326) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101304989) (lf 136347495825498) (lf 15101304989) (lf 15101304989)) (node (lf 3260715) (lf 1044936278015803404) (lf 3260715) (lf 3260715))) (node (node (lf 51129237020685) (lf 6040272920) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490495683) (lf 1026915280154820652) (lf 13490495683) (lf 13490495683)) (node (lf 65427854647335) (lf 1130507970141470742) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391851) (lf 936849888703545382) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204359) (lf 12214255627) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 918820090991296540) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 1035940071326974010) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 1130517869235929162) (lf 2056419) (lf 2056419))) (node (node (lf 112711552966797) (lf 6040272907) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995961004) (lf 126455380754476) (lf 105564995961004) (lf 105564995961004)) (node (lf 120960373522580) (lf 963882476483821644) (lf 120960373522580) (lf 120960373522580)) (node (lf 3383707) (lf 1071978766232436744) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 10469212184) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 126459138850916) (lf 4094009373) (lf 4094009373)) (node (lf 123160269340830) (lf 1130480481410842632) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375425) (lf 6272631657866327261206) (lf 3375425) (lf 3375425))) (node (node (lf 4228112407) (lf 1117002666804314136) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 7379562420672666271798) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 1130517866014703642) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375481) (lf 936849889374634032) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 15033491552) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 864776897878818844) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 136347495776314) (lf 1695823) (lf 1695823)) (node (lf 974903) (lf 1071933686255026184) (lf 974903) (lf 974903))) (node (node (lf 81605370723245044590002182) (lf 963880280748900424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349489300) (lf 737338) (lf 12349489300) (lf 12349489300)) (node (lf 1108007568553951382) (lf 1035940071998275660) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293455) (lf 1071938084570038284) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279848181766) (lf 12885426200) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015575691422) (lf 1035922479140782124) (lf 105015575691422) (lf 105015575691422)) (node (lf 1153045214564942032) (lf 138004682309640) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162443) (lf 1044917583901933590) (lf 3162443) (lf 3162443))) (node (node (lf 12953297041) (lf 136347495645208) (lf 12953297041) (lf 12953297041)) (node (lf 57729259986953) (lf 918834385582129206) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093896) (lf 1130507971215212582) (lf 136355080093896) (lf 136355080093896)) (node (lf 3383707) (lf 1044942878038360132) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 819749699509993516) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 8265105201110486532124) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 9150548936441364922432) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303956185273) (lf 738665110377365512) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187857) (lf 117653784674315) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 117661166649416) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905995) (lf 9150611998930776129622) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 828753600296828940) (lf 3293467) (lf 3293467))) (node (node (lf 50029859659795) (lf 1008900880973791256) (lf 50029859659795) (lf 50029859659795)) (node (lf 4765294659) (lf 918828889097732140) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304034852) (lf 1130485979774369812) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3539291) (lf 7453340374375221149722) (lf 3539291) (lf 3539291))) (node (node (lf 11476967587) (lf 112160655638556) (lf 11476967587) (lf 11476967587)) (node (lf 114362699776136) (lf 1116992771199811638) (lf 114362699776136) (lf 114362699776136)) (node (lf 7584194605) (lf 138004682588202) (lf 7584194605) (lf 7584194605)) (node (lf 112159246352408) (lf 8560289153779092930622) (lf 112159246352408) (lf 112159246352408))))) (node (node (node (node (lf 286731) (lf 963856091493089308) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 819740897981153308) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 105560632983610) (lf 44535388921869) (lf 44535388921869)) (node (lf 958515) (lf 1130517868430622782) (lf 958515) (lf 958515))) (node (node (lf 614411) (lf 100061598367755) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1035913683719208988) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 1008916274136957000) (lf 6107619411) (lf 6107619411)) (node (lf 210014640521278) (lf 8560145008904202862600) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1812127763) (lf 123152819290123) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 136353804124246) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 9150621013826612281444) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 1071978766500872204) (lf 3457325) (lf 3457325))) (node (node (lf 10537361557) (lf 136347495383064) (lf 10537361557) (lf 10537361557)) (node (lf 15369543875) (lf 9150620983040286703660) (lf 15369543875) (lf 15369543875)) (node (lf 128108608643239) (lf 1130525562327777302) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539307) (lf 936839987327451174) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335435) (lf 1138746) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 1026906483658801180) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 1117010363385823290) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 1130531063778312272) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 7516667915) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 12214288438) (lf 1466419) (lf 1466419)) (node (lf 6376054807) (lf 1035940071327088716) (lf 6376054807) (lf 6376054807)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681))) (node (node (lf 10537312403) (lf 864776894657298456) (lf 10537312403) (lf 10537312403)) (node (lf 4362592311) (lf 136354877866086) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130493675550572552) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 6494019608349008805910) (lf 3506497) (lf 3506497))) (node (node (lf 1302679) (lf 1026932871938015256) (lf 1302679) (lf 1302679)) (node (lf 98531217821735768226848774) (lf 8265006136212335362102) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 1130494776941264932) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473785) (lf 882802288686039088) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9463472261) (lf 15435874315) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 900805693421453340) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 8412616123096857378880) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 8191020976244990836744) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 109960491778120) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 917562) (lf 1499191) (lf 1499191)) (node (lf 8120885321) (lf 1117004865827897420) (lf 8120885321) (lf 8120885321)) (node (lf 3227925) (lf 6493929530858903093260) (lf 3227925) (lf 3227925))) (node (node (lf 819742003734659206) (lf 737304) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028284) (lf 7896071249239915102252) (lf 175926223028284) (lf 175926223028284)) (node (lf 7181492323) (lf 1130488178260787212) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 6272640667264605274138) (lf 3457357) (lf 3457357))) (node (node (lf 105563720745104) (lf 1117015860944044056) (lf 105563720745104) (lf 105563720745104)) (node (lf 7047028805) (lf 918834386655871030) (lf 7047028805) (lf 7047028805)) (node (lf 1630362445917470794) (lf 1130517866820010022) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3506559) (lf 15973417030) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1237127) (lf 900814492802809900) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 9150548916650155622428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 1008911876761583680) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708339384) (lf 6494019600652427411464) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 3288473609) (lf 117654858416139) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 126457259802696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955624935450) (lf 1117010363386036310) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3490077) (lf 765688907164893196) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 100059450884120) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 8265105209906579554348) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 138001058529300) (lf 130307766132933) (lf 130307766132933)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 126454307012636) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249731208) (lf 9150593966940080570422) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906676941) (lf 138000521019440) (lf 15906676941) (lf 15906676941)) (node (lf 123154362794008) (lf 999906875724578884) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 548899) (lf 85769020735499) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 819740900128636956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388872717) (lf 109957203165242) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 138001863196740) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 100063074762763) (lf 1663115) (lf 1663115)) (node (lf 62126769446957) (lf 11543199788) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 8486529204579442917448) (lf 14430134467) (lf 14430134467)) (node (lf 141303889002688) (lf 8191237149027105013768) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10403094675) (lf 125351842578443) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455803985946) (lf 868442) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6376087639) (lf 1117019159479058534) (lf 6376087639) (lf 6376087639)) (node (lf 3424567) (lf 855785094202769428) (lf 3424567) (lf 3424567))) (node (node (lf 10537312397) (lf 918844280247222296) (lf 10537312397) (lf 10537312397)) (node (lf 13490495621) (lf 864791188308705334) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266394278) (lf 765696606900404250) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441009) (lf 7010555475006696325162) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597603) (lf 13422878792) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 1116978477548388380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 7516930106) (lf 121509793800333) (lf 121509793800333)) (node (lf 958565) (lf 138004683096168) (lf 958565) (lf 958565))) (node (node (lf 647185) (lf 963875879145439243) (lf 647185) (lf 647185)) (node (lf 1466515) (lf 125356540198966) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 8412724216084984234060) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 828743704692031500) (lf 3195149) (lf 3195149))) (node (node (lf 10537312389) (lf 85767946993688) (lf 10537312389) (lf 10537312389)) (node (lf 96111964126363120197550110) (lf 819749694074175532) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457348688) (lf 138001058430984) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195205) (lf 1044936278686892054) (lf 3195205) (lf 3195205))) (node (node (lf 12819095707) (lf 1026938369496236056) (lf 12819095707) (lf 12819095707)) (node (lf 4899528773) (lf 7527172402059630149686) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 1130514568150859812) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375485) (lf 104465953243198) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 1138794) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 900805694897848348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966989007) (lf 8265060184905422045248) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 7674521149379438624776) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 1008918476045942860) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 12885639232) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510157849) (lf 117655261102166) (lf 6510157849) (lf 6510157849)) (node (lf 3211543) (lf 6272586616372495335436) (lf 3211543) (lf 3211543))) (node (node (lf 7896026205551422750854) (lf 868376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 141300197744825) (lf 7527172396562072010796) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 1130500272888872972) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 7453250302382673575962) (lf 3342673) (lf 3342673))) (node (node (lf 123158188507280) (lf 126450951569432) (lf 123158188507280) (lf 123158188507280)) (node (lf 5436416009) (lf 8412679167994082541622) (lf 5436416009) (lf 5436416009)) (node (lf 1630361895557480490) (lf 138001058709546) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85771235328024) (lf 130855843856464) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 9739988966106397196292) (lf 94564040146955) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 85769021243420) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 1035933474525855808) (lf 123709085573321) (lf 123709085573321)) (node (lf 761917) (lf 7674638242969750470664) (lf 761917) (lf 761917))) (node (node (lf 1187981) (lf 1117010364392734806) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 13690945612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 1117015860944044122) (lf 6510321755) (lf 6510321755)) (node (lf 3211559) (lf 1071950179198124044) (lf 3211559) (lf 3211559))) (node (node (lf 86871888846986) (lf 963870381587218456) (lf 86871888846986) (lf 86871888846986)) (node (lf 1017928978064244931) (lf 9150548925446248644652) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1062977070778040516) (lf 1130517865612050452) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391845) (lf 8560081973902582349860) (lf 3391845) (lf 3391845))) (node (node (lf 8338730055520019054755) (lf 6715389547731715719196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 1035927976967716918) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040902862) (lf 138004682637360) (lf 16040902862) (lf 16040902862)) (node (lf 9060614168) (lf 999913472794427462) (lf 9060614168) (lf 9060614168))))) (node (node (node (node (lf 1204357) (lf 11543085063) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 819740901605031964) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114897932) (lf 109958679560250) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056439) (lf 138002265882694) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 112155286781963) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124835161333661712) (lf 117659287601196) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14832672917) (lf 9150620998433449492552) (lf 14832672917) (lf 14832672917)) (node (lf 3252619) (lf 999873890375745544) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 7517061131) (lf 12013723795) (lf 12013723795)) (node (lf 4094124077) (lf 126458870415456) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162959) (lf 137999045009434) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506491) (lf 1071978767037743124) (lf 3506491) (lf 3506491))) (node (node (lf 1302559) (lf 1026930672914726936) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 100061598400566) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 1130507970409906202) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359091) (lf 1044936280029069354) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409359877) (lf 14362402902) (lf 1409359877) (lf 1409359877)) (node (lf 95669055742090) (lf 864776896402423836) (lf 95669055742090) (lf 95669055742090)) (node (lf 8707800064226900869260) (lf 1117015860944044090) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147479) (lf 6272523563778688778248) (lf 8121147479) (lf 8121147479))) (node (node (lf 253959) (lf 105560230330379) (lf 253959) (lf 253959)) (node (lf 12416606357) (lf 136351656640566) (lf 12416606357) (lf 12416606357)) (node (lf 122060220809366) (lf 8486529206778466173004) (lf 122060220809366) (lf 122060220809366)) (node (lf 3162383) (lf 7453151215494289850380) (lf 3162383) (lf 3162383))) (node (node (lf 47830836387863) (lf 85769423388696) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565935550638) (lf 963864884029112364) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101321425) (lf 1130514566271811592) (lf 15101321425) (lf 15101321425)) (node (lf 3227975) (lf 8191210135125922136086) (lf 3227975) (lf 3227975))) (node (node (lf 14966841503) (lf 1117010363385823256) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874311) (lf 8412616117599299239990) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425608) (lf 1130496976098770982) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473789) (lf 130854635896894) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 16644104312) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 918820093004709916) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 8265105220901695832128) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 693629114103578632) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433759) (lf 112157702848523) (lf 1433759) (lf 1433759)) (node (lf 135802505339063) (lf 12885770304) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549304248285069336) (lf 1008923971792142422) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 3326231) (lf 7453178237092054122508) (lf 3326231) (lf 3326231))) (node (node (lf 1677893641) (lf 864785690750451736) (lf 1677893641) (lf 1677893641)) (node (lf 17248559289) (lf 900814490990870572) (lf 17248559289) (lf 17248559289)) (node (lf 57731139018789) (lf 1130517865075179532) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 909828290133966874) (lf 3359067) (lf 3359067))) (node (node (lf 2885984291) (lf 100066027552796) (lf 2885984291) (lf 2885984291)) (node (lf 114912455598217) (lf 1008906378532306998) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742797) (lf 1130514568553513002) (lf 7315742797) (lf 7315742797)) (node (lf 94567328481304) (lf 999903577189695550) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 79174032212100) (lf 94567328989228) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243495) (lf 8486511165991677591580) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 8265060189303468556360) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056413) (lf 882806691161735176) (lf 2056413) (lf 2056413))) (node (node (lf 11879456905) (lf 125351037190151) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 13691076684) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 126451354222682) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 882806691430170636) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 100063074762776) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 8412724198492798189612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070777794724) (lf 1130494776001740822) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3359079) (lf 855785095410728998) (lf 3359079) (lf 3359079))) (node (node (lf 11611185315) (lf 7527046286976412385308) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 1116992771199991862) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 114361558278224) (lf 131407076245678) (lf 131407076245678)) (node (lf 774704907143184412) (lf 1071984268219842634) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 286725) (lf 918820095219302428) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 8486276978811053899804) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 1026926274868150330) (lf 1679437) (lf 1679437)) (node (lf 13577312604388730732592) (lf 1130511271360757822) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 106507) (lf 864791188308672523) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 1026906484061798428) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 8412679177889687191624) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986733119) (lf 130854232850440) (lf 7986733119) (lf 7986733119))) (node (node (lf 1204243) (lf 136348770959450) (lf 1204243) (lf 1204243)) (node (lf 34638710399003) (lf 125358687682646) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810637) (lf 1035951066711900256) (lf 1810637) (lf 1810637)) (node (lf 3309867) (lf 7453340366678639755276) (lf 3309867) (lf 3309867))) (node (node (lf 10478164998020038606868) (lf 123151745237016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125907571876035) (lf 1026915280557473836) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400238713586335814) (lf 137998776188950) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3441003) (lf 999900283486847014) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335431) (lf 12214951990) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 963856087936090140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 112157300195386) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056403) (lf 1130525565817438282) (lf 2056403) (lf 2056403))) (node (node (lf 6346382602072256233604) (lf 9328869434) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318457409680) (lf 11543593004) (lf 97318457409680) (lf 97318457409680)) (node (lf 14765555860) (lf 8265105227498765598796) (lf 14765555860) (lf 14765555860)) (node (lf 3178761) (lf 1071984263790657544) (lf 3178761) (lf 3178761))) (node (node (lf 10182728842672787832836) (lf 774704900767711256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564735) (lf 15301738596) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 1130484879457419272) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408193) (lf 6493992586751244533782) (lf 3408193) (lf 3408193))) (node (node (lf 6375596055) (lf 963882476215304216) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 7527136373262611120182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 999883787524096026) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408249) (lf 1044936280431722544) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 15301927012) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350187) (lf 9150449837458353291292) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465227) (lf 136347495825466) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 828743704423596040) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 109960491647048) (lf 1187979) (lf 1187979)) (node (lf 101167016476820) (lf 15033172026) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510272585) (lf 9150621000632472748108) (lf 6510272585) (lf 6510272585)) (node (lf 3326223) (lf 5682272791614206427148) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 13422362648) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 94565114003500) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 666609718516678668) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 130851950608406) (lf 3195211) (lf 3195211))) (node (node (lf 15100780689) (lf 1026943867054456856) (lf 15100780689) (lf 15100780689)) (node (lf 5436416069) (lf 8265060179407863906358) (lf 5436416069) (lf 5436416069)) (node (lf 136355080077512) (lf 1130511269750145062) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408255) (lf 114361557975110) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 94561892663303) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 8412679153700431380508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 1026926274868363328) (lf 62128917192781) (lf 62128917192781)) (node (lf 140754200477928) (lf 1071946880394756104) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1140957193) (lf 117657073041494) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 13422510152) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 1035945569153761366) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 828755799320117260) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 1026915279751708696) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 918828889500385324) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 1130494775867523092) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211615) (lf 8191210137324945391642) (lf 3211615) (lf 3211615))) (node (node (lf 12013838499) (lf 10469720092) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476249731208) (lf 8412724203990356328502) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315693645) (lf 101166881873968) (lf 7315693645) (lf 7315693645)) (node (lf 117656804573208) (lf 1071978769856315454) (lf 117656804573208) (lf 117656804573208))))) (node (node (node (node (lf 548875) (lf 85767946993675) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 7379517370382741323804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132458688581) (lf 1116998268757737530) (lf 51132458688581) (lf 51132458688581)) (node (lf 974947) (lf 1130525565012131902) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 100064886997046) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 9150620974244193681436) (lf 16040452263) (lf 16040452263)) (node (lf 1761491) (lf 1117002666804461640) (lf 1761491) (lf 1761491)) (node (lf 17249018081) (lf 1071961174046130184) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422773267) (lf 1117015862219309152) (lf 3422773267) (lf 3422773267)) (node (lf 32439015923739) (lf 15033172058) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 125351842627684) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 828744804740546580) (lf 3178801) (lf 3178801))) (node (node (lf 10537361549) (lf 1008911876090232856) (lf 10537361549) (lf 10537361549)) (node (lf 13758963909) (lf 94565517049900) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777063) (lf 138004682424342) (lf 131407277777063) (lf 131407277777063)) (node (lf 3285391) (lf 999890383050162214) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 12886007872) (lf 1597579) (lf 1597579)) (node (lf 58827831894059) (lf 1035913683047759900) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 125351037190202) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 138004682899536) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 136348770959418) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 105565330604086) (lf 3959873587) (lf 3959873587)) (node (lf 5839052823) (lf 112157300310092) (lf 5839052823) (lf 5839052823)) (node (lf 3293449) (lf 6124985642184786214924) (lf 3293449) (lf 3293449))) (node (node (lf 10537312403) (lf 900805692213133336) (lf 10537312403) (lf 10537312403)) (node (lf 34638576148527) (lf 917610) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338141) (lf 1130494775062216712) (lf 6510338141) (lf 6510338141)) (node (lf 3522881) (lf 855785094336987158) (lf 3522881) (lf 3522881))) (node (node (lf 1564831) (lf 112157300195352) (lf 1564831) (lf 1564831)) (node (lf 98531217821735768159698950) (lf 8412580088802280210486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 1130496975964553252) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539321) (lf 936845484885590064) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 15436177510) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 8265042150715703230492) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 900825485704495168) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 828744803935240200) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695889) (lf 109960491827272) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 16643981370) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839069209) (lf 1008923970718351446) (lf 5839069209) (lf 5839069209)) (node (lf 3277077) (lf 828744804203675660) (lf 3277077) (lf 3277077))) (node (node (lf 963857191810515078) (lf 15033171992) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 175926223011888) (lf 8265006130714777223212) (lf 175926223011888) (lf 175926223011888)) (node (lf 15504023779) (lf 1130493675819008012) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 828753601236353050) (lf 3178833) (lf 3178833))) (node (node (lf 123155906789520) (lf 1035953265466703896) (lf 123155906789520) (lf 123155906789520)) (node (lf 4899512329) (lf 9150503894947532996662) (lf 4899512329) (lf 4899512329)) (node (lf 1630362445917470762) (lf 1130525563401519142) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3539327) (lf 936859785516154954) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1368199) (lf 918828891312324652) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 1008892084881145884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298454544) (lf 9150593972437638709312) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140754200363192) (lf 7674611221371986198536) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 5435957257) (lf 117657073172566) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 13422641224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 1026943867054456922) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3522845) (lf 7453250294686092181516) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897477251082) (lf 864791188308672536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 8412679162496524402732) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132901) (lf 1130507970007253012) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408225) (lf 7010528450110397169700) (lf 3408225) (lf 3408225))) (node (node (lf 15235080355) (lf 10469851164) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 8486529194683838267446) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1130514568956166192) (lf 15906676909) (lf 15906676909)) (node (lf 125353386082328) (lf 1044942872669372484) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235967004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 8264961085922410414108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140365) (lf 1008916274136809530) (lf 51132727140365) (lf 51132727140365)) (node (lf 811059) (lf 1130517868833275972) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 1116992772475125814) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 105564659515436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 1026930673720262728) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 8560172030501967134728) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 125353654616164) (lf 12013707411) (lf 12013707411)) (node (lf 11584825526706189451290) (lf 917594) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087631) (lf 136347495825514) (lf 6376087631) (lf 6376087631)) (node (lf 3359035) (lf 936849887495585812) (lf 3359035) (lf 3359035))) (node (node (lf 14832345237) (lf 963880277192015896) (lf 14832345237) (lf 14832345237)) (node (lf 125907571875973) (lf 900819985864540214) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071984270166999206) (lf 1130496975293464602) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457393) (lf 8560081977201117233194) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7158066364012550996100) (lf 13422911560) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 7379562406379015110684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 1026943867054456890) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 5460866824533992112136) (lf 2023543) (lf 2023543))) (node (node (lf 253963) (lf 105559156588555) (lf 253963) (lf 253963)) (node (lf 12282388643) (lf 126456051843126) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631447) (lf 1008918473831350348) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244301) (lf 7010429357724455305228) (lf 3244301) (lf 3244301))) (node (node (lf 1286293) (lf 1008892084880637976) (lf 1286293) (lf 1286293)) (node (lf 106115691372719) (lf 7084369473998944649260) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025212113) (lf 1130507969201946632) (lf 123710025212113) (lf 123710025212113)) (node (lf 3342661) (lf 130854232965142) (lf 3342661) (lf 3342661))) (node (node (lf 14966579355) (lf 1035945568885194776) (lf 14966579355) (lf 14966579355)) (node (lf 57729259987013) (lf 7896107283534492270646) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608659657) (lf 1130517866685792292) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391869) (lf 936853188446388286) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074117765) (lf 1106032) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 7896125283639350624284) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040730831) (lf 8412634137495366893632) (lf 16040730831) (lf 16040730831)) (node (lf 16577650871) (lf 8191029983444245594120) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302663) (lf 1026932874287022156) (lf 1302663) (lf 1302663)) (node (lf 101717107957911) (lf 123158187999296) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967193) (lf 1117010363385856086) (lf 8120967193) (lf 8120967193)) (node (lf 3227927) (lf 828747003226963980) (lf 3227927) (lf 3227927))) (node (node (lf 13745439023113) (lf 917528) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575601) (lf 7896107278036934131756) (lf 12953575601) (lf 12953575601)) (node (lf 15504007331) (lf 1130507969470382092) (lf 15504007331) (lf 15504007331)) (node (lf 3178841) (lf 7674611231267590848538) (lf 3178841) (lf 3178841))) (node (node (lf 123158188490896) (lf 126451354222616) (lf 123158188490896) (lf 123158188490896)) (node (lf 57729796874249) (lf 963870382929657910) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1130507971483648042) (lf 1941613) (lf 1941613)) (node (lf 1105944) (lf 130856783380574) (lf 1105944) (lf 1105944)))) (node (node (node (lf 79791760533807327459983364) (lf 94567328858156) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 85769423896604) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556937) (lf 1116998268758130752) (lf 123709085556937) (lf 123709085556937)) (node (lf 1711431637323710524) (lf 8191147077034557440008) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 11879456909) (lf 123151745499143) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 123158993305676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869901) (lf 1035953265466703962) (lf 6241869901) (lf 6241869901)) (node (lf 3227943) (lf 7010555458514021908492) (lf 3227943) (lf 3227943))) (node (node (lf 85772310036618) (lf 100061598367768) (lf 85772310036618) (lf 85772310036618)) (node (lf 1613893) (lf 1008900880974168108) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040484) (lf 1130525562193559572) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424613) (lf 1071984265669705764) (lf 3424613) (lf 3424613))) (node (node (lf 1351717) (lf 774704901707366428) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1035927977370370102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902830) (lf 138001461477438) (lf 16040902830) (lf 16040902830)) (node (lf 136348502523928) (lf 1044949469739221062) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 1335429) (lf 11543830572) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 9150404801462079504412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082885) (lf 1117002666804314170) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 138002668585030) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 112159514787898) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 11543461932) (lf 106114751783085) (lf 106114751783085)) (node (lf 14765670596) (lf 109958679838792) (lf 14765670596) (lf 14765670596)) (node (lf 3318163) (lf 1044909887320539144) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 9329049706) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 15033253984) (lf 4094124061) (lf 4094124061)) (node (lf 123710025162911) (lf 16845283398) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522875) (lf 6272586621870053474326) (lf 3522875) (lf 3522875))) (node (node (lf 2080595991) (lf 1035937872303685656) (lf 2080595991) (lf 2080595991)) (node (lf 15369543813) (lf 1035927976698921014) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 1130511268944838682) (lf 1908841) (lf 1908841)) (node (lf 3391859) (lf 7453340383171314171946) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483101701) (lf 14362435670) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 8265006121918684200988) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132620) (lf 1117018059967332410) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147447) (lf 6493884492663606050824) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 105560632983563) (lf 385055) (lf 385055)) (node (lf 12013838485) (lf 12885426234) (lf 12013838485) (lf 12013838485)) (node (lf 1108007568553951382) (lf 1026932872340865100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211535) (lf 7674512144379207122956) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 11543085080) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565935550622) (lf 94564040261676) (lf 105565935550622) (lf 105565935550622)) (node (lf 17248821471) (lf 1130517864806744072) (lf 17248821471) (lf 17248821471)) (node (lf 3260743) (lf 882787995034877974) (lf 3260743) (lf 3260743))) (node (node (lf 12953313437) (lf 123151745499160) (lf 12953313437) (lf 12953313437)) (node (lf 44535120453641) (lf 900819988146356278) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093924) (lf 1130500274633703462) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506557) (lf 107764488126532) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221798021) (lf 16643981323) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 918820093407363100) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978771065200842) (lf 8412679173491640680512) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 141303956300009) (lf 7453178234893030866952) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1695903) (lf 1117004867103031372) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 12885819456) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449786056728) (lf 9150593984532266614870) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3162395) (lf 1071941383104970764) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 918828887084204056) (lf 1269787) (lf 1269787)) (node (lf 17248559281) (lf 918828888023990316) (lf 17248559281) (lf 17248559281)) (node (lf 107598678076773038304280644) (lf 999876090942701580) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391835) (lf 936849887898239002) (lf 3391835) (lf 3391835))) (node (node (lf 2886000675) (lf 10469457948) (lf 2886000675) (lf 2886000675)) (node (lf 128106595131529) (lf 1026920777310224438) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742765) (lf 1130517867088445482) (lf 7315742765) (lf 7315742765)) (node (lf 100064618266648) (lf 1044939574134489150) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 900799099506311300) (lf 94565516541963) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 1008892085552283676) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322191048) (lf 918844282260521032) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105581) (lf 101164197134344) (lf 2105581) (lf 2105581))) (node (node (lf 14026940553) (lf 125351037190155) (lf 14026940553) (lf 14026940553)) (node (lf 16711688377) (lf 13691125836) (lf 16711688377) (lf 16711688377)) (node (lf 6241755165) (lf 1117019159478976602) (lf 6241755165) (lf 6241755165)) (node (lf 3162411) (lf 909828289194442764) (lf 3162411) (lf 3162411))) (node (node (lf 51129237069845) (lf 105557411708952) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953940559313576148996) (lf 1008900881645305900) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 1130496975025029142) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 882806693175001126) (lf 3424615) (lf 3424615))) (node (node (lf 125905692565667) (lf 7895981168451274506268) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 900825483422728250) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 138002669437008) (lf 131407076245678) (lf 131407076245678)) (node (lf 819740897712504843) (lf 1071984268622495824) (lf 819740897712504843) (lf 819740897712504843)))))) (node (node (node (node (node (lf 548869) (lf 963856091224653852) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 774704904928591900) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 1035933474257109050) (lf 44535388921925) (lf 44535388921925)) (node (lf 958563) (lf 138001460543550) (lf 958563) (lf 958563))) (node (node (lf 221195) (lf 918834388870463542) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 9150611967044938924060) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229187940496) (lf 963880278936961096) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 25636552798) (lf 7231979435594699227144) (lf 25636552798) (lf 25636552798))) (node (node (lf 1543675923) (lf 123152416636939) (lf 1543675923) (lf 1543675923)) (node (lf 33539064422427) (lf 126458199326806) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810589) (lf 1117015860944175200) (lf 1810589) (lf 1810589)) (node (lf 3375405) (lf 8191264172823892541452) (lf 3375405) (lf 3375405))) (node (node (lf 10478164998020038606860) (lf 7114014744) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13758931139) (lf 9150611975841031946284) (lf 13758931139) (lf 13758931139)) (node (lf 13208400238713586335782) (lf 1130514567211335702) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3457387) (lf 1044936279760633894) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597575) (lf 1105978) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 85767947239452) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 117653784674362) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056371) (lf 138004682850378) (lf 2056371) (lf 2056371))) (node (node (lf 7526974222789667537028) (lf 7114014731) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995960976) (lf 11543642156) (lf 105564995960976) (lf 105564995960976)) (node (lf 1761367) (lf 8412679180088710447180) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 5534689831825006821388) (lf 3211529) (lf 3211529))) (node (node (lf 10182728842672787832836) (lf 819740897712504856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738356244535) (lf 136354743648356) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926440472734) (lf 1130485978969063432) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440961) (lf 738672806958759958) (lf 3440961) (lf 3440961))) (node (node (lf 6375858207) (lf 112156226453528) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 7896071254737473241142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 1130525562596212762) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424633) (lf 7453340386469849055280) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483200005) (lf 15301959780) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 7527172387765978988572) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 7527172407557188288576) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 666607516339306504) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 1008916276754251848) (lf 1187975) (lf 1187975)) (node (lf 11946721428) (lf 15301640250) (lf 11946721428) (lf 11946721428)) (node (lf 8120967255) (lf 112157703094348) (lf 8120967255) (lf 8120967255)) (node (lf 3178773) (lf 6051207673089068548108) (lf 3178773) (lf 3178773))) (node (node (lf 118209782145171) (lf 13690830872) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356260913) (lf 1116987273641410604) (lf 35738356260913) (lf 35738356260913)) (node (lf 6913040483) (lf 1130484879725854732) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 1071978767171960854) (lf 3342667) (lf 3342667))) (node (node (lf 15101075613) (lf 123152416636952) (lf 15101075613) (lf 15101075613)) (node (lf 57729796874309) (lf 8412634131997808754742) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930564976683) (lf 137999849930790) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441023) (lf 122058139484230) (lf 3441023) (lf 3441023)))) (node (node (node (lf 581639) (lf 94561892663307) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 963856089278496796) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 105560633196608) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153058410315186360) (lf 828753600028393480) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3288473613) (lf 1008923973335646294) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 123158724870216) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625001034) (lf 9150621006130030886998) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3391773) (lf 7010528436916257636364) (lf 3391773) (lf 3391773))) (node (node (lf 50031738707987) (lf 94565516541976) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033746499) (lf 9150503889449974857772) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425509) (lf 1130496974890811412) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277151) (lf 8560145018799807512602) (lf 3277151) (lf 3277151))) (node (node (lf 15235063971) (lf 123155772080156) (lf 15235063971) (lf 15235063971)) (node (lf 127556839309448) (lf 8486511180285328752694) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315693613) (lf 138001058758704) (lf 7315693613) (lf 7315693613)) (node (lf 117657073008664) (lf 1071984267414536254) (lf 117657073008664) (lf 117657073008664))))) (node (node (node (node (lf 286739) (lf 1008892084880637963) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 7527091322972686172188) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 918844280247222330) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 1130531062570352702) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 1008906378532012043) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 1116978477548781596) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 8412724213885960978504) (lf 1728707) (lf 1728707)) (node (lf 17249018049) (lf 882780298453483528) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570256915) (lf 125351439925259) (lf 5570256915) (lf 5570256915)) (node (lf 11584834534455804051498) (lf 15301640282) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338139) (lf 1117018059967381604) (lf 6510338139) (lf 6510338139)) (node (lf 3309873) (lf 7453178241490100633620) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 1026926274868150296) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840344261) (lf 1116987273641803820) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941351) (lf 1130493676758532122) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375473) (lf 1071967773129261094) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1335443) (lf 12885426187) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 85769020981276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 126450683035706) (lf 121510062301325) (lf 121510062301325)) (node (lf 1126035161941164210) (lf 130856782831710) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 139275) (lf 918839882200645643) (lf 139275) (lf 139275)) (node (lf 1499315) (lf 109963377180726) (lf 1499315) (lf 1499315)) (node (lf 52232641470535) (lf 112157702963276) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326217) (lf 6272559594774731063308) (lf 3326217) (lf 3326217))) (node (node (lf 1220755) (lf 918820090991050776) (lf 1220755) (lf 1220755)) (node (lf 4228341815) (lf 16643981418) (lf 4228341815) (lf 4228341815)) (node (lf 53332690051153) (lf 1130496974085505032) (lf 53332690051153) (lf 53332690051153)) (node (lf 3547567) (lf 101165136658454) (lf 3547567) (lf 3547567))) (node (node (lf 1826975) (lf 117653784674328) (lf 1826975) (lf 1826975)) (node (lf 1646665) (lf 8486367065097252634678) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1130500274499485732) (lf 66527500738633) (lf 66527500738633)) (node (lf 3187075) (lf 999895880608301104) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 1106026) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350181) (lf 8412616103305648078876) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989319) (lf 9150485886046581620800) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 7231799291609604079624) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 112156226453515) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 109964048269376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120885273) (lf 1026938369496268886) (lf 8120885273) (lf 8120885273)) (node (lf 3326229) (lf 675616914617319436) (lf 3326229) (lf 3326229))) (node (node (lf 963870385950048390) (lf 15301640216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691389105) (lf 8412580083304722071596) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 1130494775330652172) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 828755800259641370) (lf 3211601) (lf 3211601))) (node (node (lf 123158188507292) (lf 125351439925272) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729259970569) (lf 963870381855916086) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630362445917274154) (lf 138004682555430) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 1105931) (lf 1044946176573243466) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1122313) (lf 963864887317676076) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1026906483659063324) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 1026926275271098432) (lf 114912858317001) (lf 114912858317001)) (node (lf 893021) (lf 7231916385199915925512) (lf 893021) (lf 893021))) (node (node (lf 5436219409) (lf 117656804786262) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 13422690376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 123152416637018) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195173) (lf 8191120057635816423436) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897410068490) (lf 900819985864507416) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 963864885371519020) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 137998641971220) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 8560054952304818077732) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 10469900316) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 1026920777712959542) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 1130517867491098672) (lf 15906480301) (lf 15906480301)) (node (lf 126452897726488) (lf 8560226106682844512324) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1106053) (lf 85769423388683) (lf 1106053) (lf 1106053)) (node (lf 100617059360931) (lf 8412535038512355262492) (lf 100617059360931) (lf 100617059360931)) (node (lf 59928551661581) (lf 1026930672914726970) (lf 59928551661581) (lf 59928551661581)) (node (lf 679987) (lf 1130525565414785092) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 105557411708939) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914795126800) (lf 109962706092076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832787605) (lf 9150611991234194735176) (lf 14832787605) (lf 14832787605)) (node (lf 3187075) (lf 909801896486158344) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 1117018061242564708) (lf 14161191059) (lf 14161191059)) (node (lf 11584834533905444192282) (lf 16643981402) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6376087583) (lf 137997837049864) (lf 6376087583) (lf 6376087583)) (node (lf 3391803) (lf 936830091722801172) (lf 3391803) (lf 3391803))) (node (node (lf 121506572181645) (lf 109957203165208) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369609413) (lf 918834384642457654) (lf 15369609413) (lf 15369609413)) (node (lf 1108013067185963174) (lf 1130500273828397082) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3482023) (lf 101166478835754) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 13691314252) (lf 1089541) (lf 1089541)) (node (lf 96218878664867) (lf 7527136358968959959068) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854109071898132676) (lf 123152416636986) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 991351) (lf 5682227753418909384712) (lf 991351) (lf 991351))) (node (node (lf 385035) (lf 1008911876090232843) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 12214681654) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 1008918474234003532) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 1220741) (lf 1026906483658555416) (lf 1220741) (lf 1220741)) (node (lf 106115691372703) (lf 864785690750566444) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321437) (lf 1130511267736879112) (lf 15101321437) (lf 15101321437)) (node (lf 3162439) (lf 855766397270605846) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 117654858416152) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 900819987072614454) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 1130525563267301412) (lf 136904835915977) (lf 136904835915977)) (node (lf 3416479) (lf 999903583229689918) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 1138800) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 8412634117704157593628) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 918839884214009920) (lf 14966972619) (lf 14966972619)) (node (lf 1117028512710705334) (lf 1071939183813246984) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433735) (lf 112157300195339) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 125357211287616) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120770585) (lf 8412724221582542372950) (lf 8120770585) (lf 8120770585)) (node (lf 3277079) (lf 7231817308207136849932) (lf 3277079) (lf 3277079))) (node (node (lf 1677910037) (lf 16643981336) (lf 1677910037) (lf 1677910037)) (node (lf 17248559295) (lf 8265042159511796252716) (lf 17248559295) (lf 17248559295)) (node (lf 1035953273856082082) (lf 137998105100300) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227993) (lf 8191120065332397817882) (lf 3227993) (lf 3227993))) (node (node (lf 1335331) (lf 7517061144) (lf 1335331) (lf 1335331)) (node (lf 7047028745) (lf 963870383332311094) (lf 7047028745) (lf 7047028745)) (node (lf 7584194667) (lf 1130511270018580522) (lf 7584194667) (lf 7584194667)) (node (lf 1138712) (lf 130857454469224) (lf 1138712) (lf 1138712)))) (node (node (node (lf 9740205138888510980100) (lf 1008900880973791243) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 1116978477548650524) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 7896125307828606435400) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105595) (lf 1071953477464621064) (lf 2105595) (lf 2105595))) (node (node (lf 14026940557) (lf 123151745499147) (lf 14026940557) (lf 14026940557)) (node (lf 12953526455) (lf 125358016593996) (lf 12953526455) (lf 12953526455)) (node (lf 6241869853) (lf 125351842578522) (lf 6241869853) (lf 6241869853)) (node (lf 3260711) (lf 8560081960708442816524) (lf 3260711) (lf 3260711))) (node (node (lf 86871821664394) (lf 1026920777309929496) (lf 86871821664394) (lf 86871821664394)) (node (lf 42336097181763) (lf 1026915279752085548) (lf 42336097181763) (lf 42336097181763)) (node (lf 1044961022799544484) (lf 138004682407956) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3457381) (lf 828755801064947750) (lf 3457381) (lf 3457381))) (node (node (lf 1315075282931302404) (lf 7084324429206577840156) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 99740291233317385788735498) (lf 9150620988537844842550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 16845832262) (lf 131407076245678) (lf 131407076245678)) (node (lf 10469212171) (lf 130857453813830) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 1597573) (lf 11543863340) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 864776894657544220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 112156226453562) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 138003608223814) (lf 2023635) (lf 2023635))) (node (node (lf 112711552868493) (lf 117653516009483) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766673) (lf 123156845821996) (lf 106114751766673) (lf 106114751766673)) (node (lf 14765670548) (lf 1117002666804592712) (lf 14765670548) (lf 14765670548)) (node (lf 3350935) (lf 8191291192222633558024) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 136348770959466) (lf 12013756563) (lf 12013756563)) (node (lf 4362575917) (lf 15033303136) (lf 4362575917) (lf 4362575917)) (node (lf 123160269340878) (lf 138002668888144) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277119) (lf 828747003898052630) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 109958276907032) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 100062672142390) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 137999044624410) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473779) (lf 1071961176327831594) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4630585349) (lf 737291) (lf 4630585349) (lf 4630585349)) (node (lf 95668988559498) (lf 8412580074508629049372) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854107422429315212) (lf 126450951569466) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974951) (lf 630578719320277000) (lf 974951) (lf 974951))) (node (node (lf 647199) (lf 918844284475113544) (lf 647199) (lf 647199)) (node (lf 12416491669) (lf 13422362682) (lf 12416491669) (lf 12416491669)) (node (lf 135254360342678) (lf 1026932872743518284) (lf 135254360342678) (lf 135254360342678)) (node (lf 3244303) (lf 8191020978444014092300) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 12214255640) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565935485086) (lf 1008900880973905964) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305041) (lf 1130525561388253192) (lf 15101305041) (lf 15101305041)) (node (lf 3293511) (lf 936831191234428950) (lf 3293511) (lf 3293511))) (node (node (lf 15100797085) (lf 125351037190168) (lf 15100797085) (lf 15100797085)) (node (lf 7047028807) (lf 900819988549009462) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542600) (lf 101166210785318) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539325) (lf 909834889216999492) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1105927) (lf 16644137080) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 9150503880653881835548) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 963875880487796800) (lf 1712209) (lf 1712209)) (node (lf 141303956299961) (lf 6272631650169745866760) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1695919) (lf 117653784674311) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 136352327729216) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189259) (lf 1026938369899003990) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195163) (lf 7010501415318493364236) (lf 3195163) (lf 3195163))) (node (node (lf 50029725442067) (lf 963864884028997656) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153027620231119024) (lf 8265060173910305767468) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678076773038304280612) (lf 1130525561656688652) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473755) (lf 999900282681540634) (lf 3473755) (lf 3473755))) (node (node (lf 3422904355) (lf 105563585773596) (lf 3422904355) (lf 3422904355)) (node (lf 128107132035209) (lf 100062672404534) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194661) (lf 1130525563669954602) (lf 7584194661) (lf 7584194661)) (node (lf 109960223064088) (lf 130854634963006) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 900799099506311300) (lf 94567329038380) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 1008892085954936860) (lf 11879702695) (lf 11879702695)) (node (lf 8265082710607389065360) (lf 9150503904843137646664) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105565) (lf 936849886690279432) (lf 2105565) (lf 2105565))) (node (node (lf 1450129) (lf 125353654517850) (lf 1450129) (lf 1450129)) (node (lf 136352328261814) (lf 136353133035596) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843421) (lf 7517061210) (lf 1843421) (lf 1843421)) (node (lf 3195179) (lf 936849886958714892) (lf 3195179) (lf 3195179))) (node (node (lf 51129237069837) (lf 109955995090968) (lf 51129237069837) (lf 51129237069837)) (node (lf 11953940561512800755716) (lf 9150593961442522431532) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273252903) (lf 1130500273559961622) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457383) (lf 101166210400294) (lf 3457383) (lf 3457383))) (node (node (lf 15369281699) (lf 774704903854850076) (lf 15369281699) (lf 15369281699)) (node (lf 113263389532298) (lf 963875879145439290) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129454063665) (lf 122058139672670) (lf 62129454063665) (lf 62129454063665)) (lf 819740903416971292))))))
set_option maxRecDepth 524288 in
private def p33903 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x348a6d6c251048e36b2354c7a10d5145260329148a2ab03c403d515380c6030c8888144a2a3129c25985291b99453e07780c28e2b1f0c38a514d81260ffc6ab841f1c3935361218d4ca297013482f5149807601ca8a3c6270c3606b486b82f1068545163d886b2a16b42d414b5143859642ea80ec6190cea40743cd51418d161f0633a901d0f8144fe6058770a27b03dc89dc055014944e611891378de644d63d886fea21f443c37a513380ca4492898c6bb0f5e1ac2885c08d00960292868c67b009601340cc469f88a2434234ec74101861a7c36246978de21be434b869d0d4a1cfc885469b8d3644be35f80c2a25b030c35d86bf0d2e1a6c352873b2217442c03b512b8f421cea894c25b0475449e03280671b8d44960ee820ea1a3023486851238326072a890c36709660eb288fc02f047d4476032820d2176075c6e88287047d446e082810b21c6365288cc073000604fa81cc04f2071445e026807aa22b024c22880e0a2271e8436a51118daa443e3d086be8e1f1a74387510d833a06846c5510b800e0e9a884c08701123652883c0ef01d634f2850c08d03264282882c7af0da1440603980c3216742cc35250ff89660512863c28b00da0b5c10e46e18f1a1b82701c2cb068a419a19ec33d21d237ca19ed0c7067a19e41488267050e435c70150fb84e6019406190b70d7e0d1434d833b0dea0b2c10650c7835a431a858d0b1216e38b455190bea1e7067409f50c7a2020b2c87d833d04be37cc87f8d4301d6018412d8de304e243cc863833f03960a2c0c98dcf1aee42ec01d86f10d2e1a940398e0302aa0b646c65103831a439a880d0c7067543fe87d805500d243cc03d5067852a419c10650fd8f5e1bc287dc33d21f343a487a50f78f621b7a87ac67904d209b4048828721e143ce19e8679018a0324065833f053e03cc134826d21e3078c11f5029880a108c20f8e211c3238b4033844706c60ec42868e3108ae1494294852b094e40a2877c7af0e6d143622380670342030c35d86bf0d2e1a6c3a6873b08d614341d250ed8dbe43ae3d886bca1d306b41408355067d0cf619e8e02a1cf023c0b945938c4e186c035806d05e2164a872c351067d438e0d990a2a1c304440a550df8dae43763c686f6a1b704fc03990d98da21ebc352433da1ae035c19e50d7a17a0bdc86ac1ad067d0cf685e82d91b1a0cf48608de301960a046f98243048e36e46b082bf00aa35dc03d8d4302aa25041158952a1a71ec436450c181224302868c41f07fd413e049904ea19f1a7437c50cd809601ea865c7c521931edc3c150c786a2380a862c2d90295430e37c80c30d3a1b0a860c287047542fe8138e30a17b0d4419d50b9811e42e205dc0bd017642ee0ee820ca17304640bb50b7852a42d6061870d21671ebc35d50b181de0a5438686970d76030c2238e20a143014c0524aa3889e38822c9c0d501ae0d0a19ed0a11a42188c30d8325067a0a2c55490090b3a164c55385a515450cf619e90af835a0d0a856c0c901960d0a855c06d051642a60f0821ca1430cf419d82fd1c051e56036828b03c2087a350c6a10f29408e0289022867b0cf485050a58cf6189485250a781f201ea852c3910939428e0478176a143189430d8d8d097e2a6c2568e20a01318dc804433d85b2380a19dc33d01b60cea84fc0dd067d42761c6909b8a0a127284cc1eb03da18ba84bc5b70cc942560b081848d471e8c35187c1212718dc345476d855e0b0a299c6750a661db43da50918c9e0be4334508f8c9e1a3c17d8668a11b414401a508b8e461a8c3e09086a113078c02a8208a103123484050878c861a2a842c48d2107141c840c135093d41fe39187118f861c423b6c7b70ed941f609e82d08eb71d6c3e186e4a0f71d843b7871aa0f31f0c3ad5077850a08e283ac68d0cc9121e34386010f821f0c3c7447d88fa033424350738ae61a0424e5071850e08e2837c06901f601ea836c67f09fe073c0e681ad06bd41ae346866ca0d3418475083bf1d31419e37887af0e19419606480cd0a49418e06680dd039941861e883b91d39417e03480f900f9417639e905b8f1a1b5a82cc1af0a49415e06980d900694156319856320a719d43ba87a90f7141460f281e70c5d413e22b8402a09b03e40d581caa097116c07050498a0210f2823c4530a4306bc29050458d1e19b2821c64b0cd5410607c81ab039940fe07c903d80d201ea81dc5010881075606380d503a1073e0ea80c9039d40e603483df00fd40de2f78682a06b14ec2298484a06717142df864b0cd219dc317503180d240be1ee807ea05b03fc815c359054d40a61d2846b0e6e1ebc3a644c18982187c25d45418a8214fc34145358a7214d434145379a76139469f4523835e072c0e686910a6e1a0a1fdc09306d20fea28fc52301ba147a813c1af0a7640962298524a04701a407e83db00f90fee20e845107f5408610381ff0069407e2848682a03b1f0c3d9501b8c62196c2af90198f4a1dce3db8772a02f189480ac5ef2027140434150118a2a1a1a807c4f309d14036239847b01c1402e31886370b2e1674804c65b0d121e8c605c7c30f81290e314861f0b2e1644146821c9463290c18c83211461290e521831d1815401e24784910069401680285dd165940161018aa6a0070ab41938319061d40060f4828504493ffe23184671971) (ReplayFast.packedGroup 6 0xedc03b51f9a41a48a40d486b723b2442490c819b00c2489c06186bd0f621bfc18591f9045e090491951f9a41a48a418581a90d6e476488492190336018491380c30d821e3438f921b0192036c06a81d723b2489c10e82cb23f20cca919d21b2463032406d82a4a45f088c15082cb068a0cca8f6c06101861b043c6871f0d7e1e8439d86bd0f621bfc1db8363074e15f410f822303ae0b2c11791ed066548b600e821ea45712cc6c35229835236a2913c2791bc54896165821ca43348342279218a447100c6ed521ba436037406d85f91be54886191901ca43f09e41858011002605bc1f98234a437037406d85f9243548761e1912d80c244b290dc6b723b20cf48fe81a92212066c06e80cf00c238446d491e5035606bc6c68e3102162a8c06186bd0d7e1ec43d086df0e7605bc2728e27080638841b0836909660e941db8e18a42f12cc8a952159c42112c71352118d76030a8ffc69f1c1147f690082751ba9468e0ee8b92a187113c6cf50b1889e381a5edcdcf04f6384235bc1ab0d6d2e4e861820e8d6f1adc06e80db23451ade313861b027247f490a91ff064a0bd490b90b1035e0b3435b810b059a09ec06e80db019e0184908830b1726084c106857d03ae17f411f8de29727066c37c876b0db205142888513180207045ed46b79c0237c41ac8c010d6e2e4a858d1fd242a47fc09c86270c360c9417a920d216248660d78e30a163018413d82cd01d6483490b80870352066c06d80cf242242c48f282410475485e0d491a581ba036c8d25211a4222e6a90ad21523ff485c8ff479d8f6e1e7430c51ff81ba036c8ff52178272036c8a350dda1ba42ea90ad1fd0272189c30d8325059a0bd455546b7810e09ec06d80cf00c20c2c0b08ddf047e08ec8f081d70482357c10680e50072026435b86f895570ca4555521383ba0c2c120822ea423142c09c861b0c4a144c25e8b98a41f0cac5cc51f5865647d28fec0db01ba47f2600cba9065e3002903c061240d483606e80db0bf1482e0308078a413129c295851ea40f00f403952058afa17f2901cde323aa36e2900c27904e237a28ffc5f91c2147f62fc8dcea30300e401d8d4f23023592854c0db01aa42a28fdc57d043d47e61a282a6a3ef16342fe50db80c244643b586f9041a003c00290daa233018435686d92231443e8878212a3eb0ca45cd51f38f1a1c7a8f8c0c901b60a9a8f7c32f112d47b61a282410541462e140918aa1d7005406190eb0d3147ae08882c2a3d31b0c11787058ed61c12878cdaf1ba2024487851e5a3ca36a28eac1e323a9479e39d83a4a3cb0c2c6f151e38e421d028f0c08d04b208ea8efc2830bf144c689880c2a3bb1af406150ed8616030c87681688d931b2409251db9ba20c2c6f451d9812246ba8ebc0f50541475604882570479431e0f090c6a3a7018407291d29ad705546b551d3813201d48e8c6a90d69473e085813ea39b0c2c11751b581fe46d28cbc06d232d472e0d991c985020cfa8dad0b90c4e186c87491b505e9471e044822ea2ef18c48bb51c582b605646b151c38cf209b413591c184fa08fa8dfc7c50e2f1edc38b51bd80d2013485351bb81fe0a9a8dcc753236f1c8435c46b78ed61ada8dac27f054d44ee04680f504be44ea8d9d0e91b2d46c63d38726a35f07a4142823ea35b09fc10e51ab8cb619d43d287b70f6946a61de90b3818642cc03a51a78192035488b51a58bf236a28d1c5f91b19465e13f90a8a2ef18dc32d51398c4e45da872c7c50ebb1edc3ae4173a272214c0d4817702262b240b98adb065243948cb8d6d02ae254a8cbd139035205cc8cf833ea2732b240b98adb0652366c87481ad06760cfc6cb82cb04de0a1c1458d9122720a4c5964173a32e05cc6cd83511b3105ce872884f10a606a40bb81730036044c0e1895300f605640ab8d24a32f439409c8ac90c4e186c192832f156e465c17747a78f521e9a872d0e52335468636180c2a1cb2b248cb90e52339467e147833ca33b366c85c8d82a32f0ca4197919715b5466e6c09199a17236628cbc2f7156d44e60328d952212077489c90baa32b0d3c6cc5193846a1c043d086f5232344948c7c57d0be5463632085110d1546260479188a31706cc1a15189847a08ec01780db2145461e0d49102a30b168480d50b9836242e28c0c08f2301460e0478039007635546b691818226063c0ba517f855a0cbc18850a181e642828bec28f22f311542fc46c98d921ec4353481b90360cf28bbd0e3058514de29b8d28903743048bc861b0c4e0a3c1a190e522ee0bc485c910922360cfc1a28a93153a206c2fc844308b2115422d917d216e03bc7148e2309ca368a8bec1650a2e369a8bbc28f22f20d0c87282e722ee45ee22d85f8a2ef2a7430d8625098645dc54d5179a1ca186c31281b70376130c7008a9d0a262a6a8bbc5131c0145d622a80e0a23709c41398dbaa1ff018c6ef8dd92236069487f517386ce00528b8d167068545be2278dc6a2db06dc16c8342a2d70a3c2fc50e38226438a862c06b036e43128b4c4430bf1439619e828f21ca459e06e85f8a1cb0cf414790e49b5b03e40e546fd8f5e1bf26a6cdad1a9a35428b2c4bf0a5143ee0488287047608fc12081d721f5458e1ff914d080a00e404d51618186457e88790baa2bb1e8437a515b9afa359c697915982aa04fa8abc0eb01ce)) (q (ReplayFast.packedGroup 6 0x40c6fc8402a2c301841de80930a26143c1d2846b06c210142004e178042385c708c33d1c21385e0b28e1701be09bc8b0827d243248de07580ed24961a7c6f7521980420594049840306d22a8c0d0808700c247fe06186bb0f5e1a948c9c0611c42386401f9218a2c300846f14e1782ca00848b092431c2d458604986b701c603ac07280ed246e08fc01280e108a237bc8f08d5a9c2f00841928bdb02ca2a8c0d0808700c2030c35d87af0d62385a814c0390139385e04980870d6e378c11d823f048200cc0f184011b721014814803d013a35820b2c4e50042389a0b1c061217500860438061004205940b1809308b2495c2018e1f1bbe0da470b803f076e4584714869f1abe039492f826f05060a346f88dcd048e077411780770d521c028b0c08700c203b422385f904de0a3c706819f2345058e0b28021010e0184712816308aa45841378283051a0a3c1448df11b9a38346ef80eb03ba067c8ff83f1232547fe22a916d80c242c28b0d17902c544b6075844b2439058e0b28e25010e018471480ed088a058c06f826f051a0a3c1448dcd1c1a377c0ee819f2161058e0b185f882cf1114030836702cd36de0308167877a0e9a0b1c1651c4a38a40698e1f06ce0ef40b38e0d02c6377c6db916d2219371685d869b0d2d36de1de81651c4a0d9c22280611b8a389422280ed010e018439d87a10d7e030c138926082c71adc1a182cb1c5203b40438061235e08fc6e681d703c636dc01e80770d4a1ebc34a801502c645820b3c1651c3e0ef41b380d3088a03b40438061033e059c6ef827901861afc3d0873b1b8b0e9c34dc57d0be9059e03091af047e37340f1827b248a36da0b2c16508be059c144828d050609bc06f80d109ca0684043924907fe1a7c20e840306c247fc92580610be615f434d912d1b8d1a6e030844f0d363712925c0eb01ca354a6e2c0610e761bd41d383b7224a37128ffc1a1010e018491b8dd91bae039401c844f23fd4926144828d050609bc06f80611bb637b46e480eb225948a6122901ca3f703ac227857f243944b60ee85f30afa14545c9416582ce0a3c13780df01a213940b28e071c12382c1ff8403080a0d84925416582ce0a34141826f01be034427281a1010e05948fd83ff080610141b08369231e44b28ffc3b7234748a4061512d8342021c8d18def1c3a3854075844f076e44b28d1c1a1010e018407684492496468c6e351fb80c2388c6e480ed08920774858d18f1725059e8bc85f902ce47ec27281a1010e1adc22184591c36382492d8e23068648ec07682cb021612cc8a98271216147ee27281a10bf2021c069844308b238247118ddb01da46bc6e490fb216343a46f64167a2f2059a286c091047e00948ff4167a4be059413c91fb09ca0684010808700c248ec711810b01da112406186bb0d7a1afc3d787b10f421d3436f86ff0e7605a42fc8e23089203b406980d9019a386c1de90b10a1a08ba0b2c4e50342021c0b28167012611640138402a3f745e48fd51ff8cf2024411d823f01c2078c92c51fb80d600840b3827924be17e404384e51c4603b40d080610892030c35f87a10e761af43d886ff0dbe1aec3d7874d00d61adc06980cd1c360ef4858822f0a1a05a40828011074a45ce253814ca16301840eb801303ba0e9c8fd8dc88a1b05e433d86790482143405280ab00ae10da286ce230892356404b850f08d5059e27281a1010e059492b92491bb105967118449248e386a010c16502ce0084286828f22e63832286d1731c1a435c700402182c2059404380610042143422f925304de0a0c147828923fe37548588de901ca00e41239131013137e601380e08a1b0084043867b0cf237e4049845907fe100c202836106d2110404a925304de0a3c8ff850d1c0d494e92f8df8a447090c40d4df980421394704828f21ae37e2010c4e50616494c0128021004e035c06c823f244545b68b68e00a2c338a4043844524c6377c13b9160a4c738a4222808721f649868748df0a2e7021c1858ddf012246bc1449257047e373471281d703c609ec6db803d22e645e4714517380c203b422280c30d7a1ec434c91731c3d497e22c85f8a4b73824147925aa4bb03cc070525ba2da37e2929c4e50616494c6ec92571c35496607b826ca4af0244144823f0066116420152558afa2e4a929c30b09ca05840b280870d6e0184227924908be040422a924f1bb648dc04983ff01ca00e40708405013609bc8985249889e139404386b70cf619e4923809308b20ffc201840500660d841b48441249203cc92580e105123772923c0611bb6388c04891af051203b4923525184de17e2927c455249b0a242fc524b810e143607683bd0a194926137827501c208fc07a8dd0a48f08fc1de8dc903c609ec6d99245818600f4914c6bf0d5201da35bc0db01ba1adc2fc9228a48747646f146b781ba1adc06d91f98bf2388235bc1af035a06ac35b91d90c361894261920d23f2378c708830b184e48fe71884b31b1947e690691f901da0394920923f1c4d49066b0869f1c5948fe0d7920d247b139471851ff9c1a382c6aa84e523fd48de6ef8d511bba139434f8dda8d8b1b1406151f9a3f248da91dcd8b09ca361a91cd2271c2148de9068e20a3f347e490681ad1c2148d620283fea4671014235521b82aa05028fcc6b723b248348fc8de2a433) (ReplayFast.packedGroup 6 0x48ce34d8166a36f1ce439d87b10f421d1435f83f50186102c13b8d551c2e37523a0c3bd088e117c04386b700c2067c3a08bdb08ba030c35d87af0e9a4a14253923f01b2034c0a691b7006214ac91952858d7e1e8439d86bd0f621b7c35d87af0e9a067c06680d3077a111c01080870d6e01841d28361002210040b5840502f211ac29581cc8e83067c06f80d901a6111c04386b700c21d042539285018609e413d8dcd1b7612cc11f8d7b005e05328dbc0cd01b2189c30d815103a60d64176474188b2067c06f80d3077a111c0438061250e030c13c827b23c236ec1b38e1704760e946a782410e82102c8db9028a50f018435e86bf0f621e8436f873b24fa0e92942c45901be111c35e86bf0f621e8436f873b24fa1a6c6db527d833e0084043801106ce05bc18591e082bf45ac708402182be00847085209818644440a0402182be4824010916b1c0d00860af8e1124fa4824010528381861aec35f87af0f421a9439d83a52503001c03b402182be00842fc828f24ff409c705527da412057c93e92591c2149f601086b7241214a4253815f1c2249ee1de844700c217e4137828f051237546e181dd24f20e941b0836724e2382293cc73f0ed61be48c7820ea4ef0b9c1a1527581fe49ba939d02721d2382a938c0930805164e2c980e0a4db477c708520982be00848a6c45b1c2108ce01c83670816026c35a86b30f421ec439d874f2411057e010815f01da03ac9368233229949be036827f01c145368ef914ca4db409c6f7526b9ab6385c6ee52199bc6385c6b0423382be03b491a802082bf08cc0af80930042115c20183691c260d841ff840524c600fc03083c900ee1a9c8ffc7b10e660de20afc15f004208cc22b91ff088e486492c8e158126115c201836906c200c4013902704f2021c35b80611b9638540ee803f076e01dc35287af0d2a1bc400a90bb02160b2c0a58d88a43300848a6d0271c59057e01086b70466115c292852b0a52129c049840306d20d841ff840523fe09e40cf808700c2030c35d86bf0f5e1e84358874d0e764864709803f02be371c8b18deb24d64534123809ca4d70f2423551638126100c1b4802707fe19e413f8df901c203d481d415f8466024c010845708060da435b852507fe10141b08529094e47fc13c8087033e018406186bb0f5e1d3435f87a10e764864709803f0d7a1ec434c86b10a56077400a815f22c60f4c235521980c24862119c0210466498470d8021046649842229262a4d3477c90a52618896111c8138e22846708cc01092411c424964930526784fe17e2930c021248247fc13c8087033e371c0ee916d1c414956030925482cb067c0438164a483116c7104233804249041198e2724b7116c92c4233a3fe09e4043819f00c2030c35f87a10e761af43d886ff0dbe008435b921f24c208ca920d1ff04f2021c0cf806101861afc3d086f50d7a1ec437f830b0042142c92d8dc903ba08d411791250bba152c2e585830f071e0c3db922d8f8a1a1a119c06d23fe09e4043819f00c2030c35f87a10e761af43d886ff0dbe1aec3d7874d0616008435b921f24820ef40b39209074a15f420283ef0816129c91688a9046614a412080cd08b602a46b0525ba3fe09e4043819f00c2030c35f87a10e761af43d886ff0dbe1aec3d7874d0616008490f92410d6e01841de9209074a0fbc25382350a52077422d8dcea4831adc030925b246b114c22d8e2ca41301841de83a5241211aa8ffc19f0042021c91a809308ae0ffc201840500660da48ff926524ae08f41208e21088e38649209193007e474404e52659bb2111c8138ddca3ff115c049840306d20c940309265235e495c5ed91fea4cb115c049840306c201846ec92650e761e8435f80c304de497c91352658d6e018492d5263a04e3872930c0df24b714a42539218a46b008491a8e27242a378c04891af064a2f6c0cf808700c2030c35d86bf0f5e1e84352873b1c4244a61b383c101221adc03083a500ee129c01c803d0a5235846dc80df2251480e35f87a10dea378c04891af1b9e0c945ed86b700c2480c13e81d9047e0834012802f05960b340a58d8ca46b116c91a9259851a17e291ad1612486491c91a5253859a436a923d2471c363764222924f1c39491e22584471bb6493c711524384ea09ec6de523588b6067c043806101861afc3d0873b0dea48d46ec92370512481291bc0611b8e37640488289047e075c10752358d6e116c29484a700c247841b3921987820e928f0cddb249e491a8b0c45b23bd059608582cd22a5008601081651c61385e13e91e082cb385c0108165243238440d08087246a09fc91b923504fe458291ad24304f2494c8b05233a46610028b0caa304f2018406186bf0f421cec35d87af0e9a1ac47108df322c2024c9208e2d048e114491a9028a4a71adc6fc8aa300c2030c35f87a10e761aec3d7874d1c4245847165249819a0a9a90cc02102ca486404980df08060da41b0826f1546068404380612492490c06152498d7e1e8439d8aa300c2388470c83b70a260e9290cc021243238426fcc0931bf1486601081651c2e0684043830b2432490e07280ed248148666e781dd04f2024c551806101861aec35e86bf0f5e1ec43d086a50e9a1bfc39d822f243237cc8c9824706d235842118400a43338840498aa30d6e45847168df988a2))) (q (q (ReplayFast.packedGroup 6 0x130c38f873704e243c4668822d184d1cde1de808700c2030c35f87a10e761b549178e010e6e48aa878cdf1096635fa38fcddf1bb635f41b390ff09661b6c8f183a488bb116406f817f010e01848fc845902c6476406f817f010e01846ea8dd104ea46da0b1c1631b6e058c38f845d044e37161de808700c2030c35e87b10dbe1aec3d786a50042057403b80031c2247940b7471f867a2f6a22ec67902fe037c069845f02c6378c11d823f03c609b4019808700c2030c35d86bf0f5e1e84352873b0e3e11748948e268e3f1004211919282c7037c1de817f0d6e018422d8163017a06846fa8dcd1be20cfc1a1834505961c7c6e28dde8e3f037c069823f0476075c120906682c7116c06f817f010e1adc030916306860b2c0b18dcd1be209cc061915f2239058e0bf871f044e058c88d82771b79058e38f86b701be458c1a182cb08b2021c03080c30d7e1e8437a873702c6372239bc08700c2030c35f87a10e7648ca38fc0df22c6116406983bd02fe021c030871f047e00bc0f1911d21e209cc6e48dab007a01dc35287af0e6e48ca878c0df01b205fc35b80611bda43c41b3803d00ee1a943d78737074a129c259814d1afd447606f80d3077a1adc19f83450e3e08ec120806101861afc3d086f5216e1adc06f83430596034c88e8dbc8e3f37446dd82730e3d480e1858ac2a2c7116406f80d3077a05fc04380612406458c11f81e32442370c6f48db104e64912910c17f010e018492191b6a407116406f817f010e01848fcd201236f46dc061516381be05fc0438dd11baa36ec13a871f8d36484a0bfc6b702fe09fc38f84431a3e458c2fc8aa324c6387a8b1cd1f088609fc225844f22c637e493451639c52388c8b185249a3f110c22384450e8214948b18e1a8e3f1c7c68f819f21d249cc6fa4d1f9a3e1c7c0bf827f23f238848f6c4551c39347e8748d1e9c33030c94286bc9a3f05fc13f8d1f0bf23844043806102fe476413f871f1a3e17e491c80c300da008435b92030616229407081031c59347e68f871f1a4248d47184d2188b611547144d1f8e3e05fc8ec802100c2347c91c8e11010e018406186bd0f621d1437f86df019a1c7c0bf827f00da0084901830b186247b40b7816d0d0a3864008800f021e04346908e2d07f608bc71383230bba172435883f49a3f021c22c84551c46382c68f8ddd06ce09e418580c318621af42e385c90d0a1ec436f86ff0e8a05bc910816c8e3f499c708871f02fe09fc8ec806d0042057435b80ff01c2479445252678e3e499c0bf471fa1d21c7a917c3a500220d9c0a28d869ba7067c703471f9ba638846e9871f1b6f067c708471f9ba638440bf91d91ba648e4043806101861b043c6871f0d7e1e8439d86bd0f621bfc36f80cd04fe01b40109203061605bc008800f1b6e08bc2be8241245d374e0bf91d90042021c030845b08b237d46e98e071a3a376470f8e1b061609e461880c30b8e172434286bd0f621b7c37f874502da05bc90f922187ea13f4007810f021a48841174df5833e06847064dd3810e018493680c3250e374c13c8df49ba705fc8ec92871ba549b622c926ca50f03340bf827f205549b60bf827f236f1a6c887c6bf0f421cec35e87b10dbe059c6db927d1c11384e318900882ff43a40bf4c13a21e030a1ffc277217505fe0bf83ff24d91ac627e901c87ff1ac40bf8e0b08aa38420bfc6b102fe110c70991df24c6110c35b85250042057490a8e2d01260ffc6fc847504fa0f048f28c129c27384c5518e309c27110c8ef417f82fe1ac491a819f010e01848ef8bdb01861afc3d0873b185f1adc29484a700c238841e091b682ff384c8ef8dcf033e021c0308e1323be2f6c0618bdb0c46186c2cd8e210d7a1ec437f86df033e00840438e311a42480c18581dd186205b40b7822f185e1a14084810f021a090419185dd0b0240746bb817f21423582709c6b11c262f6c6e7819f010e018406186bd0f621d1437f86df004238c46908e2d24061144713830b03ba487c618816d02de08bc8a6c3f50b8e172434284fd021e04349104e1381be03640cf86b1010e1adc03086270c36116422a8e231c52372c70e836704f6030c35f87a10e761a6c89083ad1b12129c81682ed02a11ac670986b1229a49b2942c7b10e89384e7098443088e4a12709c6b11c26477c5ed9286a513024413e80e0a50f1adc29484a723be021c0cf806101861afc3d0873b24823882940c09307fd490603083bd236d384e358845b17b6373c70983bd2481384e043819f00c2030c35e87b10e8a1bfc35d87af0d4a116c22b80d900424a1c70d8e1325020fd2943c087033e018406186bf0f421cec35e87b10dbe008435b9287061605bc082801102160e948b98d8ca50f021c0cf80612406030a3a0c4491c3d1ac63588741250b477c710521380c2030c35d87af0d4a01dc0028b928d631d04703874100c20084710819f0886037c069808708b2386c6e3827b01861aec35e87af0f621ac436f86ff0e8a384c1fa8007243e376470b823b1aae090404e4e1384f603340698087080a101c2058e131aae385c02b8dd9242602a2940c06125011d063a091df1c221d048ef8bdb077a111c0438061033e030c35f87a10e7646dc2548e30a36f0e941b0836724e2389a3a0c7411c1a370c0d08e1101be111c010808700c211647048367236e) (ReplayFast.packedGroup 6 0x36ea361c0210d6e36846ed869fa23e05da34ec1a3034e362c85c8da682ff1a6c03cc06101161a740b340218d6e01e407180eb01da00840bf924b1bde02346f98593851e115486b859282ff43a4010c17f00423842116c7990e5e1cb41a640218042480c03c80eb02fe37cc03c80e5243205fe0bf845523be01e407586b7004203b411692031bd105fe03c80ed01ca03ac0108def1c16480c9354163850640b46fe407980f20cf403c8163088645aa03cc1630e3e058c03c828d22d101e603c8e070d860c2c0108ac280f3228439b86c302c601e4227817f24fe38320bfc163089e112c03c817f00420c2c34f8e1524c11a7e11386791c4a1a7c1348d5f1803091c59e48a18d8601e47058e1d02c6110c92c80790896113c7118e151c511cde0b1844324b205fc6f486c30e6e37aa3a0d1f518011cde0b1807902fe112c2278ded1c2a37c2361c1630d861c7e55190bf00f238b2361c1630a1a376422792651bbd1436221924c845b37bc6e882890a19058e0b1822d067911766ee828708b908b60b1828f00f21adc1a1822d0e3e09c436191790596021c6e582e724b236248f68d210216067490b46c3845a1c7c13886b702c60a3c1a182cb00f2021c03090bb0df21dac36180c3034234842fc471f845a01e40b1828f22fa117635b834305960cfc1a280611bba02448d790c1047e372c12081d704e6419a0b1c45d1c221c7c22e80790e82021c030822d02fe058c8ec91fd01861af43d886ff0dbe008418588a502de05b4007810902f208bc1208247048638b46bb8d611b72016439b471f82c647646f1845d80f21d040438061045a05fc0b191d923fa030c35e87b10dfe1b7c146845d0e3e382c22a85fd0afa1634703921d1c1d1c7e14680790042021c18588a502de05b4007810902f208bc1208247048645e46b98d5b1b6a496402c80cd0149117614691d91bba11542fe857d0b1a376490e8de082c711740b18e208e1b024406186bb0f5e1c346098b930596075c8fa823d04820a5222ec0790e82021c030816317b6030c35e87b10dfe1b7c35d87af0d4a08b4716845d0e3e008404388a502de05b4007810902f208bc6bb91930482091c02d8d610e6f03dc052445d82c638440b18dcf02fe01e40b18e2d0e822f6c35b845d1bc61434065802100f238b4043806101861afc3d0873b0d7a1ec43a286bb0f5e1a941168c2f232638c41fd91fb1c4e38cc1b383d91141117603c81630e822f6c11680d301be378c11f845d0475058e03c874102fe021c39b91ed1a3a48046e28dab02c6370a6d5c08700c2030c35e87b10dfe1b7c03c91ed045a008418588a502de05b40078179045e0904123824322da36aa6e2c0790e82021c0bf8d1d24021cdc8f681631b95347603c87410e6e47b49268dd88e83067c93f8df48e6f1cdc3a0817f240208b4010808700c2030c35e87b10dbe1bfc68e8dc3061622940b7816d001e05e41178241048e090c6d5cd4f227a36aa68ec6bf0f421bd422a806123211d0603c80212406382a39bc021010e01843a08455249e49446ea819f01861cdc35e83af076e1ec46eb86df0e8a0fec93e85f923c2032c450c3f5080a12023a0c22d00f2372c6ee8e0b04f60244144823f0476067c22ec1d704821172116c17f1be608b4192807902fe37bc22a815e845b05fc6f9817f1bd605fc6f4819f00f237bc9278dd10782228203cc0790886111c710916b088e111471087410042381c70d92572406499203cc22d00f2388222ec08700c2030c35f87a10dea008485b820d059647d2116c0790d6e08b4147834308ba0b5c6fb445d82fe37ac8b586b7051e0d0c165808700c2116c6e38e1f04e6068487d80c322be3762116c07902fe00840438061045a11748ec925923fa116c22c8df51a3a386c70f8e071bb2030c18586bd18621ec42e385c90d0a1b7c37f8745243e05bc1fa800f021e04342049229045d117603c8dd300f208b422e80871b8a370c926827302c637526e2c08700c201e4116827501861af43d886df08ba00842f98dc5061605bc00792551b8d371603c845d0be615f4043806101861afc3d086f5246d1176043806101be116c6fa8dc71c0e09ec06186bf0f421bd434d8dc700c2449491b422d82fe37aa0b1c1dd22d901e603c833d00f236dc03c8e1100f2058c8ec9239010e018406186bd0f621b7c35d87af0d4a0ef46f1830b08b9058e03c8163010e01845ed822d1b6e030a116cbdb077a1adc35d86bf0f5e1e84352873b0dea49042538529247e01ac25386b700c2373c91f8077000a0834165815080f3058c8b5816324b21adc03c819f1bea14a4253927a80f3058c1de817f010e1adc030822d2402030c35d86bd0d7e1ebc3d887a10d4a1b7c39d86f508ba0c2c6e19213217601dc03c857d0596001c2fe83a501ae129c09e81511b052286043806102fe480406186bf0f421cec35e87b10dbe089c01086b723b622840b781050022042c1d291731afd08b60bf822d1b8a490c1398dc29b8b058c1de808700c2030c39b9257051248148874737810e36ec8c79212845b05fc6f48dd124ae0a249104163845a36dc0b191d9045a0cf491c8dc48e3f0c2c708445d8042021c030816f000601da116c16301be1adc22d822d1bea49dc886422d88b2116c0b191d901be0ef40bf80210d6e018430d862508ba0d0c16582d705ce)) (q (ReplayFast.packedGroup 6 0x5dc08985f90512490c03086991b7646046bd8d651b9a02240aa916f22011a66198806f02fe378404790b90d6e1cdc0bb81130bf20a2492184e30be636140ee808900c215f492a9125089a1be46c58d750ed60b340aa911889c7359c6b78d7c89bf138c26f901c82ff01bc92c806f02fe42e469083310e6e023c35b81770226490c2fc82890d3236ae6e48d859b0e35c46b7c2cd02aa436a690c0210d6e186c31291650d391cde35b910324951a661b3844b0116490c04786b702ee044c08290b900c2030c35d86bd0d7e1ebc3d887a10d4a1a6436a86f50e6e34846bd8d6522a2486a690c08f0d6e05dc0898105217201840ee80150076358c16690ba8e6f023c35b8177022642e46b38d7d1a4236ea0bfc06f0042368492c836708960cc40108d9704ea36442fc82891b2a07740bf86b70a52129c03083c10e3f49e41d2417f804236442fc82891b2a0774225808b04ea03ac030869d216101be19880210d6e018406980d901be110c22a845b0e3e1a7439b90b902ee00bc0828113047e36240378e1b1b0a35bc045815501861aec35f87af0f421a9436a9149027e48946e3406f8662037c06986b70e6e05dc017823f1b12044c85c802108b61a7422a80d900de087c2be858d02fd362690091fd1ba105fe6e98e2b1bba388c6f78089225901be06f80d30d6e0cc439b8177005e08fc08981052172008422d869d08aa1c7c2218061248601bc04480c30d761ebc3528d7302fe37246c38d211ae135ce38f8dcb1b1235cc690c155229105fe22183312486008422d869d08aa1c7c06f817e8e6f008422d869d08aa1c7c22180df1b2e36846d18d9f04ea05fa198c3311c220cc435b8d210e6e09fc6d583f28e6f37dc1988bdb1a421adc6f0808f217205dc6d58105022609f40308d8d1bc6373c0d182cd0e6e437436b4df79a421adc6fb85290662186c31283f3217212fa6fbc3311a42008435b8df70126100c01890a31b5137de1988bdb1a421adc90a83f31b5609f46f180891b6b023c35b8177020a42e4010869d1b1a48fc6e782cd1bee454a690cdb501b20cc41f990b901a61adc0bb802f0c4e186c6904df98112454a6dacdb5246a0cc46da80df0d6e38046fc8e2c9c03008434e833117b6037c06986b707e642e40bb802f020a044c11f8c131bef039434f4c1388860184609806f8886037c069806100de1b0c6dd8d7d01160b34061911122b537860108d9e9ba70ef4076844301be034c03080790d86361c6b88089007605548594db58c4e186c19883f3217230bc06c80d30d6e05dc0178d2181be46b481682ee985f037c06986b702ee00bc11f8113020a42e46178d1f83463632617d22701da110c0308de31827022439dc0c30d7e1e8436a87379b9e01846c68d77059a456234fd1031ac10fce0108da88663008435b82830f321c7c1988d9b1c16023c0bb80230e6e00848ce8d9b011e1adc0bb81131ada05548c180610886116422d8e091c1a381c1b38c1286630a0c2fc83f30f321c7c01086b70c361894069844308b2116c34e869f0e76368c6908e23217205dc0458d89098604142598c27066230ba34fc02108b61a7422180d901a61e6438f82830d6e018434f8d9f011209e485c81770186361408281130d7e35bc3d081550daa04fc68f82cd1b8d1cee010845b0d3a116422180d307e61e6438f82830d6e186c312873b0d863684712808904f242e40bb8d87098604142598c27185f0cbc8a9473b8e764764010845b0d3a110c06c80d30f321c7c14186b700c230bc85c8177005e0414089821f0afa059c03c873d04f21e346ef8d7d1ace1b5c259921a985f1cec8ec802108b61a7422187990e3e0a0c6ca827902fd1cee010845b0d3a116422180d30f321c7c14186b7185e37243618da11c4a09ec044873a985f008422d869d0886034c14186b7185e05dc017823f1b6a09e46e2c27b1b7536d63cc871f050605fa617c02108b61a7422187990e3e0a0c6c8827b02fd0fce3cc871f0506008435b83f31b36382c047817700461cdc010919d1b36023c35b8177022635b40aa918302e60184221845908b638247068c2f1c0d36ae047817700461cde07f80e087e70a0c3cc871f07e617e238fc0210d6e03940768d5b2206368a1f9c02108b61a7422c844301b2034c38f827901121e6414186b700c2030c35f87a10daa0fcc68f87371b46348485c81771b12041408984b3243635ca68fc0210d6e01846cf90b902ee36140178105022635bc0aa813f059646b239bc0210d6e01840bf8da11c4a42e40bb8d87020a044c259921b1ae10fce38f808904f2008422d869d0886018406186bd0f621a6422c80d30f320a0c1f98d1f0e6e388a1f9c089004205cc35b80611b3e371c70d817703ba0fcc0828113002a00ec6b74d1f8042116c34e84590886034c35b817f1b4238946e4873ba17205dc6c38105059a485a38fc7990506008435b873b0e3e47646ee8d951a3e023c93a8d1d8042365485c8d7d011e1adc0bb81131ace055401d817300c2116422d86c31bbe1a7c617c3f318270ef42598075074a228687786a48f3311548ef471fa3be1cec141802101a6116422d871f0d3e1b0c34e827b0e6d1cee07280ed24d51cde04584430506008403080c30d7e1e8439d817f1b46348434d90b92242362234fc0210d6e367c34f8dd88e3f008435b8d910d3e) (q (ReplayFast.packedGroup 6 0x43603586270c36043205dc0211a85003e8ef80210c36189422d800f017634a2086c35905da02f6087814a801f116c010861b0c4a02f400780bb1a7d02f6010861b0c4a34ec05dc4b902c5003e8938443017a01ac05d910909ca003c3d886bd0e721d94061810d02c6129c28c852b208205b686890a682c701ac0a6810f8036429a086c4e5224e110c07f8799050601ac01086270c3634f469c8367021a1464253815120560bb2086c51102fd003e272845b08861e6403587450452003c7058e0706ce0fd4205815f1aa9003e221845b04521d1437f86df09ca03fc3cc830b243e058c0078c3102de05b41fa82410bba1a142e4810f021a05e427e83230816442c68c901c84531d1437f86df09ca00846968d351a2e0774185921f046a003c0b7914d02d905fe23483a4817b378c03591df1bb61e646ee84451b7601940108d2f0176442422d80bd018603a46a8815f8096455205ecddb1bb20d9c6ca8ddf09ca11140108d2f22121af43d8874507ea101c2058dd71aa201448aa40bb817609e413b8dc2817737146ea406f85060a9a007c22f001e07740b78dc909ca3732010c06f00421adc145834305ae44e403786d100430084037833d00de0a3c92f402180421a6403740b18f1a1b32010c23302be02c405e806f00421adc0308d911b2e02ec04890c1050e08fc120833f0686075c70140bb804236840af806f0d6e0fcc6ca828f06860b2c05d86f90bf217d43b584550afa1cfc6d181671b3d057e037815f02fe138c19e417f82be024c35b817f02ee00c420180df066105fe0af823300de00846c88d9704e605fc19e415f80de057c34f90e90e6d057e037815f0d6e0a2c1a182e7067e476403686c301821b5404790e721c605e4378833d2206070c07085930dae08a41388d6708ba34740aa894a845302dc01081731ad237446a98deb1bde00ec0aa8229077a474a36bcd7f04e235f236ac06f0042365413891b28d8701bc0af86b705160cfc03680610dae023c873817721c604140e180e108861b54061808901161b0a36ac06f0d6e0a2c1a182d70596018435f87a10daa1bd46b5813e8deb01bc35b828b06860b5c010919a8de343a403746d780de057c368c6b705160d0c16b80211b31057e03786270c36057c34f90b90e6e472c8c5834f05e11a7e075806f004246ca0afc06f02be09bc34f90b9228d1a7e03786b704de0cfc0108d9104e646546cb415f80de057c34cd19f066342e48a3806e82bf08cc03783250042365c6c883310886057a198c0211b42022c03786b700c2030c87d86bf07e636543d0828f0dea450c1a1423380de008435b86270c360a0419f8343069e4664178406f80421adc0378d9b011e05dc01882331c12100c22c8e1084670084037919d1b36023c35b8177022635b40aa8105004600bc1988737011608cc6e191d91b123844146869f0d32069492d8e0c8d33018434c80c28d3f112c703469980c21afc3d086d5244a04fa119c08b004201bc8ce8d9b011e1adc0bb81131ada0554873817906621cdc8c191490d4e1ec43598233034a383493f91031aaa102c04d4233866201bc6f48021233a366c04786b702ee044c6b681550e6e452435287af0da21aec139808b020a018406181410886113425385291c1901be198802100de08cc8ec8d8909c61a7c34e84570d32348234fce2101261adc34f83f302ee1cdc01881130806110c22880611bc636346bb8e2d011200ec0aa91a88d3f008434cd0b91b51138e22c925884670cc4037924302fe024c35b823302ee00c42018c2f08a238b2119d24307e605fe01086b700c2116492b927100620da48518d9d1b2e367c6c88d95007e0edc07580770d4a1ebc378919080df01bc1f990b91a3e05fc70d806f09c647641f9808f0d6e05dc08983310e6e42e49138061011608cc34c80c28467363435d87af0d4a01846bb803b0465138e0bf806f1bc242e468f833100de05fc5ed8de1011e1adc0bb81130e6e42e46d5806f17b60cc40bf8de109c61a662268445217e38b2271c08b011e1adc0bb8113020a1cdc85c80610e7508ce0aa807282ff01bc198817f23b20fcc85c87371a3e0fcc04786b702ee044c85c9227242a018427182331bb6361c6b880890076055406186bb0f5e1a941e0807484671adc85c861b0c4a459404586b721ce05e491a82330d3d138e1f9808f0d6e05dc08981052172485403084e30116030c35f87a10daa363491f921b1aed138e0308ddb1b0e35c4712808902aa12cc904417f80de00841f990b902fe1a746908c2f246905fe198806f17b60fcc04786b702ee044c082802f0c3642e439b862502fe45940378bdb07e6138c90a8db489c7022c713417f81be08fc609406f80de49640bf806f0662008435b8de1011e42e4873817702f2044c2fc828909c602d40d1869d1afe358c6be803b2206409c6a48e1d238a091c1e991d289c70cc4037817f1bc2023c85c86b70e6e05dc08985f90512041492180610d3214a425384e31b7635ec6b28dc9011205540a086d10dae1ebc3c686a50d8235bc06144e380de138c2f94d73952a0ca454944e380de1adc34c8529094e0cc40bf8de1011e42e439b8177022617e41448105248601842be84e3224a02240ee86f924aa1dac35686d91ade361c16681449adf11148138d728d330cc4037817f1bc2023c85c86b70e6e) (ReplayFast.packedGroup 6 0x8492d85368a1b003c8ec833d00da008469780f91bb6374433d8679060601ec133804d009643440288d671aa235346eb8403887e05ec20789fa867b003c8ec806d0cf203fc19e807d880601f4271c0ff04fe0a9219ec0ff04fe0cf415344df83560382201c06d009e429a19ec02106b234ca198c1e1041101f6866826a801f003c03e8da1066236a46c88d9b248606bc22d8529094e409c6d18445004234a403283031b1e07642018d9e866301f46d0808b001e366c6c892430662365c0108d290cf20c0c19e8d8f1b2a099c1218d728663366c34e8d9700ca369c86180211a5201a41a283031b1e137c0af8d4a80fb003c03e8e091c22370c6f480211a6a0cc40d7927f09c60c0c6d844e388b614a4253844504e601940ec8e0708070d9c1dc871e8663383427280211a6a0c0c19e8de91b6219e46ea826704862a72117c2890bf90436034804f00fd01f60868e27001e043403e9027045d05b6194816c845f490c0cf80871be6373c7168065088a03bc06186bd0f621b7c37f822f00420cf46a1422f8042350c07c819f010e378c8f281dd045e09041238d61221642840bc84031aed01f60868e2700fa04340078330867b03e4034809106060cf403d4331a486067c04380210c4e186c6a18dcf1c6201a407c8065154613943a0830305960bd46dc81ab209a07640e98179041a14ac37c876b0dc61da40b58519020a45ca03ec10d001e490c0cf808700420d1403e8d3b1b9237b47128069060601945518db309be057c6ac407d801e0434198807c89bf094407390b686630cc41a29243033e021c0108d431c6201a41818aa309be057c6b044df9b72039c12884de866302440108d3101f20c0c198833d803a012c8e1823c8663008481e8d3080fb043403e83f3017501f6007807d021a0cc46f1407d804234c46e8807d0679137e6e78065216d043626f810d0512459a26fc679001e04340488289047608fc0f1826d01e6009400e9243033e021c28680e108aa116c89384df22aa0a240108d2d0a6e441c34d870c89bf00848aa8d30821b48340079243033e021c010810d1a7637246ed806503ba0c2c1f98ddb1bda19e41348d59048e039c59e822f0dfe1ec435e80c30a2a38948138e23088e386a1f8c5a7090d0436007810d204e137c03e833107e6409c010853724050cc6185800f2486067c043867904d2138c198824701ce2cf44328b4509ca0fc46e680c303ba47a2271c0210a6e3004691407d8616040481380210cf218946988df100d21394452830304ce36bc59e824b1aa6012c054909d00f9137e8139243033e00846978dd11b76377c032844d09ca0fcc0108d2f204e377c08080871aa2039c06186c10f1a1d9c26f81cd0a5614642548dd889bf434481f445d8d82030a086c00f021a11746dd830b07e636f46dd8dcb0cf619e4134843d1a9e102c1238b3888bb003c086833d07e61172234c445229d117622d8529094e14942958065248619ec33c8269087a11a4185845d1bde356c1238b45167a0fbc59c445d80ca067c043844509be354c07780c30d7e1e8422e8d5689bf111418580f900ca01a40cf808701d2102c0618b390d76091c12587af1b5e1d34027846b075e01f2234c45b0a52129c921819f010e37446a88ddd01ce111406186bf1bb21e8422ec3670772479a19ec3f30679100e084816887e7012c0349154867b19ec33c8269087a0cf4185833107e637bc714824709ca2cf2198c67904d2354c6af84e506622cf21f9c40b1672307c12384e51be10cf633c82691ba235446ef8ddd09ca102c5ae83319a9a0c0e027903e821b490c0cf8087004234b469e8d2f1a62019407784450616077406186bd0f621b7c37f822f0482091c1218d231a56023402a90a101e63494052810902f205a2007c00f021a4692119c04f20dd05b65cf8b9b07de2e5a086c00f01ba477c708800f01ba477c713800f035e043400780dd23be032406d80d5019e05b405d8de3046608fa086c1ab001f003c048827d047e009408680bb01f608ca0bfc45301c10436007809104fa08fc010817f019a04341818d28821b003c0bf80cd012209f411f8021021a0c0c69a417f84fa17e2086c087021a1e64007809104fa08ec1208e1723aa089c893924702fe477c066809104fa0c0c11f417f804205fc69d4303804a08ce00e807a82ff00846968d3d1a56348c13d8043081603a4087d1310139003e007810d1b6e36a2086c10d1b36458434e410da2c237d2007c10d1c220434713810f021a36a4313861b001e0bd40b6822908a605fa114c61b0c4a45920bfc30b017608a40bf8b9a8453373c1668d8c82ff033406c861b0c46166c33d8679173e2e741f78dcf1c422e5c2bf843d086e38cc025902e82db0c2c313861b05ea1894261923d02d9043e6f1810d8c4e186c00782f5021a366c6d08d951b2235e416681730b92171c68d861b0c4a45846cf84c31b4e12cc5cc8bcf0d0a0c0c18484de821b003c08686270c360bd431291610986043c7048e071c1a360c25984e51601043e312861b22c2130c185816d2476043c6e48e1b1c4a0b342598b9882db1d045cd8c2706b2260c09e8d80821f189430d84c3247613946e68e1f059a12b45cc410d8c4e186c17a8dd51bb636ec6be82cd1afa186c31291611bb2130c6ef84b309ca2f3a007c00f017601ac086816d2099))))) (q (q (q (ReplayFast.packedGroup 6 0x366e3488682862f0ab419783169b33019439f912b219e44bc005820e9b2f023492e46198b0e1dfc30c4d9180ae029a6c7d28124e20da481d4d8da28a1ce26c5c367078636261d38d87914201da0bfc1af020205fa3d8c06309661ec482e81449b0b00fc07583cf00ed360e1e083cd1f55360602580a69aff11542fb4d7d82321a620d8c1b1023205c26bdc5ef087d35e606680cb0bf135de08f81709aeb03ec6b9c051206135c60d182cd027d35be08981a91adb062c0b84d6b84120ac41614d6983560d540e94d678376149a6b2c1030549358e2ab862e86bb02340cc4263a142064c029826306b935868f183a49abf022413c90ec86bb347c2a0835d039d356e2a081ce86bb0d743414d57891a12726aac2af0581354e08182a69a9f14ec0e94d4d80720f242098d4b80ea35268e8809a9a8706e40a54d4185060a9226fc06b09bd1c06380911308d134fe06d81ca9a7b03fc2404d3b8a0a1a0a69cc30b033e05a2696c1bb1a5934de246909c9a6b0d8c1d24d33894e0532698c11102a51af60db806b0d7934be22d8c129a5b0a3c8254d2b8ace18ba618cc31024934a608481249a4f104c04d4d258a0a127a691c2b90c5d1a76079869c9a43032c064833e9a3f03dc0cb842f014d347638a87b29a3700cc1cf4d19a0a2082268bc141186344143634c2f841e1bcc399837c984f12cc0a24c13851e17ea354c6a900ed300659c814a97b7013c81e4b9f86c60e9a5cdc72d0ce92e660d681ca972f177c3b74b93851e0cfa59ec74d08d52ce608d82c296031aa49054aa38cea260e396834a8f870db41b5862e8f7f013481e47bd820211fa381c2f302991a76242869d09010bce32a82ec85d70bac31082f286671c0c8f98332821f021408747bb80ca2e4a3dbc08b225901e622580788d2f019c34b47b5811247320b2c27b02c91ec622691208f5f02148e947a98b3a41a23d0c50720d91e5e04290288a6f008429b478d87a6418203bc06100ed01ce030807280eb018403a45618c6615820b4c08702d10836032820c813b021404e4231811208c20b5c08702d505be043816e8753019c1d443a780ce0e9a04cc08501310e9603383a4875b019c1d643ab80ce0eaa108c065042108560328214841f0194107421380ca084a0a2c0630289050603181408287018c0a1413f80c604fa1fac08b07e9026e042809a846b022411a43f781160fda32dc6310cb5158e31985628abb18cc2ae455f8c66157a3c3c06b222d1df63d4877c8e271ea438947758f521dd23b7c7b70f691c263db87088dcf1edc37347578f421d5a365c7a10d951d0e3d79210802b1ebc00a472f8f5e1d0a396c72f0e591c76397871c8ddb1cbc37647618ede1d82375c76f0dd51e063cb87868eff1e5c3bf474b8f2e1d2a3bbc7970eed1a563e186948ef71f0c3c047538f861dea390c7210ea51cd639087348ecf1e343b347598f1a1d62399c7b10e651bbe3d886ee8ceb1efc33a47b98f7a19d23dac7b50ce91ece3d986748f3f1eec33a479b8f7219d230cc79f0c311a563cd8618802b1a5400a43ff80ca0ffa3b5c10b00c643ca3b4c06d23591d9632590968e8f19343344745812241da3a0c09120e11cee0809034815b023405640a9811a02a210ec06d04390ff604983fc8803024c200422580da0892110c06d0441087e036821e844701b4111423f812208fa11cc091047108ee048823a847b024411e414b80d6052a0a8c06b02a1054e0358152810301a404040a7811a029a052c08d014902ae04680aa829f01ac0a7414d80d6053203fc06900fd05c6047817082eb023c0ba47378122470238fc0fd20711c3603690008e17008469f46ff804234f237cc0211a751bd60108d388de3008469b46df804234c236ec0211a5d1b5e0108d2c8dab008469546d18042349a366c0211a451b0e0108d288d83008469a46bf8042350235ec28f22e9057e035815e8d7706ac35bc06b21c11ace3cb870a8d3f03ac8a4469d8862150234dc69120251a6603581ab02951a162f782668b27193433240bd80d606ac05e450d8d22405221bc5ef086d11a60cf8065059a473a201c53b208d0cf612181f682ef06bc2944173820212020aec67f06bd030e390874680fb05b40078281069e0cfc06482a680f71ebc36e400f80f6003c0478021035205dc011801b214e34ec69a808b0352439c0c58179220642e40108d311a4e455c6918d2504ea018c0d1804100fa026435987b10d7a11a40618d3d089a409c69f407d8042090412391891a5d01ee03d806d001e42e404786270c3606a40bb802f235a0bbc1ac91b480f7003c04781a902ee006c01180ff2172189c30d82f5004201f403d8d3480fb023c0d481770036008c873818b220605740b990b90c4e01f4161416d804234ca03ec0ff06b201ec3a080210cf619e46968d3b1a4e0b341f7807d1a861e6421e407d82da2e92007c00f00fa36846cf806708960cf46cb8d9b1b32008469480f923b2365413c910900da0c0c03d8d8f003600dc0258051048614546a58d9d1af2039c20781a3021d01f6286800f00fa37a40108d3501f247646ea8e0900da19ec33c830300f636c4133804d0096434402882431ada35542018e0480fb008469a80f923b201b433c807c8a1b143407c800f00da189c181807b009a0b1a28ac06d03560b740a5450d8a1a0c2c00780bb1586) (ReplayFast.packedGroup 6 0x5128b2c32b210e458e1a491618e5a1f328afc0d7018e0a9a8adc06d00d60abc17851598a9a165a8abc0d9018e12128aad03d003a08728a8c6ab0e7a0ef41d2800700e91a5e34b820ea0ff41fc1a5514f8c5218b40f9514d86c60ecc1d246a988d61aa43a85119809644628a4c0dd019a074a8a1c28b24ed44f6211913986d20ff2898d099043939b61208247047239b2896c4e502dd44a60ce810b0289449e079818d01494496249912186e218ba88fc2770429447602d83e9073d446e0d18144a23303c403f51178f021d7a888c06d043e00ac070510f8f4a1dcc2ae510b8eb6061a883c48d21f7195431750ed891e0e7a817c5490ab91e0e2eb850f205e184c30787830b9540be28785d70f9640ba20dc323083521d62a68874883717a404b879f0e96106a86dc655097137c62ef85491be2172a868c2b3025e0b1a817c4f30a1e139a7b8c54b0b953c7e2f780a304d13be61c2839500693966195902e9a3b015c056490d86be0a4430149098eea1e4a472c5a51099223641587f901a2033c1a180d301a2209419785f91f751fee32582a58d1e199a126c82b0ff220941528691049a19a406980d1019e192c2fe8343065e3eea126c825049a034c06880cf012222041a185f90ff6247a152c24d054a1fe441282ad111a2414440808d011e2394883881891cb2374046808f012e058476a488d921a247c48284f3110217741158505120a0c6c046808f1a3a0584876881890eb16d42b948639212143c48147ff88c61802152c68f0ff2034406780c506860a941af47e9865e3eda3edc0d3018a12123e9c62d058509363fc87db21e609343ff888d02c202440478f4f04562242126d0b321f61fe43ed87d321e6218c3f4824d1c0a23e2126c63101a20234048802b011e13dc0b082ad06363d3c76a8f1f049a19d438e8311059a08747a647e98fb642cc3fc90f310c60ab418d8631011a023c2ea87e909ee058433a8d1d1daa3c7c38e824706223d6416684e31e991fa63fc87db21e6218c3f4808d10ea135c26788c511ca1234868909d21b63be243ac0d1019e0d0a438cc0b0d111fee1978e0a8fa71fec87984d50fa521b6284843c90c7034c06880cf01220d0c2fc832f1c1620523fdc1790a563dc23edc8630ff242cc3ed850709fe3dc23edc8750126023404787db21e21fec0b08ed51eb63c7c09e8871091a3dc470184d702b221ac72c909d07b621b42058f5c8ff30bf442f87f92216207a886c6750e3a45fa885c359221542fe04680910bda42fa885c08d012209a413285d50bda215c0fa8853108e20942a485ab0c7a406a884c68104d11fe63fc882aa20f141c87651038ca212fa880c4ff1b9d4026318832f20111fe685983510ff244041158852a2030344015821d0122023c78e8f4b1ea20b3441247f9a1e61fe40b088409deb092c1218ef49ee3033c06281cc9dbf3b7c1238f70a1ff15242af50fb81a2033c0498343001d43ce28390f1811a023c876c1350331438e1f784e6a0fb192483e50e18e2604e41684d938f3e1a843004d1d8122023c18a8d931a3943763c08718a1b7025c46850d78f3e1ddc2ae50d1865e2232866c2692187034406282a69b17112c6c550bf840609aa6dbcdb70b9924763e0868883e30c6c0f8487f8c560b1a43dc87f123a178c43d487f8bae177443f49158b56215a488c9110bbe176448e49119222175c48a401583ba005285dc48508791e5e01c807523a21e5a859c029019e052a858c0d1018a0a92853c28503d2087a840c27f20e141de02b80a883e3177411587b30e2a0c3a0f7c1ef03e218ba839c08904e24682838c1e1043d149e29380c9090541be07f8359054141b613d81a7225d07de0ec81f6a0d318fc344506781fe41860d680e0a09714042108682a08f03fc0d780e0a07709f41524e27835a389a81cd0071c2d32662d785ab193140d62ef8e08992b16942d485a1192940c62d585632033406432d502f863e0d2a815c06b098140a62819080a03b180c800c6a10f553eae1e98fac9f3f05647534e31a1ca13a2716c10101e63af26c3c447077a361c1d54e2b8072102c04d4e2989ca0fd20b4c19d021605a2713c281068138968e880989c4701240934e2181220a1c07046c9879a1b2403a4e1f820e042c7544e1d80c6482270dc05d0069385e2a98e158ca618ba708c5790bd617b40564e0f84e2076c12182309c1b06cc14383388f971d843e5875f0f02172c3068686855303d405442a38552032c1514e0b84563e7a704c5470abd381e34786829c0b13fc6cd4e0389fe1272700c38d094937de30d86829beb127431485729bd30c646f44df381ee120a6f8c55d1bdf1dd43c24ded8c5615e26f5c68d0d0536762ec8d9c89df144c27745cf8bae173a6f4c3290625378e10182c69bc30e5c2514ddf8bba1ecc3bd85ce9bbb19542614ddb8722376624684a09baf0e442524dd58d22150a6e9c32b05a137463cf87810ba1373e246849e858b0abc1624dcd8a16424a6e5c3970af1372637587b89b8f1dec3a44dc5872241ca6e1c551006936f628784ea8e9f1ccc3a7441988ca178420c4dbb8aa2153c01a4db989f6367a6dbc77b0f6536d68d8834a9b6707d46d8c135058d094e14982529b5f078c11c4da3811602146d14d9d811602246ce4dab8f4e1e126d1c4650831367e04380850642061a6cec5490ba1)) (q (ReplayFast.packedGroup 6 0x331a65fc5d70bb6176465f4fab89fe127a64dc5ad1935342e2d685a70b62342a7c6c3bd100d3e2e329854d0b21392657885a515d51ea672487a89e8703ec153478d9c921e347504e498782392279fcae9193716c45934c958b3e16b42d58c9a9927325c64a8c929c4b00e47124d8183b209ec10640f181e2360279ec1e304113c9e27b90949d9f155401a4e9b86ca101c1fa474583d21d12712c0e51c4a01ca74bc121214539ce0d580f32245395622b85249ca70abc8924e4f82220b540a545f5836e0d022f9c5f301be17d2379c6ef0de51d3e1e28413008a111c1b1874f229a47fc39c474f878a104c02280e909920de43a7846a9a2f021c085819d21d523ce0e68d9b039517de31c8547221e196a114c5e52035064606c80d70bed00860c88021078201ac03486d1075e0ee41d98e531c9e08a468b84ff1d2e40ac72a84a91ce637ac4794e9780d601a436885349cdb15bc731c2af058d396e28284a29c7f050471f86d29ca3177c3004e4ba38e1c148394e41869e0d02010c0211a2f39b4470c0d901aa01ac460c525098100860c8802102ae12b409191010fc914fe0d284b3028106460c8802100d614fc7978155075e23bc8ab853b2056398c7e3453f83220ebc217853f11820f4c4708fac918314fc01081911a2e041c0aa803b075e2384460869f0d4e38fe869812891c308a44704d1781d600ec03486f5075e01ac00b802507a6056c1eb8f3f00e63d0c35391451a2e3b3c7258405013a09041288e411e4d345e06c869c8a7f0644010853f1a2e05543ea434d85260c7c1a64d1780d6459c79f453f8246467429f84a491c30364063848500d21bd42a04807900e0f241e78ff4900f3fa41ea8fec885f035c816419180d2008473e8f3d0321075632a82f4832301a40358e5102ae048c06a80231a2e38fc0ea8e5b02e206446e787e483ab01a40358e5102ae048c68b8e3f020e1bd406c80c7002e06740a086d321ee3e2c05380a50bde201c21781d511c212940b0913d1d2e44b43418e9b0a7a14820eac5ef00d61304341835b0a7a0752217c069085e10cc74c83c51d1d201e8c788069f1701a40358e5102ae048c3f285071b9d345e034806b1ca2041c7c58e5b033a345c7a04f8b81aa008c8514f3d80d201ac72884a709563cf474d4f41808205ec0934f3d81b203542944f198c52128a2b6c56d0b893a0603686510b2d0ed61dd83b49c8f094404e4e418ade0822473c1d90419231e11590028fbf4404242410f8c5a1884261405f80be39f41e68fbc80bf0f041d98e7a8043008427f810f00bd008602f80211c82391c47388c70a1640ac1d784a90fbe40ac74048e780d21ea4285902b00d63a647288e9d0a6212ac4738e818a86198c4798e7389ae1f92723c50b205601ac1e083d31d023cfa010ce73078239cc8ce8021075e01ac78c83cd1c8e3cf278cc05f0a1640ac7404e739ce6017a74fc3bf07963a3a739c50b205601ac0348e731ca23a06255883a9ce7142c81584a9107539b61d787de9cc712ac3f24e4784521502720ce9f11df0f041e98fc4918f01a41e087a907723a82437c3cd07ae3fb2087c3af0a1640ac3ef405f80be0f0408747d983ba1eea087c05f00d6043c1e9916d1e7d14e613b9132845303640638f18821f017c3f58e470a76043a09dc855052620b2087c10f00420ebc06c80c7079a0f4c7f58ff309363e2a087c0d70d22043c1e0813b0a723eba09dd15f1f55043e1e0806d021e3e3429c88c0821f09cc08780eb07ae056409d81a324a504ee34686a310b5043e0358f4107a614e479f405f8fd6391c1d7806911de08a474087a91d3e39044608e991d3a0f14747853d00d20afc731849b00d6394474c80d700be009c00b86830ad640b41cf88c71ce2101482584350bde03bc1398e971c7e11140218251021e1f6409d886e9c833a7c03487a911de08a41d7806b07720ecc7298ea11d2212b429e8e408d471a8c8bb4e41893601a406b8027002e0094341856b205a0e7c4638e73086a17bc4378e6d1c813a7e0348e939cfa0ee473f4e819c8e1fac29d88ee9ceb3a741d98e948453036406a806b0451231e2cc88c70b7523be1d780d901ae031c0348e811d3640ac8b483b907663a7c74982bf0936467c33e86911aa622c424088ef1cea10b4149826d10dd467e0348e9b07663a4c1dc8e9f0e160ebc06c80c71f171a0c78cc42b09013c5e91186dc918301b44608f8a9c930f4c1eb8ff49c8f39240348e471e320f4c78b4f199c923c6429d919c9c930f047244e4b81b2031c2404e4980d2392c3f580690a760ee4724519d875e455a1dac3b51d21466e2a485d90abd46662a68574a32b18a430e84bea32717142e1854d0af146462a3855ca2e709ec92945998ca245ca2cac5990c3a16528c7c5051b9d462e06a80c703a5460e1e08fc89bc312342828de0a30318dc34350938652424a6c4c013000a36228bec03f00ea0dec39986a6a2cf0f2479e515b8d4a43bc1d24d8d9b1a026a17dc64f05f60a9286fc5ed0d0539a632782f922b5231e3269172918301b403483b907a639a23f5d0df22cd1f7e3ef87eb11ce134c46047eb8992133446347df8fd61f7c26287e4a2e701ac8b7c48d097d459e8b387d50992210a8b6c1590fa93ebe6a98faea2d301ac0348e55095a3a6a8b3c06b098220ea86fc0d901aa149210ac21521be) (q (ReplayFast.packedGroup 6 0x1a3484b52db819a14a23e0c32b0f8241a266bc59f0489323e96d8cd71a6e323a96dc4cf13894b66283849ea5af13d465a52d58ca218bc767c5531d9d4b4e92d8034a5a3144c5b5526986ea49a2967c38709454b3602e839f00660822965c5ab0f8f1f1c8c0521f898e13544a450ff80ba3462124c5ab048b179c31982450ede1ecc90f87910ef6180c12192b8848b09143c88773219243fc12492b8a407480c95c4e4b84e2392a438c2ff05851e3e438878e8ecf0be48d7451988ba1d9c28c52c985f24b1e2db90429c63190424585131c621a2a962c7751b514b0e2db8592a5831a3c17e8746a57f329c26489aaa35f04d41614b9b863e2e6c72c4b8583ea0b02122c5490c06091412791af25712e0e5c185d70bba17645c252bd8a1e144466952bb8a1e14444d751cda39a4ae62a485cca0a7414c817422d845a1812484c9090c09380628481351c014ade22c912124e1445e88b85caa46f1f0c1cf5235a46a48da95ac633243d4ace1469130a5631a8439452af89264082956c10103a64aae06e8482a553124c1b952a785262b4a952c2f90cd54a8e22b9280a543124c317529f88a24a0294ed0d30e714a6e17c876ca53341e427452978d1e4a5617e866c9c2b3854949c05703314a461498602a51f0e542bb528d83c2165a916c76f24594a2e22b83fca50f1eac3bf8586a44315349105285851a087293fc54d0aed38560cc80f301512df62a68e1496bf2df42ed85dd16bd2df665a85e916f912ee35d84baa177023404980c501a642ea93ec54b0b9949ee09a8b738a0e12924b4c96909922dca93cc4d5098e13444ca5277a4ee133c26b8c82a4ef266426589b086bb023c1ae52738aa207ca90ac19901e6074a664d215087d2d9631d863d17a11e0e1f7878296c72d8c2ed85dd0bae2d925c7cb8f0bb617745b34b8f971e17a4664526d8cfa1992935c61f0cc9458e8b18688a4d3122424e5267a03a45da932c5a50c01498e10c8596a3f717ac8fd52618c260cac8b1525f8b9618343444b6396c6331c2f48b8ca4bb13ec27c8a5aa3d30da42004b638bc2178c5b14d0d891a47a25c1cd0d0bc6177c5c14d0d9a1a179c5c64cad89f213cc6564a7389f613cc53952058a1e481292dc6530aaa18ba92cc5130a1e3372540d25919e613dc540525989e613ec53b52518c52187c928525589e62792928c2190b35493e2898cd6a4970dd42515247893a49161ba9018a487016c1cf4c6d98da13ec522523d8ca218ba65cccb914be13e45404cb989fa13ec65c508ba1160d2a52bd23d09f213ec52b5241a482314c27e8a3ca48313e427d8a36a47f13f44f3523d996613f453c50cb80ba01642514f719ee2432c83450198bb2406481751858bce1dba896c0fb22591a1e28886868ea71d4c3d14dc38a8e18e48c2439b8af615d41cd8dc2a477194c17852258c72489291cc055015944861b79120a46b176491a5237a46e179c2f28b62a46f2e0c2f48cbca46b17742ed8b60a46711642cd522f86560d2a915c5db0bb232ca914c5db0bb2295a913c45107f948962d0865aa44717942fb52218ca216424c1c9830f99487e2a485d9243b414c2af521b8996266a875d0eb09814866325859aa42f033493851418c82144c8a04a538b5616bc5295215a4e211442204c8f991e135c4e2521389a213544cd521181ba0d02904c03124e148162888ccea4071e143ba902ea40341ec18a51ff805e00c411f80df24e1374606d80dd23fd184e321832b0d11181e30986070c12174488b84ec8c271ecc6e890790c2547fe11f91fd806649c28e1c5a523da1f1e8e187c6a3f70e3c43a51f9820212128fad0c923e71e4430051ed8c7e1a1a8f4c64d0971479e32585908f531254317478d8f521e328f2c495028e37728f0c5131f6d476e06d81d28ba7152c2e951d3865230f28e7c4750a8547363c087c90d11472e1cd91c5840a15e28e1c7a722ed47063b791b78f4a45da8dac5df0ce946ce2a491a8a35f37bc2af51ad8bae34428d4c6372035469613e82a6a33f36ac2e751558c6617642a48dd0a2a334542ef8d0e8d5303b4354441b89fa106a6afc19f1abd04a602481288bef16842fb45858c7e1612836c0ed22a13bd607c80809dbf3bd476f4f8d80ca41b2293c4530a4d361e0768d868f6306943d8407981da01e27a0c45f1f193c9e18e8f269ad303fc6b44e4782123d02021c0431c8d44b613f9154876b0f0c1da486f878221ba833c1a122591f2e2eb87ca83ef00f40fb4c998b423262693c0e91a4d0a06140906689df122c2774dbd89e636f26d1c5e11b4535360748d4c8f6b09e43da47af80721eba74dc4451d3546760da8e54a2db06d40b848e1a20223828b4c2832059459e0d5814ca28706dc8a150358bae3dc26d4c59f2069368619590869b2b021c0458da10112365492b8da8a28f05d401890e701ba49c40d9800e804f035c035802701b249c40369147001d455e34687469a3f014c68f46138c2613b2899c6810cfa150a892c45b05120382891c0870116122427688f6a23f078410e510f8d0219f424e861f0cd143ae86d86baa12b09fc111507383c20882801c5df0ab936266c482109fe718ac2cb4fed81d61a5a7f5c363075108be22c822e8d2f362434b4fc788b63ef60dd85249f5f077488f4fad86320c7451c4cbf997e3eb42f085df19793eb665f8d0d0bca) (ReplayFast.packedGroup 6 0x390e7218e7704a239921cdc5eb07354fde31082c0a5af17ac2b94f198a0a0e5c78c8dca9be3176c27e876e99df110421e837507da37c2656ccad25ae33ba8e2c5ed073a47129fac26b01eb03d40534a7394e629f427b8ceea7e70c8c27d876ea063177c81853f1a1de1d52182c30509d14fbe450936ca7db43bc39853eb885a36426c6c0e926da102c6c6533183464cc29f4c5df27cf151c86b535b81da4d6a829c5d920a536d631e8db4a6d301249b453e58ca60bd289fc689227e466a9b1c29126c54be697c92f086df0dbc93841b785da0bc40db931f220e05329f1c1fb0be1346e00e8d1aa7c3014c05653df8ed2465c9eec2b1058146662f6820323314f6e2f68574a7b303e40e653d78a0a0e5c24e47a98f5200d29a7c45b269d24264848562a67319e41339338853303ac2ff8298a7ab143c8c053d38a0605c29c3c507270d4f469978369001d4f3e88084ff279b016c24e50e38916438a9e5c5eb0af54f2628384a2a6a7167c31f8486980f02441449352842709ec1094baf980e0cbc5d753c786b201ba9e2c289047d4f0e28284a49fe304042a14f8f9ff63e3c2bf8ff0a7834efc5938b310b3e2caa800d0010c094efe9df8b250b4a2c8a9dfc5a10b562ca29dec02d073d042e0858140a777042c0b553b983d2163410f53b786da0e7a9dac1ef0e814ece8a386c2a76312b426c53af86ce112c1d353ad807201d29d5c11d02a54e9600d93a4a7530ab418853a78112021c76953a580620e7a14cc27105314e8e7bf82cd1f651ae639a86b8a04b06e481253a18a9a16cc2ba539f83d20a1410e51a78222469c0a5539d86624e6e15782f700b20b0a006c00d00261eea9ccc36925153a6e3008e9b25d54e5e088814ea72b0a3411153938d1a164a9c8c64d0cd54e3e2a98596a71b04d43b6522f864248ba486ce09270a1dcc192879112191d9e1578766986b30d41978be4a6c3384c9b09266a7171a249b0c32526c14e262828440a70f401c24e5385a0d244fc6d4538385ee1db29c0c31d0edd4dfe318831d09fa4702199c2f71aa9077e18481df0666471a85bc0ef089242da9b1c5490eee1e049b1855ea3eb47d42e5537da09e12e29bdc05d266537ce20f8df2a0f741ec2744fed84e63fb29bcc17f09714dde2f782a2a34701848d1537581220234132881ea6e706942559330a6e3113c8a6536f888e12b48a6536d88960d9c1d24d4b879a103c6a5536b823245b2364c03b0d91309e0d28c26a6d30d8c1d98378a6cf03ac03b48b189f21dba444c8b1065622229b2d2230fd93fbe1db8feea003400432d5363a57207d41138266a6c30a441af4875872221d29afc28926bb07bc11f51cf8a02473a836c44720d94bee05192faa5d7176497552b98bb24ae28e5c5ef239540be2ec902e9b9717ac6e5404381ce010a6d1c4f91b454c262f69308a07304448b3443b806640e221cc43b0d0210e2023c047077e0d8c2ad837ca6b70f2401f8074a30b18cc8c2429d853e0a74070535989ea1e6a9abc04d00fd4d5615982c2a6a704048ba535183ea158a6dacdb50cb54d3e1419046a69b09b4135829d047d4d2e2879086a6930234049843ea68f051c25f5345828e0bc23d4d3150f514d0e2a7838b0ae5230e26784d7118525ae194896aa68306ec19f533f8ca6165a985c39d26154c262a881fd0ae9476e06591daa4b306a48514cf3a4b24c2467952a18caa4a82988c20726213e4e1578e1696ff08ac6f4496985c218ba40dc96916fd1b3636f881b0d993db61c5848f09453b7e76f8f931dce09447b6533d818a033c0e9533381264cca99dc32b06522cca99cc6df001e3c5c36a533780a2417a860c31f22c5206e860881b048e1b72693c0451a4d4cd60f1823ca6670da401a5331820e0502143c287047d3c5e8608f16a65f49c4007532d86de0ff2995c2f105da06dc0a64f718bb63dc2957d0fb0f524aba994c2bf02d94b6e06492daa64f348405453258516087a991c31906520d2a990c2af0e0543ee15790fa8e071c0c1755311a0424c5c9884bb18ca64c543174ba197422ec2988c12b058549e61948b94955b00ec03a4aaba6222aac5565277a4f249da98fc2f1263b0474317531b87760f5473e47a98caa1ea298cc12b00694c5e15882b300694c2e1c5930aa62b0ad498a52f780da035c97b5315856e00d2989c45308fd4c46195832f15794c3e0108832a61b0a3410f530b826a4c125d8cc0d065e2ec2984c51119a94c1e19483190d1646fc1895305a1a20b1c1588034a60704d4164412d8a0e401c01a812d093d07567e385250a3e06e40ea530185920b1c15782fea5ff080c136486d814621b295dd0db0caa18b4176520f8652483a4d8d2bb137a144c4d84ba186560ca45d04deb8a0637aa97ec115022e18ba96fc63725bd4bee2848d7a9c93392457752f9823612fa8a0c4f522814bde03580d5067e0baa97ac5132595412631b901887f30fe48244d8f8d1a42421fccd8f07f2413a979cc0b0c254bc625f8d4309714bbe281838d08ea4274252848f25de19f40c98440a5df140c2a18193209e10e22e8c2270ba14bb61288e248ba30fb42e852eb8a92172a689c5a31a254ba62d785ab15dd4b9e0fa92e0a5cb0dd42fb52e38d224b8a8f9c77323e54b8e2f88682a5334a643d952e185fe0b0296fc6410c862f6296ec6730656260c30950978c96)))) (q (q (ReplayFast.packedGroup 6 0x1af47615143a22e3b0a3ecc1191d5204140178ec322861b843ec845b08b23afc75d906706163c923eccec3222e046475482e91d5a00bc9af857d1d723c940cf81f900621f649ffc44b24e23aea9afc5fb1d85450e76181191d52067c04381f905d23ab4032911708ba110c37b802f0bf615f429c8f24a22f008c014803701c607ac07084551d793c9611f8eae85d33c941744343805e087a174c02f043907e60fc8ec2828b445c0a241f9a7fe09bc082802f03f2115422d84591d7a3ae475f8ebb0686089416583b905d23a9c2598c27222f41749b642e9805e4ffc1378343044a351c08e82e905ce3ad49af9116868707e42be84591d76116c75f8eb927fe09bc082802f006e08fc75782791d6a0d0c8a182cb28031ec475341f9a7fe09bc0118029005e00dc070823f1d5e09e475a821f03f2431a9ffcead04ee3abc13793c7805e08fa928c037029945d615a925124b5445e13c8eaea16b3ad40d18ea7033e3aa408c8037214525a615b811d12d1360601b8e409acb0a0c8ba45158a2a3aca69ac089048642d236cc0fd010107ae07686da806f3ae401b86d882cb00fc75b4143876234d201bc1431d7a111c0f58ead095a00dc0d481ad1c6a3aa475a80ed02c9050e0a186da985f12b47534143828606b475a414382861b660d58ea68287445c0f58ead059a066c36c846902863aa40da8c2e8db31b6486781eb1d5a0b340cd80db22e636041ff80eb1d563abc75882571ac941be07586db817a38d20f5c6db1e4a07aa789cf131d691b6e36d8ec29c3f0f0475c46db9d4e036c837821d05963ae405e8e351d6606a40d781ad1d52387c75f8eb50db6309a837c1e103d23abc06481a9035a3aa475a8eb306164f1c80fceaf1d563ac4132824315251b6e36986db226a478c80f81d703c207a47558eaf0f6a0904121906f1d61407e10f857d0b1a3ae4760844f0786407a986c6db23c60eaa929cfeb1d6d44b62bf8eb8a22f06ac7cf501f89660eaa0f5c0db03d608726c4d39f01123aba68bc2cb043930be75f84b31d71156e07f8eb0867b0f0c2bf8d8883b30ef485e40bd9d7200dc05e8ec1103e01a480f8ebd20463acc181903f0ab6007400d85151d4e12b40ec833d261a3b0a19ec21b24fe05fc2608b0483b340fc00e80bd1d82407c75e90230606156c01b939f225a088493f8d16806f3b0c756833d1d623ae405e8ec1203e3af48118eb706c60efc2bf827301f240f418180371d56156c0ec8c2e867b0a0c07c8163a1e20a9a05eceb91d86500405e844f088e3afc75e83df0e7502f607c8d731d6e445c756925302c6453419e873f1d4e433c05e82cb11ce4ffaa00ceb322d23ac29ffc3031d5508561468ec2801700240058214a7fb3a9c377c2e71d6907e60fc80f91c6907e60ed81f51d721634760857d01c6033401e83c300ee362c35386ad1d7603fc377870f1d6209c412181f9052e156c2ff83691d7a10741fe531d82364c729fdc4a70966383291ec1a5034248f2386d0ef1e261c3475c857d0b1a0eac1e18ec0a18f3acc8638eaaa7f3022413c912e9c371f0c70d53b99d664cee16e8ea6a4f306e40a6525384de09c41398eaf1d5a4ee4761523d9d4e35f475451e181f238b471a91d3877200f485e4e0d82a63a9a0f5c1e103d60b1a68bceaf1d563ac4132824315410cf688b8ead04e603e40338d731d6e0d8c7598303207e0204755803707be076475e844701de4dbc68b87390e7e3aa437790cf041a0b2c1668eb5067a0d447068eaea22f3b0c146858d043e007481f50f186b23aca0b1c4a7095a3a9c0d58162a17b03b403b501f8b3a03e422f8ff307c202027f9c051207d3ea607785ff08d93c9616e8eb286df115c1b74f1385ae3aca3ecc0890fb13b7e7538f9f24a53b2e759869902323aa40cf90bd1d690cf60ed833c98e316d42f69192975f474c6384b9d975e0cac1948b9c966b4cec59a832f166d3b1e763824b04863b2a763cec7048e3c926eec1491bb91e5e07287969da700441d2496b92d625b274ac0fd26ad39de195927894430c8418c8a209bbf0c7c19089f8922b0ef41d88e9491f3123491e48a58bd622923dcc7b90dd60612472c22b11a7024c0468091011e025c7768ed307de058445448a58a0a0e5c9a448538722355a423c4ff1bad20e6452889d07de22a2415c82b11a613cc468482b89ea13e447c481f903e033c06281d30396140c87848258cea1cb4991481f911a0ccc01588470032082442388250c62210442988571056207c11588e50b620c6c41a91fb10720fbc27a8dde908f42fc4238915104939ae1f785db222e139a730c2f92085397e2f7901e90c718843158590907b055478948078b3a0f0c403482590be397c71e8e5f104a193c2ce82f910c6199a412ce5f107a2094705c0cf106303140e54825904a20c406880cf018a0d7415f833910560c9c1538e0b26e90d7606780c503a6140c1ae483d819e034472f859d0682218c333864d019e034c29480d1068220c4412882b108220f419391e090c7034c06880cf018a0234048867d0d1a17e429282a704d2031406882a7106220ac40f886310ad397e2ce82fb111938f606880cf067d13a624584e89c73397c7308e39048638f2730c24704963982705c08d01223b7a431c32901220a4c70588631f5139963108ff28ab73aac2ad8eb69cbf38ec72f82511cd5) (ReplayFast.packedGroup 6 0x3b0c22c8ebb02ce1cfc895870f0ea23ea429581d3068a0a6414d8eaf04821d120b1c2e91d7200f401b821f0612444201ec03d1d6101be2408285090a17bc6cd403d807a01bc08ec3071d8501e605e83c11c6901be0b18eb9023a00dc75e834f1d7601bc7578091251249bc75683b700d63a9c05e8e3503d601e413d817e83d7068c0bf406f9d72047405e8e351d7a0d3c75d81670e7e433c03783a11d5a09dc7d781eb00f20ffe1658ecb1d4d0e860b1803d1d8200dc1d08ec2869f3af41a7806f80de3b0a1fac2cb059a38321dbc03722be4a221a7c163006e024c9378ead1d720474761828301c201ac75381eb249a3aba0f5c447017a38d40f580611d660d3c75a90b5059a4fe48ae8fae82c7037c0b1430da73e465c135417f86aa3ad208ec57d0be63b0a01ec0bd1c6a008c01b881f023a15f40bf8ead07fe42041db8eab007a3ae41e18ec300ee116422d86a51d763afc877936d1d6612cc99d93fa82ff44b408ec11d10920474036806b0b3a39940bf8653085e0bc20bfceb3023a05fc06b8d8082ff02f471a806d1d5a01ac0bf8eb504f60c321dbc0bd1c6a008c28a817e867b426410f411d823a3b0a172c3c30d2d047640f80bd1c6a00dc08e82831d7a03840f5844308b2116c75c8ebb1d7e059c045873f2256433c1728d8b007a3aac840833d1d590b9601b881f023a3af405e8e3508b23aec75c816723c61abc39f90cf2256022c22d8ebf08860f540f58283067a3ab42c790bd017a38d40118d47000600fc01e8eb71d56465c0f08e1b05960b94a00433d817a38d401b8f8d067a3ad416583f48763014481e43a7804649420fcc44707622e7a0b7ceb91d5a09cc03381eb08863b0c22c845b1d763afc0458367077205bc897912b09520e920b7c023006e069475380bd03f238d49b6873f23c6433c35783b702dd0c2676184591d76116c75f83b906ce022c0eb806703d6110c01180371a8a082c0f081e91d563abc13882430b0234d48d0912f1c9617fc382912b1c1e0e941d385c927f612c425784b30c323a9c18486ee8b0348f422ec1a5034e4ff21ffc03724e90fde01e80e300ed054e0118037094e12b475382e702a50ede165814a861b3a9c0d18ede860f3b04183830d1d610e86146858d22210c368378455061a0edc75786a507423ab414691f6876f02f471a810108aa008c01b8e1f241601dc7cf803f029a3adc1ec87de8743008c87e853907fe15f416586991d4e0b341a1cc131d690c3605e8e350202115401b80910512301c26f80211d4e3ae47cf84ad241622849b68ebb045e15f41fd9252860f45a475942858902140424241f9804600dc699417f9f3e3a9c40f81eb1d7a00dc1d08eb90786038c0bf8d4f03a63afc26084b30fca40344ca417fa0de43c4758411d82063592011ceb90046018e22784471d7e409c75e4023804600a401b82851d7e0d0c761845b01c238b475c817f1d5a0ee401480231d860a1475f934f1d6202f471a8fed0afa047475381f900c60c341a18307076e4a0c0d18d2f1d690d0e1d083431d850e868378eb105063b0a1a1c30d02fe3ab408e8ea703f2041414782891d6a3abc0d182cd1bf105fe10a830d02fe3ae408e8ea7020a00bc05e8e35077a0d0c2be83ab0e7a416c10e82cb22363c4a186ceb9023a30ba0bfc2851d7e008c014817f1d790c1e0118029006e038c0f580e108a63af2142c02f061a3ab4142828b1a2e0c3475682850516047475381a51d7212cc0fc8105060e454c04491d91d5d0c1e0178306850b0c34756802f07420a148378eb104fe0c1e183857d043d0a1675a8eb9020a047475383a1184e444c1868ead034a12cc03181f922a64fe47578285076d0e861868ead059600bc10a821c861b3b0c1d08eb1023a3a9c0d28eb9096607e408280370506445c1db915305960c321fac35506710ede01780891e490e8636d906f005e3b0c1d08089278a3aba1d0c11d1d4e07e40d28eb9096604147cf8e1c801b366400683ac86f734bc75f430d859a3ad47208eb2860f3ae408e8ea7020a008c014803701c607ac0708ebd08a6114475f87b11d750ba62c68ec282df05bc03b4235a6ce05be002820c82d702f47cf8e3482cb3e7c905411d9d7205ac761828d1d5a0c1c1448eaf07fe0b2c01b815102d63b0c1468ead060e0a2475781dd03f2006c1418eb1041e15fc760806502323aa41478eb5061641bc08d82e9010e0474082802f1a8e407c0b2816f0dc61b84382845d0f6a113c1208ebf041212dc6954165803605ac0658ec3051a3ab41418eb105123abc18381dd03f2083c81e8e3500ca41bc17481191d52021c11a86a723ba112c22383a11d763af49b383fb02c908d60b58ec305060a3c08c82891d523ad4757830b0036032c1468ead203e0c1c0ee81f9041e15fc760903d1c6a037c018802f226a1ccc3da82350482082493885590ade3aec75b836707de0edc01f837a860f05ac761828d1d5a019408c8ea905063ac483782e901be021c0fc803122ba4ffc89742e982d6032c08c8ea9004600a40d0819f1d7e3ad46968ec282d73b0c2fc8eb90d7a3af41748ead22864f1c75781dd0886019408c8ea9010e07e40828d451d86116c22c8ebf1d76068427283b906ce117489786c50f761b8489580c30b02160c833816b26da0fdc1fa8307061a12bc2e386b08d7b03343ec8eb50052)) (q (ReplayFast.packedGroup 6 0x1e6a436c45500791f7e190879a8fb336848b0922e8f9f04f476647bb9fe212042a147b788aa1212381c70302951ed62f493f28f63177c8f9902e8e7f1e3c300455b8ab63b1c764470d897e0444978433d85de0bc4145833c8e0b0cec7d0470185f2355237bc56b0b7d1bbe17e86e385821b8631086688db7189424b8682837312346e7849d00b60e7c018836d06d212e425f81b9218a052c727800f220d1af615792ae8d730ab43ce46b1808a0de435c809a8d2f0ca48c64619857e0bc22e4c58d2729171e1c793ca8b1f163c4fb831913e9163e18f831b143d160e191832116991606191831d168d089622b82248ab702547638f2304a23caa29cc0cb1a7d1456098812b1d9d02ae07980aa81671ce435383a5016601d2271c1090d9112c62268e2883b30764223915a895f077438087b487ff13dc2ef83fe88bb173486e830e88870abc7c992d2885f36ec101816687ff0c746e48f2687ef080c98243f581e60ede02980a687530acc0a743a7840605fe340817f1bda0b1a1d0cd230ccd0dee98b932f0c5d0dc69078ba6869f0d3c2cf85a715d10d3e57585ad16450d0e2d18b24800b001468583430b5e16a468443439a1634442ac8d0b1a250c26017801b0411013e027905e860f36ec2bb42e988ca1802172c37108010b561938db485a721fc2bb42a18732396a14dc54d0b6a4a3a14cc67f08810a169cd833284ff0d2c39684fd0ce908d67dc8f9b06163d82117c2af05ee0d7c27182ec844b0da4938400d801a3bdc77082431de1085633e835e84273cc478a81551cfd083e95e8cf0841b0834786815b1c9908360ac81571c8907ae06d821e834717bc240401380da004a0cbc48d27ad05fe1c5839d09364c120b7c5d724f905ae1c693c282cf17b42bc41658c3a187c6e2415386ea0fb497d414584560ab4197831b061d04fe163837526a1047618f91848183080409b82c6817b03dc05240798bde21b203bc62b0c3a0bb2038c2c900a6065c28280a680c711240d38742807b0a3c8304037884647a2011c96b06560cbc4be400d801a3e541258f72801b09441238f6e800f09fc8cb9383054100166498c99192a3282001c005000603fc75882751d6a09c47578ec304e63ab406080bd1c6a3ae400386a502a61c32003c00301fe3ac475c800504ea3ad41398ead23c2431a002c00500c63ae2002c005000e0d447594007800a000c0658037067d0016001855b0006038c05e8e3500c200147538eb503460034897915d0e861a940038ead059a45cc11a807900e2076475c4007800e00147538eb5034602f471a80610006038c00687430d4a032c88f803d1d55003600380051d4e3ad40068ead059a208a006cd89000f3ad40038ead001a01dc75b802301123abc0f4808b1d76000c063937b1d56002416580051d4e068c07180bd1c6a3e7c08e403d807a000a08ec13f21b2481a03bc0030ab600340448eaf000638b403b90ef023a429a03bc0bd1c6a1a946c28ec105d2429a006c0051d4e068c00180e3017a38d403087430d4a01e403b800d1d6d047675c857d03f101e6716800280ef001475381a3017a38d4030800301c61d0c35280c7018a008c6a38eb305a60b7c0098eab007b478475c401383c2386a003c0051d4e3ad40d1800301c602f471a917302d6001600180ff1d723ac401e8ead04e60e9c25380050d4a43bc87e8079000e047410780130751001e1d384a7000a1a9487780791d6200f4756827321fa008c75e8447074a004c10682cb0d3100160118037029602f471a8eb1007a3ab41d384a70006038c06380c50046351c1658655000e3afc25a83c107ee01dc755803f000a414470d8eb6800f09cc05e8e350006113c71683b903b208d40038d610df500f601185148007000c75c400d807e0f2485e4005804600dc0a582d51d65000e0118037000a02fc0014005828a3ab40028ebd023a02f471a803d04e641bc1e086968007000c699800300d6003422581651d7500360028ebd007a0514756827320de003408ec57f023905960028ebd017a38d401b91150782001475e803d028a3ab405e8e351d860c1c144857f1d5e14e437d90fd23c61a941d4800726cd000e0028ebd007a05147568273017a38d48378ea71d6605942be8ec3060e207c1e182e5089e3afc29d84ad00063ad469683512315000e16682130dee43f482d86a52236000c9b341659d86001475e803d028a3ab413980bd1c6a41bc183857f07861edc75d822f1d5e14e487e86a502c9001601e81451d5a09cc05e8e3520de00dc0b783bd088e3b0c34b857d02ce3abc048828901c201ac753817f0f9e01843a1912f23464a0c352915d000a482c09e820c82ff068c0bf8eb482cf051475680bd1c6a00f4139844720de0ef434b857d1d8605bc0b3834282ff06941bd4167828a3ab40ee8089088e02f471a83bd007a09cc8378061004600dc0b3912f2506457425383f50419059e22380bd1c6a0ef401e81451d5a09cc011803703463a9c0b3820d0df643f43529367000e05342538d6082cf068c1ff4145842a05120b1c2b91c3505160a28ebd00da047401b881f01c21154761414580da00f405e8e35006e058c760881f07aa03840b38eb91d860c2422d8459044a3afc75d82cb08ba4ee4259814526da000c8f186af03b1059e7608eb90afa110c05e8e3507aa00f42ff906f006e) (q (ReplayFast.packedGroup 6 0x17b4133822702de213a46ac8d5108923861a6882c91ab21540108833244a1e943b985470b42400c1ba85590cb215f403485bd07cd20862348f3a8feb177c2f088d48fcb18b46d847e3814617bc13647d19c624c3c41087f50fa21f8c3f28dfd25ee1f723f1c4ff1a6e39342cc88530fc60dd49b287ee8fa338c4416802700d638d424688e12056465487d81350a161f743ec87d09c6b208471887f51086131c3f24dfd905a035c06a82cb06560d046fe4e3181aa031c0358069039604d41064e27826a1f4c9e44dfd80d637f42568f2c904339a4410930e9bfb01b40358dfc9c3b192c3344821904220b470e85b701ae03541a080d90bf60cac7dd4e1da0d61faa6fed3a31e6d37ee2a392869beb13fc2a14def8bae18026d6c4f7270135de740859d0f8d35c62a3859f0ab934e602d9292996f0c6c18e8a08922b24547508fef1fe9326e31586210c4e18b42cb92b310c52cce02e8d6a93f30c6c18e89f8922b3d0448a8e9c94172ccc1918a0a98d316e41c886650cfa19fc6fa4c638cca18742bb4015802a18023ffc5e10ffd30c697e84991a1529b68178def25d527d6536851314c520f641e92e91e7e2c9241ecb3119362bc23d4c08501163b6a3a0d30d02811c3e0b08e308dfb318c2898c68813b1114205846b23720272356c089010a022c776469f89fe12922e5d007094512be95087a888d312ac2568fda86fb01241be441189523cba206c32b06422a8a1bbcb3115520a4c56f430d835e150a14bc4f50a9639aa121c65b0f4a43244fa82430b990a563b990c90ede40bc206903484ef13e491f423189ae132c4dc41dd83ba09dc1184257907a39e2109ce3514ba13ec65b417d8c6246aa0bac45907f90496048912481cf12ac08540998192037424240158822101c2e5400785860acc3b68699002a3c547988107000e02647d1876d05920b0c1bb81e50482096c70e8f991eba0fcc73f821301ce12bc7c1821d051a3f4a073c0eb007609c46fd8fb521563e0c0ee869f0d4a1a9c35686fd21a61c3c8e38231024a0a5c14a831d0bae05f45514099800e005489d82c8800f0b2478a8eff00823cc40838015000e090416182b302ea3d740bd82571f46039c04c4257802a001c16182b302ea3d743b682411e62098412b830d0e823e647c190e9095e3ed2003cf151dfe01047988107002a11a47d180ff000e3e0c3a090e91f6a35c436990d31b5a04923a0c233042511a678a8eff00823cc400a829108d2078c3a28daf0e823e0c06580db1f6a0b346bb8f5d02f630c469c81cd0d220d7a618c10718621daa6bbc0151aee0b0a234ceff1e2a00547cc84691b5b05ec7ae8175023e0b0a69ccdad042511a612380e71e2a010479881070133026435a86cb024a0c0c1094377802a015407980a4837b1db419d40159d820052058d05d0215005675e8f151cfe00ec164876d02f23cc41098107002a06f40928f5d0d8e02c4882807b0d560ddc7c184690d3e3ed47138fa286ef42ac9cf8fb51a723e6200acf15007605e4083812501621aac36586b50d8e018416186210c5a0b243b6818d1dfe02140728d8b0132026c1208dfd1d763e8c7e091d5232e0ddc7cc80151f0506f616182b30eda05e478a81bd02963cc40838ebf1eba063477f8041024a02c43558ec11cfe3ae46c54ec186060b2275fc2c91d7e0c0c73f4ebf9e2a041c164876d02f200ec09286c70162441403d86ab1d7e3ed42348d391f064e7c7cc4ebf86aa3e8c34f90ab1f053af616182b30eda1a6275dc1e500ba08247e2856f07863f426fec10701ce01046fe81250d8e1b2c88286b50132091c7cc8745276a3e0c6b88fb49d730f047e249a3894e49dc64884c913453ade04480851dd53ad63108eb38c5a12fa3dcc3210f71260e4c19068991349dc4dd8c8909a633725c3c4a909563cda5b3cb67198217a45c34b678bce17945b34a998bca2a62758d3d70c52372a757c6330bbe4e02756c63320a50c4638b875d0622185c807460588ca1812755c01927793a9e1948ea69bbb14746ee4ea9811a0992753c34b236245da748d07b2751394e195908a8a33021c272844d0a31393e81384c09c9b12347014e459fe2072a720c4fb154538d627c84fd14fd38b615382649c5327142ec89c69c3f387c4e885d913ad387e2ef85d7139d387608f81749c1f0cbc8434e0d8bc64a42436c10110d90d0e2d383428d0f1904343435d85fa0d7248ac3bb122937e62eb85cc9be713d48714ded8bbe4d4a6a7c1af1a9d372608187b68287111c0a14da184b642226ccc505259d1b3687a86cc9b1703949d64d898ca24e3a6c2c4511be536060ab93729acb12a49b84d618d1a473a1fac19307e9351e04293a69a8b12349e7443b8c36188c2cb85f281ef03dc9f5402d805a10ea69fc6551ca534d615b931e9a6717648e641d588b60752698c5d724bd106627c84189a5717649014d23856a496a645cc810a22322a68bc5311f69344e0798d909a170164846410b833a042a64cc56f0b7e48642e24c9580ae0da4211839e85130a246d74c9399260f041dc83b31d21324e64983cd078a3a62649cfe907a63a3a617c4ff0d1a150a377c68f0ddd309e0dc87469827141c6ab4b9f8b6e1fea174c5e105d12d1e156907c943f4eac698849e93ef13dc0b0929893eb407432d496b8ca2123425c48a18c62470243fc3230bc6) (ReplayFast.packedGroup 6 0x154c642849e9dc3132c26b89489dbf003c16b816c990b04dc6424edb8a0e18a4767c515093d3b2e27f86290aa63b0c1cf8e029d8f0c842c74ec3a79a127a75fcd45073e393269acd0b0945322e32c93c11d7e195432c881f0b3a34d4645883c9a6b34d42d58ec1963e13544aa4ebf9a6a16ac71ccb09099e255269cc2f7271926e64dc8cdb099e27224dcc4d5098e26e269ac6592782196441e8c171906195440f859d191713fc6ab8d4522de0e0c0a380351bbe30624e8cce1099e2742642c12f0069320e58284cf129d306610c933e982f2c6426a894e982304441784bc19a6a4caa5dfc33701c1292e50684fd1765291e421806c9443291c5108a4a86230c74197934b0a1e058418887c492ff2f044bf4a53891a294a5dac3751c99294e25d910093370c8c8c248719916143c2898c828feb04d44388faa8fab2bc441e87d520122afa3f7c16109ee44323eac99b0fde2efc5dd87d50bbe1fd44504a4f84564ae24cdc1350a0e25bc24f8b731a72373c71c8625086a366c06a496f826a141c438849e8fdf266c4b787ef063a293c52990088fdf25bc31e8c170fde25fc26a84cf182a30447268375203230624cdc50712de18f409a899b157e0c6c40e8b731a7238e40fa8375014640c45ad499b826a141c4cd84cf1b9e32124b7cebf0a0e04d44b78dcf17693afe5ca831d14193af673b8ba31cee0cbc5fe4eb984563ae275dc63321ad1f3e04b87ce9d730fbc2458161240213b2759c4fb02f93a8602e88429783133c6084bb59782133c5da4e9d891a36ea740c62d1c052ede421849e948f13dc27e8c78944313d452347f5941a13dc5db458d8946035c248848f040207ec01a458994421fd45fe41b78b1a16240db415183560542734c0cd01ba072a71cc507093e12440cc44079c7239a420584071df539a67df84131df938e677f8fcd081e3f020ccd259033134e6283849f094a124424792591a7138d60fd88429c63141c09a881d16e63eac02e90ec9903325c4cd84cf19092d1e6468997099e3202193c32720fe2d1a69ccd39073d388610c8e1b8b8a165a438c13510e11fbe3f78c1c98630a8c7d248718c5a21c200bc0171861172e00b85ca824b005c09244af802e12ba685c0171a1521b600b886c87ef005c1fb43a7802e0e9a183c017060d10be00b842e9bbf005c7674dbb802e4b5228ac0170a2905fe00b817e86f7005c1bd4443802e110a6cbc0171c35058e00b81629aef005c9bd403d802e00f25d8c017176134b600b8dba9a3b005c9c34c07802e301a14ec0170539326600b93789913005c9a74c1b802e4cca536c01726211af600b86bc825b005c0964a43802e4c5a4d1c0172615243600b930491c3005c98a439b802e0e6a46cc0171df1235600b9288805b005c0164889802e411a42dc0171c410a0600b828090ab005c6cb484f802e34b2424c0172041038600b80e0908b005c8064035802e00d2421c017200d20ee00b8a4284ff0c8413f48378bb2177c64e482d9bbe28d41918b488feb0c6418e8a348fe717bc70347ef982e16ac60d47ed8bde028c13547eb8d42177c9b186028fab2efc2d58bc08fa318f40be429587de29b2056c0ad1a3a014c251420d85262a5a0c8c34d2562383206ac9a31911031e0d4818b039501b61c3909a80d7005c098931880d303fc8d2402782220532010d31d0299005e14a80170dde008200bc021052a0bf400b40258b3e243200bc1f500420a54347802701aa031c0358069002e00943ea8669208a083430f86350b3a04d40e684ff1c061a0c1ba856f00da1f4484e850b041209841af83250d161f143b987f5108901b601082950d1e031c06a806b0faa01a41068135039a4114334861f1c06192c30e806d032232623eac7eb00420a54822859d0d1e19a4325861f03ea009c27f8e030d0615bc2ea8021052a1a3c3f787ed121a1fca2ccc36306f10a5642d882d10b60a5498787d510b613fc2cc84cf10750a560358855052a20ec81591950a163a048e18848906717ac34d47f58ac61fd42f288d8905b210c26a87d489cf101c27340d781ae0b1a413c1351b6218b49e4481d826a36c4316849e8b33214c2cc85bc86a70d4c341440988120b1a3eec641227d1de631b84fd02f906263bc80970dd606223e8c021185e0f6494a44098c5a3eaa1a0ce3902b2156a0e9d0750c3e3eaa09dceb305e9036622383a481af18b42514021804204ec06b884903a6036406b8021027621240e98295899e1f520e9c85b0b6e20ca06cc83b00d640ac8ca850b1aed035e0e980d700da165406c85f883a7212409dce31108a04ec14a81d3068210220e9c0d5018e193c83a81d2868304ec14a80d70afa03642fd83410b3e21521a0c0d5018e01ac0e993930fa23d2406b80d5068201a40ac84ad11123a2a3e8c06b00d23a740ac8f448813035c06a83410afa03642fd882d0fe61f742cf832b1fcd0a5646a885a8277235442d930f0b3a38c43e8802701aa031c33188450a8e04ec40e82951cbe072a09dc8550bbe20b4034831f02762384116872508be1dcc1f1837520050a5698788371c62211442a882d0b3a213c14a8319104d0a562ef863300d20a543c8860108be0f8c1ba93e9081229b2718c8d5004238c441985b910b538c698780691bfb0e441f348d5a2be18e442a85a50cb61eb439687a52192238446a881d0406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a6e2ef8e9a984f19346134e6b8bae47d264cc0d31931352e0228d4a83b30ef40ec44e382b6138a005c0b5001509e627a8e6a83bf09e40ef46c982b61b221d3d0bf074d10be85f842e94db29b409845d18fda174497d4a2fa72e4d540a74a07940e0c8c18d8a2e98130c744f94a07968a0c74503497d9f5a3bfc8714959863e0c644ac492992fa0c8418c892892b7302487684cf12560c8c4ad45838b0628f2876cb4b064628e24bec92b063a25f2601ca3d063a300a871cfad17fd268e87989a298130c7c1908925099e27f2520d0e318120c7452050e386420c6451750dd89ae132c4db50d994b648bc5e550d78ca218ac2cd50cfa2ee1fac3d550c7818248da85ec651216b123497850a7893218ba846d0531c05422e24691011a8a04bc6dd50899cd205da843c375205d4206879907b904e3f146d8506f83ea0afc9258562844b003c11284c2a0d313dc4b0506789ee05f26ccc4f309f629ba150c62d1b320a82830c7d117c90a861588c850542290a7cac7910f8a4e2c30149a989f626a25b2c17d0c7618f45b284d512e532d692e8f9509fa32d2829c393070632144218faaa08f0f2c450502b893a40ac25250358ca212343868dd8a057123c64249d993b227741918a92968329e41918b7a9407280c51583231681280e18d831d14053bc67788a2b06423012778c319063a28fa6e2c54d253e3bc21e5d02b079637142d58c16938b271427d8936a063487c58c502b9b8a0f2c27f85ab07ca4efc7df8c82a043133c58246138c26263a80fcf93250a48822bbc81f0722211c7018577203b04bc807c48f1091401e1c6858c9d1f04d441393c9040e3a3a41dc1c70fe90aa648d8d9d1225097e12f82a88243048442480331075371680383cb87960e442bb81ff040e207c421859d072212846e2854f1909401e4aa900712aa19649e083e509fe3efc806c4cf1611401e26a8b1ea007053c9cb84911f553fd62678a6893ef122c28989f69fe3175469d8cbe8537081c14d4fef9fde278c27a89e49fdf13f427b8af29fdb0a348bc4fe993d213f457b4fdb863a1fba5ebc3e515712f4e5e984cf12ed25ee5eb84cf12f53f4e79681591cf13cbe1c9805909493c8e9028f22969f16844d94b43865e2b0a516cf2f169e28fa502ca2d140a0c745a14a2d86460c6c5164fcd826a389c1618fc587260e0c5214fbf8ca212343868dce9f5318b497c413185820b240988a4280d701ac1634fa380d6290c1614f999f3213ec27e8bc484ef09dc57a84fb13c5261661484cf13093e7e946883a9f33283c27c8a149f2b497453e4f938ca245627c5cafb09fa27b21e5c3cb0b512d6665589ea87970f9432c859d07962d648cc87d49ee71944246870d22013a3e0ff884299170e741c5803496b32d641e583e50cb21f5440f8c7d8a0e04d47b6881d093e12444244b598b3a0f2c1f286590faa322c51083cb18fa2d645ad86310f661c541e58a9715da051455f4c7d952e0c8c4f04b5987963dca5a9cc7d16a6176c5ac4c7d8bba17a463e4caf95c6133c4a243cb879616748cc8e8e94bb17bc69d49c99392297427a8a74939313f427b8cae87973e2c4e483e50cb21fd41e54f8b9392071c1e5c5b107a20f2c2d786310b3a3e2c57e8aa7083627ba7c5cb251917153464549c98b62135c26889c89d330e2c1588c849d1f16c42d78b24900f0efc744451d8a3a294a1dac807076a3a3c1e38e989edf4c6c73f83c31f892f0e27e84f717852d3e1918b4e993b27bc1918aa696b73dbc64e85dd16b53dce1f28aae9edf175c2f18b589d730ab475c4311963a2b244f683111625276618e831b13b13cfe088927887130e2496b4ef9892a2e4a76fc38b1edd322e1cb92d692cf210c24e457393ae17744b343e5991616741f285730b52211c1c88dfda37a0f9a2b9cc8b103e15cc33c82af16fa123c24888491df115ce645854d0ca6207c2ce8875268615cc79f8597072e086476f8f6e87cb0f942d48c8b072215dc1818dfc9e9317b497f4dfd87ca16a4645859d1bf915de40f859d0aee0b4c7a0c54f197934d606580df090516a62d486591c9116a62d885a916510f96645859d0a9a34d41c885770606322c7a08d350b3a0e441f24ef19de215da76fc4011dbd34d62ce8c8b233234d493b4ef98a9a194c40f859d0aea49fc33c839d0716498c77c4d359916153440f859d055e23e433c867b0ae63cfc69a9343072e3d2420082a3001e4c9c3664f6f8a9a0e7477c4f419e82322a7aec4551f153d06329859d1f16456422a821b0bf11ede6bc87b687ef32141fb4d3580360e7469a8f40995713dc27e8caa9a6b16749a1881f0ae618a4311861d1a6937762468ddc9df73bec0074b938caa4d1a0d9c1b317253d261999383025e21227a2c655091a3c327a0c81f0b3a15ec2ba839d1a593cfe02793370af53cee08888489e6f21242a786bc997b154464241d1819a03740e84c21829a0bba5b0d23519762d8465e854b0b9a08ac6104f2f863e0c845014ec7870604b259bc5e51161163e2c78ec7063a0c8c59b4f2b8066007c1044f25891a130a791d24f19d93c5681c82ea9e2712348758dce9ddb0abc17b8333273a0bb2178ceed05e138d60608e349e1b18bc33d849e9dff0c845124efb80fa1b3277cc84317613bde1908df09de30c0c1f2402d803e00b2776c2af05b247ac0a64eeb8c52) (ReplayFast.packedGroup 6 0x135c267811d079615cc30987d1032e1fd427f8853141a292c5d98321222d1fd60cb8a1517723e645e283210722176c81a817d0c722f9a3e8c4cf14220c845e784f712f6175c4504613974e2e8c5d5858389fe214a2b9d11b09aa135c267811d0796160c30985731c9a0dd43e8904917751f4672683750c6234dc31b865b20321e9450b8ef7178d15ce5f28a150ae6176419084f11d5a05f41ba8639206a2f9a309c4cf1422184c27b8bce8c270c845e985898bb222822c1cba717462eac5d68e4d1a6e0dd45d28295175115ce5f28bd10bb23efc6ab92e517cd0b564638940823b162431e83cb0c6204742c187f505aa184c32d87a50f4e15cc0cb887f10161f4243fc5dd0bb625722b9c63d0796196c3d286130c6215cc8978df1226a20b64528eb127ae0e5c80e93c28ae718f41e5865b0f4a1e9c3098631072215cc2ee87d109e212746eb8117091e202c45288491d6115ce1e58613124a258427b87d10bae15ca3facc7d0b0704742c4863d07960b5432d87a50f461dcc6058583091a42143fa893521351fd6309863d079648d441687d08c270c8418f89248b0704742c4863d0796446c4ad8613225e24b42c146138b12047488d895b079618f432d87a318161e943b987f50bba1f44416887f03ea466c309487fa13a18b432c92e0905b196c3d387a50c62202e4058df109ee269a405c93326b224ba3fac92512ca176483487d08b07486c4d942d5928604762c4863d0796196426784d709aa04742c182d510fe13fc405819710a62d4c3fa882d144205f2405c589099e135c2c183cb0c7a196c3d6872d10162d541a68c869017162426784d709aa04742c183cb05aa21fc31e865b0f5a1cb43d38631108e0e447018117091e24ac4ad898f0bba05f440584f7069a334a405c80b14c221249ac8eb114a9263e5b489fd16e213dc871492b8cb21fd243fc3cb1852065c5af8c150722214c60984f10fa20c8418f8a008edf263c5314583823a135426b84cf0b1218f41e5858309fe1dbc4298b490cb61e9438b814517f91dbe31e86590c622d2c62c8c610cb61e9c4b78a3909ee21fa2c1c3cb169a44542ee84f10a0e160c0be411d89ae162431e83cb0cb218c432d87a50ee625bc08e892b1c9a0dd48178327145a34dc91a8fe90edd24ae31e83cb1256196c3d6872d099e16244d48b6d069a33824d4c659023a18f41e58bb4823b19644b7863d079624ac32d87ad0e5a1e9426a84d7099e16244d4811d1cb22d5a08ec3cb1a6e48d408e8a2d14ae418208ec63d0cb61e9480c83751aae13c408e87d1064228024d4cb6b2062298c08e898f89ee3332495c4d509ae133c2c4863d07961964318865b0f4a1dcc864892b12de28fc78c8e4d06ea40bc5168c4b1be234dc7b98b609257312462d8d37210a314c2c18df11479162632c892b144a162249ac375205e184a496c6590bb205f427b8b47099626ba2c4c63d0796196c3d18c0b0b12184c2a485d9125618f41e58659146924ae32c892b040642fc217838b073a290c970492b8b12446c31e83cb1256263c24689a9125a0c8449a87d10bb2484c714493589e2491c4e2492d926a134449649a98c7a196c3d286311a6e44b4526832102fa37c44d44a4d9a6e44b449a892f09f229324c7d0310bb22634190817d09f613dc4de498d926a131c498492b925626344c784fb0bb2293631e892902f9162652686590b12289610190bf081210bc74c92e08b13135c193863d0796162432d87ad0e5a48bc5124bb58bb2152451ad11320360aac9734a258c7a0f2c2c4865b0f4a1dcc16a8a4d099e446c51a8a251c9a34dc1ba9229205e3f3251ac63d0796162432d87a50ee60b54526911b146a39341ba902f145528d688d897c8b13135c88d863d079618c432d87a5176a080c7589143188e28d42c48df0976b135c19383cb0c7a446c2678a4d147e196c3d287730c622ed46f88c051c9a34dc1ba902f18a9301652684cf0c7a0f2c62e9113055a2ffa5dac3cb147e196c3d28773063a2ffc7268375205e301251fca39176a28fa526c4d509ae133c88d863d079618c489f82d50cb61e948a982031d62450c63d8ef71499454e31e865b0f5a1cb48a9922f1499454e31e9153185234dc91587d109e2295c9228d56a2a70c84514513f89aa135c267911b0c7a0f2c62d913f1891450e1018391085d44fe69b924118a6176c601817ca26b26942658992a25f24c4265892ca25b17642ed89aaa24b3ea4970511b8cb225ba88bc5db11410b5618c82d4a22b316c4298c48976b2ed480c51138cb61e94318854920321e74244c3750911444615082c2a21b2bec9ac8b129667389c59950fd94860b0287ac54d11f11f8e027914b260101a63f180690fd9389e71390f3071629b24bec4cf12f912262448e02a1e30e2c5214b33a60604d45998e26a1db48bc54450e38bae1f7a7e6cfe90fa13ea63108fa89f5b17749f94f19969628e462e899b09ee316243dc87b16c6372c7a08f18885f434421781670c5603021fbd0bf0bda4d0c984857b073a0fda64cc0df1931352e0728d4a864f19643ea40b786320c9a005c0b700150e6e1c4839a9347268c747d0f31d1d37768798fcc8a3b377428e4f938b6a3e4a63ed0f318f935c62ef8d70903b141c40e41658b7205926a7c1011a9d0e262a783888f53021c3d44eff8cf21cde136873704d5)) (q (ReplayFast.packedGroup 6 0x1c4152869121224e7417885f3135108be15284ff00e229340978e03091e08bc12688491c06187c348866909fe18946cd822f0ada20f451287d4845f1a44701861f091e18a431284ff149a0af40978137178208bc0f0833720ae14a43dd883304111da62f983b51c923f5a221d0630f790a964bb80d4851f07fc10ac38b080d01c610a83330582189c038828f0d2213fc86f85bf054a218c3ea428f8dde170c2214071842a0b0431380710d2213fc86f828e80e3085416080710bda0a3e19986ef04c3171464d40f58c663f6a038c2c105621884313862d269a01c41338a3926b901c616082b1059204dc315862706660a7c3b480f500e239946e587f30b8908563db828f040607d42df906b000a1afc7028261042a0c943ee88639dc228b23fdcae915d6009457747b7851e080c2df8443a52e03564e580d4851f0a3c221820103f6024c20383691086380a221c28f03f60804049840706d2210c84d90632501101e52189fa851f101c10081fb04061fec3db86790cfa17bc10a8eab274a210c2218a3d10c629f42e2859510da0a3c8bd8df490c7101c3fd87b7040617bc10a832503ea11f453e85c5107a1e343eec7dd15d91ede0fd87b70d2238141af862721f20b0c0468d13070e32123dbc1fb040629f42e287b714fa1e3406a47e989360e1c85d8c848f6f11f421487b70fd11fee203820103f6080c3fd86810bde08540d68863149a04bc8878e031d96171430f848f1086415c06885f90b2129363e984a290c708040fd81cd018a259a3fdc7fb1c0a189470147fb880e08040fd87fb15f6218c046884321360fd2431c20314fa171441e820103f607d455b82690122210c24e815d064a29341e387dc8ff711f4282934912cd101e0fd820304c20a7c89d8a850ff620f435f8e05080e218c564938319360b0a564c2610406126c15e843d218e194c472486388fa372421487e9870e42ec43189fa880f1fec41e86bf22762adc23e8ac9080e0d5429187e9139749dc4e54afb8fa61282564d383055e00b464280cf03992ade282843e950b080c2e28a7d8d1e387253cc1591e6929560ac8f288fd32ecc6078a550fd115fe7c4857f1f95295663c851318ed0ef67bf83bd1f0523963c687d4913338742df42a585fa4fdc152486b80b241443178d0b0a9e0822401c8cb117e2264435880311ca2312125cf6b1dc6092c7bb431186222ada528c9b70a262702526c40715f5292e18e89f6947f11049404a3da32e42ac1af4a3ba32e42ac0ae4a398196036c0e647db88fa1f6c1c442f1855e194c1768337055e194c1784915851e45c23eecae30fba2ba21dac3b5122928de366835e946b21bc73a4a2d92ae13345854a2789fe17141cb856b1b3647a41a8800e944b21bc7414a23a3063a0a50ac2f70ff1284e314861f1f3d0f3e1de8ffc87934cdc06b43c7879e0f241ea83c71cf50f2674183c91f852846671851319f1283e67585131a0527fe7b789fe9397272c26984c51375272e4e584cd19b923be4778e92941b452c02782c8940317ac69d49d3885634ea4bbc2fd0d1e42443778669208a28bc30f861b0c42192c4bb82c30be6452c4e982c3229616fc2b793d708fa324a4ffce831fa20ef47e4420fa57a083a4fec62b0aa615544fdcc850585274e79a8fcb1d0a12b40ac8994938b2aec09e8b0a93672bfc1f78b169357169c59549a9800a16ec7eb492b88c2332a107ccdb0a26083a14dc3910b6a0a6c43a927f0d020afc4954919965e2cb417e8b9f0d1e1d1c37790450b7219a430f861b1232423c0fa909d1fe226a44d584c9163a13fc7018d9b0be207ec44690529357009466f49a9804a273a48cc9d319ca24642648d05213a380c27f905327c6366a4c8cfcb1f1215fc7eb498f9d020b021e7cfd11cfe0f3c7e0497b93da0c7456449798baa34ec5b1497785fa1a3c334864b0c3e411427f8e030dee1a0a4bac47d000d230e69688e1220d1f9e46187e709961f823a9c7530cb525ce65184f714a925c626b84cb136525be65384cf135525b64b684fd09ea27fa4b6c9fb09ee2d724aec95d09fa13d4513495d983e13dc511487f90fe314427b8a3692b7279c27b8b0c926b385c6ef8bb0925b2f0c50784f5142524ae0ff85ca924f024404690cc924b0244046826a918f16d480f487f89fa13d451d47f59eda035c1ce890c8fa333b427b8a788f3b032c11f4779a23235d413646958a921dcc3ce919b05562e122aec1fb12190e9e2a4855d24d21a521cdc3a7217e080c2178de31eda0e745214389871221241cd46138d3e414c0fd84088ae717ac8c993ca823b04742b98979099e135c26a8bd5177a2fa469b84ff1c9a3dcc5e5885306ea2fcc9118bee8ae704742b983cb13220cac6da8573023a264418c89868ae7446c2b984d509ae047431e83cb0c26196c3d6872d0ef21f449178a508fa339341ba84ff0c7a0f2c32d87ad0e5a34dc7b9885321b243b4911922f15091de631e83cb0cb61eb4396922f14f9184e08e8c4d18d634dc7b984ff1c9a315c639885306ea488c6374573899e047431e83cb0cb2317c32d87ad0e5a25bc9178a66823b04742b9896d0796184c3e8819712e2176c88d892706421de23e8c11d0ae625b41e589730c7625d44bd85d72236249c19090668c2704742b9896d079625dc88d8927064218dc2ec817d09ee25d22b9d11b09aa) (ReplayFast.packedGroup 6 0x23361908a089197177c2f28cca84cf4fd413348c9910208ac45643879ffe0e1a462c323063e29123e0c5df0f8122fe2f085df198121ae421908c90071a3433447fb8c5618b474c89f88fd318cc90e47bd908a0fa23c1c63f0e7d10fe0c9843e8ed3133c26a8ca48be332745018a0719ae28122c0c6270a37013c038d14b058d001e77a8071210a001a10ac13103f608047d141b984ae3cb2003c1b900e2001c8ab851b0c4e0b042c081b90a36189c16082c300b2001c348807122ae428451b815d03fe42c410a45818406057228dc0070d2201c42c083330be21954157851a8be316040038071066619541578285091a393488390510ad2082228dce4d202a080c863429d8a360a722c0c007037201c48ab85810ed2080c2e281c10faa272c2f84769800e06e403881c113961da475a82c28ed306e400381c1139609342c0807100b21da40ff8215842a39323b4d1570b8a1f542f8ce4f0f1916060dc82c914420b02003c1b902da001a2b5c67b0cf2003c9e88a3e82bb17143de4007837201c407f815d066615ac0fd80070bde01c49c1848d0fd2426a2b5c07102ba0a149c18333000e1954157848d025e414443588a50411118665b858114650f3e5438cf9187a3f6c5f843578ade1702130cff7079e3a9207ac0f517f1057600381b9111a44440dc800702ba22342e1812f071225da0aec50500e21234328815d20a209842e28c9b058623e409b89fd041217bc85d42619bc20af487a415d85823ac41304007837201c407f847d000e0ccc038815d2706170c3c68655091a04bc82883571e6e080c4014357866601c40fa8655055e06e451c821f05da0d5c65f87fa82bb01c400381b9055e11f488390f513fa17143c688c51196233445f87831191001e0dc8071000e03fe3478746800f06e43b48007111a0b242e182c3056615ac0ae87d4800f06e400393df08c20b0c64d82c300e217141cd90d701fe3502230c12f217a01c20aec47d13fd001e23e81b90ed20b240ae82030faa1184003415d83720b0c15982c9049a05742e185f10ad721249a186811ed905760dc82c319360b0c15982c900e212342e2856f0946057451d86990ad51da63b48a218c4201c44fdc12f21691da60dc82c10ed2080c4bb476983720b04097813700e2093474e85c308fa17c4424838b0ed1272e35d8c009367114c24041b98372421403849aba5e200c49be498f93662cba0dcc35903710c9e328870c83730c9c0dc82bf231e01c2193c1b9057e01c4880832690df21bc74f8a348f7b20f435f456793562cc2193c56703720bf483187bd13960c9c101878d131d17c696685f0939706e417b8a39223e418c1a88071091a159c15f82b90ca2362499790f513950c9e2b381b9057e0bf417b807113f600146ec837508fa1e341938c97191a327c14a8c7e93f701c424681b9057e0ae432889ca8acf06e44fd82070ade159c0ff82bf0572285417e80710b9619ec47c85c293f70bf42e249cb89423c3402e93b6931f2bc42d4898e91cb041c71f45f18b8211f44fd41b9837201c488082bb11ca17c40dc8691142a0bf417b80710d7646542ba89cb0cf237d4845850b0f1a39243e38af08be306e403885f11c9927ee1da87d491cb06e403888e52201272e39d84c091cb0aec17e85c5107a1afc0dc8a1505ee01c48688a531a8a3a7439d88e4837306e475882fd05ee25de4bf87d48feb05fc3fa446192ee11842338afc92ef2c7c2318af48ad7188486b8fc71e4906e617b807103723ea416341b9a0c61ef41fa83510576285417e8071091a434409b81b91a5a3d244fc93d1139636ec2ea856b0f1a25da4e5d06306a201c424682f70f7a06e48688a15026e34b44fc93d105760bf44e549f9893a1a042bc41b9826e434403882bb142a0bf417b81b911c925fe4bf895709a225320dcc6511d3a19ec0dc49cb88fa123486881371b76170c4728d2d0ae923962e188e492ef39244bb497f89ae134c590407180e225fc17e868f0cd218848d7497f92fe01c24e2c5071d56346c09a881d1d42127a4bfc1c701a920ce2888ae685e30bdc9ce82f0870f328463f846519210c1e4e2895680e325fc183883300e20bdc1c382fd0faa4c241cb898f13530f2c578498f96b625da4bfc307106601c417e85f115e2251426a8ae6860f20cc1c3807105fa0bdc4bf830703fe1f52183c07105ee00bc00e8a1505fa0c1c3ea497f90660e1c03882fd0b8a07fc7588a210b8631c45ad859d05ee2abc578863d02fa27e44bf497795c22a5c57889e109fa259e19188a08be30bf4513438780e228541c3883312ce017442182bf0be1259e0388a1505fa0bdc8688c8b0fa923be1cc847c906701c417e88628fe725ec88645f185fa3eac06a438780e228541c385f08f6f27bc3188b151b5a2b2a2f8c7b70be11f7627e899a8f6f18b42478c85058d17c603882fd1c0603521dec13712cd0e1e03882fd057e129427f80d4854b210c2504071941a01c2117c47d11dd01c61178333059201c412682c1077a3a6415284ff0c4e366c09b82b1080e0e1c2f840f59a1e2a3c62180f51a010ef6152822f131d0a3e1de8e66845f01c4117805d0f6e093414780710f6e0a94117805d09fe4b346b58209057a12640f3903320d620f435f8d9b085623923dbc22f054a13fc9c1812f0f6e15bc2b8838b1092366c40f86be8f6f))) (q (q (ReplayFast.packedGroup 6 0x43243d3814f0c6210241fa852904c91b364eb84cf19d114a611392b90fe5084e8bb87a318161e943188213114226344c49381143614a453a460587960ccc30282cf182d181630282cf15ed18160e3824f059e181450b9009145518169bf8ac6849f0b3c65f420b947a05f20a7c3330796082c0a78007049a41ec5a9824f0c6245dc3d286050bce1b349f989628d9b2bd43ee89e68c0b2d4c4af424f8c6e0b3c318865b0f4a093c30292bf0f6a27a2302ca5719662d04366424f96f625942648b6c84170b3c32c93c1059e053c003824d20f609dc91a917704161eac3508711064627a44f389e313d6370c127860519391c4649e84d5153d053e0e3824d0cb2053a19ec14706790276074809c853732d452d93811849014e029829a8d9b17a4450464981be427a304c5d724cd17c62468b93073a0e2c4614577a25e135c2678a488a5f0f642a143cf87220f3a294c32f26950f3e2da927e81f703ec13643078a5e1802118c231190e133c4d042d186e23af41d18b9c859f268c0b742b38caa18bc25f82d9001d0a6e3ce826682df05bc217816f0536450c003429b8cb205bc14d854d16d10a6e32c816f260242fc9ed829b0b6a452c75889fd093204748f48b7d001e01f469083b70d990a6e0b7865916d101ae315854f0aa201aa111cab116262a740a28ac282df268c0b7887b06663ac41e5858f0c6e0ccc8bb88a10f46302c344887f12b905be0b786591d62053a0b7c24d0239053e0a7816f13b2088c1059235053616ac5658bd70c6218dc168429b8c622b1c55989e90fde2c3a111c66f09e23fa46ab837516a617dc5ac420b8c6e45dc0be87a5079e461454c416f829e0474003848d072243446ed8b531c9a27e43fd861d0445053e14d82cf02de0ac4316814f000e42345b384610416262c61584c91875053e167816f05662e8419d814f05fe0c1a168c32f12390a6e167816f05a20a6a1e7caa10bd22bda167c16f079e0474003862d0562423416743cf82de0474168c62b05660ac400388d90c5a27e20b7d0d102dd0a6e19d82ff05460a6a167d23513b209dc4dc429b86ee2e847d0416f853605bc2308b67159a082e4c2820b150e29dc50e8a6b14be18cc197914084174b7c10586330f661c441678bd913ee2f8a167c2ad065e1fbc5a682d084170f3c5f88cf91422182419781611d2105be0b782c705364b8409b8ddf000e15dc4ec92350c6e14a44968fe912ba272415685ab0cb61e943d187170e220c3c1678227041607cc51082768aef276491a8529125a0cbc4ae45298c6e05f43188c830b562b2c5eb89ef0fde2c5214dc16f25c2001c14d82c0860f0c1c796416f8a5205bc91a82772782206c2f88b6516b914a60b782c70cae088e09b92e11a5a001c1c885790cf218bc5af8843229e28e411d416fa5c205bc16391bd09fe16f49e086bf25c505be970814f0d22001c0b782c727c204dc2bb8391144234b485291bd24e615e44bc820b212a088c06d80df0a5244cc22f89d9000e202c48c8649130a2a44546854b0b0e1df43c98dee901718c431b817d12da196c3d287a70682202c3f9416fa5c2001c11382c7026e15dc1c88d2d0af217544ec8b5d0c6218dc0be89c90cb61e943d390c90fe605bc5ac4bb581924aaa5d9c7c304bd2eae048881f011a2eaa3cec79d076d2ec6048808d018a03447164bada7ae3ac4452900e975700349ba4ba98a0a05ac85d88429037257c40d4ba787e608cc1344ba59a6a354a0eed13703b92d865b08ba392ae2c2c2648b20812f27c457f809715512e7e4aa8465128d2e461908e4097172cc459585a715e12dc66608cf907de343a12fd0511ac5070e87981350b1a0e4c1c1855d006902a609a850718fa2dc40cc81c3015241dc5c5405580aa097a5c5c055104d2dc618490d0931330e426a898896d7330c2f28d089417282c18d8c0896d3080c8a185c307ed26164c28a7709ea297a4c2c4fd09ee32c24c0c9811309263661c831d14fd0886110907327b9258e4c684d512c5298e06082c103f6101a4c0c4d5098e26024b1c4cf14c519263248bd90c8a2fda324c6470c92339a4afc96309aa131c4af496392c6133c5b54b61a43e2c0c267894c96bf28e41114a8d88c22a325aec46115522c5c4f884f7162e2cbc4f88b0b15762b3475c8afe938f336426789c68fa336643e84b5788ea489a5aac1371d3923e60cc88f91c292d4e86890bc95932b24522831d18192d468a885d923592d3666a813d13852d2e962879a9693107c1f14b47818a01fa51fc4ff147e37d2546cc41151a339c67e8bf7198a3ae45c54a919a2a332c5fd8ceb17222a444e48d031d72311257dc3751c052b26190831914652ade15d90a693671eec96d89b306192a161c58c848f771eec06e8e44948f04dc5238c8490ff0ca443f4a4d8cb225c464043bd825e04dc01a87c30779290e1b68556947f4b6c1864a3d8c1a1fa251dc5470b0d23e602b88f8919b179433a48c5918a23345a84a378c664f9a466c8c5119928d61c69388945b327c63f83ef191926e64dc90310b562d92513c383190928966ab80d4943f06ac50f430d861a072a510c13710d5272e4e58fd907823a1a4fec39d21e1272e1e683b31d1123e647c819892ef3ce42728f2091f302a406490a29197037c90843c39fce3f7c1e18e8c917f22fc4658d1086e30dc4197920f17fd) (ReplayFast.packedGroup 6 0xa5c0ad8f1a815b05fc00382ff015a0fdc24d866321bd02b60bf800705fe02b4152868d0cc604bc3ed42a5800e0e5c24d89b308f902b600382bf057605fc17f80ad0cfa198c32f85750f8632f2056d397057e001c15185f3266e0e5c24c849b015a1a0c37b878d152e390c51f85f30a3e21c414b81591e8d05fe495817f040e07fc152417f82fe24ae09a800705fe0afc4ad892d12563ac423e495b8cfa198c2bd492b857e452c00382ff192610bc4958c62925b001c17f868d000e24b2011c33b13962cd41a08022927717ac809492d89fe28044d9492b8b3a001c0c849299252251214bc99f133a26544cb8297132505fe0bf84a482cf378c101862b02cd06465778acf03222a5a494caaf159e2afc05b8ae2923301840338e7c920717cc28f8cf31fa923661f28e129193232448f433d8eda01640ff833d0d7900362e08005001923462d98666829f2cac597854b029d230e4aa893d0526250a431c86315e11c3e5d7870f187921fe157864f0eda04bc43f8d548aa315444618e02867b18a4311854f0caa238419e80348aa317b42a881fd0af1230e31491c510850ade32a82b6829f2c2c57f8b17029e2cba44ec64f0d1a199a401c48d21b51ffe32788028dab169c3ff45178a2e1b52448d3c10b7a0ddc1518804910f04bc5aa48058be63ec23dac65310091ec64f8831d15990bee3198b3683d7193c40180d3019e07ac2928d0c83d700ac0f5864f0f6907ae0f5938282a71ec40a98e6a83d70abc327868f05f6001c3a385b703d521fe995879520e20bbc06d814c83d707ac9928c11265507ae17782ed03d6009a43dc5df0bce2a9a435c59f1b250ade15b93448a234484200439986521912099c6330bbe1442096c06d025a0e6409984a48f1f34941cf84a08c8b1e3c70645118c8a14449164387870e341c4958ca090cb07bc133480b924613dc4a54805a47604449954599a7da16623fdc091011a09a23f9c0fd08811fbe3138e5e8f6b0abc01480cf1c7a308203bce3d0b1601da3cec28723b20bb2257c62d095d1e4e0488ea88e5f3b1c68e45618ab215842b185470bbe2daa362c11d01531b1406b80a9040207ec06190f30a0e04d45db40a98d8a02a406146cd8a1243cc09a90068d8b030c70080068d2b482485145179e2e1b7a1b7c3e30b890a6e1ec849c8187030c08e422985fe298a061c3cb0185088e23a838d1bea380c34f836f214210e2061c229018618dc111901906ea001c1888d3722ee1e943d585ef0fd61764319851705364e044c445179fea24ea188c691202e380a111c22901860c4400381db8d22405c84e40c3a2ee1e8c60587a504521014319855917061a5400383af04461b340ed8aa7018636b49ea8b3e81874b2c8bb87ab0d42180422486370f46302c34481a724ce09d407787a52192367480c86330e5e3a6c27d80c32702219436241dba2ee1e943b986cd2336152411180070d2a15645c187a318161eac35090c90c6e18cc3c98dad20222a9c96592671bf2180428b80ef10ca076c7254793845214ac1d7855917061014553872f8c6e40648bb87ab0d421e9486492cb24ce180474d80ef08921cbc59e46cd954a088e34a91770f4a1dcc4cd84f7044615248cd86cd1629088e34a91770f4a266c27b83230452088c53984f1000e11d45ef832f0d46142c6ea46cd8c6e090a34ad1770f4a1c5c4ee869513da05144ed4695a01227ca111d1770f4a1c5c11184f7230a22842ec8b448c7b256c27d925485370a6c27984f714fd0a6e67884fb14e908a62ac82290d9a093c0fa86950ce21564114863d0c6618dc8bb901b0f4a152414d46958ab2093c0fa863d0f261a5410547938ab232fa34ac24f03ea46cc65a42298796093c0fa85e50c7a18dc114854913da4dfc61b84d5130d18f631e86cd023a001c31e824f0c621a540fd8201197e21ac44388d1100a3f6c44e4695849e13fc0fa923522ee1e943b9856306ea380c31292e28c7b04741e586950c7a001c2f2824f03ea18c4114865b0a921e943b9856306ea3e2c1058a0703f60804726886b11da240c40a8a4b11511a5600385e5049e07d4496820b141607ec100863704521524448886a849f093c06b82cf0d2a3bc2127c2cf0d2a3fa406b811d07ca093c45046958f261a5406b897d12511a563c9869507ca035c3da879c8fbb0dd482447b5891a0c8418c8929148218dc80c8afb09aa28a23cec79d01ae1e4c49484d51805014e02987368f3b1a543c983e501ae39341ba90491481053e289814e8f271a543c980d707ca2b447538ac08f271e4c27a84fd13c91e4e34a85e50e230f9445046cd8b562bf234ac0d702390a5e24582968abb00742ae4605855e3ea2217c203085d0fde10183f680db123c036416582ca31a2121c5dd048514a62da8dc4836f194c0db40258bbe009228cc1a10a310a762aa8eea84f331f47184213891a43aa0a7c48b04f1035e1e5800721020b3c3028cbf22ee1e9486487730f560ccc0a7829d04261a5481787eb24ce4ae41ba86810522089c29480d68d2b0b3c65f829d196a25ec45044c7938e131c26a89b68a530fd4132429d859e32fc00383330c6e053c3488529052210248de829d0d2a400422f8df502ee0d6406982c11f8a0f8a34ac4ff22ee1e943b987a30c6e18c436683a70c2e0d6434a429d8a3a294c446829c8a530b3c65f91770f4a)) (q (ReplayFast.packedGroup 6 0xfc1b181d881b304047c1838f01b103ce8c48f7681b3036401386210c5a12fc01386210c5a0b8c08d92f081b3129c013862b0c4218b424281011f06033406580c51b823dec0798ee301f222247338f7904ea1bc40cf8f4d1efe1be46c586a521de03649b683611f024a2c08f84050c211be60ad8d6f1e211bc67338039010a121407191a2804f009c0798ee2871f111c7bf402782023e0c0138f7d071e1a163a78f7e871f1bc406280cd0d0a032c4448f7901f2399c242838e804f1bc406280cd0d0a032c4448f7901f2399c2428027071f0e3c3cb44b5888a3e02013c6f1018a033434280cb111203e473381011f0603246e08a5502b63c440138111096e12d43e18d0b0c223dfa378c68502023e0c202840b08263e049cc8f7c8daf101420593991f0118467bc8f6b0c22474402146a9894e4db2342c1011f0618367c285311f0a03cc77180f90d0a18347c0468581f2399c01c81011f06112424286a902023e0c0668405082644e47be46119cce474c7b5417582ea3e22306ce67007204047c18449090a102c354438f84820944123838f1ed51216080845d9f060ee47bf44419e7a3dda1c7cdaf1eed0c3e8b68f4c85131e5c0218241048e3dac1448f76860f18cc2ef87b282a715240518cef08be054a179c6470656458a139c66f0ce60c3c22e871d0c1a1f34344425b8cde0c1c8c0425985fa29f20d0c5490cde19cc699861108b902ee17c903f02d901f6424816e80d7192c332406591c20bca01bc623006e080c9ed40378cf617b4035803703fa15bc12d93c508821c7c05d403780d601a48a38d950c4e188c30d86250bda1bc41c78779276600dc136807d24ae02ea01bd1d90dae01940488405006e027c2168259001e1be437f86df088a03bc13980bb109e1bd438583670962068470c406b8c46472c03485ed040609ac7088685006e35d403e406380c62cf2034c06b040601a203ccdd1214501ae0358093018a034c0e3807925f60e3c242406b8bda080c0358579071e001c034458da7821fa2143c507026a16320f1d1d9055e4e0c17b833303c61e7414386551e291bc62bc86790c5d1b767db84a91f651b4623a83e88d8718e46fd92248d330f2c70945c981ae263a166c01f01fa0b342e4856b001d172600f80310066306c185c6f507661bc2166c01f01fa00cc4bc82cd0b9202ea166c03100661b5c05d8915278a483436086dd21461b0c1858699172a0b34368497992f210ee21d80ba92f3087414680ba8ad7001c19d40fda23201fc06680fd215a15aa4b6c0070d25259683f907c91a3192c468495f84060b3a4aec2f9004524a60fa80d691f30cbc22e48e7879646a246ac5d70796499a333c0230ccd006600c8b46906b4e641fd85429063313c1948c1c90433b341668ee28def2b3c3ec89e08db7001c17f411f8c5e414408f8d768d3b2b7c1948acc8cbf09cc473413b8caa04ea14cc67d0531174683284c08ab71a04135826d04fa3d0a28dc67d054647c446a826a892f438425e405780ba015c39b44698a0e4b645b9849111f1113e95b859a88130234049843c8743177c5a543718bb218cc75692b50f3e0dd40fa87810ba10d761c88e8e83cf0cec00741639d564e9468d816282ff12341934121a20a43bc259844f1da614fa056cb871041008e00380230c4e188c31282ff015a192c786833b272e452c36886c10dea12b41b84023800e0bfc056864b004609fc1ae81e70a9a16cc0bf82b90742165c317867f0d1a42a4090921482ff16cc0bf41e78046001c17f827f015a2074204835d0c961bdc02e897904120cc40f385968813141c3318683103a4b6493d848f092201741cf843503310e863258a13074109fe011800705fe02b4325827f0812199433f8a13093d10261a0800705fe198c05685b304fe008c7d5869f091e13fc02e8683073e10ac51f427f84fe0d0600381ce84ff008c20441a38a82324a081d0c31755008e09a914b272e0afc003802301a20314046809117620a9c41a827f0fad02f61518d5302062572011c00705fe02b4325865f000e0bfc05682bb057e4e5c331864b21a204dc6ef862f017a1b6c1a090d1026e377c31784992296001c734853919261a7408081a30476008a1a0c0070a3502f600381cf0db6125c09b914b000e26cc51f8a5d26ee02f454b8ebd067614e46a7823b0ab60d0423489948a3714e481642d181be4922056c007015a189c28d833b0d820b4437a40ad815a43cc05680cf000e20c2266c80b154509fe2668341153505ce195827e815b02b400382ff0b7e05cc4b293371252017415f89791e56257c4b6861f0f1d25e60fd8507025a2712494c173015a259400382ff125216fc99b8135058e1884003896d8f1a199434682969253001c494496582e602b42df8827009e21bc0b980ad104e257e00381f515d22bbc5578acf15d60cac9c2495d81be068a496d39f212a09922bacacf13062baa0b9c0ad125a05cc2ba495b8d1a40520b9d3370b7e001c3c681cf1cd215042158172925b001c4f08aaf159e2bac495c3210656260a438d12107f90d0e1a1834f16511bde25084a50c3e19fc3324575815a16fc00382ff0aea187c32fd075039d15d600382a59c06073a14bd14923f105fe03582c70aea188493640ad98fa02b40bf800705fe17cc99b89fd072e0b1c2b781d308fa147c3c688711d46) (q (ReplayFast.packedGroup 6 0xf340ad8d4d1a9610147c18f8108a214ec35d90390caa4cb425c41158f0e399a058c115007e02c439e81ad1efd02c601380b0835b4dbc6b28f830a763e12058c18b20b602c20adcd8b01ca35220abc1931dc5050682b8524822b12b47bf40c9a1de44141d2801102810196253809c808f399c0138b00807f3dfc023803f1f06009c01083b902ae129c24681ad0222056c2988f85229606bc06486bb096e399c77187e1039a041401c80ff02f23df40ec8f8100ca04520d6c157094e00fc7c1804700423ca40d693571ccd06b6013906d20b6042c6b78f4c82b700fc7c183b9008e009c4cc4157807e3e0c1dc8047013a2b8a023c03f1f060ebc0ad80471efa3dfc04e81051dc63dfc0238f7d075e00fc7c1802702860f8c39e875909b214c47c281af03264f62023c15b008e0ebc01f8f83071a0e0c1ee8e671efe055c0cdc09d004e362c355875901fe13647c0853125163e120adc047004e00842538d371efe056c6098d730706399c1fa8ee301fe06562008f8082b700fc0238f7f1a6e129c1d78f83004e00841db8ee3020a3df41ee8e6720da1d6426c85311f0a06bc0e64105828601142098598813b12a42568f851e7e3ca2023c03f07d200fc04e83e0807f008401f81051efa011c9898f851efe0ecc254821315c5011e082815b1f02011c1d78f7d06ca129c6ab8d1f1dc6011420783790e6243bc9b68f7e82b700fc010815a808f009c28f8046820b00fc010810502b711442414105820a0f6c733803f00423dfc7c0815b1f0a114c241415b804e12a407f815787ea3b8a0aad3f109b5041623e803f807e3dfa07fc3c101e502c60858f4c807f00fc6e089d3016103ce9f78d8a8163009c7be909b091a100c6b790391f0a3d3479484ab01623592033cb4f137500fe01f8d37004e100c023c9b11f0900fe2828027007e10747c0873b1f0a35bc7a684e5137a265c26884c5138626bc07f8296807f19f48fc8451087e418a013c0271f0600fc7338a5502b63c4481c86bb0caa011c033848d193247e2033c021007e399c52a81ab02b63c4408886bb008e009c7c180f3038e4c8471e886d1f11011e01f8e6714aa056c7888111035635b40238f79007e399c52a81ab004e3e0c0aa84730042041442d8f7704e214ec7c2852b02b63c4481c84a70d76019c77180e500c237047a685191f0234fc5ab4105804e3e0c0828155807e399c0ad8f11004229540d581cd032a40e40138f83204e3c4a023c04721d2009c7c181058a7600fc7338a5502b63c4481c92bb0d75011e01f8e6714aa056c78886bb022206ac6b49320807f009c7c181050a763e148118f7d007e0f7c7c38f7f1aca1ce439991bd06063c440238f6a820b04148de8f10820b009c7c190230246055c79480e396e64102033c0e303263c440ad806681c7009c7c1802107e6399c07181cd14aa056c78883f508ea0322071c3f31cce01840138f8301ee3df46e0819b035206bc0d681ab1e9a3e147bd8f29010e0554788826307ea3de4202841f01d609d47c08365089a3864258406787e6399a013c02707e6019a064c0071ce5019e01382511e2242840c983f51cce019c01080e3035639cc18881cc80cf009c0108dc100ce0fd40c98433086a23cc0d58a54804f009c06480e394aa399a064c0e31efa027601083b0804f009c81c8f1104a206ac0a6801b0191019e0ad8f10804f3b8c0d581e5013a052c01480d901d23dfc03381ab0d6e3c446be8f4d02f6052c082802f04723dec6af80271eed08e60d5814b00520d54465828083cb027487482e31dc6038c7be809d03ca08e40bc8f1100820adc25381ab0e060ad47c3881f00423dfc1dd8d8d1f02306c0288e671b0e15fc141c28308b2137a171c0e31efa079478880211ae609460ad8e66847306ac01093830395079615b84a7035602740718f7d1dc600840f28d73023e01940498f81047205e40e58355055e1c0a11cce6701d2117c71586b522563dfc147936c823f370408f41e581c63df404e8dc11f0e207c032811f86d60db487d406580b643a4032409d81c63df477180210762399c01c809d02f229541e9815b1e2240e435d811f03b3129c6e08d3f1f0236347bf411f813a00840718f7d0762399c0ad8f1114aa40e435d8655094e016c1e981791dc600e46e08f7f1b1a3e0404988e1256e3e2208ac0931efe370425c8d0b0c2210149cc409d9dc600840718f7d0762399c01c8dc1022a0ebc52a815b03563c440e681cb20721aec02d852b0d22160c24686550f420e3441a83331a323e04120809c822b00840718f7d0762399c52a81ab01e7001c0e540e38d0a3b8a06cc4491f1232247c240c9804240f2021c4130d6100fe0108080804f4f147c4402182023e0c306803f004e18ac31080c91b8203e4733802101b23df406280cd019622247bc80c910aa3b8c07c8e6702023e0c36b84851b161a9c8a2802701961e5c0218241048e3dac7bb81e50471036606280cd019622247bc80c910aa3b8c07c8e67004e1884316848502023e0c0718dc1082603647a680f31a9a1e5c0bd824104a23c447b5811500b2342c68c83610ab245f2079c0c901f2399c01f80270c5618846e080218042295206cc0c90196033442a8ee302023e0c20980c511123de407c8e67090a036437c879681b3090412380f2807f03e425380d91efa04047c18e671efe) (ReplayFast.packedGroup 6 0x7c0b686bc804f008400f907320e203440b6833c80430e442bd868110a5007e00f8395207d007e18180f90f7e0b4a008c0390042004400f902316e5007e7bf8e67078200e4788803b004205e4022801f1f023dfc1b3802701e602cc77190d3031a010a008c45d004205e40088ee31f06010402480ed008d012600f8f81008a3dfc9b691e30d5e00840bc80111dc6010401c8f11004e2ab4023c15f1ccd00860208021035600e46004021804201040d581cb00724e0a022c4a7008200e459c916680833dfc79484ad1efe007c7c0836708963ca402083ad1f1215f42f9404180723c44083802700421cf482d853f02164cc47c28f4d1ef6023c4278f88807f0f04256807501921a9200fc0411dc6011c025803f1f0a00e478880211efe12a400f80a7080a107c2118f831efa050c9f69368803f00fc7c28f7f00723c4400f8f4d02120104771802702f201140308f7c808f00fc7c2801f1e9a010477183ed1cce019c02880eb1f063de420f80551efe0f040248179008d0126254802701ee093c7be81551ac900fe0208ee3004237049518425084e00fc05181af11e500fe01c8f1100823b8c95184231efa012420f8f83078a101400f8f4d0212009c010803f014a05e471186cf0e6a0dfc2ac8d6b0072010477192a308463df40108f11003e3d340848405083e3e0c01f80a502f2009c7118049078a1b3c39a837906c2024c098403f80723c44013804b007d007e0398f85036a007c0bc90e6803f007c7c180411dc601cc7c28457227a3df401c8f11004e42e479481071c461b1c877936f1efd01ce0208ee3031a010477183ed003e3e0c028803901e2108c9e140519cce03b4033401f80420104771841f08a20144053801f07f90146020818d1dc5010601c8f110082399c07280511e9a05ec271801107f63df2028c0411cce009c7bf83c11b161aac3ac86a70e661a9487783ed00e63e1401c8f1100a20fec2018f7d094e0d8c7f584db06fa1684361405187da01040398f851cce3dfc1e0845701ca00e47888f83002205e40c0818326d6416404d8f2880833dfc0208f7d07f63e0c1dc807a80833dfc04a80511e5212b41d981050081014601c8021035601fc00d80511bb2053204acf7f00723c4401383af00f6117c1fd83df1efa3e1c0208f29012a3e142548d650e721cf486987591c8e136c7a683e51af9025629d80e280833dfc1b180391e2201040138dbf020e12b404a809d229a02fc472409d80821ce439e873321a61d641bc8e2309b213e420b81810a6502566c0905d1ac901ee7bf80391e22009c7c1801101d205e40bd818103063d3403d8f29013646747c285310129026e01c8f11004e14ac04a8f8522da00c48274095895a041c22381a502421d043a6875508da11ac26e85a50bc2228203dc1a926d64134820811927a63752039ce6701ca019e7c080391e22399c01d802700e63e0c1e980750d4a43bc04a807b00cd02567c084591f1101ee0398f830a62399c1e98449004e00e4788803b00ea1abc390846b080a44e2039c0391e22399c01d802700e61a9487783fb00cf3df46b28f7e80cb10a427f847e808734a47a6401180723c440138f830022010c0848f4d011e019402e80671cce01ec7bc80951f0e0f542ff8e2513de2bbc1208d6b070a29b204ac07b1ef2019c733801100ca0174013856f051e1ebc1208247088101ee033828f00ce399c01c8f11008604247a6808f020e3ca47c18041004e00840ad840b1f020a0c7c440678022019402e903e80cb00447f980651cce009c14787ae80cb090404a802100ca40ec125404380ce00441b48043080a05d2021cf8301d200e47888041004e010a033cf8301d200e47888041004e3e04205804381361ad4365812680233e0c7be83c51f063df401380391e22349c35a86cb01d2388c008804280cb399c7b5802725da3de2030c021084636440498369042a41da023c0391e22042401383fb1efa01166b2929d1c4500fe733935b0d4e434c09440399efe01147be8039007e14ac01383b309fe127408b80471e5212b49d88755220a0484085830f1f09011e01f80451c9a40e2022c039004e3dfc0228f8301ee3b8c0238f8100c2399c03280fe80c301140584047808a0fec7c140459efe0ee42238039007e14ac010804506d201b47c08d911dc603a4205806108d6399c3a8806722561aa2022cf7f077201ec0338e6701da011c07683b9088e00fc295804508d63b8c202819a80cf3dfc1dc8447007e14ac013809d15c613641ee906b07221d547c390ef00ce0eaa03dc4991efe0ee4223803f0a56009c25384d90eaa1d5c877875126da3e048758457251644f42028ee301d211aa030c02707a6362c35787210d4e4514072803f0a5611ac2228f891f02024c14480d91ef1011601c80f71f0600841db803f0a5603b41e98044808f011c3a840398072055a022c405084612d42354039a37a399c01c80451efa05e401f8027031606fc0e38f4d00c23ca435d9039094e01ec7c1811f051e056c202840b032901ee01383fb1f0203fc7bf4061804e0674030853b1f0a039c36990f7277613941fd8f8080c3399c0728061010a3e0c08a838f00f504567c18e67004e1a941e98d8a80f70674013910500f61d0c3b5816904de0cb416583391ef502c68118f82808b05e401080b11e520454022803f004e))))) (q (q (q (ReplayFast.packedGroup 6 0x30c15791770f4a18dc0408017129e1f5c0be91850bca24f44a3806d14c5020600b894f0ce202040a18957022e45dc3d28773031204fe8408ddd24f604d415c813e828702043eb817b1246141c8408ddd24f604d479782fd07061cbc4a1814312b105ee0cd8947002e253c0c883211292250c12c817b12a1066e040838d24f60626491831d1281045e00b894f01e716ac08f4081800e250c18c8940802f020400b895703121f5c42383911c06045c2478849059d020600b8957023e257c00388c311aa254a00bc19b128e17ac0c48501033a020406c80171292190434680f30b3a16cc4a883a30dea06242f5811f202a1a6c49e894307322502079c189033a1a340cf80f311a1067e4a480d9023e25441d185a70be63fda0cec5b90b8e0c0c368419b802e25240c4811f0bc219040b280d908c6066c1f889510c9616cc83a419b8a26252a00bc189023e160c0cb80d9128e118c2f0801712ae4e4c2ce85b312a218fc3c18941090e0cbc2858803127d005e0c48e4d0716065c4a38d450b06417c06c9101023e1f5c16785b10ade15a48bb86bf0f56005c35086510daa25420c8c3210321065649e895312820c6c11581f10c2a36da082c165020906469608942831306240b280d9129a13144a481052582073a0c4c94d16c225fc06c88530d02252c43a89510a1e06243e291ec831325344ab863112be31f4491893d1f5a254a0c1c95302f6252408f859f080a151c0c1894d173e39ac1f7894a830739341ba8295129505ee08f894b09ea122c2898ded23da1f143b9875d09ce35c2090c2f910fd047e0218add02f6047c55c404382422cc49608043161105ee0218b0902422cc432782f9055e215c33487010cee19fc94d8175891a41441de404380862c7c264895482433b04021c043024105be8fd852882d341cc496415f875e0d0a0adc3910aa104b6283812c82af16ac72841559a7220ea0a9c5070385042e18f810a829b155460c41438056157207acb5101e904c62ec83a68253175c7ca41279752349208ac493097d042e2f18252820f175c39f40438086363c0858954808704540218add12aa041c9c68ab8822b0454090cab900862b7408fc10712a904660fd8bb6822b0be48148e391661010e0e3895513de1a4442b810b0086048c17e8259000e2ca483586ef0cd216742dc81f50c3e2c942a38045213a2a9c43d8c9d15fa157c27e818882172cc48068b3102162c9406180ed0f4a1dcc1f28637165a466c80c81f506ea093c72685051a6e2892085cb3102160f2c8bb410b82de1e9480287b680870bf4021410782162c2408c8b1f020e045208cc1190a16394c18c8aca8233042c58482cb14a504563ec908513dd042e05b8aca80430c6c01041078a1e2c52079c2f9212e4e4c01140d981e6036408390850045041e0038acf01b239dc08380f3128a013c09a9085037a095c0a88f2c81b303cc3b380d8820f207407941059d1e268c713856f021503ce0798aaf020a1c0406c40f3800e2b3c4f0810715ce0364321832b022a2b8c326848d01e61bdc9178b910a161c9c3058496822b27840838007159e20cc3ec40f3800e2b3c19582cb13c20c8406c8aef0aea177c0798ae8820f25140038acf13c20c8408a8ae3020e2abc73b8965055a2afa08ac4ff01b2001c4f08acf0d1a0c8428e8e450a16394c8488aae820f363c06c4105820a041c41b8ae8820f080c5ad4105800e0364082859d020e042e17c82bf004604266e7867f0b25041e56789e1064203649c8906b15c62b9c0e885210c8220cc27d8dff245904160038acf13c20c840fa819104062ba457692b509ee2b9206ccaf101fe2b840038acf15da176c06c89e1064213f482340d981fe2b8457685db15e20f2c003811d020a07d407687a50ee6466c574895f01b2499c577410595da2bc41e582cf15d218dc80c8375104d03fe0038af101fe26a454b8aef01b2041207fcacf020e27841908af112be03fc574410795e2041c2f7806915d21b141f280ed0f562bbc3f58aec820f2a5c57880d907962bbc082c5e324cd03fe0038559107a2bc455f8ea7159d03ce2d980f3274219f42c985b30c9603cc9d0867d0ccd03ce5578643000e080c56780d9152e0cac860406381de112403140ed87ca45da075c7cb1be503a6323832b0c89011e197804681cf45dc3d2875d060a2282072c38d08ea088c850829881c724f455484d7152d0366577820d159d034e2f98891100a09047ba8ea51f22197c37981f6819316a45c540bf85a234f2040d11901024cdc3f9405586460152059c5b3233102c686892f0814b1694933409d865231d204dc7c50d0d01ae2d9806a812b327c63f8a2d1ee101ee003930080eb2a3c53b83ef14bd01ce2ee88a080cf3ecc1e08e7880c3153c2bc405589fa17a43cd405180a20f5c1e08fdc80a3201c745404b872e0e342e040498a1217bc0a94047845609cc0f840458c2604dc510803303f643f2021c7d31f5501061e59018807708ac0d040398c9e4a92013c6390ea6161a010c54b0bba08ac15688f8803f009c7c98021003e05b419e80271f2621344c880d301a2009c7c985fc804f008400f84a7075e0784013857d118e0b2c48c8039011e02440468093103e3c0c7418f9b1f9e3f247b080e5275e112c39e912b20b644a479982e71f72067c9fc4039804e153401081e1118e) (ReplayFast.packedGroup 6 0x7d4031868f0086009433680070b72423c5594069885611f2031c6ef03ea1a3c33680070b7219a431082c3211e29f44468069038e018c2ce86350c3e380c27f807d008a42741ba852f246a4f84285810701ce2fb454189cd17021f3c65d40e78ac21dc460580e6820f2fd46618a8b13aa1f3c5c440e784421a2c192835f05222814484905501ce2f2427e8a1881cf383c4108415184501f63478747211e400a034ca7d1636018c264801680c71a3c3a38a7d160d0106671870f19f1005602083cb0cb200540318069206231f44af8963103617744b3406980fa01a416784ff18fa257c0ff820701ce127c6eb87e71085039e33883cb057e32742c7869126c101f6034806300820f2c45085d704620e44701849112be2eb45b1406980c6005402083cb00d222842eb89d080d300544b88caf00d23bc4977808080d300544e88015038e25c46578a0303b6093c3488671079607ec0ca8a1526c1018e26390dd195e005403183911c06124424782cf00fa133c034407d8fe22122034c8ed1091005602083cb002a01a403e84cf1142177c674407d8ab20f2c70f88a080d3005486e8caf020e131c02083cb0ce201a4267848b14a21a8c073898680d319c41e591770f4a1dcc0348c5f064204fc533406991da19c436283cb066604fc0ca8a6703f60c8c5b7401580fa090400a84ff00d2152436282cb00820f2c31885890c6e45dc30492cb0f4a1e8c34c8773219204c40d3834703be37e203ec069008209241e5804100d2005427f85d9114201f426792f512c101f61e586310c6e45dc3d287a30d322cec3b983010261005603480410cb20054124881a802b01a42a485d900820f2c31b9177208e4b2c80c87a50f5601f44d890c90d42012400a876880fb258c18e898080d315242ec86c5079601a431b901b03ea20741998a3080d31764020904680c7337c26789ce808301a40c4807d09ea018c09684cf195249ec1ba8637008104b61e589ad134a18ec0c1901880d3018c0c1806900c606249778caf09ae132c36287e7025a156433786590bee26d476d86531c410626034806303124bbc63e8a4c8313018c63e807d09ea25ba03ec07d00c60f2c31b865b0f4a1dcc3d184f10c62041c098919b055636ca083ccd1099e270203ec06318fa333c26789be80c7018c267810680c719cc0d2807d09ee018c26b818880c7237c471806319a501f60d2807d00d20f2c53084f512e615dc0b580e514d217bc867407d835206b45308a6509ea01f44b941ad89fa13dc651807d199d06a60d484cf099606b427b8673038601f447d88fd00c633da0e1c4f709fa269a0d6c93309ea24bc49b807d80da22949eb849100f906a60d284cf138213dc49c41a594ce13dc668406980d20f2c3e340698ce614b40d481a50cb201a441581ad1e460b3c0fe82050e5e03520d6c069195a19bc2a488e703ea2072034c1a50a5a13c41e58069014617bc03681c3191e33243ee8cd8834b0f2c8db852d034a06b456287170386333466c84e1028a2dfc5e88d3918b5070e26789b0835b14b433981a994e627d43b784f7099623dc47a8063041d06969688b74812b20c404a41a184060b020cfd0f3050d067617c8117064e16fa0cdc633172d065627f9053205506460fd826c831326bc27b893082f7080c38040638bae0f2c8bb863711aa411c3d58eb31c261f1c13a84fd0d42018c30041338d1a045c7d58e0309fe41d4334895d156e159461341178c3e12344ae86688137117c2858c2e810343cc09a861308d1005e00b894f020e047c04d8133022e255c0c8808105fa1a3c12c82c112a625443f7817a8103041c08b895703221c0449f81330312047c04d8017129e177c04086331286254c2a483710cea24f438e82d4832304cc0c48017129e02040fa92b512a5045e0998117023d04ce099894d09e6252a0c4c11f002e253c2d680d90136041c3668953023e005c4a785ab12ae167c4a882591286177c319893d12820ca401d81948267047c00b894f031206442cf81330c9625420c8c11f0312050c4a1809b002e253c083894112a60124194893d007609120c4c017129e254c2a4809b023e177c08389570b5618dc02488e7048624f20c1c37524f5026e0838017129e251c0c4809b129a04d40c181d304f216dc4a8409b820e026c84289488137020400b894f128e0bec04d4189802e253c08f85df010218cc4ab85ab22ee1e9c9ac894a82f7335c49e41438d22005c4a782fd04b2254437781f5004904ce2ce9074822f005c4a785df010216ac45041079246005c4a78633022e03640038943020e16bc8bb87a7023e177c40587de820f045c49189570266041c3ff894d09f603640408017129e18cc08f85df0b5a119c6c9410792ae04cc08b8007128624fc08f80d9002e253c2d6832b0c86050c346894d08ce041c4a94143802e03643a38949098a253444c906a82670be449f8117000e250c0408017129e18cc08f85df0656133208bc80b022e04cc4ab82fd05f224fc08f8017129e177c4a189230c661032099c80b0102005c4a780c307ca22842ef811e822f202c00b894f0266255c06183e5022d04ce00b894f0266050c2db862d12a242740c18946828704cc5c281428267020400b894f272241ac8218949129a047c09989508287020400b894f0c6616dc08f83a112a1045e4058017129e)) (q (ReplayFast.packedGroup 6 0x42346e78681009625ac8328522809701fc0fd8057070632141c88037091a3f1412f864d1b9e1a04846804b210a16f40488ba707d1024651c823e80ff015c1c983830032024448680190122015c1c1807f1909024606280d10f262234153407f9a6e0fd400c8b5321a2421402b83911a6e1234158837523d205a412792f10c3a19340f98b2b044e16f49e085f301ea3e3c6958b708097421402b83831a6e006424683d901ee1814025824f058243445a982c725e205a430e864d05fe2cac50a8c8503e608dc91391790b923e3a025c0570c0a421407b83d91a6e00640fd804b2202373c161810905fe01fc1ac910880ff34d411f404b83f6015c1c883751a6e0064246870d144e223408e804a80df2f6c8d385d080af355c0378dd900ae0afc18187a102020f8a037c057003240d4119806f004a0f9c8a185bc80df00646ec8d570cfe015c0378233206a393469b842f174a16f41f5406f857e1d1a02bcd570cfe0064246806f00fe02443a390d123e2052c02b40918032449403fc06f003240d46ec8025053e2da42de87bf07cd01be6ab8681182634dc6ec826d01e2347c1f1405785fe193425f404b903e193446e8917120a0a5448f40378032186c24686270c4627ec7864019891a195415780370096006469b80630706015c3118f0d0802003c03f86550f2a186402e865500dd01fe02e8655220601be0a3903f0279015e02582af006e00640318655091a41445d99103028e365c062805d0706415c4b5850b0292441c02b852522020afc5ed853b103e19541f4858b05da0c94351885e80c719542468e4d1aae376433d805920a2018c12f84b9022a41948128bdb07c5018e246910312d6385c0a381490281006600c804b006e015c1578655091a018c0298bb280c7067c00c804b006e015c1578655091a001c0298bb31c9a073a029c0050b82013c35f401980960804031806f00320adc15f804a80330abc0298655003229740378063028e0bd42f78505056e0d4c03f406f80a600642f78505091a0abc70b86550096414474e9057018a102403789268033123415780531c2e19540259051006e015c75f839f0126128c0978d0b20ae031423f8d0b00320afc2e280908127123415780531c2e018c02586550d02024c0978d0b057e033c3fd800723920bb2049c053055e123470b8037073e3762031c063011b141c27f834080c70abc02991070b16012c2468007012a128c44382bf011a024c71e8d7b00c50256029804b091a00dc8658007055e385c1cf85ef206e01fc493888680ff015c880869280a7012c01b8057091a19ec027816d00a601fc15f84a280a7012c246867b009e05b402982bf05ae4f4425140538096123433d82af00ae00dc0298031009e05b401986230cf219542cd91df278a0afc1349101094632540ea80fb1e49014e246867b2196188c029807f24e204b203fc6230caa0334086816d1c360b5c16e822480a719ec2468e4d0946014c06693572651014e32a932f24e23ef48f28f25009e03ea025d085009601fc1998d37055e12341278095093a3b0c1ba8d5500a6034c5d880fe80a7195433c805304ce47a411b800f26820b6425e40d380ae34dc01b82af0caa441c2a285f30b7a4f0445f8511130a3fec5648ebb16e10256025807f1a6e195424686810cf6041a03fcd37006e0abc32a848d1b9e039c6ec8f4525b21a0433d83931df2249474e811a80970abc163803700ae0abc32a848d009619e42f7910700fe426404a85bb0aae1f0c726847d2296034a04ac00700960abc33c8bb1110d01fe02585ef0cf200dc157848d00fe385c9218ebf08fa02542ca8d7926ae034e1da80d8812b00dc02b85c480ff00dc02580570bde00142dd82cb026a001c8a585f3049e034c59580bd04c20252025c2af0182012c157807f232a441a03fc07f006e015c0ae40ff891a3be449a404b924a00dc02b82af0caa12340a3813100b601fc09e87c3126a0e7c01a81ef0fda09ac07b804b0f1a03fa09ec0fb06d24df2098c48d026219ec24e4131833e393402b8655091a041c4b68a5c820f041c02940fb82da43140074037855e378c1578037220e17b410189251e8100de33d88530c46471401b82af091a12748f480fa825b0acc09640fb891a03ec096d05f02d903ee31182b280af0abc24680fb00ae0e5c09686770c461d1c8f482b2825b015c2f680fb055e441c2b489250be1015e02b82af1b9e1234761865501760be438081eb02e9015e07d82af0caa1234340867f0cf61414283849b220e1f0c08d8d232586015c3c7411b8aae097c083c01d10c903ee6ab867f212101fe88c80fb00fd039e1c18dd881230f1c06c407d860605b2031c81f01260244047823510723f3a021c381006214240cc83f31691006e24692f1003612fa012c2fd0049006e08d84950062006c6ec8f0d0aca1e3a012c68f000e19a430f909d0d1e1d1c0318a7d211e19b400385b90dde07d4021802500fa039c5828303145e19a4446859d0c3e011427f8e03246a14bc28591ed0f921a84301829106be34bc0a1813d14f2395a073c6ef03ea018c3478043004a19b400385b90e8e2c1437781f500c61a3c02180250cda001c2dc86690c6a423c0738687186a1a22073c6ef03ea018c3478043004a19b400385b90cd2167430f8747000e427458c87c90d420ba495f407d8dde) (q (ReplayFast.packedGroup 6 0x3674409400b819a021c045800b064222d46de875f0f0222ec42e80cd011602246ce85d3117202ce059884a801713ec06680870116021400588b5221636f2005c4fb10ba021c04580891b721b9437590790e5636f4005817b11fa4554480400b80160d2a05cc633119902d631991b48147021c04488ab1bd222f2050cde9114d010e021885d0002033c06688af12b622da021c08b0112173c3c5871d10ba000406780871bd22b144ad889a8007021c042832109fa061a000c85d019a0004001403f8656021c0458dbd21ca4d2a005c32b1115000e00182f90006002c043808b010a3bf405a8f5a8007002c001808b010a022419d803f0086219c441832b1f3a3c1445582931f4e09f48eb40438006002c01f833b010e022c04283291ec60634782403f810e022c4348897116e221418d917f0e361d846de88b48017000c043803f0a16002c0218869112e221418d917f237e383a021c00b007e142c0018087010a022402188291bd24c1c38c86430d66042c4494043810e022406988668017002c01f919d0c9e36540418087010a4a6c09582f9055e1c0476a912110923682005c03f233a021c044800b00860be47a74043912e021c044833b110a0cbc7a8400b807e4674414850b010e022498383290c7e190c3208f51067606ec19f828b1e9e3d2c16c800b1e3900fe0018087011200fc43488671bd21c5c3929322807f00fc04580850112010c44b88ab02161c1c605877b1a62229a021c03f010e022418d83130e2e1c9438c8781008501e604280891236042c45d4043811602241a588bd0b9e22ea01fc043007e028c03c80a1016b063c94d4079814601e405040a3865647ba050c8850652220a03cc08501120be4772404380f200fe001803f047608f406f91fc807f021c0448f571a8e000c6c28f550a62021c0428089116e2b1443b8de90e321acc085890a8007022c021808500063c2400180430f5242e405184c10006021404580430f5206cc78290b91da2028c78384ab007d010e0508459016a010a050c0a3000602e40218d47018a021404481b31dce02848dd8f1e814302240428d4721723b247778d5101423adc259803e818b036c34a40438006010a05cd257016b01e40018087010a3b72051c1af0006395429280850116116c7844043810a0224779403f91660ca444f4003810e022c04480430146000c01f88bd1156021c0448de90e321c743a587cd0d2e02d46d1908511e102d60518002815f22d46f488a2814342e4326810f098621c406e8e96808722dc483890b0b9e1e2c38e8de9158900fe043808b010a022420c87490e2a0314004c8a71bd222ea001c0870116022445788db11ae173c3c5871d1bd2226a000c0870116022400080031bd6002412e803f031a3d4a01fc0030d1a397c281803e80131a340018e5f0a060024356868d007d0026004868d0a06010c2a181bf180e02ba021c085011600243d481b5038a04947844009810e021403c81bf038a00240928edc80131a340018e5f0a06002201fd2a300134a7c2a14003811602140448d950006354403c8d588007461c6ca4001810a02240008d952312461c6a840018d1a05e46f58001007e09e405a8003084e446421a80a1224e010a001c179010a000c77a8008816b4cd411e82b1058d0026356904b001102be04580851e1100fe01f8080801302bc0048085011238ec3648ee8808702bc0048087011602d201fd097000237ac0bc80af0012021c04584751ac200fc021818d084e0fcc05ace5d1e1e1b247b440438872010c827403f8be6022c0428421086a3c22000cdeb007e00040c9842103161ea201fc03f1dea064c0c58087010a3b5c71b83cd01b100fe8de800108ea0f8a000c68d212246f41fa818b015e000405c80b5010e021471b86bb1d8a056401f8ed881a72184321930680f347fc03c40cfa28e3652066c02510b903160458085011210646e385ce805300a40188a630611027e00c812080c703140548d39019a031405480ed0f4a1dcc1f2809f0bce09042ac8631049e07d46e1856306ea001c9c182f7055e4e7406780630f69033e5028a59116229ea066c0c5013e03340038d3712c503360628d39015103162f38659019a033c1f280ed0f4a1dcc09a930103ea0312067c0cd0482196417f8b32819b030c2f3863707ca09042c7817d013e277c06180ed0f46302c04f89e713ba14b484940c58306158a04fc1790186179c04f832307ca07d445084fb06662b5407687ad0e5a0d3408f409f82f2030c1f283230bce082c27d91770f4a1dcc8cd8b1c812b06143ad84e8812718bc521849c81230cd45df4067a202006403384ff012200640cb8e4d23d2079c29e90de812301442f791011c9a00dc2468091192a10741fc90ea8123006401b80512202024419d87d5013e3934216811d17420bfc9ab8e7907a63ed2048c01903ce01442f784ff087a14d403fd1010032019e24684ba80a3006417f8051006e006408e87d506762e847d9806707723a547da405180a2130401b8dd9274a0064028814b03561302028c1af006e4404832848d093e37643408d1b00fe006429288cb0122440c08e87d50e6e2e842e0810d00a1024600c80371bb24e946a1407f87ea440402bd085039d012e52e803721be309a01bc019210a00dc4468e0a806f01fc0fd908500ae0e0c01b848d190a) (ReplayFast.packedGroup 6 0x4c0299337000e021402d8653055e04bc24c808705ea38f428b8934810f194c15782190e8a162c60d93390c5d021600382a280a7004c99b82af00a6194c0a680850d7e1f0c16380071b62382c642408580a60534009800505f24cdc1578007103e0214980805b010e1e34097849901ee3bfc49a4087855e36c2042c3e500a6194c00282f9266e001c01e883d05460ddc2a686df156d014e0098005266e0abc3c6805305b602146d880071c7a0b1c02d812f1a5a0db43118086810b36c407b933707f63bec3178499058d014e99b878d0026001417c82af007a014c17a813b0c361874045802b005e00cc0448db10196037c04280868117001c6d88103148e093c4314089806607cc6d88087261208ea043c007248610ac6ad4053807a4cdc3c68005055e0b7c029821f03da126431783fb001d014e002803d05be0abc06880df042e4f443e18c84807b398c009c00505f24cdc15f80130c3e194c1ab878d000e3eac14b4013800e4cdc002801305f20d5c01e81ff0ad20174157838b00a60bd483880d101be210c1bd405383fe0abc71e82d7108610ec317403d8026001417c805300ba0afc003803d009734642468015112100f6157805300ba1f0c1cf850500620462009c013000a017415f82af0062021c0fd804b007a0da43c7408780ba0be410485c5029900f600280130062017415f82af000e07ec04393a51b2e377c00782d71a42192401e859a810f0abc0258d2480630174003802b1d5608242f78926802715a42b785910ad215bc99f821b266e1e347ae85f8800b0abc00380050ca648ec1778e3d05820864329933702da0abc00982af1dbe00a2002d337055e001c04382ef05d6193c9fb805d06ae41c40f089ff01a2032c06f8005066202140188fa30a71021e0038d21000e4e345cc4005a66e06840028a22810b0e24240408387ca159a006c00d01c501fe1bb84d7118501e64658d6680eb252c2698b0c80df168c588406ba54e2a72025c0c11085002e2f193f30015010e5a18ab0808313dc01b885f007e0584020850b142233cc319804509fe184c0ca8a0f02460afc2ef87b90dfa0d640ed8dd5038207241fa826508e608dc070404182c20c7427b803710be00fc020851f0c26048c04a8f2719c633ac37680b48083058427b8179006e217c01f8da5008614e402081cf21aa184c7b2809d02460ffa021c1611ebe36946d38037007e0bdc1ad835114ba3d941978bf117b22f342f28a4a807f450c1ae803f114a220440c890511ba2324469403f807e04bc021848f091a212441683cf029d00fe6ed83910fea081c0ff85cb0d0221d4595863f22860d744218e5b247219ec34f8cf31502147c5c7804b0572073c17b86570c5e0b942f98ff9007e3c6c785922d030201d2025c35d22860e4434f8ddb0a3e33cc0ff82071086396c91c80971e01010e1c88e0300862c5c2878b20808704bc09b8d2d0722380c0218d370c0a42944fc910710924aa403783e3176a114435b88c080870e4409b8d2d008621244fc40438722380c28f835d1502450c0258b2b008618fc7588b8f0be638bc230922c80970e440b7837280870e4470182bf120500fe04b8d5c80171c941a640098bba49f2001c375033d0006004800100160d1408e80030002002c1a2811d010e022407687a50e2e0282004c00100160d1408e8009121e03b43d2870900f2257c43c40098002002c1a2811d001200040058345023a03b43d287170145002e000800b007e196c1e58000807f18dc000400b905e1e94864800b055222ac00087a5007e1c24042808912be0ccc0fa887d063609542ee891a807f00044af87171156010c01f88608087021c044831b062a0ab4449403f810e022418b400b8f4a432404580890b9e2142004c001011602248cf80ec800703b46d58d9c800303344178001000600241908087010a002c430922f0e4a1b9c0c384f710e5002e001800110ba0be400587ff10ed002e00180010012021c0448db90dca1c546f48866800300241908087010a00040c384f7107d0006375872b0002208c917800880030024190800310ba00040668087010a0224327811f0526042c15186b30e520d2419282f9055e3d640d882ee801300043fb40038016217406680870116031400188b711ee13dc00486e90dca1c4c83c84ef09d613b489188e90a16183c30b864d003212f444781391ba500260058003018a23dc27b80cd1b3e22da001c0c5010e022c04480090f161e2438e876100fe000c02184f709de00fc190860722aa175c489403f90ba1a3400080cf019a00fc4594043819a021c04480ae8007031442e868d00121e2c3768001019e033402188b5000624ec4674043818a217434680090f121d8403f90c90f221e2c38e800b0002033c0668083010e022c27784ff02b6012c0358ae30146010c36a884a80132174346808b0112002403f85d3016601ac425407f810e022c48084f709de13ac475850b00fd02ce045808901a50026045808920f2002405980d38b9e0aa2059c0cd11762404487832109ee0c1c48d40098ec61c7406680870112002442e808b0112174c05940c5801600040458089101e03143af87811026173c40b40c590ba1a34000880d019e021c04584ef101200fe27f804a8017000406680870116002c400880d1b7a00fc3af87fd0f022174000817b1022)))) (q (q (ReplayFast.packedGroup 6 0x33dc67a80e917b900e6039868d0086007c02f8b0f0c7a00e2021c02d00e60be4157864f054601ac6f3805303d61c04848887f0cfe05d46e7402d80e600b412c8077008629d45f0806f18cd010e03a85df00e600b412c800b212e01dc03a863300be2b4c31e8043154500b6039802500e601dc03a802d0bde002c02f803909e218f43468d6112b637dc025908880ef01cc04f805300e501d600f8b0e805b007c0168b0e80e30964632806fa45e4bcc391402d80de09dc016805f023e177c3198b0d15e62c44232886a80df00b4039868d2122009402dc05f1fde00e6319811f15a62ac43e08b10805b01cc005909704ee2bcc039800b0b6e017c05c872d005a279401c922f156100b612c8ad2801700b458b800b0b3a01c4003800501b2007c54e8b0f15a62ac42f3863300de2e6c32590750c79002e0388007000a007c02f82a300d6016c6f289e5153a047c5878ad310f62ac4005822d22ca026c586405b80ee007c06c8075000a008c02d910080ef01c400382a300d6001406c8fa500464e4c03a406b80d62c52038c071003e01dc40f80d902be192c335864b000e0014011810900960aec4434077809e01c403b404f800e4464027914b0ab60f2203bc0070d7e073c734895b0d1a13fc9c981770f7501c6420801f00e219f434085ef184e16fc4ae8e1c80e3001403881fb00ee321416682bd00f619fc32e83bc80f7001c34184ff039d01de00f807100ee08040fd8843093e128433f867b00f619840b1407b8dc20b0a03bc20103f6210c5238d2480e301c416482c1026e0ac4203806d058218843138a0d026608bc06c4071a1a2001401186610cc6045c978401f80e2080c2f690bf07ee450c1cd842f1d62007c0028007026e27f4542849914c6100413386db03ce19840f74073805a2c5a038c02d162e059402f8007000a047c5588ad300d64982016c071005a017c08f8a9d0bc6411a038c071005a18f4032802880e33fbc038805f208d01c65b1802d80ee01cc01685df01da1eb43968c33264601c2039c07700be1c44016800500e6257c32c807f010a11d41c6807a810b27240078cab14e101fe03b805f0e2200b407687a50ee60f9403f8083849e07d48cd8f8a80ff01dc02f871109e201cc00284750bde102432982af032a0a7484e838d043218942278436805b01dc157800500e6257c32c805f11fe00b438884f11fd211d41c68195093a10dc03d829d0432187c312844e80f716f41f0402d92be30b403b80ed0f5a1cb4016407792be01da039c95f00e601de0618b0e80e7257c31880ed0f4a1eb43968073185a29bc3e89381005b4c8c0168c6480e701cc07687ad0e5a4c8c5614073800a017c038871104ee34dc00a40718bbe00b4633406581ca05aa02fc9e5063a2b0a01ac3cb063601ca016c3330406244419981fb050a017c01a85d500ca078c17b8333055e00b45d3816c80cb0ccc101908f05ee01862f993c10b7a3f5a02fc12f2705017601f800480b72574331819c80a74b24002404b8c4a26ac0f340018c7e1e6c48e819b1b2648b43be8791034e28ec301827b000100f62c086c08063167c0744029800e001408e402783ba3eba007c59f0a8e177c16580ed004e470c0528dc311b21eac32f877f0d4245742c29265088e03bc007401f87160182000c001216d003e0008f8c801b16d400f8014800b036400682f9000e1f8c018800d05f20014649886f001e00f4025856d000a00a401881a2809701ec15f9193000e19f434080bd009639ba01ec00510de324c018800d05f2001c01e82bf232619f434080bd1b06012e2e282cf21be0dda01ec00d0096001417c83c10079012e002886f001a0be441685c4801f0014014800d05f20ecc007869e807b21bc64980070b8a02fc0b3807f0079003e4378c93000e0afc00791930b8a02fc2f682cf06ee00f66c18e70806300142c0830a8053003417c800500520afc6ec80d480530014157802900e2324a014c00d05f2001436c886f08fa003e2b985c4801b001402f804f1aa9001600282af266e003432980290a9a00c416c82dd001e429c014800d0ca6001499b803105ba39b48ac4031855e05b45be84990ed900a60068653266e00141578007007a00a4018816d058a016c08884990c5e01dc49a4031806200f2007c62327a248cc0074029805200c617c85c4805301743299337055e05b43e181b7005245d40188034807b00347309337000a20f451182dd267e16546bc878d08aa45e403280d10539003601e85bf001a0be49c8887e801b0abc00682c7055e00f42df933702be1afc002805305c21f0c006805d00620e7c282811900ba16fc99b815f0d7e001c02540538eda003601e85bf02be4cdc5118005007a16fc99b815f0d7e0abc00382e1057e1f0c92181350932126c3c6842b1a7603dc349847108f2024c28d81ef0322003201ed337000a001c01e805301060b6404282bf010d021699b803d000a014c04182d9000e0224042878c811315a4043c2cf0be61a741e14085807a020c15782c7266e001416e843b12d21f6c2b8854081074cdc01e800500a6020c511405385f222744ff87db02224a6a01ec5c30ade1c02009d0ff058d001600282f900a6170c0298013000a0be41578007007a4c0404293e50432001c2e28bb11509021617c80070ca60b5c2e286490a9a45ac2cd403d807a) (ReplayFast.packedGroup 6 0x22c052847d072e0d3a052c08b001a0094956408b81160e4405293c1004a047c0548ad7001a0204591892b13d102a601286330b3e177c56c800d01022be40b989ea814b022c1c8859d278241d43278ab5023e167c559408b8b3a03249c9895d20d501c6811807f00e2022c73e407f80fe408c74180a31f9101fe7e88a0d00fe3a0a051c3c101b102761e880d881170efc06c407f87a60362038c3d701b101ae2d680d88017002c86d404f855e013a018cc7d006100f601f803c801718940054063804a055201fc165007d017e1f7851301d500ee0028082804f02740068007000a009c00b805b009a00e405b8028804f009c00484f700d6000c02f802300fe019c0318071065200ea03fc09d001a001a035c0271c9a0e5c04e402780fe0034003800501164b7403584fb004d00461f380108007000c593405d80060172020c003008100fe001803e8143000c595409f80061ec204ec0031309026e0018ac8812f000c462409580060e1a049c003171d024600188be8117000c636408980061182043c00306ed02160018b668107000c5d0407f800632e203dc003112901de001881880eb000c4904073800627c2038c003141101be0018b2080db000c42c406b80062faa032c0031159018e0018a4480bf000c519405b80062b32028c00315fd01360018b0a8093000c554403980062b7a014c0031575009e0018a1c8047000c59740159ece3f8c2728fe0802321bc06c40038006135400b40038052000c08f80111632257c31b8a9f0bc6003400a89e704ee0c8c1e5817c802b004400180231631004600b80030022257c81080370051004600a83cb0052000c0088aa122ee1e9c013902913d1009e001863100aa003457b40118b0600a2001c0490072179436283e501da1e943b980270006093c0fa919b009a123c3168011009e20549bf88a8809f0bdc5314003800607d4027400380721b1407680110f4a1dcc1f285e50006158a027c7e5009b1b1401c85e5004e0f9407687a50ee60134014804f049e07d42b183750549013e283908120de4e32026cd39007217941f280ed0f4a1dcc01380d703ea466c2af85451c120f940258a8926fe30fa025c2af05ee194c03e862e807301240548d39007216ac02480a901da1e943b98027049e07d48cd804b14b63abc612404b809202a401380390b5603b43d287730105012601385590cb200440288014807303cc8bb87a50ee6009c0088cc7205e466c1ba81f5033e093a013c00d0051004601c80a901da1e943b983e50022012c8cd4011809a177c0248039015203b43d2877307ca0b2c2ac8333050a0bdc0fa939d04123cf46d485630022075c013804f0df6478c07687ab0d42055c0fc8f96809f03b43d287731b520b2c108404d809200e405480ed0f4a1dcc1f2804b23362e32025c1f5066501260318039015203b43d18c0b0ab200a41998285008608241928337066a00ac4228dcd008f1a446fa40438d220ccc17b82af06be4e7418482eb24621c0a01cc039008603cc36280ed0f561a84706811e808700e436280ed0f4a432456d8a4f157900e654a8039152603cc753403da1e600c201cc63701e600a4338865b0f4a1dcc09f858e806b001413f4031826a49ec40e92d908d227147e28e34805b324c1f180d880470d74014400d801a05ac0128135004635840e74023801a05ac09a80250a0a34dc28f92db0d1a11d4186400d801a00b401186c51a6e20b48184023804600b6016867d0bde088a016c505071a4d24701862d0c4a01b4006869b04520192011cd371745003e0298120801b003423a8023039e0d74011800f001a11d41c68505026a1d9c84084a30d260c243128d3b08620662011c00f001a11bc23b8d37270604dc19982f7105a08249ce802b01223c52007c00d08ea0e3428285ef2692067c0e7833303f640aa006c00d0bde28d41f9838d07c5003600680651a6e2d82006c38d02d64274247800d009a0fcc81e9217087100361c68d3707d616dc090400b8c5212ba004c00900160094569400b801a2c3c0058105001100360068ab100161d9c004400d801a18cc54e8ac316260ab4023400d8016002419582cb068a4214007851f026a0034027895d02a206f47db81b91361003e004800b001e0cac16583450d1a2bcc72f92ef067600f2007c00b080a15640cf89c5001b04d40a9849125b1002658b800d12be2c3c5898b170012047407687a50ee60f2c8cd81f500164204014400d962e047c00483cb00d6182458940098012003458b80a9001e03b43d2877307ca008a006cb17001202a407687a50ee60f940068023866607d48cd8cfe801b2c5c00480a90ab2002c4208b1100464e0c28a800c80472c5c004800b162602a407687a50ee60f948cd804912510036329828506663bb41988325201500265878ac3005a2c5c1e591770f4a432438b802316f233fc1158145000e00245f0800d19f500b600581c716262c5c1e591770f46302c3d586a100462c3454e825b0069003617b800c8047257c58b401f800a008a005c073004a007c005807313ca010c01880390c66425c0168ab115a62a74586832b0bce2e4201cc07117b900c6018800b0c3e4274021802d003e017c035803918ca33d41798bdc8073010c02d403180e6010c016801f007219942ce804b023e2b4c5588b1100622a72025cb7718ca)) (q (ReplayFast.packedGroup 6 0x2e27f80110002007400d80810016010407c802c802b008c02180010a3e02b2008c01f0cfe00a40088dfd0949004600f800b801600160028039001a00c2005c003000e127c30f800d0002009c01b852f01020042001d1bd0012007c1c1800d0016489c00183e88017007c0068383007e000c88e802f00160094080803d204e00840098014801700dc00c400380160f6415f881d0002001400880028087001c0008a1e805300a4005401980324ab2020c019061900f600c80c6800730bc001403b803214e201cc019267900de83a8002806b49ac00140338eca000a015c665000500a63318002804f1a3400140258c9e000a011c0190675008600c800f0675007e000801d803e002a00dc00300160004006895c80230064844400f801e000a005c0030016003e000800e80170004008800b0036005c58384c91635002e00192c7001615ac7d9856b00163bd40518e788037000c00d92c1067615f42f9800b1f75006e001857d0036002c0108025003a17ec465845b0db900760108003004a006c00580111f7617d403c801c804315f401080030036002c00880250bf62c0c6bf88cb08b6345c7db40218036002c8578fba803b3f5425584108037006400891da8017000c01280031556014c0018aab055e0c9432782ef05da000c008812102921c040f09071267a4a6c06f80590a4a002a009c01915550046008801900262aaa008c01100330094001401180260cec00880139b1e000a008c0030022455c00b801305860ea400c40138006005c8ab93970025006618181b8802746f47e9401180061a3437140078a0e13fc002c003004a073a001c0010006001485f803f085e27f400f81a0800b000c01f805d000e021c15182ff00321c12001c01300060014009803c800b001c002833b0b8a20f400c80010021004e00d8021003a00340008019002620f42e280351f71006e003800d003500860068001003e001c043883d0b8a30c200ec00d000243cc09a82a1003e0b0a00dc0050675000e00d805b000e026c04880030c66009c412401b800e00e200cc0070075004e00286270d82030407e4011803e3ee2003c007007e000c00080110032004c050854705ee4e34044800d010a009c19981f50b19006600882f7000e00fc00c848f00c20ccc2a9804a8033004417b938d000e013c004808f00ca010403b40118022001c00d80230032184c8de8195001a00fc048801c80331a4400092df000e00fc001881f00ea01943fc807b003204a200ec1c10392001c01f80030a92018c006801d005607ec053804506b2099411382370b9a21143de878506de16743ba90868037001c27f8063007e003412680ab032a00cc971800d0c4a3eac20091bd1df500662a486330ee61ae4244902e80270bc4199401196c2000600c801100060004009806b023d004e01480570026000400c800700cd004e00880010032004c00385c5010e0a8c36d8fa48023006400080130db6000400c80112202378404a8974802304d400c80170022000401b838b057e00840268043013a006a021c81f1e7500de0008e4d068100862b782bf00fd00460148011004100a600080068043006400b800100260bfc19d808322963f4a00dcf3102b2452c73f40118026000400c86db0582004400990b31d3100466ab808d0003006400885830036000405080031c9a0dd401b800d01264f048428027012e28da00dc01b002605fa008c01b002612341938019006e003404980a1007e421401380890c7e000c3198009002248b200dcdcf0cf6123496c8dd91bb600dc00c80130036194485e90ff21a1006e0018633004e0dd4006809301424f048c8877701121e7a00cc0130c9a27ec32680130212006c6e7867b1bb200643268013091a00dc87f80b08033193400981650032006c08440198c9a27ec009c01300320594002401980ba004e32a8019091a004c09b802100520ccc0018019210a123432a8013026e008404b848d003219540098005026e00840068085004618cc84280270f661dec0248a4f00b500a668c82bf00f9008605d8d190e01004e32a8019091a0abc6e78dd90cf6004a008c50f00dd000600085bd2782004428685f31c6500469e085bd0142008c02180290092008402d40018122000c9e08011038e047c0368027048218cc0508345013e0002008c5bd0142000c319811f00a201240238d7106ea1a7c8de8010808f1dd402a81c700e5010e02182f7066a3f5c6bf8d2f008d00be026802f0ece013402f859d0116192c03480df08aa479c2ca8623226101a6017805f0a0e022c40f8ecf009a017c2ce808b0c96408c2c88597051a0874019909903d2078493887992671017e045804d0c96167431485911fda165a017c02f009a022c3b2867f001a167432590751a6a207c8bc829d23cd00be01784530b3a0134045864b20ea0264292402f8b3a0134045864b204641d4017800900be110c282842b1c0e073a02fc3fb0a6d00be2ce804d0116192c83a847d00d2026402f8171005e044c093405f8b3a0134045864b20ea0e4c477404d809a0e4c1ce883c809b01341c88007000a167417f8070809b000c319808b08be0dd408f806b001a0134028804908360294039404d8006047c0358037001a0144026802300be0022052c81f0b3a1cbc8409083029a284a045c08b01920e449e0408b823e) (q (ReplayFast.packedGroup 2 0x2c0a001c007000200540088033001a008c00183d907be0a6c2528b030012123c9cb847b244e005c01e853b010200ec6bf8fe512ee05647464003800e0044015861f093e000c24e40158046004400080150032007c003801b272e129424f83d90069006e00680010a4e02b200cc0230a76010c0564015802a) (ReplayFast.packedGroup 0 0xf000614ac00080050039000e0098001003a005400180010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33903 : (runProg 6 (evenMask 217) (s33903,get4 s33903 0) p33903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h55 h63 h64 h76 h80 h84 h90 h93 h94 h99 h106 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33903 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4071,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z907 90),Z4930,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5513 u93 93) u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2899 u55 55) u64 64),(R Z6560 u28 28),(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4248,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u120 120),(R Z5672 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3207 126),(R Z6845 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4635 u109 109) u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1448,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1448,Z1448⟩,⟨(R u126 Z2388 126),(R (R Z5833 u109 109) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,(R Z6998 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z669,(R (R Z4817 u76 76) u93 93),Z669,Z669⟩,⟨Z1739,Z5298,Z1739,Z1739⟩,⟨Z2629,(R Z6196 u28 28),Z2629,Z2629⟩,⟨Z3801,(R Z7591 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4130 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R Z4967 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1956,(R Z5536 u93 93),Z1956,Z1956⟩,⟨(R u121 Z2957 121),(R (R Z6652 u55 55) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z291,(R (R Z4390 u93 93) u109 109),Z291,Z291⟩,⟨(R Z1229 u84 84),(R (R Z5067 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5705 u120 120),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3335,Z6876,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),(R Z4724 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1516 62),(R (R Z5176 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2449 u109 109),(R Z5950 u55 55),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3613,Z7179,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4846 u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1771,(R Z5429 u93 93),Z1771,Z1771⟩,⟨Z2668,Z6272,Z2668,Z2668⟩,⟨Z3854,(R Z7688 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z4987 u117 117),Z1076,Z1076⟩,⟨Z1976,(R Z5579 u93 93),Z1976,Z1976⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6726,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4478,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5104 u20 20) u84 84) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5741,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3386,Z6899,Z3386,Z3386⟩⟩,⟨⟨Z515,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),Z515,Z515⟩,⟨(R Z1604 u127 127),(R Z5229 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2500 80),Z6024,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3651,(R Z7275 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u44 Z1827 44),Z5452,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2716 u84 84),(R Z6412 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3880,(R Z7743 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4195,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,(R Z5021 u109 109),Z1115,Z1115⟩,⟨Z2041,(R Z5622 u120 120),Z2041,Z2041⟩,⟨Z3106,Z6795,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z333 71),(R Z4590 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1377,(R (R Z5127 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2299,(R Z5804 u120 120),Z2299,Z2299⟩,⟨Z3446,Z6957,Z3446,Z3446⟩⟩,⟨⟨Z609,(R (R Z4776 u76 76) u109 109),Z609,Z609⟩,⟨Z1659,Z5262,Z1659,Z1659⟩,⟨Z2584,(R Z6100 u55 55),Z2584,Z2584⟩,⟨Z3739,(R Z7360 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4909 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5485 u109 109) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u62 Z2786 62),Z6488,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨(R Z4004 u76 76),Z7785,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4087,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),Z4935,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1926,(R (R Z5517 u93 93) u117 117),Z1926,Z1926⟩,⟨(R u57 Z2936 57),Z6580,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4334,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5047 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z5678,Z2083,Z2083⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6849 u99 99),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4660 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1458,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1458,Z1458⟩,⟨(R u126 Z2394 126),(R Z5854 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3528,(R Z7026 u55 55),Z3528,Z3528⟩⟩,⟨⟨(R Z678 u16 16),(R (R (R Z4823 u76 76) u93 93) u120 120),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1744,(R Z5304 u120 120),Z1744,Z1744⟩,⟨Z2640,Z6216,Z2640,Z2640⟩,⟨Z3808,(R (R Z7596 u28 28) u55 55),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R Z4972 u93 93),Z1027,Z1027⟩,⟨Z1961,(R Z5552 u93 93),Z1961,Z1961⟩,⟨(R u121 Z2961 121),Z6680,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,(R (R Z4408 u93 93) u117 117),Z296,Z296⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5071 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2194 44),(R Z5721 u117 117),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3353,Z6885,Z3353,Z3353⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4737 u76 76) u93 93),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u63 Z1557 63),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5968,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3617,(R Z7217 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4852 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1789,(R Z5435 u109 109),Z1789,Z1789⟩,⟨Z2674,(R Z6292 u55 55),Z2674,Z2674⟩,⟨Z3861,Z7702,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4170 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1081,Z4993,Z1081,Z1081⟩,⟨(R u7 Z1986 7),Z5591,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6743,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4488,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u44 Z2249 44),(R Z5748 u117 117),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3413,Z6905,Z3413,Z3413⟩⟩,⟨⟨Z538,(R (R (R Z4759 u20 20) u76 76) u84 84),Z538,Z538⟩,⟨(R (R Z1628 u28 28) u64 64),Z5235,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2512 57),Z6036,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3671,(R Z7292 u55 55),Z3671,Z3671⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4886 u76 76) u120 120),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1831,Z5459,Z1831,Z1831⟩,⟨Z2738,Z6428,Z2738,Z2738⟩,⟨Z3884,(R (R Z7752 u28 28) u99 99),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4203,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5026 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2048,(R Z5630 u109 109),Z2048,Z2048⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6811 u99 99),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z4595,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1387,(R (R Z5132 u20 20) u84 84),Z1387,Z1387⟩,⟨(R Z2318 u61 61),(R (R Z5811 u117 117) u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3454,Z6974,Z3454,Z3454⟩⟩,⟨⟨Z620,(R Z4782 u76 76),Z620,Z620⟩,⟨(R u65 Z1692 65),(R Z5277 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6128,Z2596,Z2596⟩,⟨Z3755,Z7371,Z3755,Z3755⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4915 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5490 u117 117),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 Z2792 62),Z6500,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R (R Z4020 u76 76) u109 109),(R Z7798 u99 99),(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4099,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z941 u20 20),Z4957,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1936,(R Z5523 u93 93),Z1936,Z1936⟩,⟨(R u57 Z2941 57),(R Z6600 u55 55),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4356 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z5054 u120 120),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5691,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3306 126),Z6858,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4680 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u61 61),(R (R (R Z5167 u20 20) u84 84) u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2407 63),(R Z5860 u120 120),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3572,(R Z7097 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z687,(R (R Z4834 u76 76) u117 117),Z687,Z687⟩,⟨(R u106 Z1752 106),(R Z5310 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2660 u99 99),Z6244,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3827,(R Z7632 u55 55),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4140 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z4976 u93 93) u120 120),Z1046,Z1046⟩,⟨Z1966,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6708 u55 55),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4434,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2206,(R Z5730 u109 109),Z2206,Z2206⟩,⟨Z3372,Z6890,Z3372,Z3372⟩⟩,⟨⟨(R u90 Z483 90),(R Z4742 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1568 63),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u44 Z2459 44),Z5988,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3632,(R Z7252 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z742 71),(R Z4869 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,Z5441,Z1819,Z1819⟩,⟨Z2683,Z6368,Z2683,Z2683⟩,⟨Z3868,(R Z7732 u55 55),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R Z4998 u117 117),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z5600 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3058 121),(R Z6757 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4524 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R (R Z5116 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2259 44),(R (R Z5792 u109 109) u117 117),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3422,Z6911,Z3422,Z3422⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u80 Z1638 80),Z5245,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2542 121),Z6056,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,Z7334,Z3691,Z3691⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4891 u76 76) u120 120),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u44 Z1835 44),Z5474,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2744 u61 61),Z6452,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨(R Z3974 u76 76),(R Z7761 u28 28),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z156,Z4220,Z156,Z156⟩,⟨(R u7 Z1132 7),(R Z5031 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z5641,Z2058,Z2058⟩,⟨(R u62 Z3192 62),(R Z6832 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4611 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R (R Z5136 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2348,(R (R Z5820 u109 109) u120 120),Z2348,Z2348⟩,⟨Z3498,Z6980,Z3498,Z3498⟩⟩,⟨⟨(R Z646 u93 93),(R Z4802 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5282 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,Z6148,Z2605,Z2605⟩,⟨Z3775,Z7513,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4919 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z5497,Z1885,Z1885⟩,⟨(R (R Z2821 u117 117) u120 120),Z6524,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R (R Z4036 u76 76) u117 117),(R (R Z7822 u55 55) u99 99),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,Z4961,Z958,Z958⟩,⟨Z1948,(R (R Z5528 u93 93) u117 117),Z1948,Z1948⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6628 u55 55),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z268,(R Z4376 u93 93),Z268,Z268⟩,⟨(R Z1207 u20 20),(R (R Z5062 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u106 Z2171 106),(R Z5699 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3319,(R Z6864 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R Z4696 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1504 62),(R (R Z5172 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2423,Z5878,Z2423,Z2423⟩,⟨Z3594,(R Z7155 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R Z703 u94 94),(R Z4842 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u106 Z1756 106),(R Z5422 u93 93),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2664 u99 99),(R Z6256 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3832,(R Z7647 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4148 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),Z4982,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1972,(R (R Z5569 u93 93) u120 120),Z1972,Z1972⟩,⟨(R u57 Z3020 57),Z6717,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4447,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u90 Z1316 90),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5736,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3380,(R Z6894 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z493,(R (R Z4747 u76 76) u117 117),Z493,Z493⟩,⟨(R Z1600 u93 93),(R Z5224 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2488,(R Z6004 u99 99),Z2488,Z2488⟩,⟨Z3644,Z7259,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4873 u76 76) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1823 44),Z5447,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2706,(R Z6400 u55 55),Z2706,Z2706⟩,⟨Z3876,(R Z7739 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4181 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z5007,Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5617 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z6769 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4542 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1373,(R (R Z5122 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z5798 u117 117),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3428,(R Z6925 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4770 u76 76) u93 93),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u80 Z1649 80),(R Z5254 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2560,Z6080,Z2560,Z2560⟩,⟨Z3729,(R Z7343 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4904 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1856,Z5479,Z1856,Z1856⟩,⟨(R u62 Z2777 62),(R Z6468 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z3982 u76 76),(R Z7769 u99 99),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4239 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1143 7),Z5036,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,(R Z5655 u109 109),Z2071,Z2071⟩,⟨(R u126 Z3197 126),(R Z6839 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4624 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u90 Z1424 90),(R (R Z5143 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2362 62),(R Z5826 u109 109),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3505,(R Z6992 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z652,(R (R Z4809 u76 76) u117 117),Z652,Z652⟩,⟨(R Z1734 u42 42),(R (R Z5289 u109 109) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2611 u122 122),Z6172,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3782,(R Z7578 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R Z887 u20 20),Z4925,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1898,(R Z5504 u117 117),Z1898,Z1898⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6548 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4052 u20 20) u84 84),(R Z7841 u55 55),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4076,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z908 90),Z4931,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5514 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2900 u55 55) u64 64),(R (R Z6568 u28 28) u55 55),(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨Z194,(R Z4315 u93 93),Z194,Z194⟩,⟨(R u71 Z1165 71),Z5042,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),Z5673,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6846 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4636 u109 109) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1449,(R (R Z5158 u20 20) u84 84),Z1449,Z1449⟩,⟨(R u126 Z2390 126),(R (R Z5835 u109 109) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3522,(R Z6999 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z670,(R (R (R Z4818 u76 76) u93 93) u109 109),Z670,Z670⟩,⟨(R u106 Z1740 106),(R Z5299 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2633,Z6200,Z2633,Z2633⟩,⟨Z3803,(R Z7592 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4131 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R Z4968 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,(R Z5537 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2958 121),Z6656,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z293,(R (R Z4391 u93 93) u109 109),Z293,Z293⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5068 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z5717 u109 109),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3341,(R Z6882 u55 55),Z3341,Z3341⟩⟩,⟨⟨Z440,(R (R (R Z4733 u20 20) u76 76) u84 84),Z440,Z440⟩,⟨(R u62 Z1520 62),(R (R Z5178 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5956,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3614,Z7203,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z722 7),(R Z4847 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,Z5431,Z1773,Z1773⟩,⟨Z2669,Z6276,Z2669,Z2669⟩,⟨Z3858,(R Z7692 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4162 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z4988 u120 120),Z1077,Z1077⟩,⟨Z1977,(R (R Z5582 u93 93) u117 117),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6730 u55 55),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4480,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2241 u99 99),(R Z5744 u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3388,(R Z6900 u55 55),Z3388,Z3388⟩⟩,⟨⟨Z518,(R (R (R Z4755 u20 20) u76 76) u84 84),Z518,Z518⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5230 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2501 u108 108),(R Z6028 u55 55),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3661,(R Z7276 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4881 u76 76) u109 109),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1828,(R Z5456 u109 109),Z1828,Z1828⟩,⟨(R (R Z2717 u84 84) u120 120),Z6416,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3881,(R Z7746 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4196,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,Z5022,Z1118,Z1118⟩,⟨Z2042,Z5623,Z2042,Z2042⟩,⟨Z3115,(R Z6799 u99 99),Z3115,Z3115⟩⟩,⟨⟨Z334,(R Z4591 u109 109),Z334,Z334⟩,⟨Z1379,(R (R Z5129 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2306,Z5805,Z2306,Z2306⟩,⟨Z3447,(R Z6961 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z612,(R Z4777 u76 76),Z612,Z612⟩,⟨(R u1 Z1663 1),(R Z5264 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2586,Z6104,Z2586,Z2586⟩,⟨Z3741,Z7364,Z3741,Z3741⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4910 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5486 u109 109),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u62 Z2787 62),(R Z6492 u55 55),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨(R Z4006 u76 76),Z7794,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4088,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z4952 u93 93),Z917,Z917⟩,⟨Z1928,(R (R Z5518 u93 93) u120 120),Z1928,Z1928⟩,⟨(R u57 Z2937 57),Z6584,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4339 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5048 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),(R Z5680 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6854,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4663 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R (R Z5163 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,⟨Z3531,(R Z7035 u55 55),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4824 u76 76) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u106 Z1746 106),Z5305,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2643,Z6224,Z2643,Z2643⟩,⟨Z3809,(R Z7613 u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z4973 u93 93),Z1032,Z1032⟩,⟨Z1962,(R Z5557 u93 93),Z1962,Z1962⟩,⟨(R u121 Z2962 121),Z6684,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,(R (R Z4411 u93 93) u120 120),Z297,Z297⟩,⟨Z1235,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1235,Z1235⟩,⟨(R u44 Z2196 44),(R Z5727 u109 109),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3355,Z6887,Z3355,Z3355⟩⟩,⟨⟨(R u90 Z472 90),(R Z4738 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u63 Z1560 63),(R (R Z5185 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2454,Z5976,Z2454,Z2454⟩,⟨Z3618,Z7227,Z3618,Z3618⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4853 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1790,Z5436,Z1790,Z1790⟩,⟨Z2677,Z6352,Z2677,Z2677⟩,⟨Z3862,(R Z7705 u99 99),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4171 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z4994 u109 109),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5592,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6745,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4500 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),Z1341,Z1341⟩,⟨(R u44 Z2250 44),(R Z5750 u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3415,Z6906,Z3415,Z3415⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5238,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2518 57),Z6040,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,Z7320,Z3675,Z3675⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4887 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u44 Z1832 44),(R Z5460 u117 117),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2740 u55 55) u61 61),Z6432,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3885,(R (R (R Z7753 u28 28) u55 55) u99 99),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4208,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),Z5027,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,(R Z5634 u117 117),Z2052,Z2052⟩,⟨(R (R Z3121 u108 108) u122 122),Z6818,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4607 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,(R (R Z5133 u20 20) u84 84),Z1388,Z1388⟩,⟨(R Z2319 u61 61),(R Z5814 u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3456,(R Z6975 u99 99),Z3456,Z3456⟩⟩,⟨⟨Z621,(R (R Z4799 u76 76) u93 93),Z621,Z621⟩,⟨(R u65 Z1694 65),Z5278,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,(R Z6132 u28 28),Z2598,Z2598⟩,⟨Z3756,(R Z7491 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4916 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1870 u108 108),Z5492,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2815 126),(R Z6508 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4022 u76 76),(R Z7800 u99 99),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4107 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R Z4958 u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1937,(R (R Z5524 u93 93) u109 109),Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z6604 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4359 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1197,Z1197⟩,⟨(R u121 Z2123 121),Z5693,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6860,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4683 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u61 61),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2413 63),(R Z5866 u120 120),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3575,(R Z7128 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z689 80),(R Z4838 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u106 Z1753 106),(R Z5418 u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2661,Z6245,Z2661,Z2661⟩,⟨Z3828,Z7634,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4142 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1047,(R Z4977 u93 93),Z1047,Z1047⟩,⟨Z1968,(R (R (R Z5563 u93 93) u109 109) u120 120),Z1968,Z1968⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6712 u55 55),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4435,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5096 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2207,Z5732,Z2207,Z2207⟩,⟨Z3373,(R Z6891 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4743 u76 76) u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1574,(R Z5208 u93 93),Z1574,Z1574⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5992 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3633,(R Z7255 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z745 71),(R Z4870 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1820 44),Z5443,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2694,Z6380,Z2694,Z2694⟩,⟨Z3873,(R (R Z7734 u28 28) u99 99),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1100,(R Z4999 u120 120),Z1100,Z1100⟩,⟨(R u71 Z2012 71),Z5601,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),Z6759,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4528,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1369,Z1369⟩,⟨(R u44 Z2260 44),(R (R Z5793 u109 109) u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3424,Z6920,Z3424,Z3424⟩⟩,⟨⟨Z545,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z545,Z545⟩,⟨Z1639,Z5247,Z1639,Z1639⟩,⟨(R u121 Z2547 121),Z6060,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z7337,Z3696,Z3696⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4894 u76 76) u117 117),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u44 Z1836 44),Z5475,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2745 u55 55) u61 61),(R Z6456 u28 28),(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,⟨(R Z3976 u76 76),(R (R Z7762 u28 28) u55 55),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4223 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z5032 u109 109) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,(R Z5643 u117 117),Z2061,Z2061⟩,⟨(R u62 Z3193 62),Z6834,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4614,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1392,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1392,Z1392⟩,⟨(R u62 Z2351 62),(R Z5821 u109 109),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3500,(R Z6981 u55 55),Z3500,Z3500⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4804 u76 76),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1706 u99 99),Z5283,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2607 u122 122),Z6152,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3776,Z7520,Z3776,Z3776⟩⟩,⟨⟨Z859,Z4922,Z859,Z859⟩,⟨Z1888,(R Z5499 u117 117),Z1888,Z1888⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6532 u55 55),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4038 u76 76) u120 120),(R Z7824 u99 99),(R (R Z4038 u76 76) u120 120),(R (R Z4038 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4121 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R Z4963 u120 120),Z961,Z961⟩,⟨Z1950,(R (R Z5529 u93 93) u120 120),Z1950,Z1950⟩,⟨(R u121 Z2954 121),(R Z6632 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,(R Z4379 u93 93),Z269,Z269⟩,⟨(R Z1208 u20 20),(R (R Z5064 u20 20) u84 84),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u106 Z2180 106),Z5700,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3322,(R Z6866 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4711 u117 117) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1509 62),(R (R Z5173 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2432,Z5890,Z2432,Z2432⟩,⟨Z3595,(R Z7171 u55 55),Z3595,Z3595⟩⟩,⟨⟨Z705,(R Z4843 u76 76),Z705,Z705⟩,⟨Z1757,(R (R Z5423 u93 93) u109 109),Z1757,Z1757⟩,⟨(R Z2665 u99 99),Z6260,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3833,(R Z7650 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4154 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4983 u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1973,(R Z5570 u93 93),Z1973,Z1973⟩,⟨(R u57 Z3021 57),Z6719,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4455 u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u90 Z1317 90),(R (R Z5100 u20 20) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5738,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩,⟨⟨Z500,(R (R Z4748 u76 76) u120 120),Z500,Z500⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5226 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u80 Z2489 80),Z6008,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3645,Z7262,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z751 71),(R Z4874 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1824,Z5448,Z1824,Z1824⟩,⟨(R Z2713 u120 120),Z6404,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3877,(R (R Z7740 u28 28) u55 55),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4182 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5008 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5618,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6772 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4543 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1374,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1374,Z1374⟩,⟨(R u44 (R Z2266 u42 42) 44),(R Z5799 u120 120),(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨Z3430,Z6926,Z3430,Z3430⟩⟩,⟨⟨(R u44 Z561 44),(R Z4771 u76 76),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u80 Z1651 80),(R Z5255 u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2576,Z6084,Z2576,Z2576⟩,⟨Z3733,(R Z7356 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4906 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1857,(R Z5481 u109 109),Z1857,Z1857⟩,⟨(R u62 Z2780 62),Z6472,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R Z3984 u76 76),(R Z7779 u99 99),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4240 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z5037,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,Z5656,Z2074,Z2074⟩,⟨(R u126 Z3198 126),(R Z6840 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4625 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1427,Z1427⟩,⟨(R u62 Z2364 62),(R (R Z5829 u109 109) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3506,(R Z6993 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z657,(R (R Z4810 u76 76) u120 120),Z657,Z657⟩,⟨Z1735,Z5292,Z1735,Z1735⟩,⟨(R Z2612 u122 122),Z6184,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3784,(R Z7588 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u90 Z895 90),Z4926,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1919 u109 109),(R Z5506 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6549 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4056,(R Z7842 u55 55),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4080,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,Z4932,Z909,Z909⟩,⟨Z1924,(R Z5515 u93 93),Z1924,Z1924⟩,⟨(R Z2904 u64 64),Z6572,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4319,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5043 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u120 120),Z5674,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 Z3230 63),(R (R Z6847 u28 28) u55 55),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z387,(R Z4644 u109 109),Z387,Z387⟩,⟨Z1450,(R (R Z5159 u20 20) u84 84),Z1450,Z1450⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z5843 u117 117),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3524,Z7003,Z3524,Z3524⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4819 u76 76) u93 93),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1741,(R Z5300 u120 120),Z1741,Z1741⟩,⟨(R Z2634 u55 55),(R Z6208 u99 99),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3805,(R Z7594 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4132 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z4970 u93 93),Z969,Z969⟩,⟨Z1959,(R (R Z5538 u93 93) u117 117),Z1959,Z1959⟩,⟨(R u121 Z2959 121),Z6664,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z294,(R (R Z4392 u93 93) u109 109),Z294,Z294⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z5718,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨Z3351,(R Z6883 u55 55),Z3351,Z3351⟩⟩,⟨⟨(R Z461 u26 26),(R Z4734 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1553,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1553,Z1553⟩,⟨(R (R Z2451 u109 109) u127 127),Z5960,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3615,Z7204,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z723 7),(R Z4850 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,Z5432,Z1787,Z1787⟩,⟨Z2671,Z6281,Z2671,Z2671⟩,⟨Z3859,(R Z7695 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4166 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1078,Z4989,Z1078,Z1078⟩,⟨(R u7 Z1981 7),(R (R Z5584 u93 93) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z6738 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4484 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5108 u20 20) u84 84) u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u44 Z2247 44),Z5745,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3390,Z6901,Z3390,Z3390⟩⟩,⟨⟨Z519,(R (R (R Z4756 u20 20) u76 76) u84 84),Z519,Z519⟩,⟨Z1606,(R (R Z5231 u93 93) u117 117),Z1606,Z1606⟩,⟨Z2507,Z6029,Z2507,Z2507⟩,⟨Z3663,(R (R Z7277 u55 55) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u80 Z799 80),(R Z4883 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u44 Z1829 44),Z5457,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6420,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3882,(R (R Z7749 u28 28) u99 99),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4197 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),Z5023,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,(R Z5626 u109 109),Z2044,Z2044⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6805 u55 55),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4592 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1381,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1381,Z1381⟩,⟨Z2310,(R Z5807 u117 117),Z2310,Z2310⟩,⟨Z3451,(R Z6972 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z615,(R Z4778 u76 76),Z615,Z615⟩,⟨(R u1 Z1666 1),(R Z5265 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,Z6120,Z2589,Z2589⟩,⟨Z3752,Z7367,Z3752,Z3752⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1867 u99 99),Z5488,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u62 Z2789 62),(R Z6493 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R Z4014 u76 76),(R Z7795 u55 55),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4091 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),Z4954,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1929,(R Z5519 u93 93),Z1929,Z1929⟩,⟨(R u57 Z2939 57),Z6592,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4340 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5049,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5685 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3302 126),(R Z6855 u55 55),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4668,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1464,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1464,Z1464⟩,⟨Z2402,(R (R Z5857 u117 117) u120 120),Z2402,Z2402⟩,⟨Z3545,(R Z7043 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z680 80),(R Z4831 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u106 Z1749 106),(R (R Z5307 u117 117) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2646,(R Z6232 u55 55),Z2646,Z2646⟩,⟨Z3823,(R Z7615 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4138 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R Z4974 u93 93),Z1038,Z1038⟩,⟨Z1963,(R (R Z5560 u93 93) u109 109),Z1963,Z1963⟩,⟨(R u121 Z2963 121),(R Z6688 u55 55),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,(R Z4416 u93 93),Z298,Z298⟩,⟨(R u57 Z1248 57),(R (R Z5089 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2198 44),(R (R Z5728 u109 109) u117 117),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3357,Z6888,Z3357,Z3357⟩⟩,⟨⟨(R u106 Z473 106),(R Z4739 u76 76),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1564,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1564,Z1564⟩,⟨(R u44 Z2455 44),Z5980,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3619,(R Z7248 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4855 u76 76) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1791,Z5437,Z1791,Z1791⟩,⟨Z2678,Z6356,Z2678,Z2678⟩,⟨Z3864,(R Z7713 u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4172 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1086,Z4995,Z1086,Z1086⟩,⟨(R u7 Z1992 7),(R Z5594 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R Z6754 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4504 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1358,Z1358⟩,⟨(R u44 Z2251 44),(R Z5789 u109 109),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3417,(R Z6907 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5240,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z6048,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,(R Z7322 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4889 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u44 Z1833 44),Z5462,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2741 u55 55) u61 61),Z6440,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3886,(R Z7754 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4212,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5029 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2055,Z5636,Z2055,Z2055⟩,⟨(R (R Z3123 u108 108) u122 122),Z6824,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4608 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1389,Z1389⟩,⟨(R Z2320 u61 61),(R Z5817 u109 109),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3458,Z6976,Z3458,Z3458⟩⟩,⟨⟨Z623,(R Z4800 u76 76),Z623,Z623⟩,⟨(R u65 Z1695 65),Z5279,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2599,Z6136,Z2599,Z2599⟩,⟨Z3759,Z7503,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6512,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4026 u76 76),(R Z7801 u99 99),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4108 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z4959,Z943,Z943⟩,⟨Z1939,(R Z5525 u93 93),Z1939,Z1939⟩,⟨(R u57 Z2946 57),Z6612,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,Z4364,Z247,Z247⟩,⟨(R Z1203 u20 20),(R (R Z5060 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2125 121),(R Z5695 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,Z6861,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),(R Z4684 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u61 61),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2415 63),(R (R Z5869 u117 117) u120 120),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3589,(R Z7132 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z691 80),(R Z4840 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1754,(R Z5419 u93 93),Z1754,Z1754⟩,⟨(R Z2662 u99 99),Z6248,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3829,Z7641,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4144 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,Z4979,Z1049,Z1049⟩,⟨Z1969,(R Z5566 u93 93),Z1969,Z1969⟩,⟨Z3018,Z6713,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z308 7),(R Z4439 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1276 121),(R (R Z5097 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2228,(R Z5734 u117 117),Z2228,Z2228⟩,⟨Z3375,Z6892,Z3375,Z3375⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R Z4744 u76 76),(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨Z1584,Z5209,Z1584,Z1584⟩,⟨Z2482,Z5996,Z2482,Z2482⟩,⟨Z3641,(R (R Z7256 u28 28) u55 55),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z746 71),(R Z4871 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1821,Z5445,Z1821,Z1821⟩,⟨Z2695,Z6384,Z2695,Z2695⟩,⟨Z3874,(R Z7736 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,Z5003,Z1101,Z1101⟩,⟨(R u71 Z2013 71),Z5602,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3060 121),Z6761,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4530,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1370,(R (R Z5120 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u44 Z2261 44),(R Z5794 u109 109),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3425,(R Z6922 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z548,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z548,Z548⟩,⟨(R u80 Z1640 80),Z5249,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2548 121),Z6068,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3725,Z7338,Z3725,Z3725⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4895 u76 76) u120 120),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1837,(R Z5477 u117 117),Z1837,Z1837⟩,⟨Z2772,Z6460,Z2772,Z2772⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z7767 u28 28) u55 55),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z163,(R Z4224 u109 109),Z163,Z163⟩,⟨(R u7 Z1137 7),(R (R Z5033 u109 109) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2067,(R Z5650 u120 120),Z2067,Z2067⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6836,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4621 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R (R Z5141 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u62 Z2356 62),(R Z5823 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3501,Z6983,Z3501,Z3501⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4805 u76 76) u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1712,(R Z5285 u109 109),Z1712,Z1712⟩,⟨(R Z2608 u122 122),Z6160,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3778,(R Z7566 u55 55),Z3778,Z3778⟩⟩,⟨⟨Z864,(R Z4923 u93 93),Z864,Z864⟩,⟨Z1893,(R Z5500 u120 120),Z1893,Z1893⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6536 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4042 u76 76),(R Z7825 u99 99),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4122 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),Z4964,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1951,(R Z5530 u93 93),Z1951,Z1951⟩,⟨(R u121 Z2955 121),(R Z6636 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,(R Z4380 u93 93),Z270,Z270⟩,⟨Z1210,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1210,Z1210⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R Z5702 u117 117) u120 120),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨Z3326,(R Z6867 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4712 u117 117) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1510 62),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2434,(R Z5926 u99 99),Z2434,Z2434⟩,⟨Z3596,Z7176,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z716 7),(R Z4844 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1758 106),(R Z5426 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2666,Z6264,Z2666,Z2666⟩,⟨Z3835,Z7654,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4156 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4984,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1974,(R Z5575 u93 93),Z1974,Z1974⟩,⟨(R u57 Z3022 57),Z6720,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4459 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 Z1322 90),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2238 u108 108),(R Z5739 u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩,⟨⟨Z503,(R (R (R Z4751 u20 20) u76 76) u84 84),Z503,Z503⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5227 u93 93) u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u80 Z2490 80),Z6012,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3647,(R Z7265 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4876 u76 76) u109 109),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1825,(R Z5450 u117 117),Z1825,Z1825⟩,⟨(R (R Z2714 u84 84) u120 120),Z6408,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3878,(R (R Z7741 u28 28) u99 99),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4183 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,(R Z5009 u120 120),Z1112,Z1112⟩,⟨(R Z2024 u99 99),Z5619,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3102,Z6773,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z331 71),Z4548,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1375,Z1375⟩,⟨(R u44 Z2267 44),Z5800,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3441,(R Z6931 u55 55),Z3441,Z3441⟩⟩,⟨⟨Z599,(R Z4773 u76 76),Z599,Z599⟩,⟨(R u80 Z1652 80),(R Z5260 u109 109),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2581,Z6089,Z2581,Z2581⟩,⟨Z3735,(R Z7357 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1860,(R Z5482 u109 109),Z1860,Z1860⟩,⟨(R u62 Z2781 62),Z6476,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z3990 u76 76),(R Z7780 u99 99),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4243 u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),(R Z5038 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u120 120),(R Z5659 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3201 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4627 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1433 90),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2368 62),(R Z5830 u109 109),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3517,(R Z6995 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z659,(R (R Z4813 u76 76) u93 93),Z659,Z659⟩,⟨(R Z1736 u42 42),(R Z5294 u117 117),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2613,Z6188,Z2613,Z2613⟩,⟨Z3787,(R Z7589 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z897,Z4928,Z897,Z897⟩,⟨(R Z1920 u117 117),(R Z5509 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6552 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4063,(R Z7848 u55 55),Z4063,Z4063⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4086,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z910 90),(R Z4933 u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1925,(R Z5516 u93 93),Z1925,Z1925⟩,⟨(R u57 Z2935 57),(R Z6576 u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4328,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5045,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u120 120),(R Z5677 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6848,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4659 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1455,(R (R Z5160 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z5850 u120 120),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3527,Z7024,Z3527,Z3527⟩⟩,⟨⟨(R Z676 u16 16),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u106 Z1743 106),Z5301,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2635 u55 55),Z6212,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3806,(R Z7595 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4134 u20 20) u84 84) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z4971 u93 93) u109 109),Z1023,Z1023⟩,⟨Z1960,(R (R Z5551 u93 93) u109 109),Z1960,Z1960⟩,⟨(R u121 Z2960 121),(R Z6672 u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z295,(R (R Z4407 u93 93) u117 117),Z295,Z295⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2189,Z5719,Z2189,Z2189⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩,⟨⟨(R Z462 u42 42),(R Z4736 u76 76),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1554,(R (R Z5181 u20 20) u84 84),Z1554,Z1554⟩,⟨(R Z2452 u127 127),Z5964,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3616,(R Z7208 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4851 u76 76) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,Z5434,Z1788,Z1788⟩,⟨Z2672,Z6284,Z2672,Z2672⟩,⟨Z3860,Z7699,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4168 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z4991,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5587,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R Z6741 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4486,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u44 Z2248 44),(R (R Z5747 u117 117) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3412,Z6903,Z3412,Z3412⟩⟩,⟨⟨Z535,(R (R (R Z4757 u20 20) u76 76) u84 84),Z535,Z535⟩,⟨Z1608,(R Z5233 u93 93),Z1608,Z1608⟩,⟨(R u57 Z2509 57),Z6032,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,(R Z7291 u55 55),Z3670,Z3670⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4885 u76 76) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1830,Z5458,Z1830,Z1830⟩,⟨Z2729,(R Z6424 u99 99),Z2729,Z2729⟩,⟨Z3883,(R (R Z7751 u28 28) u99 99),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4199 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5025 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2047,(R (R Z5629 u109 109) u120 120),Z2047,Z2047⟩,⟨(R Z3119 u122 122),(R Z6808 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z4594,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R (R Z5131 u20 20) u84 84),Z1384,Z1384⟩,⟨(R Z2316 u61 61),Z5809,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3452,Z6973,Z3452,Z3452⟩⟩,⟨⟨Z618,(R (R Z4781 u76 76) u120 120),Z618,Z618⟩,⟨(R u1 Z1672 1),Z5266,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2590,Z6124,Z2590,Z2590⟩,⟨Z3754,Z7368,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4914 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5489,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 Z2790 62),(R Z6496 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z4016 u76 76),(R Z7796 u55 55),(R Z4016 u76 76),(R Z4016 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4095,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z4955,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R Z5521 u93 93),Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6596,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4343,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5052 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5687,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3303 126),(R Z6856 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4679 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1469 u61 61),(R (R (R Z5166 u20 20) u84 84) u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2404 63),(R Z5858 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3550,Z7062,Z3550,Z3550⟩⟩,⟨⟨Z683,(R Z4832 u76 76),Z683,Z683⟩,⟨Z1750,(R Z5308 u117 117),Z1750,Z1750⟩,⟨Z2657,Z6240,Z2657,Z2657⟩,⟨Z3826,(R Z7622 u55 55),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4139 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R (R Z4975 u93 93) u117 117),Z1044,Z1044⟩,⟨Z1965,(R (R Z5561 u93 93) u109 109),Z1965,Z1965⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6705 u55 55),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z4427,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5090 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2200,(R (R Z5729 u109 109) u120 120),Z2200,Z2200⟩,⟨Z3359,Z6889,Z3359,Z3359⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4740 u76 76),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u63 Z1566 63),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2456,Z5984,Z2456,Z2456⟩,⟨Z3620,(R (R Z7250 u28 28) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4868 u76 76) u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1818,Z5438,Z1818,Z1818⟩,⟨Z2680,Z6360,Z2680,Z2680⟩,⟨Z3866,(R Z7715 u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1087,Z4996,Z1087,Z1087⟩,⟨(R u7 Z1995 7),Z5596,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z6756,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4523 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R (R Z5115 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2252 44),(R Z5790 u109 109),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3420,(R Z6910 u99 99),Z3420,Z3420⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1637,Z5241,Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z6052,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,(R Z7333 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4890 u76 76) u117 117),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1834,(R Z5473 u109 109),Z1834,Z1834⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z6448 u55 55),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z7757 u28 28),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4218,Z141,Z141⟩,⟨Z1129,(R Z5030 u109 109),Z1129,Z1129⟩,⟨Z2057,(R Z5639 u117 117),Z2057,Z2057⟩,⟨(R u62 Z3191 62),Z6831,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4610 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1390,Z1390⟩,⟨(R Z2321 u61 61),(R (R Z5819 u109 109) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3489,Z6979,Z3489,Z3489⟩⟩,⟨⟨Z625,(R Z4801 u76 76),Z625,Z625⟩,⟨(R u65 Z1703 65),(R Z5281 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,(R Z6144 u99 99),Z2602,Z2602⟩,⟨Z3763,Z7510,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z5495 u117 117),Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z6516,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4030 u76 76),Z7810,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4111 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,Z4960,Z954,Z954⟩,⟨Z1943,(R Z5526 u93 93),Z1943,Z1943⟩,⟨(R u57 Z2947 57),Z6620,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z267,(R Z4371 u93 93),Z267,Z267⟩,⟨(R Z1205 u20 20),(R (R Z5061 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u106 Z2169 106),Z5696,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3318,(R Z6863 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),Z4688,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1473 u61 61),(R (R (R Z5170 u20 20) u84 84) u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 Z2417 63),Z5874,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3591,(R Z7153 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z696,(R (R Z4841 u76 76) u109 109),Z696,Z696⟩,⟨(R u106 Z1755 106),(R Z5420 u93 93),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2663 u99 99),Z6252,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3830,(R (R Z7645 u28 28) u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4146 u20 20) u84 84),Z35,Z35⟩,⟨Z1050,Z4980,Z1050,Z1050⟩,⟨Z1971,(R (R Z5568 u93 93) u117 117),Z1971,Z1971⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6715,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4443,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2234,(R Z5735 u120 120),Z2234,Z2234⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4745 u76 76),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨Z1585,(R Z5222 u93 93),Z1585,Z1585⟩,⟨(R u80 Z2484 80),Z6000,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3642,(R Z7258 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4872 u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1822,(R Z5446 u109 109),Z1822,Z1822⟩,⟨Z2700,Z6392,Z2700,Z2700⟩,⟨Z3875,(R Z7738 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,Z5006,Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z5604 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3069 u127 127),(R Z6763 u55 55),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4539 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,(R (R Z5121 u20 20) u84 84),Z1372,Z1372⟩,⟨(R u44 Z2262 44),Z5796,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3427,Z6924,Z3427,Z3427⟩⟩,⟨⟨(R u44 Z550 44),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u80 Z1642 80),Z5251,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2556 u117 117),(R Z6076 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3727,Z7340,Z3727,Z3727⟩⟩,⟨⟨Z811,(R (R (R Z4898 u76 76) u117 117) u120 120),Z811,Z811⟩,⟨(R u44 Z1838 44),(R Z5478 u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 Z2774 62),Z6464,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R Z7768 u28 28) u55 55),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4227,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),(R Z5034 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,Z5654,Z2069,Z2069⟩,⟨(R u126 Z3195 126),(R Z6838 u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4623 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1421 90),(R (R Z5142 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2358 62),(R (R Z5825 u109 109) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3503,Z6990,Z3503,Z3503⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4807 u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1713,(R Z5286 u109 109),Z1713,Z1713⟩,⟨(R Z2610 u122 122),(R Z6168 u55 55),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3780,(R Z7568 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4924,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1897,Z5501,Z1897,Z1897⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6544 u28 28) u99 99),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R (R Z4051 u20 20) u84 84),(R (R Z7832 u55 55) u99 99),(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4124 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z4966 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,(R (R Z5534 u93 93) u109 109),Z1954,Z1954⟩,⟨(R u121 Z2956 121),(R Z6644 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z289,(R Z4387 u93 93),Z289,Z289⟩,⟨Z1222,(R (R Z5066 u20 20) u84 84),Z1222,Z1222⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R Z5703 u117 117),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨Z3328,Z6875,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z430 65),(R Z4716 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1515 62),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5934,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3610,(R Z7178 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4845 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,(R (R Z5427 u93 93) u117 117),Z1761,Z1761⟩,⟨Z2667,(R Z6268 u99 99),Z2667,Z2667⟩,⟨Z3839,(R Z7659 u55 55),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4159 u20 20) u84 84) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4985,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1975,(R (R Z5577 u93 93) u117 117),Z1975,Z1975⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6724 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4472,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1328 90),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5740 u120 120),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3385,Z6898,Z3385,Z3385⟩⟩,⟨⟨Z514,(R (R (R Z4753 u20 20) u76 76) u84 84),Z514,Z514⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5228 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u80 Z2495 80),Z6020,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3649,(R Z7273 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4877 u76 76) u109 109),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u44 Z1826 44),(R Z5451 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6409 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3879,(R Z7742 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4184 u20 20) u84 84),Z88,Z88⟩,⟨Z1114,Z5010,Z1114,Z1114⟩,⟨Z2030,(R Z5621 u117 117),Z2030,Z2030⟩,⟨Z3104,Z6794,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z332 71),(R Z4589 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R (R Z5125 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2297,(R Z5803 u117 117),Z2297,Z2297⟩,⟨Z3443,Z6950,Z3443,Z3443⟩⟩,⟨⟨Z606,(R Z4775 u76 76),Z606,Z606⟩,⟨(R Z1654 u94 94),Z5261,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2582,Z6092,Z2582,Z2582⟩,⟨Z3738,(R Z7359 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4908 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1863,(R (R Z5484 u109 109) u117 117),Z1863,Z1863⟩,⟨(R u62 Z2783 62),Z6484,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨(R Z4002 u76 76),(R (R Z7781 u55 55) u99 99),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4244 u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),(R Z5039 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2078,Z5661,Z2078,Z2078⟩,⟨(R u126 Z3202 126),(R Z6843 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4628 u109 109),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5146 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3519,(R Z6996 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z661,(R (R Z4814 u76 76) u93 93),Z661,Z661⟩,⟨(R Z1738 u42 42),Z5296,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2623,Z6192,Z2623,Z2623⟩,⟨Z3789,(R (R Z7590 u28 28) u99 99),Z3789,Z3789⟩⟩,⟨⟨(R u90 Z899 90),(R Z4929 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5512 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2897,(R Z6557 u28 28),Z2897,Z2897⟩,Z4064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33903 ok33903)
