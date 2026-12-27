import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s36716 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 1044926382947483668) (lf 57349)) (node (lf 12013854883) (lf 1008906378532012056) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301387) (lf 1008906378532306998) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927727) (lf 137998776336406) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000833945388945089052676) (lf 1035922479140667403) (lf 127553684307994) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 136347495825432) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 1117019159478976570) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1711431637323710524) (lf 1130534361507938372) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14161207443) (lf 1008911876090232843) (lf 127555160703024) (lf 14161207443)) (node (lf 4094124075) (lf 9150539909450900865052) (lf 4094124075) (lf 4094124075)) (node (lf 6510321693) (lf 8265096220299510841420) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 127554489204744) (lf 3178785) (lf 3178785))) (node (node (lf 85837127663781805736280084) (lf 1026943867054456839) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907840344261) (lf 8412670155297269645356) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 1117018059967430756) (lf 15906709733) (lf 15906709733)) (node (lf 3277145) (lf 6272613637970259607564) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335429) (lf 112159514787864) (lf 6272586621870053474326) (lf 1335429)) (node (lf 1035923583015338118) (lf 900825483422728216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707800064226900869260) (lf 9150620988537844842550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 1130494776672829472) (lf 974947) (lf 974947))) (node (node (lf 253963) (lf 954863185621057590) (lf 127554086961184) (lf 253963)) (node (lf 3288702993) (lf 7379517370382741323804) (lf 3288702993) (lf 3288702993)) (node (lf 102762974708232082422267924) (lf 9150503900445091135552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3195139) (lf 666609712007053320) (lf 3195139) (lf 3195139))) (node (node (lf 14295474325) (lf 954873077803057163) (lf 130854232637528) (lf 14295474325)) (node (lf 4362526767) (lf 1116978477548781596) (lf 4362526767) (lf 4362526767)) (node (lf 12913153249393756454942) (lf 9150611993433217990732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260715) (lf 936856480001851400) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 1117018061242564708) (lf 2214846487) (lf 2214846487)) (node (lf 12027736542807803314182) (lf 9150611975841031946284) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071984270166999206) (lf 137999044263944) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391845) (lf 1044928581433901068) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 819740903148535836) (lf 936831191234428950) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 109958276907032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 1008916274136809530) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 137999850078246) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 1116992772206690358) (lf 936839987327451174) (lf 1695903)) (node (lf 3959873587) (lf 85769020981276) (lf 3959873587) (lf 3959873587)) (node (lf 16510599318) (lf 1008911876761583680) (lf 16510599318) (lf 16510599318)) (node (lf 3293453) (lf 101165002031112) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233367) (lf 112156226453515) (lf 122052099637318) (lf 48930482233367)) (node (lf 140750441873584) (lf 954857684640153644) (lf 140750441873584) (lf 140750441873584)) (node (lf 141302345490641) (lf 1026937270790029396) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440961) (lf 5534689831825006821388) (lf 3440961) (lf 3440961))) (node (node (lf 35736342732825) (lf 136348770959472) (lf 35736342732825) (lf 35736342732825)) (node (lf 15570903236) (lf 1116992771199549494) (lf 15570903236) (lf 15570903236)) (node (lf 61030076604459) (lf 1130488178260787212) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 909804096448970764) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1677860873) (lf 85771235967004) (lf 828755800259641370) (lf 1677860873)) (node (lf 97318390292621) (lf 123151745499160) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 123151745499194) (lf 53331750363153) (lf 53331750363153)) (node (lf 1693419988264583256) (lf 138000521019440) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14026940557) (lf 9060565050) (lf 882798991359115306) (lf 14026940557)) (node (lf 101717107957911) (lf 8265042150715703230492) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189259) (lf 8486421118188385828936) (lf 52233044189259) (lf 52233044189259)) (node (lf 3277079) (lf 720660604922314760) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897477251082) (lf 116555346771979) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530505150531) (lf 864785693971841068) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181459491) (lf 126451354222682) (lf 7181459491) (lf 7181459491)) (node (lf 3162443) (lf 5903633720499123699724) (lf 3162443) (lf 3162443))) (node (node (lf 123708011454609) (lf 864785690750451736) (lf 123708011454609) (lf 123708011454609)) (node (lf 112163810721930) (lf 900819988146356278) (lf 112163810721930) (lf 112163810721930)) (node (lf 7315693613) (lf 1130500273425743892) (lf 7315693613) (lf 7315693613)) (node (lf 3506553) (lf 693635711173345300) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548869) (lf 94560952975371) (lf 101165002588180) (lf 548869)) (node (lf 1876131) (lf 1116992771199516696) (lf 1876131) (lf 1876131)) (node (lf 130305886871749) (lf 100063075057718) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407076245678) (lf 1130494776270176282) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 94565516541963) (lf 1044926383752790048) (lf 112710479093893)) (node (lf 11879702699) (lf 7379472334386467536924) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 7822320312737077985344) (lf 5704933395) (lf 5704933395)) (node (lf 2105581) (lf 138003608223814) (lf 2105581) (lf 2105581))) (node (node (lf 1220629) (lf 1035933474257109003) (lf 127556503666756) (lf 1220629)) (node (lf 3959775259) (lf 85769021243420) (lf 3959775259) (lf 3959775259)) (node (lf 15101305045) (lf 954875278705459276) (lf 15101305045) (lf 15101305045)) (node (lf 3326241) (lf 882802288551657480) (lf 3326241) (lf 3326241))) (node (node (lf 88521223397525) (lf 123154631311456) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377247941) (lf 1008900880974168108) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 136347495825514) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 720652912099065868) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335431) (lf 123151744958475) (lf 720658408449245206) (lf 1335431)) (node (lf 3288653833) (lf 1008911876090232856) (lf 3288653833) (lf 3288653833)) (node (lf 1695823) (lf 900825483422728250) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 137999447277600) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 100064886997046) (lf 828759099599880230) (lf 1187979)) (node (lf 7583834161) (lf 8264961085922410414108) (lf 7583834161) (lf 7583834161)) (node (lf 121510330671253) (lf 8486457142587358347328) (lf 121510330671253) (lf 121510330671253)) (node (lf 3449251) (lf 792710503452475400) (lf 3449251) (lf 3449251))) (node (node (lf 84022336846697872777953286) (lf 1008916277022687304) (lf 999906875724578884) (lf 84022336846697872777953286)) (node (lf 483375) (lf 7379517379178834346028) (lf 483375) (lf 483375)) (node (lf 1843297) (lf 1117004865827897420) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 111055641034760) (lf 3457325) (lf 3457325))) (node (node (lf 253979) (lf 126451354222603) (lf 253979) (lf 253979)) (node (lf 44535120453701) (lf 94565517049900) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835916005) (lf 138000520839176) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539301) (lf 792710504929165324) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155205) (lf 864776894657298443) (lf 127553415872534) (lf 1155205)) (node (lf 95668988559498) (lf 112156226453528) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040845519) (lf 109958679560250) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 1130500274902138922) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 109960491499578) (lf 936839987864404006) (lf 1140957193)) (node (lf 12282388643) (lf 7527136358968959959068) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332377) (lf 1026926275673751616) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 127553281097736) (lf 3244303) (lf 3244303))) (node (node (lf 48929945329673) (lf 1026932874555457612) (lf 1071984268219891786) (lf 48929945329673)) (node (lf 1597507) (lf 1035922479140782124) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 116555749605460) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 6272559594774731063308) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293657) (lf 864776894657298456) (lf 53330676293657) (lf 53330676293657)) (node (lf 50032947060803) (lf 864791190053584950) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355938164705535279146) (lf 792710508083281932) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3457393) (lf 5682272796012252938260) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1138699) (lf 1116978478823964700) (lf 8191120065332397817882) (lf 1138699)) (node (lf 11879686285) (lf 136347495645208) (lf 11879686285) (lf 11879686285)) (node (lf 101553901350691461298487312) (lf 7516930106) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 141303956300009) (lf 138000521166896) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1204243) (lf 9329049658) (lf 101166881636400) (lf 1204243)) (node (lf 100617327796375) (lf 8265060165114212745244) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 954873079279550536) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 84667093172232) (lf 3490073) (lf 3490073))) (node (node (lf 86871888846986) (lf 1117009264881107028) (lf 86871888846986) (lf 86871888846986)) (node (lf 55531042086981) (lf 900814490588217388) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 1026943867457142880) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 6125012663782550487052) (lf 3457357) (lf 3457357))) (node (node (lf 8265006124671624773776) (lf 94564040146968) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 51132727140427) (lf 918834385582129206) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906480301) (lf 1130517865612050452) (lf 15906480301) (lf 15906480301)) (node (lf 3375485) (lf 8781343814799604269076) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548875) (lf 3892510727) (lf 8191237155624174780436) (lf 548875)) (node (lf 125355869618308) (lf 116553870163992) (lf 125355869618308) (lf 125355869618308)) (node (lf 130306155323589) (lf 1008906379203444790) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856716849) (lf 1130511268944838682) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7526974222789667537028) (lf 100064618299446) (lf 1044931881311010848) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 8264916049926136627228) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 900825485704495168) (lf 14295916691) (lf 14295916691)) (node (lf 974959) (lf 1130525565817438282) (lf 974959) (lf 974959))) (node (node (lf 10182728842672787832836) (lf 105560632983563) (lf 15570763846) (lf 10182728842672787832836)) (node (lf 4094124061) (lf 1008892085552283676) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 112157300310092) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 127555160375304) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 1035953265466703883) (lf 88521223348365) (lf 88521223348365)) (node (lf 7822338331541218279556) (lf 94565516918828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400242012121219110) (lf 16845283398) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211615) (lf 7453232280287582666764) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597579) (lf 126450682494987) (lf 747680006213517334) (lf 1597579)) (node (lf 19864616968) (lf 105560632983576) (lf 19864616968) (lf 19864616968)) (node (lf 7449747535) (lf 1008911876090232890) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 1130534359092019232) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 1026920779659116598) (lf 936849888703545382) (lf 1695889)) (node (lf 106114751783085) (lf 864776894657544220) (lf 106114751783085) (lf 106114751783085)) (node (lf 990909030104334484) (lf 1008911876090445888) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3211529) (lf 909804095508938760) (lf 3211529) (lf 3211529))) (node (node (lf 10671546515) (lf 109960223342664) (lf 936856480538820676) (lf 10671546515)) (node (lf 4362575921) (lf 8412535047308448284716) (lf 4362575921) (lf 4362575921)) (node (lf 53332689952801) (lf 116555749474388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 15569829896) (lf 3522875) (lf 3522875))) (node (node (lf 778271) (lf 1117019160754192486) (lf 778271) (lf 778271)) (node (lf 44535120453641) (lf 918834384642457654) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 138002265882632) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457383) (lf 127555697999884) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1613957) (lf 85767946993675) (lf 720660607472500762) (lf 1613957)) (node (lf 33538124898317) (lf 112157702848536) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434573) (lf 112157300195386) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798647) (lf 1130514568553513002) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 6040272903) (lf 1071984265803972646) (lf 2214731785)) (node (lf 1466517) (lf 8412580074508629049372) (lf 1466517) (lf 1466517)) (node (lf 66526963769417) (lf 9150620994035402981440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178773) (lf 792716001010696200) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1117004867103031372) (lf 130857453863000) (lf 1269787)) (node (lf 5570617411) (lf 7379562415175108132908) (lf 5570617411) (lf 5570617411)) (node (lf 9445746397716005126304) (lf 123152416637018) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260741) (lf 666609715362562060) (lf 3260741) (lf 3260741))) (node (node (lf 87046201075363972919787536) (lf 85767946993688) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99739700883462732043010058) (lf 864791191127326774) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194667) (lf 1130517865075179532) (lf 7584194667) (lf 7584194667)) (node (lf 3359091) (lf 6493929535256949604372) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 94561892663307) (lf 909828290133966874) (lf 614411)) (node (lf 1062946280693907596) (lf 1117015860944044056) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573321) (lf 123152416636986) (lf 123709085573321) (lf 123709085573321)) (node (lf 140754200477928) (lf 1130534360165761072) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 3422773267) (lf 900825487650652224) (lf 882802289893998640) (lf 3422773267)) (node (lf 9076626847213796245654) (lf 918820093407363100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765561280206010400794) (lf 1026930673720262728) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244315) (lf 882793492458504200) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 125351037190155) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115941660810297348) (lf 8265060173910305767468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134604257418382426180) (lf 1035951067114553440) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244369) (lf 7231817308207136849932) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 94565516541976) (lf 2886000675) (lf 2886000675)) (node (lf 59928820162629) (lf 9150503894947532996662) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211051) (lf 1130491477466808342) (lf 7584211051) (lf 7584211051)) (node (lf 3473789) (lf 7453205263087864905748) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411430411) (lf 999880487445512212) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 126450682773528) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793800333) (lf 1026920778115612726) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792661942320) (lf 137999044771866) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 139275) (lf 864791188308672523) (lf 1071957877122252832) (lf 139275)) (node (lf 4362477615) (lf 774704905331245084) (lf 4362477615) (lf 4362477615)) (node (lf 51132995625029) (lf 8265060184905422045248) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018081) (lf 1130534362313244752) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312403) (lf 918844284206678088) (lf 1071967774337515594) (lf 10537312403)) (node (lf 11658630518499585654812) (lf 1026906484464451612) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 6510338127) (lf 1008918474234003532) (lf 6510338127) (lf 6510338127)) (node (lf 3457321) (lf 12348751880) (lf 3457321) (lf 3457321))) (node (node (lf 990878240020267148) (lf 125351842578443) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172896167501956) (lf 1008900882047959084) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777063) (lf 138004682154094) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440993) (lf 7231889365801174908940) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 136347495104519) (lf 792716003695263766) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 109957203165208) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 105560632983610) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1130511269750145062) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 100062672109579) (lf 1071957877524906022) (lf 1302663)) (node (lf 97318457409680) (lf 85767947239452) (lf 97318457409680) (lf 97318457409680)) (node (lf 16510599378) (lf 105560633196608) (lf 16510599378) (lf 16510599378)) (node (lf 3178765) (lf 693635708220506120) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768341) (lf 1117002667811340360) (lf 1071984267817238596) (lf 18143619768341)) (node (lf 141300197695665) (lf 9150404810258172526636) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517664) (lf 1008922871877861460) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277119) (lf 127557308121096) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 136347495776267) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 1026920777309962294) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093896) (lf 16846225416) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457387) (lf 909804095509413900) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 1026906483658555403) (lf 828753601236353050) (lf 319495)) (node (lf 90673421238059478307651596) (lf 1026937269984591896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192781) (lf 1008922871206674490) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023655) (lf 138004279935018) (lf 2023655) (lf 2023655))) (node (node (lf 5436088337) (lf 125351036928007) (lf 909828291207708714) (lf 5436088337)) (node (lf 3691405351) (lf 9150449837458353291292) (lf 3691405351) (lf 3691405351)) (node (lf 12691792317210304249880) (lf 7822338331533634011208) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326229) (lf 936831191234035720) (lf 3326229) (lf 3326229))) (node (node (lf 50031738740763) (lf 1008922874092453972) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 8265006130714777223212) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 125351439925338) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 8191020978444014092300) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454623) (lf 85769423388696) (lf 123708011454623) (lf 123708011454623)) (node (lf 113813212455107) (lf 7822320307239519846454) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584194661) (lf 1130488178797658132) (lf 7584194661) (lf 7584194661)) (node (lf 3408249) (lf 1044917586854330388) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1663115) (lf 864785695783780396) (lf 7453367395972985421850) (lf 1663115)) (node (lf 401455) (lf 126451354222616) (lf 401455) (lf 401455)) (node (lf 1008921229322191048) (lf 125351842578490) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140754200363192) (lf 138004682702958) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 12013707411) (lf 954868679756480523) (lf 999895880608301104) (lf 12013707411)) (node (lf 16711622839) (lf 8412670146501176623132) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 9150620998433449492552) (lf 6241869901) (lf 6241869901)) (node (lf 3391773) (lf 101166210138120) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 7516930059) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 918828889500385324) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425541) (lf 1035953265735155812) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490133) (lf 693631314334793740) (lf 3490133) (lf 3490133))) (node (node (lf 1400995) (lf 900819985864507416) (lf 1400995) (lf 1400995)) (node (lf 100344827885064449117683724) (lf 8486457137089800208438) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 138001058545686) (lf 7584210991) (lf 7584210991)) (node (lf 3383707) (lf 8781370836397368541204) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 9059893259) (lf 6494019607249497178132) (lf 90117)) (node (lf 15235080355) (lf 1026920777309929496) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323595) (lf 1026920777310224438) (lf 130306155323595) (lf 130306155323595)) (node (lf 110620845065368920025317422) (lf 1130525562327777302) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000834017446539126980612) (lf 94565113888779) (lf 1071984264998666266) (lf 81000834017446539126980612)) (node (lf 385063) (lf 6715389547731715719196) (lf 385063) (lf 385063)) (node (lf 1008921229187940496) (lf 7517061178) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105595) (lf 138002265882694) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 1026926277217255488) (lf 1071984266475061296) (lf 12013756563)) (node (lf 4094124059) (lf 1008892084881145884) (lf 4094124059) (lf 4094124059)) (node (lf 6241820749) (lf 8412670172889455689804) (lf 6241820749) (lf 6241820749)) (node (lf 3211553) (lf 93464394285064) (lf 3211553) (lf 3211553))) (node (node (lf 85837127663781805736280076) (lf 1035951066443415563) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377215173) (lf 954857686116761644) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 126451354255462) (lf 15638241477) (lf 15638241477)) (node (lf 3342681) (lf 720652910891106316) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597573) (lf 116557292929048) (lf 828747003898052630) (lf 1597573)) (node (lf 1035927981061849222) (lf 918839882200645656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132620) (lf 100063075188790) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 1130496975696117792) (lf 974931) (lf 974931))) (node (node (lf 647179) (lf 954863182198259723) (lf 1071984265401319456) (lf 647179)) (node (lf 7583703085) (lf 7527091322972686172188) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726246480931749908) (lf 954868680159297600) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3252619) (lf 693631310173929480) (lf 3252619) (lf 3252619))) (node (node (lf 14295408773) (lf 954873081494143048) (lf 130857454469230) (lf 14295408773)) (node (lf 532535) (lf 1116978477548830748) (lf 532535) (lf 532535)) (node (lf 15101321423) (lf 1035940071595622476) (lf 15101321423) (lf 15101321423)) (node (lf 3309867) (lf 107758045659144) (lf 3309867) (lf 3309867))) (node (node (lf 270367) (lf 126450951569419) (lf 270367) (lf 270367)) (node (lf 12027736546106405347334) (lf 1035922479409578028) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1108013067185963174) (lf 137999446966280) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424613) (lf 8781415867995595816972) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630618117) (lf 819740903416971292) (lf 82469278236694) (lf 4630618117)) (node (lf 783720904639398026) (lf 109958679560216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 1026930672914726970) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 1130525563401519142) (lf 958549) (lf 958549))) (node (node (lf 1695919) (lf 1116992771199516683) (lf 91265371258918) (lf 1695919)) (node (lf 1499315) (lf 85769423634460) (lf 1499315) (lf 1499315)) (node (lf 135254830104726) (lf 1008911877164236864) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326221) (lf 882786895388639240) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346057) (lf 112159514902604) (lf 15569977414) (lf 48929945346057)) (node (lf 140750441873568) (lf 94564040261676) (lf 140750441873568) (lf 140750441873568)) (node (lf 123710025113761) (lf 9150611997831264501844) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473729) (lf 5682263784414951669772) (lf 3473729) (lf 3473729))) (node (node (lf 53328528777241) (lf 774704900767711256) (lf 53328528777241) (lf 53328528777241)) (node (lf 15570960585) (lf 7379562420672666271798) (lf 15570960585) (lf 15570960585)) (node (lf 58830516477995) (lf 1130491476795719692) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309935) (lf 8781559983183671934988) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4899086345) (lf 85769423388683) (lf 7231889373497756303386) (lf 4899086345)) (node (lf 11611234445) (lf 125351037190168) (lf 11611234445) (lf 11611234445)) (node (lf 62127843385361) (lf 125351037190202) (lf 62127843385361) (lf 62127843385361)) (node (lf 206716307161204) (lf 1130514568956166192) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11879587985) (lf 7114014731) (lf 1044942877098541098) (lf 11879587985)) (node (lf 101717107859607) (lf 900805694495195164) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 918844282260521032) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 765696601867108360) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 116557561544788) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 9150449846254446313516) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 7517061210) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 7231799293808627335180) (lf 3195211) (lf 3195211))) (node (node (lf 864779649745649808) (lf 900814488306286616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113263322349706) (lf 900819988549009462) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315497005) (lf 138001058529300) (lf 7315497005) (lf 7315497005)) (node (lf 3539321) (lf 7453178241490100633620) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155655) (lf 100064618266648) (lf 882786895523250196) (lf 155655)) (node (lf 1417349) (lf 105557411708952) (lf 1417349) (lf 1417349)) (node (lf 112713566560397) (lf 1116992771199811638) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040706222) (lf 1130496975293464602) (lf 16040706222) (lf 16040706222))) (node (node (lf 112711552835717) (lf 94567329038380) (lf 6494019613846566944800) (lf 112711552835717)) (node (lf 11879702695) (lf 7527046286976412385308) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 8265042170506912530496) (lf 6107586579) (lf 6107586579)) (node (lf 2105565) (lf 138004682096710) (lf 2105565) (lf 2105565))) (node (node (lf 46730922074131) (lf 105560230330379) (lf 1071964475802632260) (lf 46730922074131)) (node (lf 11584825526706189451290) (lf 85769423896604) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305037) (lf 9150539935839179931724) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 96761721257992) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397517) (lf 123152819290123) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289221) (lf 1026915279752085548) (lf 117111747289221) (lf 117111747289221)) (node (lf 56631493189671) (lf 16845283336) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473755) (lf 6272640659568023879692) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597575) (lf 123154631229464) (lf 720658409657204758) (lf 1597575)) (node (lf 19864616998) (lf 1026926274868150296) (lf 19864616998) (lf 19864616998)) (node (lf 5436465227) (lf 918839882200645690) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1130514567882424352) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 1008906381149601846) (lf 882806693175001126) (lf 1187975)) (node (lf 7583703057) (lf 8412535038512355262492) (lf 7583703057) (lf 7583703057)) (node (lf 120960574963908) (lf 954868681233039424) (lf 120960574963908) (lf 120960574963908)) (node (lf 3482023) (lf 101164465094664) (lf 3482023) (lf 3482023))) (node (node (lf 10256524826167014998022) (lf 1026930675263766600) (lf 127556502732868) (lf 10256524826167014998022)) (node (lf 483359) (lf 7822239236948668891180) (lf 483359) (lf 483359)) (node (lf 53332690051153) (lf 1008922871206723668) (lf 53332690051153) (lf 53332690051153)) (node (lf 3506477) (lf 114354578571272) (lf 3506477) (lf 3506477))) (node (node (lf 6375596059) (lf 126453166243942) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 1116987273641803820) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608659657) (lf 16845832200) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359079) (lf 7453277316283856453644) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221601413) (lf 900805696441352220) (lf 6125039693076896153626) (lf 13221601413)) (node (lf 1417261) (lf 1008918473160097816) (lf 1417261) (lf 1417261)) (node (lf 1071978771065200842) (lf 1117002666804314170) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8121147447) (lf 138001058709546) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731789) (lf 112155286781963) (lf 1044949473899970598) (lf 2214731789)) (node (lf 12282388627) (lf 7822284264148849655836) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 9150611986836148224064) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 1071938082556772360) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233353) (lf 1035940071326973963) (lf 999913472794493008) (lf 48930482233353)) (node (lf 4765294659) (lf 94565114003500) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942032) (lf 1117009263874359380) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178821) (lf 6493920523659648335884) (lf 3178821) (lf 3178821))) (node (node (lf 87045020344130017658339344) (lf 900805692213133336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979623499) (lf 8265006136212335362102) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355929156955920744490) (lf 1130500272888872972) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3482023) (lf 5903633724897170210836) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 819749699241558060) (lf 828759098794573850) (lf 106507)) (node (lf 15906250925) (lf 1026943867054456856) (lf 15906250925) (lf 15906250925)) (node (lf 101553901350691461298454544) (lf 136347495645242) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303956299961) (lf 1130525564072607792) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1543675923) (lf 136347495383047) (lf 127555698294832) (lf 1543675923)) (node (lf 828762948696850582) (lf 8412634117704157593628) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765570287955625001034) (lf 9150539933640156676168) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3522841) (lf 909811792090447880) (lf 3522841) (lf 3522841))) (node (node (lf 85772310036618) (lf 1117009263874179083) (lf 85772310036618) (lf 85772310036618)) (node (lf 55530505150469) (lf 9150485875051465343020) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504007331) (lf 1026943867859796064) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 6272586616372495335436) (lf 3490125) (lf 3490125))) (node (node (lf 1008911880453079184) (lf 1008900880973791256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388921869) (lf 8265060179407863906358) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307430383788) (lf 1130525562193559572) (lf 130307430383788) (lf 130307430383788)) (node (lf 3391869) (lf 6125039689778361270292) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 9060171800) (lf 1044942875622146068) (lf 286739)) (node (lf 1368103) (lf 6040272920) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 1008906379606097974) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662171728) (lf 137999044624410) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7527046280383705464964) (lf 100059450884107) (lf 101165807747104) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 8412490002516081475612) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 900825486107148352) (lf 1728707) (lf 1728707)) (node (lf 974943) (lf 1130534361910591562) (lf 974943) (lf 974943))) (node (node (lf 83418980732527781374738436) (lf 1116998269764829248) (lf 130854232637510) (lf 83418980732527781374738436)) (node (lf 4362575917) (lf 1008892085954936860) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 112157702963276) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 107764488110088) (lf 3326247) (lf 3326247))) (node (node (lf 720662262378037388) (lf 125351439925259) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412634141899923931268) (lf 1116987273641672748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777123) (lf 138002266234954) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277151) (lf 747674509863337996) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 9329000472) (lf 747680007421476886) (lf 1335443)) (node (lf 1400875) (lf 1116998268757737496) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1026926274868150330) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 1130496976098770982) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 1026920779927552054) (lf 101166210547750) (lf 1302667)) (node (lf 106114751766673) (lf 900805692213379100) (lf 106114751766673) (lf 106114751766673)) (node (lf 120960574849172) (lf 1026926274868363328) (lf 120960574849172) (lf 120960574849172)) (node (lf 3227913) (lf 936825693675814920) (lf 3227913) (lf 3227913))) (node (node (lf 12282159251) (lf 109960491778120) (lf 1044949475913236548) (lf 12282159251)) (node (lf 4362477601) (lf 8486322023603420708908) (lf 4362477601) (lf 4362477601)) (node (lf 53332555735073) (lf 1117009263874228308) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178813) (lf 111056580591624) (lf 3178813) (lf 3178813))) (node (node (lf 10805829787) (lf 7517061131) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 954863182198292534) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093924) (lf 138002668584968) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359083) (lf 882782497476739084) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1105927) (lf 85771235835932) (lf 7674566195271317061658) (lf 1105927)) (node (lf 11068316686594672508940) (lf 1117004865827602456) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 62127843434569) (lf 112157702848570) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130791) (lf 1130517867088445482) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473609) (lf 6040272907) (lf 828759099868315690) (lf 3288473609)) (node (lf 1515669) (lf 8486367050803601473564) (lf 1515669) (lf 1515669)) (node (lf 53332287234073) (lf 105560633327680) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195157) (lf 101165136265224) (lf 3195157) (lf 3195157))) (node (node (lf 50029859676187) (lf 116557561413716) (lf 1071984269562069086) (lf 50029859676187)) (node (lf 13624713411) (lf 7527136367765052981292) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564843680) (lf 123152819290202) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342661) (lf 7453151215494289850380) (lf 3342661) (lf 3342661))) (node (node (lf 87046201075363972785569808) (lf 1008892084880637976) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 99740291179273090748661770) (lf 864791191529979958) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 1130525561656688652) (lf 7315742821) (lf 7315742821)) (node (lf 3391859) (lf 828744804740546580) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155211) (lf 94567328596012) (lf 101165405241370) (lf 1155211)) (node (lf 1433647) (lf 125351439925272) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 123152819290170) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315186360) (lf 138003608961118) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570256915) (lf 900825483422728203) (lf 1044942877501194288) (lf 5570256915)) (node (lf 1107986675685179542) (lf 9150503880653881835548) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 9150611991234194735176) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 87965628104712) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 126450683035659) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342723) (lf 8412634126500250615852) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603345246266892386) (lf 123152819372128) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3342673) (lf 693631313126834188) (lf 3342673) (lf 3342673))) (node (node (lf 3422904355) (lf 1116987273641295896) (lf 3422904355) (lf 3422904355)) (node (lf 44535388872717) (lf 954863182601158710) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 1130494776001740822) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506557) (lf 7674566191972782178324) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 109960223064088) (lf 127553281654804) (lf 1106053)) (node (lf 127005875298467) (lf 7114014744) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886822541) (lf 9150611981338590085174) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792527724592) (lf 1130525562596212762) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 253969) (lf 900819990092513334) (lf 882793493800976416) (lf 253969)) (node (lf 7583703087) (lf 9150359765465805717532) (lf 7583703087) (lf 7583703087)) (node (lf 48933972254741) (lf 8412634137495366893632) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018049) (lf 138004682096728) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525670547) (lf 918844280247222283) (lf 114361558040656) (lf 117108525670547)) (node (lf 4362559543) (lf 9150611967044938924060) (lf 4362559543) (lf 4362559543)) (node (lf 6510338079) (lf 8486529206778466173004) (lf 6510338079) (lf 6510338079)) (node (lf 3522857) (lf 15570763784) (lf 3522857) (lf 3522857))) (node (node (lf 990879889489035404) (lf 125353654616164) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630151028807) (lf 9150593961442522431532) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288167) (lf 137998104625160) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490145) (lf 7453250294686092181516) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 136348502523928) (lf 1044931880639922198) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 1008916274136809496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1116998268757737530) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 137999849930790) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 100064887128118) (lf 882796791127900198) (lf 1433735)) (node (lf 105564995960976) (lf 1008892084880883740) (lf 105564995960976) (lf 105564995960976)) (node (lf 14899888278) (lf 1116998268757950528) (lf 14899888278) (lf 14899888278)) (node (lf 3195149) (lf 720657306387382280) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 1117002668079775816) (lf 114355115524166) (lf 13745439023113)) (node (lf 141300197695649) (lf 864785690750566444) (lf 141300197695649) (lf 141300197695649)) (node (lf 12986944727638820388896) (lf 1008922872280514644) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309887) (lf 15569977352) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 136348770959466) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 1035927976698921014) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080077512) (lf 138004682096648) (lf 136355080077512) (lf 136355080077512)) (node (lf 3506539) (lf 936825693676290060) (lf 3506539) (lf 3506539)))) (node (node (node (lf 581639) (lf 1026906486276390940) (lf 747682205236772890) (lf 581639)) (node (lf 11068532865973856059404) (lf 116555346771992) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53331750395921) (lf 116555346772026) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781943) (lf 1130534359763107882) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 125353654517818) (lf 101166478983210) (lf 5436219409)) (node (lf 3691307031) (lf 7527172387765978988572) (lf 3691307031) (lf 3691307031)) (node (lf 12691900403601361141784) (lf 918844281186779208) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3162391) (lf 82469277843464) (lf 3162391) (lf 3162391))) (node (node (lf 50031738707987) (lf 1026937272333533268) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 8412580083304722071596) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 125351842578522) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 1044916486805815308) (lf 3260743) (lf 3260743))) (node (node (lf 106113677893777) (lf 1116978477548142616) (lf 106113677893777) (lf 106113677893777)) (node (lf 927853687049044106) (lf 900819987072614454) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194637) (lf 1130491477332590612) (lf 7584194637) (lf 7584194637)) (node (lf 3424633) (lf 5903651739295679725588) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1155085) (lf 900814492534374444) (lf 1044942876024799258) (lf 1155085)) (node (lf 7449485359) (lf 1117019159478976536) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 1117018059967332410) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 893021) (lf 138001863196740) (lf 893021) (lf 893021))) (node (node (lf 14161191059) (lf 105559156588551) (lf 127555160555568) (lf 14161191059)) (node (lf 136902151184567) (lf 8486457122796149047324) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 109958679838792) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 882796790993436680) (lf 3440925) (lf 3440925))) (node (node (lf 51129505521677) (lf 136348502523994) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840311491) (lf 9150503889449974857772) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241507) (lf 1035953266137808996) (lf 15638241507) (lf 15638241507)) (node (lf 3539285) (lf 8191048000041778364428) (lf 3539285) (lf 3539285))) (node (node (lf 1466531) (lf 918834384642424856) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947084) (lf 954863183674900534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960551) (lf 137998776188950) (lf 7449960551) (lf 7449960551)) (node (lf 3408255) (lf 6272640663966070390804) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 85770966892568) (lf 792714904183635988) (lf 155653)) (node (lf 1417379) (lf 100062672109592) (lf 1417379) (lf 1417379)) (node (lf 114912724082829) (lf 1035927976699183158) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040902862) (lf 1130534358420930582) (lf 16040902862) (lf 16040902862))) (node (node (lf 95118293082253) (lf 94567328989228) (lf 828753601639006240) (lf 95118293082253)) (node (lf 7449468967) (lf 774704901707366428) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 136347495776314) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 138002668585030) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 1026926274868150283) (lf 107764488126532) (lf 14161240211)) (node (lf 33539064422427) (lf 1026906483659063324) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820701) (lf 8486457149184428113996) (lf 6241820701) (lf 6241820701)) (node (lf 3244321) (lf 127554757672968) (lf 3244321) (lf 3244321))) (node (node (lf 85837127663780156267462668) (lf 123152416636935) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111478853765) (lf 954857686519414828) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 1117019159479009382) (lf 15906676933) (lf 15906676933)) (node (lf 3359067) (lf 7453205258689818394636) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138823) (lf 116557561364504) (lf 6493974572352735019030) (lf 1138823)) (node (lf 1035927981531652230) (lf 954868679756480536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854107422429315212) (lf 1116992771199942710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 1130500274231050272) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 954863185889493046) (lf 828755801064947750) (lf 647199)) (node (lf 62126769446957) (lf 7822239228152575868956) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400518164) (lf 8265096213702441074752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3318163) (lf 720652908340805640) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 109960223211592) (lf 936856480001867844) (lf 954848892909928580)) (node (lf 532511) (lf 819749694074175532) (lf 532511) (lf 532511)) (node (lf 15101321375) (lf 112157703094348) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 127556502716424) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 126453166194790) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 1035922479812231212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365787996326) (lf 137999849668616) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3457381) (lf 828759097855049740) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630683653) (lf 85765799510027) (lf 999881586957139990) (lf 4630683653)) (node (lf 95669055742090) (lf 1117002666804314136) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966972619) (lf 1035937872303685690) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 1071947978631921702) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581133446) (lf 1116992772475125814) (lf 999890383050162214) (lf 7600842271574581133446)) (node (lf 1466531) (lf 1116978477548388380) (lf 1466531) (lf 1466531)) (node (lf 53332287332425) (lf 9150593972437638709312) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 81368558239752) (lf 3162383) (lf 3162383))) (node (node (lf 18143619751945) (lf 1008918476045942860) (lf 127556905533514) (lf 18143619751945)) (node (lf 140750441808032) (lf 1008900880973905964) (lf 140750441808032) (lf 140750441808032)) (node (lf 141302345490593) (lf 1035944469642133588) (lf 141302345490593) (lf 141302345490593)) (node (lf 3506497) (lf 5903624713299868942348) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293661) (lf 819740897712504856) (lf 53330676293661) (lf 53330676293661)) (node (lf 127557309112516) (lf 7527136373262611120182) (lf 127557309112516) (lf 127557309112516)) (node (lf 13355938164705535475786) (lf 1130494775330652172) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3408241) (lf 127552744783884) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4899151881) (lf 85771236016156) (lf 7674611231267590848538) (lf 4899151881)) (node (lf 15906218155) (lf 7114276888) (lf 15906218155) (lf 15906218155)) (node (lf 101553310987325458780586000) (lf 126450683035706) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583256) (lf 936845487368699952) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14027071633) (lf 9329000506) (lf 127554758049834) (lf 14027071633)) (node (lf 135802102669479) (lf 9150485866255372320796) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 9150503904843137646664) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326231) (lf 101165404733448) (lf 3326231) (lf 3326231))) (node (node (lf 711654513434574986) (lf 116557293158484) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55530505183301) (lf 7527172396562072010796) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 136347495776346) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 7453160222693544607756) (lf 3342667) (lf 3342667))) (node (node (lf 1008894837821505680) (lf 918828887084204056) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1679437) (lf 9150485880549023481910) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 137998641971220) (lf 15906676941) (lf 15906676941)) (node (lf 3187075) (lf 7674539170375017906196) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 100059182202891) (lf 7674728321559367811092) (lf 155659)) (node (lf 1876141) (lf 109955995090968) (lf 1876141) (lf 1876141)) (node (lf 130305886871693) (lf 8412724203990356328502) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407076245678) (lf 1130500273828397082) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552966797) (lf 1116987273641295883) (lf 792721500045443104) (lf 112711552966797)) (node (lf 16040468655) (lf 7822194192156302082076) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 8412616123096857378880) (lf 1745107) (lf 1745107)) (node (lf 1941725) (lf 1130517869235929162) (lf 1941725) (lf 1941725))) (node (node (lf 46731190542357) (lf 105562445267008) (lf 114361557975110) (lf 46731190542357)) (node (lf 4362575931) (lf 1116978477548650524) (lf 4362575931) (lf 4362575931)) (node (lf 15101304989) (lf 1008918473160212556) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 936845484885409800) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 1117015861950873696) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 1035922479141044268) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 137998105485324) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 828753600296828940) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 125353654517784) (lf 1044923084546768918) (lf 1204363)) (node (lf 19864535048) (lf 1035933474257109016) (lf 19864535048) (lf 19864535048)) (node (lf 5436465223) (lf 954868679756480570) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 1130517866417356832) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 1008906378532012043) (lf 101166210400294) (lf 1302673)) (node (lf 62126769446929) (lf 819740901202378780) (lf 62126769446929) (lf 62126769446929)) (node (lf 120960574963860) (lf 954868681635692608) (lf 120960574963860) (lf 120960574963860)) (node (lf 3514795) (lf 882782497342062600) (lf 3514795) (lf 3514795))) (node (node (lf 10256632915856673923078) (lf 1026930675532202056) (lf 909834882774548548) (lf 10256632915856673923078)) (node (lf 11732417493144888000542) (lf 819749696221659180) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 53332690018385) (lf 1026937269984641108) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 5906153480) (lf 3522861) (lf 3522861))) (node (node (lf 253975) (lf 1117019160485757030) (lf 253975) (lf 253975)) (node (lf 40136939708425) (lf 1116987273641852972) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 138001863180296) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408231) (lf 909828289194442764) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1220741) (lf 918820095219302428) (lf 6272613645666841002010) (lf 1220741)) (node (lf 33538393350187) (lf 1026932871938015256) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 1008918473160097850) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 1130511270018580522) (lf 974951) (lf 974951))) (node (node (lf 3288473613) (lf 112159514787898) (lf 999890383050309670) (lf 3288473613)) (node (lf 1515699) (lf 864776896402423836) (lf 1515699) (lf 1515699)) (node (lf 48933972287513) (lf 1035933474525855808) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293455) (lf 720658405899026440) (lf 3293455) (lf 3293455))) (node (node (lf 10330573015638421454868) (lf 112159515033676) (lf 127557308186704) (lf 10330573015638421454868)) (node (lf 5033730115) (lf 94565516656684) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714698912) (lf 1117009263874408532) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195205) (lf 828743704692031500) (lf 3195205) (lf 3195205))) (node (node (lf 87046200935750735069642768) (lf 918820090991050776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979639883) (lf 8412580088802280210486) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164155175485482) (lf 137998105100300) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506545) (lf 6124994653782087483412) (lf 3506545) (lf 3506545)))) (node (node (node (lf 221195) (lf 819749699509993516) (lf 792718201510559770) (lf 221195)) (node (lf 130304007577741) (lf 123152416636952) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858317001) (lf 1026943867054456890) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905775456441) (lf 127555160940592) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 136347495383051) (lf 1071957878195994672) (lf 1812111379)) (node (lf 1107986675685277862) (lf 8486421093999130017820) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765570287955625000986) (lf 1117002666804461640) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162395) (lf 792721498568917000) (lf 3162395) (lf 3162395))) (node (node (lf 86871821664394) (lf 123151745499147) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926090784102505085681668) (lf 7822338316140471222316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1035953273856082082) (lf 9150612004428334268512) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 6493947545257412608012) (lf 3178833) (lf 3178833))) (node (node (lf 1008911880453062800) (lf 1026915279751708696) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 42336231399437) (lf 8412634131997808754742) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1130534358286712852) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 6272613642368306118676) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 3892510731) (lf 936830091722801172) (lf 548883)) (node (lf 6912663591) (lf 123151745237016) (lf 6912663591) (lf 6912663591)) (node (lf 121510062301325) (lf 9150593966940080570422) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657386792662171696) (lf 1130514567479771162) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7527046286980976582794) (lf 100064886734902) (lf 101165807894560) (lf 7527046286980976582794)) (node (lf 1071953480082866342) (lf 8486276978811053899804) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1728659) (lf 9150485886046581620800) (lf 1728659) (lf 1728659)) (node (lf 909407) (lf 1130525566220091472) (lf 909407) (lf 909407))) (node (node (lf 10182981044251920580612) (lf 1116998268757737483) (lf 111063023157322) (lf 10182981044251920580612)) (node (lf 4362575901) (lf 9150593952646429409308) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1117004865827717196) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 12348604424) (lf 3408169) (lf 3408169))) (node (node (lf 990879889489084564) (lf 125353654567012) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670170696942895236) (lf 8412724198492798189612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608643239) (lf 138002668888144) (lf 128108608643239) (lf 128108608643239)) (node (lf 3318163) (lf 6494019602851450667020) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 9060614168) (lf 7453250300183650320406) (lf 1597587)) (node (lf 58827026571307) (lf 918844280247222296) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 1035933474257109050) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 1130500274633703462) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 1035927978913873974) (lf 999900283486847014) (lf 1433739)) (node (lf 864788446912544912) (lf 918820090991296540) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967005335) (lf 1035933474257322048) (lf 14967005335) (lf 14967005335)) (node (lf 3260681) (lf 76971719622664) (lf 3260681) (lf 3260681))) (node (node (lf 12282224791) (lf 109960223391816) (lf 999906875724726340) (lf 12282224791)) (node (lf 1441187618913386528) (lf 819749697295401004) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332287299617) (lf 8412724220483030745172) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211583) (lf 127556905418760) (lf 3211583) (lf 3211583))) (node (node (lf 10805829783) (lf 9329049706) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852101) (lf 100061598400566) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542600) (lf 16845045768) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391851) (lf 7453367388276404027404) (lf 3391851) (lf 3391851)))) (node (node (node (lf 73735) (lf 1008892084880637963) (lf 720660608680460314) (lf 73735)) (node (lf 11068532865974057410602) (lf 116554273030168) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 53331750395977) (lf 1117004865827602490) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040055) (lf 138000118513706) (lf 2040055) (lf 2040055))) (node (node (lf 5435957257) (lf 9328869434) (lf 1044931881982099498) (lf 5435957257)) (node (lf 12349489300) (lf 864776897476165660) (lf 12349489300) (lf 12349489300)) (node (lf 66526963769369) (lf 1116998268758081600) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227925) (lf 882787994900283400) (lf 3227925) (lf 3227925))) (node (node (lf 50029725442067) (lf 1008922871206674439) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161584323) (lf 7822284272944942678060) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214430625952) (lf 1117015860944044122) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3162439) (lf 7674512144379207122956) (lf 3162439) (lf 3162439))) (node (node (lf 106113677910173) (lf 1026906483658555416) (lf 106113677910173) (lf 106113677910173)) (node (lf 99740291233317385855918090) (lf 9150449851752004452406) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 1130534357749841932) (lf 7315742797) (lf 7315742797)) (node (lf 3252619) (lf 675621312663830548) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1269899) (lf 864785690750451719) (lf 127555698114586) (lf 1269899)) (node (lf 3288719403) (lf 125351842578456) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 1117015860944044090) (lf 123709085556881) (lf 123709085556881)) (node (lf 140754200477880) (lf 16846225592) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10134659219) (lf 900825487919087680) (lf 936845484885590064) (lf 10134659219)) (node (lf 1107986125593821334) (lf 954848888949997596) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321755) (lf 1035937872572366920) (lf 6510321755) (lf 6510321755)) (node (lf 3293467) (lf 87966836064264) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 7114276875) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 8486421102795223040044) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603345245797105732) (lf 1117015860944126048) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3391829) (lf 7453178237092054122508) (lf 3391829) (lf 3391829))) (node (node (lf 6644129827) (lf 100059450884120) (lf 6644129827) (lf 6644129827)) (node (lf 51132727140365) (lf 8265096208204882935862) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211047) (lf 1130496975025029142) (lf 7584211047) (lf 7584211047)) (node (lf 3539325) (lf 720657310145576980) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 109960491499544) (lf 1071984264596013076) (lf 1138821)) (node (lf 127005875364007) (lf 7516667928) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898132676) (lf 1035927976967716918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 138004279803930) (lf 958563) (lf 958563))) (node (node (lf 385041) (lf 918834388602028086) (lf 1044942876427452448) (lf 385041)) (node (lf 62126769446959) (lf 819740897981153308) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632900) (lf 918839884214009920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248821441) (lf 138004280361054) (lf 17248821441) (lf 17248821441))) (node (node (lf 14295408787) (lf 918844284475113544) (lf 127557308973136) (lf 14295408787)) (node (lf 4362559535) (lf 1035913683316555804) (lf 4362559535) (lf 4362559535)) (node (lf 6376087631) (lf 1026932872340865100) (lf 6376087631) (lf 6376087631)) (node (lf 3162411) (lf 107756837699592) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 1117018060974129252) (lf 1302559) (lf 1302559)) (node (lf 12027628456416746422278) (lf 1026915280154820652) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365787996386) (lf 137998641561608) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3514795) (lf 765688908372852748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 136347495104523) (lf 101165136805910) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1026930672914726936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 954873077803057210) (lf 7449862223) (lf 7449862223)) (node (lf 1126035161941164210) (lf 1130514568285077542) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695879) (lf 100064618741814) (lf 882796792335859750) (lf 1695879)) (node (lf 105564995944592) (lf 1026906483658801180) (lf 105564995944592) (lf 105564995944592)) (node (lf 135254830104726) (lf 8412724209487914467392) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244301) (lf 747678904554258440) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346069) (lf 954875280248963148) (lf 999913472794427462) (lf 48929945346069)) (node (lf 141300197630113) (lf 900814488306401324) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212113) (lf 9150593983432754987092) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 130849266401288) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 136348502524016) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035269) (lf 100062672142390) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030211084331) (lf 1130484879725854732) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539307) (lf 76971720097804) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1237127) (lf 1035913683047514123) (lf 1044926383350136858) (lf 1237127)) (node (lf 11068532865974057410572) (lf 116555749425176) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 62127843418129) (lf 116555749425210) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023607) (lf 138001058758704) (lf 2023607) (lf 2023607))) (node (node (lf 10805715085) (lf 126450682773515) (lf 127555698245674) (lf 10805715085)) (node (lf 7986405415) (lf 7822320292945868685340) (lf 7986405415) (lf 7986405415)) (node (lf 12691900407449987383320) (lf 8265060189303468556360) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211543) (lf 127553415331848) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 1035944471588290644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1017928978064244931) (lf 8486367059599694495788) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6778806307) (lf 1117018059967332442) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 8781316788803793485836) (lf 3293511) (lf 3293511))) (node (node (lf 123705863938193) (lf 819749693805658136) (lf 123705863938193) (lf 123705863938193)) (node (lf 927853687049044106) (lf 8265042165009354391606) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194605) (lf 1130494775867523092) (lf 7584194605) (lf 7584194605)) (node (lf 3449251) (lf 6125012668180596998164) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217805837) (lf 900814488306286603) (lf 84668301492250) (lf 42334217805837)) (node (lf 3154468903) (lf 7517061144) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 126450951569466) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 892989) (lf 138001863344196) (lf 892989) (lf 892989))) (node (node (lf 10403111059) (lf 105559156588555) (lf 936845485422542896) (lf 10403111059)) (node (lf 16711688377) (lf 954848890023739420) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 1117002666804641864) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 91264163037192) (lf 3490077) (lf 3490077))) (node (node (lf 33537050976269) (lf 136347495645195) (lf 33537050976269) (lf 33537050976269)) (node (lf 125908377182403) (lf 954857685043019820) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789637) (lf 125351842627684) (lf 15369789637) (lf 15369789637)) (node (lf 3178841) (lf 8781343810401557757964) (lf 3178841) (lf 3178841))) (node (node (lf 1859747) (lf 954863182198259736) (lf 1859747) (lf 1859747)) (node (lf 100344827939107644646129676) (lf 954863184077553718) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960527) (lf 1130514567211335702) (lf 7449960527) (lf 7449960527)) (node (lf 3441023) (lf 828753600833699860) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 85771235328024) (lf 1044931880505704468) (lf 286725)) (node (lf 15369347235) (lf 100063074762776) (lf 15369347235) (lf 15369347235)) (node (lf 121509793849541) (lf 100062672404534) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040902830) (lf 1130491477735243802) (lf 16040902830) (lf 16040902830))) (node (node (lf 112711552868493) (lf 94567060602924) (lf 747685503771656224) (lf 112711552868493)) (node (lf 909359) (lf 7084324429206577840156) (lf 909359) (lf 909359)) (node (lf 6107603027) (lf 136347495825466) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 16845045830) (lf 2056413) (lf 2056413))) (node (node (lf 7748434236364146507923) (lf 1035933476472012864) (lf 107764488273988) (lf 7748434236364146507923)) (node (lf 3959840811) (lf 1035913683048022044) (lf 3959840811) (lf 3959840811)) (node (lf 6241755165) (lf 954875278302806092) (lf 6241755165) (lf 6241755165)) (node (lf 3277089) (lf 101166881308680) (lf 3277089) (lf 3277089))) (node (node (lf 85837127663781805736230924) (lf 123152416636939) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125907571875973) (lf 9150539918246993887276) (lf 125907571875973) (lf 125907571875973)) (node (lf 1062977070778040516) (lf 1117019159479058534) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391835) (lf 7674566187574735667212) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204359) (lf 123154362794008) (lf 828750302432985110) (lf 1204359)) (node (lf 8486322024707295297670) (lf 105559156588568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898083468) (lf 1116992771199991862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13651122103079349665842) (lf 1130511269347491872) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81605370723245044590002182) (lf 100064618561590) (lf 7453250308979743342630) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 819740900128636956) (lf 4362477585) (lf 4362477585)) (node (lf 117112149942421) (lf 8412670166292385923136) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 765688905285599240) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 109960491647048) (lf 107758045675588) (lf 1237015)) (node (lf 483383) (lf 7084369473998944649260) (lf 483383) (lf 483383)) (node (lf 123160269275294) (lf 1117004865827848268) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391789) (lf 1071964470836232200) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 126452897808486) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 9150620983040286703660) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 138000118136840) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506533) (lf 7231916387398939181068) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000375941) (lf 85771235573788) (lf 936831191771381782) (lf 10000375941)) (node (lf 94569476931722) (lf 954875276826345496) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714443) (lf 109958276907066) (lf 16040714443) (lf 16040714443)) (node (lf 991351) (lf 1130534359494672422) (lf 991351) (lf 991351))) (node (node (lf 1187857) (lf 105557411708939) (lf 127554489466918) (lf 1187857)) (node (lf 1466515) (lf 7379562406379015110684) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 1026926275271098432) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 81369766199304) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233365) (lf 1026932874287022156) (lf 1044957172897398858) (lf 48930482233365)) (node (lf 1153027619828400288) (lf 1026915279751823404) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123709890896033) (lf 1035944470044786772) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522881) (lf 6124985642184786214924) (lf 3522881) (lf 3522881))) (node (node (lf 35736342700049) (lf 85765799510040) (lf 35736342700049) (lf 35736342700049)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 1130496974353940492) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3441009) (lf 1071933684510818316) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79791760533807327459983364) (lf 1116978477548142603) (lf 765696604954247194) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 7516930072) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901283135817486237712) (lf 7114276922) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 206716307144792) (lf 1130517867491098672) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14027202705) (lf 7516667915) (lf 1044957170749915178) (lf 14027202705)) (node (lf 135802102669463) (lf 918820091930968092) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 8265096218100487585864) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424537) (lf 882790193923571720) (lf 3424537) (lf 3424537))) (node (node (lf 711654513434574986) (lf 116555749425163) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 7822320301741961707564) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 136347495825498) (lf 15369789603) (lf 15369789603)) (node (lf 3375437) (lf 675616915825278988) (lf 3375437) (lf 3375437))) (node (node (lf 1008911880453079196) (lf 954857684640038936) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388921925) (lf 7822338321638029361206) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 1130514567077117972) (lf 15906676909) (lf 15906676909)) (node (lf 3219847) (lf 693635712381304852) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 100064886702104) (lf 882786896731209748) (lf 286731)) (node (lf 1876101) (lf 112155286781976) (lf 1876101) (lf 1876101)) (node (lf 121510062301381) (lf 8486511180285328752694) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407076245678) (lf 138001058578458) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 1116987274916986924) (lf 792721501253402656) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 774704903854850076) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 8486403099391829803072) (lf 14295916739) (lf 14295916739)) (node (lf 140754267504860) (lf 138002265997386) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 46730922074117) (lf 105562176880704) (lf 12348751942) (lf 46730922074117)) (node (lf 4094124077) (lf 8412724189696705167388) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 1026932871938129996) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 96762929217544) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230797) (lf 1117015860944044043) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172896167502018) (lf 94565114265644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012121219142) (lf 137999045009434) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539291) (lf 7231871351402665394188) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 126452897726488) (lf 828753600967917590) (lf 1335435)) (node (lf 162730942447624) (lf 105560230330392) (lf 162730942447624) (lf 162730942447624)) (node (lf 6376005711) (lf 105559156588602) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 1130525562998865952) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 1008906381418037302) (lf 909828290939273254) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 9150404801462079504412) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112082825364) (lf 9150539929242110165056) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178761) (lf 76970511663112) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856606773254) (lf 1035937872303685643) (lf 1044946177378304068) (lf 10256632915856606773254)) (node (lf 1581121) (lf 8264961094718503436332) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 116555346821204) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 122052099489800) (lf 3309873) (lf 3309873))) (node (node (lf 6375596055) (lf 1117019159478976523) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 900819985864540214) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835899593) (lf 16844898312) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424615) (lf 101164465717260) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221666949) (lf 954848888546885643) (lf 828750302701420570) (lf 13221666949)) (node (lf 26941055131661) (lf 112157300195352) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 1026932871938015290) (lf 53331750412365) (lf 53331750412365)) (node (lf 974903) (lf 138000118366250) (lf 974903) (lf 974903))) (node (node (lf 5435957261) (lf 116557561364538) (lf 127554489614374) (lf 5435957261)) (node (lf 12416606357) (lf 8265006121918684200988) (lf 12416606357) (lf 12416606357)) (node (lf 66526426865689) (lf 1035933474928508992) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 747680004065902600) (lf 3326223) (lf 3326223))) (node (node (lf 10330573015638421438472) (lf 1117004866834595916) (lf 127558247759960) (lf 10330573015638421438472)) (node (lf 5033746499) (lf 1116987273641410604) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564941984) (lf 1026943867054456922) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227973) (lf 7231790286609372577804) (lf 3227973) (lf 3227973))) (node (node (lf 87046201075363972919820304) (lf 954848888546885656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979607107) (lf 8486367065097252634678) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941613) (lf 1130514566540247052) (lf 1941613) (lf 1941613)) (node (lf 3539313) (lf 6272568606372032331796) (lf 3539313) (lf 3539313)))) (node (node (node (lf 352267) (lf 94561892663303) (lf 101165405093914) (lf 352267)) (node (lf 15906218125) (lf 123152819290136) (lf 15906218125) (lf 15906218125)) (node (lf 123709085573325) (lf 1035951066443415610) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956185273) (lf 138004279984176) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812127763) (lf 136348770959418) (lf 882802288686039088) (lf 1812127763)) (node (lf 1107986675685277846) (lf 918820093004709916) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12765570287955624935450) (lf 9150593976835685220424) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195163) (lf 101165807435784) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 123154631229530) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 918828888023990316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1035951066711900256) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 828747003226963980) (lf 3211601) (lf 3211601))) (node (node (lf 1335331) (lf 94565113888792) (lf 1335331) (lf 1335331)) (node (lf 51132727140421) (lf 918834386655871030) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129856929895) (lf 1130488178931875862) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441021) (lf 720657308937617428) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 9328607256) (lf 81369766608916) (lf 548899)) (node (lf 88859811120685952352403462) (lf 125351036928024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323533) (lf 1026920777712959542) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510795824) (lf 1130517866014703642) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7527046286980775231620) (lf 864791193073483830) (lf 127555698163744) (lf 7527046286980775231620)) (node (lf 1450033) (lf 774704904928591900) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 918839883140268096) (lf 1744981) (lf 1744981)) (node (lf 210014640652382) (lf 138004280246352) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10182981046451145187332) (lf 1116998270033264704) (lf 127556906319946) (lf 10182981046451145187332)) (node (lf 4094009373) (lf 1026906484061798428) (lf 4094009373) (lf 4094009373)) (node (lf 6510338139) (lf 1008918473831350348) (lf 6510338139) (lf 6510338139)) (node (lf 3424553) (lf 114361557975048) (lf 3424553) (lf 3424553))) (node (node (lf 990879889489084556) (lf 125353386180708) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172895966150788) (lf 1008900881645305900) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726957799) (lf 138003608412254) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408225) (lf 828755799320117260) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 9329049624) (lf 792716002487304214) (lf 1597603)) (node (lf 58826892337187) (lf 954873077803057176) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731147) (lf 105560230330426) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 138001058676774) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 100064618692662) (lf 127555698212902) (lf 1695883)) (node (lf 105564995961004) (lf 954848888547131420) (lf 105564995961004) (lf 105564995961004)) (node (lf 16577716375) (lf 105560230543424) (lf 16577716375) (lf 16577716375)) (node (lf 3326217) (lf 675621309442588680) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 109960491827272) (lf 127556502880324) (lf 819742003734659206)) (node (lf 106115288670369) (lf 819749697698054188) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600517712) (lf 8486511196778003169364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244351) (lf 114355115524104) (lf 3244351) (lf 3244351))) (node (node (lf 14966595743) (lf 136348502524010) (lf 14966595743) (lf 14966595743)) (node (lf 44535120437257) (lf 1008906378532044854) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 138003608223752) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3441003) (lf 882782498684698636) (lf 3441003) (lf 3441003)))) (node (node (node (lf 188423) (lf 1008892087766876188) (lf 6272640667264605274138) (lf 188423)) (node (lf 11068532859376786292748) (lf 1008922871206674456) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843418185) (lf 116554273030202) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130743) (lf 1130525563669954602) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288604689) (lf 123154631229498) (lf 101166478835754) (lf 3288604689)) (node (lf 1499191) (lf 864776897878818844) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 1116998268758130752) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277077) (lf 82468069883912) (lf 3277077) (lf 3277077))) (node (node (lf 50031738724379) (lf 1008922871206674443) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 864785692495446060) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 1035953265466703962) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 666609716570521612) (lf 3211591) (lf 3211591))) (node (node (lf 123705863954589) (lf 85769020735512) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291233317385788735498) (lf 7527172402059630149686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 1130485979774369812) (lf 7315742765) (lf 7315742765)) (node (lf 3375481) (lf 675621313871790100) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1400971) (lf 864785690750451723) (lf 882790194058133530) (lf 1400971)) (node (lf 3288719399) (lf 1117018059967332376) (lf 3288719399) (lf 3288719399)) (node (lf 123709085524113) (lf 125351439925306) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905708339384) (lf 130854232694894) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10403094675) (lf 918839882200645643) (lf 96762929397808) (lf 10403094675)) (node (lf 12953526455) (lf 8265096193911231774748) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 1035937872975020104) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 127554086502408) (lf 3375389) (lf 3375389))) (node (node (lf 51129237069837) (lf 9329000538) (lf 51129237069837) (lf 51129237069837)) (node (lf 125907571876035) (lf 918828889097732140) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603345246266892356) (lf 1117015860944175200) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3424597) (lf 7674539165976971395084) (lf 3424597) (lf 3424597))) (node (node (lf 1368227) (lf 864791188308672536) (lf 1368227) (lf 1368227)) (node (lf 51132458639373) (lf 8412670160794827784246) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 1130500273559961622) (lf 7584211023) (lf 7584211023)) (node (lf 3359103) (lf 1044923084412551188) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 112159246352408) (lf 5903651740395191353366) (lf 1204357)) (node (lf 819750800901554310) (lf 136347495383064) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8117504253868195217548) (lf 1035927977370370102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 1130534358689366042) (lf 958547) (lf 958547))) (node (node (lf 647185) (lf 918834388870463542) (lf 87966836375584) (lf 647185)) (node (lf 4362477613) (lf 7084369465202851627036) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632852) (lf 918839884616663104) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303889002688) (lf 1130534363252768862) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10537312389) (lf 954873081225707592) (lf 15570763864) (lf 10537312389)) (node (lf 532539) (lf 85769424027676) (lf 532539) (lf 532539)) (node (lf 6376087583) (lf 1026932872743518284) (lf 6376087583) (lf 6376087583)) (node (lf 3195179) (lf 909834881834975240) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 1117018059967332363) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 1026915280557473836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 137998775795720) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375461) (lf 8191120057635816423436) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 136348770959384) (lf 882787996242837526) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 1035937872303685656) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 109957203165242) (lf 14027448523) (lf 14027448523)) (node (lf 991349) (lf 1130517866820010022) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 100064887177270) (lf 1044942876830105638) (lf 1433759)) (node (lf 1466419) (lf 1035913683047759900) (lf 1466419) (lf 1466419)) (node (lf 16510501014) (lf 8486511185782886891584) (lf 16510501014) (lf 16510501014)) (node (lf 3260685) (lf 792714901499052040) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768329) (lf 954875280517398604) (lf 127557308121158) (lf 18143619768329)) (node (lf 106115221553312) (lf 918828887084318764) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025212065) (lf 1026937270387376212) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408193) (lf 130857453862920) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 136347495825419) (lf 1318945) (lf 1318945)) (node (lf 13960290500) (lf 100063074795574) (lf 13960290500) (lf 13960290500)) (node (lf 59930564976683) (lf 1130485979237498892) (lf 59930564976683) (lf 59930564976683)) (node (lf 3244399) (lf 7674755338759085572108) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1368199) (lf 85769020735499) (lf 6494019610548032061466) (lf 1368199)) (node (lf 11879686315) (lf 1117009263874179096) (lf 11879686315) (lf 11879686315)) (node (lf 62128917192777) (lf 1117009263874179130) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 1130511270421233712) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 7114014727) (lf 1071957877793341482) (lf 11879456909)) (node (lf 101717107957927) (lf 900805693421453340) (lf 101717107957927) (lf 101717107957927)) (node (lf 103972048137830297449857048) (lf 8412634141893413404744) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3227927) (lf 1071939182068416520) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 1035944469373550603) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 864785693569187884) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 126450951569498) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 5682272791614206427148) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454621) (lf 94561892663320) (lf 123708011454621) (lf 123708011454621)) (node (lf 113263389532298) (lf 8412616117599299239990) (lf 113263389532298) (lf 113263389532298)) (node (lf 7315693645) (lf 1130496974890811412) (lf 7315693645) (lf 7315693645)) (node (lf 3473785) (lf 6272586620770541846548) (lf 3473785) (lf 3473785)))) (node (node (node (lf 80999653353768227677749252) (lf 900814492802809900) (lf 909811793030365210) (lf 80999653353768227677749252)) (node (lf 385067) (lf 136347495776280) (lf 385067) (lf 385067)) (node (lf 1008921229322190992) (lf 126451354222650) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 761917) (lf 1130525565414785092) (lf 761917) (lf 761917))) (node (node (lf 12013723795) (lf 105562445135936) (lf 999895880608448560) (lf 12013723795)) (node (lf 136352328261814) (lf 954848890426392604) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321741) (lf 954875277229064268) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 91265370996744) (lf 3522845) (lf 3522845))) (node (node (lf 51129237020685) (lf 136348770959450) (lf 51129237020685) (lf 51129237020685)) (node (lf 117111747322053) (lf 8265096202707324796972) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307766132933) (lf 1117018059967381604) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227993) (lf 6125039685380314759180) (lf 3227993) (lf 3227993))) (node (node (lf 11476983971) (lf 100061598367768) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 9150539923744552026166) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 1130517865746268182) (lf 7449927759) (lf 7449927759)) (node (lf 3473791) (lf 747678907909849108) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p36716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b6e3438683068a154496cc28d254d4b268ff92b1259203dc8f880bf018206ec701869525af182c70252c98d0e18cc2568c5b23fe4ac495b92c30c6a0b5417e8a1b190a133c70052b1977a0b6c32788e111ca319c95b92c30d06286c9648343068a0bf464292d70212199462d8121023a05ac95846658c7e121c26784f70cc94b5e96a8e210272377296ac28b23e94b265de8a1b11ca319c95b92c30c6a06fc96481b302da05a407b81df05aa31c417e851709ea321431f84d52306120c29c52c9977a0b6c09392b7258618a43198e0f1c120cdc964829325a74a8426152d18c8e198a967c26903351e1e3f68786a59b05146cf52cb828a3682958d2b11c0d1f6e3ee87daa5731b340534df99bf247fc70747758fda1dd295bc32f25724ada964ce1f1c1a1a5470d918b1c2e4b1e3088c82a58b2d2c18f8b5ea5874ae461b52bba5762d2a960ce1f257f1a5470d52bda5722ef295dc32716694ae6193831f17a14ade1918bbca56b077c1a252b38b121812958c13f1b414abe03a8247048a00cc05f91f0a55b06cc91851ff837247fa955c07501ee06340b5523b81ba48ea954c13f0276376c9188dbca54f110c30546d38da61f9c35852a59c16170470a518fa31e3682951c6330c52130a950c4490c154a7e22180c4a53b1124293529b887238ea8fcc0ad016647e294cc2d31b394a5e214860a8e5f1cbc2ffc0590d961c3c05385ff042d1c763f2871ca52b0f7c93c83e500760202949c1f10b1a085a948c7d50e194a3e07786a4a51b37d46ef8da7251704ec094528981a603346cd52878e0a1ace3ea86b2a50b015c09552838b8238f2940c13f039549fe21d8e3a8d4b015c352527d81b6029a93dc0d3019a48f49028d9aa4f301e41ef8dcd080a3a1293bc0d701a6368a93ace3d0b1a3a0a939c7e70d7549c6704858d1c2545e6313868122f21f42903c5730c4e481c3cf526f81c249b6024808e8e171c2c935c7e70e3d49a60cf8173014e0204933c6c50fca1ae2932c5f118f9481621f9204a4c710dc21d8e828d4f1d7c05386a70d9d1a8e35192618d92029a92fc34b24bb029c1cf86c924b71f543ac525980b2016c71d525783de092292ac58d24a148160399204a4a706440f15251869e0e92927c033049149369188e24a49710ec7304a7994f217ec53e52498dbe04a2157c2af014d491e03c843f0189490692080a6a48b1f5436f52438dbe1f5436452418d961cbe8dc81288d4b029c36486a30dbe04ba157c6cd055e1a94397523f80da01bc705523d81b6034c6d9523b80e606448fc52398fca1b6a90ec057243948de05391fda3fa1aba91ac7c10de548ce0d38128a463062c910522f845239c2916c7e70ddd48ae0fc8248a3330f9420584051d163a0474c805b085a0d2c1d492271d3e11142938529233148a63f28754a44f10b402d81ab014e1b243518759073948963f386c6a4471c040e6522180ea05a28fdd1fb02e601cc6ea521f815a0ad290ec0ef2437029c90cc6c9242f1a8c36f812aa42b08a4723521381ea04da908c6e10f821c3a907c6db0fca1aba906c11124171c0c904c7e70da5481e3fc87d0a40b10141ef51af80f246ba901c6a50e2148063f687b4a3ff01d407e816ca3fb1f9436251fb82de05c40b98ded1baa47e6023808ea3ef10e474551f583ee087a3e4c6150d571aac3e451f38d0e18cc1c184aaa3e301d40b651ef86fe080e28784aa84030804101863c8d5b16b43384665893e1de433286ad0fc147b628081c30a7147ae0ab8180a3d30b0c16a51e78cae0be433a51e58cae1a6c17d8674a3c707ec01c51e185522e7a8efc1f9009208428eec48d0a22048425651db8a6e47663ba87ed0f2d1aa635487408eef1f743bb47858f0a1fe437b51d7820618f2374c6ad0dd147563fc8784a3a7077c2aa51d1806600d42b642ad8c6245fa0e3c2ad038e0cd28e7c28f0485473628785e5071210728e5c6610f3314dc241c7db0fba1e6223cc4790162120a8e4c5870d1a12aa8e3c01f006a0e428e2c68b0a120d040f351c38d3216ea8e0c0ad0162149a8dfc0b1018207928dec3af1e6100060048005000210b41d7839d025646ee3ad91b98f821b828dbc1b70a4d46d605b80bd007146ce320857723631a043d187dd0fdd07ee0fd81fd0c7946be22283e2a35b195433851ab8a16108a25ec62b0c6e12f233cc69b0cf146a6329867688d310ac23451a781ea04928d2c50b084d07b605580b903d1079e0f680ad03cd468e2f4868ea343150c8cfc44109014676071919b866e0aea8ccc39d232f11943aa91958fca1db28c9c28d0c191306260862d097515262a485470d1d46462a0853d0d1d463e6d884e71b6d46360db81e303ca1a7429f868e87b701e41a983daa31706dc2a191898882149a1edc3ff087e0f6a8c3c493092a461610782090071460e32584d50cc946062f4863322ff144c347517d89f20f2c2ea917b89d61a043c291798ff21fa28bbc5d5079617228bac63f0cc615cc8b9c7d90f431fb43d0517184aa45be34087290f961fc28b6c63322d717a48b4c50b0d1d459e31d862d03720bba8b2c4f9079613c28b1c4f509d9458607d8105032911de238847701891fde3fc87f682cf04140b3515f8c7e192c332515d862a0c5c5b0515b95ae0c4c54c5159891e124401c51578bba0a9430d5155842a08aa330c63f0cc1) (ReplayFast.packedGroup 6 0x1a54721431d9bba4adc09386350c520bd418e934f018202fc318870f0e32182c70f92710b4e17c460f470f833a04fc0688283037e030405f80550d0601b407792ff25de1b8436f87c10faa1c3c3658737068a029c196860b0612055c9a88c070be630226eed2b7269e0c7409f819d00aa382407792ff24fe4bbc36f8dc502de05c43ea8ddd0e6e47e41318e3304fe4d4e184832ca56f4d3c16d8e09256e05c46ee82d31c6d4d2e06080bf0c154ade9a78e09027e067405f80b300aa485c184934aa4ff4d3c704806d063a04fc068819d017e02cc02a81730396485c38383090f8238cc35f8245049600ec03f521781de01b436d815c8de305bc0e592170e091b6e90b86f0863b0c8c197813f01a24d3c0ce8055063a1c3c704806d25fe1b6c37087e50f821ae4365927f014e4d3c704806d065e034405680bf053238d493682b51b8a092c01d9352a4ff0ccc93f8e348e1f4d3c05680bf04521c3c15d8e0c8e1f0674114813f01a2015403692ff0dc21f04365870f264e4ada9aac5890c1d4d4e0b9807ea6a34c2472d52b7833a030405f932103e209f40538217249616243078e70863b0cbc0df934f0d0e065c18e92b700da1a1c0df934f032e015409f819d256e4bfc11486df0faa1bc4077816f017e05749a8932104664c329a8c0bf25b54ade9a780bf04524b6c706431d8d0e06fc9a7819702de04fc0688127033a030405980551c1201b407792ff0db61b8436f87e50f821f5435786cb0de205740af831d1c7a0f7c902840b1c7638fc71c83b1007e019a18ec06d033a18d431482f5256e0c741e680a6a69f06ec9a6d1ff25454d2e9158e32a693182c7235347807600f46e292ab1bb94d161438e5aa6870b5c8fac0bf017247d29a0c3ad073d4cfe2c48220a67b14c4235533b865e0aea99cc0c1017e4cde2cc860ea66b10f48fb5333863e2ed2998c055027e04b2997c6951cb54cb63e08738a6574c247115329815a02fc06880c91b8609a415c5327815a02fc15d5325864e231a991c32f04960ad2966c0c701a203247038dc1066e4b32912c019014e489435047238f2a1c8a990ce49263f01dc91546cd83e21b3419683090d2a4c5c70f46cd8e6e1cec3ea87950e1a1b3410b80a70b1210f48c991f6a63b4c7470f530983f24c2298ec3091cb51d3e3ea874ea6371cf43af531980e60984122527f885249fc7239317851a182a933d267014d4c5636380a6a627029c23591950d894c4601e805501a205c4033930f8da60442986c3091c914c2e03b8deaa61301dc958530786120572981c05501924c0a982c0d1019238949368dc2a60701fc03393018d661af297fc0ef02514bf6184823aa5eb038c97a52fb80be4b5297ad1ff0c6a18a497182f49bb701bc11d47199172376438c92f51bb54be696892f7845637e43ef52dfa5be029a97ad1ff00ea18d43148685036648c417782f51bd609c4978c0e3066e4b8a968c63f25a105a603a868705160ad405680df02d247c4470c0f703351c666ec91ff00ea22e431a87191bb606fc0d9816903120b5447082f919aa2eac97987410fba1c5c9784dd78292050c6eb52f386260a7c19a47198c7e37648ff80751172376c0d981690312238496887df0f961c6496292f18c6a18a4978822b04260bd2978c29f0546334a354c6a90e2d4ac614482489bb722e46ed82f725614bbe02a80d10342072c09492cba48a1c12954c07502d21a1c8f880f7033601ec8ff92a8a56337648ff88b90c6a18a417752a9a552375c0a28df09bb737648ff88b90c6a18a41778dd9259647fc95891ff1bb54b269588ddb9be204ec1698ddaa563051409f82d31bad376695892c91bb14bb607182baa5d71dcc974c73d0d854b9e16982eca5cb1c8c360c7950d814b8e14582baa5b7037c13482b4a4db01cc06f826924d94ac67078da1256222e496d92caa5c31f6c3a052db82121a1c09d81451bde381c0da82e31c1208a470680e303c60664966c26905794b2e50d831f145d4ac608488e1117137ae0ff828f0491238631a82f705a922e645c8deb25c2376447092cb256137ae45c81bf25c223843438075259a37ac0dd8169033601ec96d92b12552367296dc8e125c222e497192cc9bd7238497088b9259a0c9c96d8deb0272281296dcc07037e4adc96186950a2e304496d8ded25c704e495852cda3fe375c96692b0a5bb0a2c10f51fd8cc6386634087d90fda1faa6fcc7cb0e3122e645c832711c122e645c92e29bc7029c8fe8066917322e445d8c0725c2238496e92b7258637e46ec81b323e205a401981df1bc6304419b85171bc237ac11485271bba030c10f4df991c24ac445c92dd256e4b0c09d81491bf20cdc70c88bb180e47fc0d991f11bee05a4019822903be37cc608821f0a2e030c2938e029173238419583291176301c45c92b7258636848ff81b323e248c46cf816901d2366c0ef8c110a2e36ac6db83370a4e36a421480cd0d494b8e9708e071bb647fc6f88da302762812970d2c923fe03dc8f881bb25454b7e3e086caa5bb0c9c45b52c985a6383a958c3271409238695b92c318ce238495892c91bde4b7407a8137036a06f470d86950a2e387c96d8c70a5bb4b2495b92c30d0e18cc6ec92dd18e212b470c8c5b0992286a96ed2df25ba316a96fc68725c2065496f52e183be4b7e50d810d15814b7634386330959)) (q (ReplayFast.packedGroup 6 0x56e90b815b036e4dc26cbc4fb0612170427384e9079e08fc12083d31b2e1a4418b935ea60f380c2738dfc8db71a54744415ba6e6056c0de9217269e0c74985923f033a01547148dfb260e03bc09f86daa60f37ec72780ef260d056e90b815b02de38a49bac17324da37329b9d21726e34d2c995ce890d2a3a2a966c5f118d1485e18e934b269e4c2c91f92cd033a01549a180a72656485c9b7c1b5036e4a8a9b6d3591cb54b5696a933b85a60bba995d2cd26960c749a780c1017e02e4059935d07c64cac1a98e10a42f4d3c18e930b247e4b340ce805526964d0c05386c90faa1b7c36287e50e024cec9b68e5b242e388a9b6d33b269e0c74985923f259a067402a934b2686029c36387e70e3e1bbc0ad80ad017e0c240ae80130476092c15c536b87ca0f7a99dd34f063a4c2c91f92cd033a01549a59343014e1b2c3e0873902b64dac184933aa6d705bc18e930b02b6388c0b9926d1b8d4da61f28464825704ec095536780aa04fc095533b863a4c2c9a1819d015a02fc05c81f72675485e90b9358a677087c16b933b06594d960569363817e0ae29b0c225056a0b5c197832ca647015405386cb0f821ce436487d50eb21b1c3f3871f075a0d2c1cf8589044208940f782d704764c8c196535f83ea07cc2f19178a6bb0c74985934f268b1c6497fd2a51c3d0f5e2e083d6a42f4d3c18e930b1c16067402a81bd1bea04fc97f92170636072a9a1c27f26894cae36487d50eb20d2401b8055075a4cfc1cf531385ae087a966d34b063a4c2c9a7819d00aa10ec21c842d24c6387c72d8e9f1d3248140db81bd1baa0c247188e0502e604fc90b52b787c639428fbc53126251cde359877082b7056c06080bf0e6e492c3058e709cdf05cc5594e27862e45e21e7c27f0612005400b8163079e090239bd34f063a4c2c91f815b1c9209fc0ce8055014e39bc36487d50dbe4d3c0ad8e0d063a067402a93391ce21cdc71286951cd606f46fb813f01de4d0c0944737836e10f634a8e6a82b7030405f860b0e6e0c74985827902b64d3c91f819d00aa1a0c8fb843d014e4adc3648e071c460d143ea8309186e1d642e08e26a56f06dc0ad831d261609e439b91f7269e48fc0ce8055014e1b2c3e087390d2a4adc72b8309259947de9a7831d261648fc0ce80551c624c740db8e9f23ee029c36587c10e724b369a1832c8e6f0c74985827902b64d3c91f819d018202cc02a87371c3e38c498e81b5036e381474f80ef23ee029c36386c90fce1f54377875902c6139c74983e31d160d241a992c9873a0eb4740473780aa4d3c18e815b261609e491f819d0e6e4d742e0843d014e1b243ea87591c4f10f406080b300aa1a542fd92c9036e38ac1f18e2906920d4c1cf83ad1c4d4b2606080b300aa3a441f18e8906920d4c995443da59a10f49644737a47e376439b935d9c4606dc9acc6951cad1cde0ce83090d2a1cdc38f87e70d8e029c96692c9887606dc7444737853e08fa0adc15b05520c7406080bf0c161a0c0df834502b609e496481f7063a4c2c9a7931d1c3e067405f80b900aa087c73c82d705c60cb47028737027e03bc924c7d524914b2618e91f5269e0c74985923f033a01542fb80a70d961f0439c86c50fca1c040df82d7065a17c46ec8cb70612055c72581cb05c64b220adc683037e0c7406080bf0c160d14985934f26b20a7c65c8c3919a608e472d8e0b0d2a056c0ab83271cae06f46fa92ef827e4bba9acc31d2616030405f860b04f21a0c0df8345269e067402a8333247e0abc61c8cd30bfa4c72931d2631d1610cc74953418d8a029a994c33306122cea18ec0c1017e182c18e4def8612318218ec31d0d9b0a1c1418e46863b37bc18e81b50d9a02fc05993291c8e38c474f9341269348ac72d5341a69e387c036819d00aa47dc05386c70fce1c7c37780c1015a02cc18481f10476092c8fd815d02c2005400284e71d260f7c1f18e8b07ca0d4c9348e811baa0eb490292271d314ca66f786cd269e1a547218e1b2652395c184934108763a229a0d3291cae07c49a78e1b00da067406080b300aa029c36386c90fce1f5438f87590482170474883e31d120d241a9858d26574d0473f5329817e02cc91552d79c1208a47064def863a06d4366934f017e034406980c901aa381c7178e311c4a370c7169319240a388c387ce2b061217042738c66863b0c7406080bf25ae0c7436686951c051b3618e934f0c6a18a40de82f51bde37cc1148df7261237d4184934b1c0a1b3410a85fb17791b3618e81bd1be608a46fb934b269e37bc9848df506121b3431886290b4e31f2366c1bd063a37cc1148df7269638149a78def261237d418486cd0be231fa366c6310c52169a18ec6350c52049c18e870f26920bd436652cd887638a2366c2db05064d3c0ce80c100aa08a49948e07256e383c706833726124b3444c86cd1c154ca611482db0506067406080bf00aa01b49ac8e2526524cac0f88309065a1cdc39c87d50f821c342ff821726aa38c29acc229036e49fc9ac8e73066e39aa9adc12109611f4e3f687d30c4d4d26197870f063a49fc9a493588d831b043885359815a02fc11482bb1cd54d5e0f88309049608ea9a4c1b7015a02fc11482bb1c494ade70d81b71c0d49fe28a8127254547e619193328e1f02fc060870f269137765e48327185d1c3e18e8e21036e) (q (ReplayFast.packedGroup 6 0x15492a52d58b1a0e92917c3c92456396c03b8deb1c8e4d44917522b889248ac964c2930c1548ae2248e2f26ba4e1a74ec433085a39449b78e8c9cff09e41418e349c5f112498b470f81de1a8e16d86a487931a8c38783c91c5e39ce73f806d03520c247394e7f8192035496a4e739d3e0a047398e89087601e402a80a70d8a1b243f287d50d721d6491592c91cd639fc74e8e95240a10fc9b58dd29d3b18442fd8c829cff015405386c90faa1d6436387e70e3e0e7c00b834b1d3a08ec73f81f70b0601441258210a59339cc74f8e8908760a0402a80a70d8a1f9436487d50eb248ac02f86c70fce1c7c3b6815b05164e5c74a92c9271a162411081ef0bf60902964c28100f20d2400b83e104820f942f88466a4573a7c744843b00aa390c2c683a29c5f1c3c1e48e5700f237ac7218e2f259139ce74483ad076239fc1ed8e949c5f01e4144922a87931a8c3878e9f1d220f2406880d3019238bc7358dd31b2e395c2e0830927260a2c8ce8e72a73f17d464153939c863a7c31886291d124d262d393198b1a31f26cbc28926310f263878e910d461c3c74f843700da01540d48287014e1b1c3f386ef0e3e1d8c1e4930b1cae17041848d970482004c0ae43c98d461c3c74f843700da06a402a8287014e1b1c3f3871f1c860f2472b85c1061207c412043c98e1e390c3518e9f086e01b40d48055050e029c1e492c9845239aa1e4c0770d8e1f9c35086c50fca1ae4387806d00aa0a2498c82450492374c12581ef00764e5403f83c902aa0062387c6a327261c3c9a492c8a6d7093c9b55349835601b49d2828b273e4e941459348a74b4e9413f93a726931a5499a827f00aa029c36487d50eb21b143f2876d0d723a2c738934900f2485c74c824f087e4dae9b59394a74f1a540ad9397266a015405386c90faa1d6436287e50eda3a2c9a48e98a73b02c415d52c9a7261a8c9ce807901860f8c1a9834904e64cd40d5806d00aa4b2405393a58192035434a9216a5931a5436487d50eb24cd402a92c91d154e8e1d6839ca72f01e49cb539d8d464e4c38781ab00da1a549ce53a186a6037c213539da73a032406a9216a73b09fc99a8055014e1b1436487e50faa1db43ac93991d1601e499a815b26923a649cbc43f01ce4ade95b83e2a69301541d880790a2e0e74232834907ca0f82913c5f10bea49940ab8b1c8e1f4e4c03c86a3266a06ac03680550d0a4d24061827307be0f8c1f2803700460d241a9939726160a2c7278e4d1c92489c01f83ad01a61c3c053807b0d8a09c43f2874b06de15bc1085397a6924e5c144939ca73f034c06a938b240a399a9cec6a327371a549ccd22f1c8d4e5e351932ea6931a8c9c9869526914e5601d8082a69301e49a453938d46139c9bcc6951d251a8e351937927264dca9bcc6a327264a9c351937927270a3414993919cd64e3e1148e42a6f34de43055389885601541a79388a71b01549c4c3b1073d4de63518e911d2a1a8c74483b1069e02dc21580d500da01540d4922b1cae09fc05386c90faa1d641cf92698b12181a351d37924d20a4c1468273018602d427381ab00da4e0c1ef920507fe0f8c1a4938b0c0a16249bb805508721a8c9c4538b81a603246e5538980aa1d641cf83ad1c7208a472f53879c924e161148e32a7070a4c146933ea70309348bc5379a4d20a4c1468273018602d4273933f07c60d249bc537f8eda119a9bcd37926fb38fc1148e66a6f3489c9bbce3b269f08a4730533f9cc64c1e1148e3ca4d34a9c9b9934f04fe4df427381ab24d201b402a93071d1a03bc06a842f014e1b1436386c90fca1f9c3ea876d0dde1c7c3ac815d0c163a3421780d5016e02f40588e8307624cfc9bc823aa69f139c9bb934f00f2111c01583e2a6fb4a9c9be5329849e4ca29bec05d24d24d3c13f93730c1601b42738e8d01aa06ac02a842f014e1b243ea87590d8e1f9c38f86ef0d8a1f943b6805d016e02c474183b1267e08ec9bc815d26f700541ce533f80aa07bc00b81f1073e4cfc71e537982de1a1c342824b26f2023c04a804b08394de6746842f1b9e01f428b8464a69f139c9bb9305269e393a9bbd31f1ca149a69349376a56f00ac062526989ce0c249348029004a00ac05d80bd04924ada9bbc309063a395a9b9c4470c1549a61849269063a393a982c0770522092401b844707c549a618484e702ae0564036815b00aa10e49349305089a0394221936f1ca21c3c03c83df019200ec06283e5010209cc933530589ce056c34386851b8201e422383df07c600dc1a48353084e4c1406e9227018a0a4472952698872139c0368055269e1134221936f1ca2388c387807907be034401d83e524d209cc305536f88864d76148860aa69f139c0ad86870d0a370403c844707be0f8c01b834906a6109c03d9305244e1c3c1488248a44f01b406a83b1244d4c161398279018a092406f8e489b83394418ec077052248aa0adc0bf01824d3c0ad80c901aa0c746e08e17240a182c9ae431da6de0c7296acdd3240a3a5290bcdd5240a3a62387ce571b8e394c27392051ca10c760ad80d10192370c06a8e2d240a0c749858e23269638c40698e25269e02e434386350c521c3c71781bd260a4b540ca415ba69e485c0ad8e12a6e33a2c7149263086205cc93c535f8612058a8fdce3123f60c241258163002608ea367c6cf014d) (ReplayFast.packedGroup 6 0x1d7e9d3875f262e4caa9d3c75f00aa05549d3932aa757390c34a8e46a74f06a421480c3016e01b42238e831c760a0c05386c50d8e1f943f386b90dde1c7c3b192e907a200241e793579c9e365c1228dcd0496020a974c283016202dc03683e507ce0fac73d8dcd1b2e012c7279357012549d60d4806d079e4c24727475f8ebe4c5c36683b1085a01b402a81a9014e1b243ea87591b8138867198d971b8937be22686830d0e15440aa8e9f1c624d442988dee9b830e741d18349069e4d3c93a8e928ebf10b4226806d00aa06a43af86cd0896029c36487d50eb21b1c3f386ef0d8a1f943b686af035202c405b83b1085a0554036815b00aa0e741d18349001200541f0806702c6057c1f2830902de11949a88529038616340f28e208ebf111c0d480c3016e0ec4216806d00aa4e9c053827f05063704719834f1b2e09141ce8dc504961d7c1f592e927294e9e02a86c70d921f9c3ea86ef0eb20e749c9c1a902aa01b400a834f02c60c246e05383814e1b1436487e50faa1abc3ac806700120e72720c43b00aa39041a4834f269e49d42de83a2a69f01e41f14e41887601541ce83a5076616347205349845238ea90bc2291c7d38e636487d50eb20f261d880550791370e71592ef1bf90f261a7839c852b4e4c13d82851c6905561e4815501a2035414a8e85231638a2622c4411d090a561e4815501a2032406a8dc300e6034c712917b0612031c0ad86310c5238e49139317052a485c2d3920507be38fc205858d1cfa0efc622522780be0a2c0624e398792111471c4dc39ba2462c6e142958c6218a498b85a7052a462c7158e311c42170498c42959d1a3a642e082949c4b38948c58e66a2f739bc8c58e231b2e370a737cdd11b2e394a72fce5b1b2e375271cc15501aa0324069809f07920154220922b1d1a399c6e8834f1b2e394c18485c1012e1f9c3ab8063273e0e7a04bc6ef0e3e1d8c04b42958c6218a49a48e3e82ab0f240ad8e3906120a54222852702aa397c737929523324b248bd85fd1d15466621892c91d1539be1e484451c7639bc98b934e9cdf11140a886870c6218a474585a7086249e4742807b23164dc40cb92271585397e0aa83c9052a111471c830904fe10ec21691992592372e03c844507c60d4c0ad852707be0c2411986830d0a4c5c9be9205231611cc13883451b9639f46248b3d054a30a26e5c68702a2065c72f8dcb1c4a0eb4737519980f20f2422283e306a6056c29383df00da05443438e812332485c74c83ad231611cc71881971cdd05561e4815b052a1114293852900f20f8c1a9834907be0f9471c827f035201b402a80a70d8a1b243f287d50d721db43ac93831cf600fc0aa8e3b252a39849d29279049e020a9d2c3b708c94a5603c83e306a600ac1ef868505164e5c06280df2349055614a8079079211141f1835302b6149c1ef83e5069238e413f806d0352015405386c50fca1db436487d50eb24e0c73d803f0d8e1f9c35086b90a5207c400c8155252a3a1c1dd8464a70701541ce8e7d87660eb473e4295852a364c74183c91c720a546c9830908560f34214917b26e74c5c931517b8d063a14730918b1c520d14747c333186d364e219842d24c63a349c192a68d234a1c0e842959c7209fc0d4806d00aa029c36387e70dde1c7c3b182950d22025c7414691852a0f241a88e8b25921a426c6c28b0c151a461e48e3b1d164d3c14686908e1f06a4036870e8d230d443058e8a86a3112474542959c7209fc03681a900aa029c36487d50eb21b1c3f387630e3e1bbc18483c90a2a0a5404b8d930b7a0d441ce45bd87663a3a1a8c71f0dde01b400a801706a20574120823b09f60c5c2de917a89d302c4271c0c30571025e184827f035201b427484e3079e17041e9824111ca08fc1f285e3002607d40f9824b0d2205740b7831700fa45e46c68049012d499693a8e55a4ca31fa14ac3c9052a395474992b388924b2272ace3904fe01b40d48055014e1b243ea87590d8e1f9c38f86ef079e4e9c1499372852b4e9414a933e8f6b1ed43f687fb0d2d0a5671c827f00da06a402a80a70d921f543ac86c70fce1c7c377823307920f3c72a922b245e0a5495983a4a74f38e413f806d0352015405386c90faa1d6436387e70e3e1bbc1e483cf1caa48ba9d2c3c9274a38bc74953a59c7209fc03681a900aa029c36487d50eb21b1c3f3871f0dde0f241e78e55245e0a349b9c39d1d370ecc74d522f80aa48ac1ce83a5076616243078e9aa45711042248e989cab01549d34e3983520f24036922b00f211141f180371c7239346f5930504920a249bb843b2731393603c844507c60d4c0ad852707be054434386831c9e393421d842d075a396c729920526e6462c2398dc7032e0a34711834502e639241998ac69c73111403c83e306a60d2401b80551caa37ac98282490d9a0a2405386c90faa1d649cc937700aa0e741d283ad0b1a38e272ac44500f20f8c1a480551c9e39543ac87d50d92029c1399373268548ae1e4922b24c648bc14381a900da015405386c90faa1d649d2930b1ca2393c9d4d30b069e395602a839d076639529d3c3b107394e96917936b26124ddc14381a927274cfc0368055014e1b243ea8759069e4b541ce83b31c814b561a78055014e1b243ea875925a94dae143806d0352015405386c90faa1d647288e331c9e)))) (q (q (ReplayFast.packedGroup 6 0xf2439c934300da015405386c70d921f9c3ea86ef0e3e1d642c58d99861236560aa806d02c631a400982a304751ce698687391ce1162e7248e5b0c22358c34a85fb1cae4e242228e50879306a422380c300da01542c58447052a4c2c061832900da0154724827907910a560d483291b2a1b3414a823300da015405386290c62169c0aa8d991bde08a47218e47088a0c2471c92649bdf18a431885a71c6a4c34738858d18c93666194939a852b0ca406180b71b2a4e1c124803700da015405386c50fca1db49908d99052a48526ccc3b107c20f9423386112731365619484491b2a06ac9c84d95888e030c622c32900da015473f83c88b1709fc1e4ce3f014d0ca60ad83c905160ca4214858b188a182c99a8d8d9cf63a22622c58b08520a2c2198439188a4e5c9b94c459d2a3a3494a85268b1710a4216842b274e149c94a8e82865306a42c5832907920a2c985805f02aa056c2de860b26a2363499745bd988a1b6c74584431d09162e19483c905164c2c0aa806d02b601542c5860b2686029c36386c90fce1f543b187591b2a495c7398527252a3a6c2de834f07ae48ba6cac3c905160ca42c5860b00be05540ad8e871b1b0c2446a8695018a039c74c458b86520f24985806d00aa162c6c69343014e1b1c3f38763065236341e4930b02aa01b48cd8e730882111491583d71d19363622484431d29162e19483c92616055402a8d8d268601b402a80a70d8e1f9c3b1871f0dde02c419483c90516017c0aa8e870612319c991816302c21a543498e81002a004c07980f11b323a641ed823b26f20c5c2eb85c30b160f426c6c06d088e110c7468d951ca60d3c13f8309014e319c36385bf0b861a4c3f386ef0e3e1d8c0b18e2702c10ca60d48329079236346f792c926a34c2c0aa815b1d12149c74592951c9e0c2463392cb8b823a0a6c6c32907924c2c0368055076237bc6c69343014e495e36487d50eb21b1c3f387630dde0f24985815500da056c02a8e730a4e4a541ce8e9b002a4d7a739c15500da3a7c72b8e7307ae3a426f7d25706520f24145930b00be05540a8815b1bde038c06288d50d2a4c726f7c5150d2a37ba92bc3291b1b36341e4444ba59607421ebc34f07ad0ca61e4930b0652112c0aa8e8b1c9e0c2439cd2cd18cd112e0d483c926160ca49a1806d00aa029c36587c10e721b243ea87590d8e1f9c38f86ef089602c4145805f02aa466c1848163002a004c9c6823b0b12092c9b0519ba616395c2228e9b8d921f543ac930b27523942225c32900da015405386c70fce1bbc226851508960ec405880b707920a2c02f81551d0e0c249918c3f02c2058c34a8e8102de03a407683531bda0f84027837f02493a1e34a935086530f24985815500da0154224844703520ca46c88e4f1d123a0c184827f18ce029c2df85c30d261b1c3f386ef0e3e1d8c0b08163079e389e1e88507002603cc0788e2704750ca603680551d0e029c13f83c926160ca47254e87888e3a1a194c447089202c41e4828b261601b402a83291d0e029c8cd827f1c450ca622683c92616055403680550d0e1a0c0df85511d0e029c194853104fe395a194c32918c13a1e1e4828b1c7f49a46e0c6c90faa1d6436387e70dde4e4c9c6458b8a0e45e21e4c3c90b1610a46e093171c7e39ee214815b0a4e05540a8868724c63a1403c83df240a0f6c8c58473032e39ec9b88e8707722b7a71fc42902b6149c0aa81510876498c74c807907be4e5c1ed8473051239f498e8c3e9b83370499a8e9f08764caa6e0c429262d162e2c583c91c7e06a4036805502b64c5c36680a70d921f543ac8dc11c821b143f287010a4e14a4742918b1c523a1c0a581cd02de4dd26e0c0551d163a6c6e04e3f82aa18c43148441089248ac6228e3f0b4e47ea2c5d257262e4eac0d4806d00aa495c98b86cd0b16029a974c0e724e9162e36683c902aa18c431485a72656162c8fdc58d1abe17c46b0458b8d8e1f9c38f86ef035205540368e9f1b323a649a880e7061207c4633816102c608ec632869323f603b407980f104960c5c2eb858b22f237b40bb923b1ba9495e1e492e90d9a495c995536b9d2a1a5474c52578c6218a42d393ab035201b402a80a70d921f5438680c3016e05549b5858d18ca0c2419386951cae495c10b536b835201b402a80a70d8e1f9c3b1871f0dde055474f8d991d324d4421f9379061207c41e78c6702c2058c11d935787a216fc2e186930a0e03cc0788e26a5d3030c0d483c900da015422384431d1a38fc742834f0506029c36487d50eb249a41d24d978eae1d7e3f3876287930f24214842d08624c5c74543c98ebe0f2498b86cd1b2d49d603b82890189365e0ad931700da06a402a80a70d921f543ac83d50d8e1f9c3b1871f0dde1b143f2876d0a4e14a47458e87077611941f28d971d06373603c83de9b2f0554036927507d60f5c6e68d971c9d0f5602a83b11b810f260d4875f00da015422484450d9a029c36487d50eb20f5471d83c91c790f5603681a900aa029c36387e70ec61c7c36287e50d72111406180b702aa4dac1d883511d064ba41ea83d10b8200249ab536b80da06a402a80a70d8e1f9c3b1871f0dde1124222815526d63a0c974927507a14dae03681a900aa029c36487d50eb21b1c3f386ef02aa4dac184937ba6f6058a9b5d35126124daa9d3c42f1d11) (ReplayFast.packedGroup 6 0x37f46f3806f007a04ec6f14dd58c6a18a46c88d9923fe0f5405e80b702b605b401980c304424b74177858904924d0c1d880d50852018402a832926da01bc05386c50d921f943ea86af0eb20e7c004919d2552019a1eac0c3016e056c0b68033049203dc07491ff00c21c649a6844507aa37060d68e051bfa1cbe2e08df487ab4d0c06a842900c21c6402a872f1b8201bc05386c90faa1b7c1ea80550b1a38146f68dd385b64a2a397c0d50852030c05b805502aa3a4c71e843d1bfa1cbc6f34dd19c6248c46ea472f80de07c416d813b0e5d370672d858d1c6536660308e1f0e324c249528445257d364e03092c09b230a3430592d900c218a431984491b2636446cc8e169b2701842248329085202f405b92d91b2a0a340ad80550792384c037827f23fe05b40538dfb01d203dc3648de50faa04ec36f81291b260b6c71d4d9180c2112422386290c66364470a8d99a3fe130a6c8cd91261601842248329085202f405b92d91b2a0a340ad80551b3247fc0b6803301d203dc1108589271205543ad827f0f8237d46ef86e1025536666c8930b00c21124194842925b236541468e0b04fe0a526c8c06108920ca42238429016e4b646ca828d02b6366471e843d1c2a0a0c0378d909b3301842248329085202dc146815b1b3205b401982491b82372e13f82831c65370696c8d95051a0a526ccc06108920ca421492d91b2a0a34704828305291ce603a922102da009c07b873901893656030815b01a2032406a8e2d1ba248c470b4d9380c2056c02a8e1323fe05b46fd803301d203dc6f2813b02520b5c96e4d91a3fe05b46fe80e90d451ce606f80e30335162e91486ae879301840ad8e130792393a21ec06102b6385472883c9a49e05b2194c1ad0362380c8ff8e1a852b49a40aac05500e21a9c9c440f18f9e1d243a3833480c3018407880d301aa0a5406881551c4a10f20aac0f10192035414a80d11cbe45ec0aa930b26b1055607880c91c42034406a917b052a397c0aa82950c6218a42d391fb26550a5614a8443262e03c4069806107910a5607880d50192034c7338e6f00c30c24078815500c2284a078c29506520554341858b01e24cd42de87390612319c2fe8e9f23160d147188c65866630ba078c29501e20a4c94b40f181e23644632858b0652055434183091b26462c1a28c2f066638a26c9cd93271e31926c9c29518ca08a494d40f19b2231942c58295087210cc078832902aa0c246ca8dcb1b25365611986851d2248141388dd3049e2d0a6c8c58b01e23a1414a8429259203c421984391d1a372c74a4c65852a10a496483290b1631947304d8da3f23772632c29501e20ca421984391cc6372c735458b852a03c4194858b266a16f4622843b1b19311672d80771bd6485239cc295266a03c474c8e95087639ea2ded24b1ce1162e14a858b1c9e10e474e8e4d1cad162e214935c87930c747244295852a03c40aa806d00aa06a413c80a70d8e1f9c377871f0b160f2463285bd04f206a4036830918ce23540b18161188a004c076816f0476092c127927925961ce2632c3c90b1603c40d4806d00aa0a5413c80a70d921f543ac86c70fce1c7c37781550612319c46a816302c2005400980ed02de08ec125824f188a1ce42fd83a48e7337b46ea804d0e71311663392cd1d310f261e4930b1c96393c1e4930b01e2394c2c58e5b035201b402a8295065209e405386c70fce1d8c0aa868318ca47e46ee834523163112632d30b00da0b5c171928f1be9311634a8e728b1703c40d4806d00aa0a541e48279014e1b1c3f3871f0dde162c14980f102aa01b418488d502c6058400980ed02de08ec125824f254e37a46e892c9009a02c4047458b85264c2c72984430c1e166472c43d5a506391a1e4c3c907aa38ea1e4c3c90b160c2431486310b4e0ca40aa8c6718ca17ec9cc473981c2023a2c5c3c9035201b402a86cd014e1b243ea875907aa391c7198e4101864c7a1eac22905290f260d483d5079209fc14a815500da015405386c70fce1bbc38f8229061223540b18161002605bc11d824b049e49bc6e243d5852a0f249b7938487930a540789216852b0ca47308329035201b402a83c91ce20a1c05386c90faa1d6407883d526160a521eace711cce10f42208e4087930ca47308329035203c4733936f052b39242c583b31cd103c619480f1085210b48cc8e61085a4d22079c30905b62ed2078c29502aa03cc1ea930b01e2184463483091c9d03c607883d526164d0c036805501e606a405386c70fce1c7c37781511cb64c746ca40f386520a5473040f1852a0554036805507920f5498592c904f2112422381a91b223a0c7448e4f014e0c243638c670fce16fc2e186930dde1c7c3b183cf02c60f4400980f301e20fa49c0823a87ab0a549a483c98652398214ac1a907920f54985934300da015405386c70fce1c7c37786c50fca1db40aa83290e720a541d8815b1b32396c308846b0d2a14a42938e5687ab0f2414a806d00aa1b341ea81a9014d0f5636487d50eb20f5221ec43d1ce10f2614a92c903520ec40368055079209fc05386c70fce1bbc38f8d990b1701b402a832904fe029c36487d50eb21b1c3f386ef04660554986937a87930ca473f83c9052a01b402a80a7270a4c1414893551b810f261948e49260a0a4462242958352055419482952616)) (q (ReplayFast.packedGroup 6 0x5821ead267010505860b083d503520d421eac1a91c5e0ca21e7ca9d06462ac216ec69306020c1c6c740f38c6a18a417a80611b4a367c8c780f282c308cc0b082dd06a34bfc6ec42dd80c218c43148da51b6236ec18485c10b4e4c646d74161a62e01846d0844900c20b640b08db685b301846d84161a4b210a41198dcb247e05843f386c70eae1e4405384e724b210a496c80611b6636bc1a782d90a410586224842902b71d8c38f86ef09ce01846d28d8b03e20c241e7824102b6058c9ab816085b311841ce429580c2368c06c8db2846701846d3415b8476004c0f881631c7a139c721412b8f821b5a030c2d900c2056c02a812b00f208cc98586e105ba0a5404d80a503460ca42228527269e0f7c388834906a60f948ff8e0d1c26387c7038e7d0a860e7470b8755232a0f5214ac07900c2056c14a8e8b1c2605b401a83e3088a1b6a14ac07902b60d4414a816d006a0f8c22292a287ab0ec41e4c61108cd0a56030805505290d46030805523fe0a56706923f1c3e034c21d80a70d921f543ac8295269e0d241a993a31c210b7622392c884670b649bb82d9025608cc03c815b06a205b401a83e307aa10fc222936a852b11146c9423380c2056c223934f006a47c496b412b80c21c6414a8233261610f48ff8dc1052a08cc985843d00ea056c0b680f701d20b641e491ff00c21c649a1873900aa04ac7458dfd1bce394409d806f05ba17f405342dd80aa4862095c29504664c2c21e807502b605b407b80e905b20f248ff80610e3236449a180550d0601c4397812b014e10d421b83cd085637b474f8e990276462c1a28e310666289a095c0610e324c2c39780550d921f5436f812b0b823662095c6c90faa1b7c02a812a84670a5416c806102b61a1c342835100ea47fc0b680f7046606b40d183291bee38146fe8df1231648c46ff84231b7e380430883eb1bae2942119c2d90e7208cc9838e6084670a5436682d90e720d4416e82330d8a16f421b8c448d8b4abc125807100ea056c0b680f701d248840b783c923fe015405386c50d921f943ea86b90dbe3654114934700fe098c6e24d9580aa37dc6f08dd31c690b7616e8e8a8e730a5416c80610e321ce4985843d23fe0f246e093431b29370e19981ca9b2b10f403a815b02da03dc07491ff24c6018438c80551b2a01c405386c90faa1b7c3978dc30b8204ae0958dec9b8701546ccc12b1bbd1cbe3978e049b2b01547288dfd1bce01bc09d921a9b23398c72485c11ce11ce616c82950d9a1ce431486310b4e498c0308e1f1c2a38242c68d91065639526c8c07100c2383406992d49b1f13942709178852b0a5439cd1ff0e2318a431984be8793056c06880d3249a4e2a14ac29525920b641a8c06125ad0a5616c806102b6015405b80bd018610a422184491b2a0ca41a891ff02da00cc07480f704921b8414a8e611d0637ec6f280710276029c36487d50dbe08a409493131c750a5616c80c3016e056c1a8816d0066092437080f723fe01842248329088602f414a82210b1216641e446e184fe09e472443c99bc63a5a14ac2d908864df499f842905b239fc03084490652110c6ca80c305290d4603084490652110c6ca84290186383470a8e171c2609e414a42d99b22056c343868506a20b64985828b0e72374421e844d00f20f7c1f193a1244d0b661a8806102b60b641e4807907c6384c01a816c87930b646c886cd06a2018438c815b1bd21ce41448e8b259647fc7288df5035a0b7603a815b02da03dc07491ff00c21c6402a8071086e17047198ddf1bea04ec16d81290dc21f0436580a701a2032471192311b8d0b666c886cd06a201840ad8055079201e41ef83e307ca00dc01a834906a647c47088e1f1c1249c401f83ad08760e943aa87570eba1f943f387950e961a84388836f06da4ac403087190ba6156c6c78055247e382c0f8929300320b7416c8489240d0f266c886290c660f248ff84be8e731a1c39c443d80c24d121a8cd9100c20d446cc8329087a4c2c9a180c3017a36449858dd123fe02dc0ad816d006603a4910816f085218d431492dd05ae0bbc6e193971b2a37fc7298dd580de1a926e1c0b10186018438c919d05760cbc6ea8deb0b82370a6f5ce0525de38c26eacdf525de388a6e8c0610e32056c70b8e1f272e4a9221ec351087a366606180b700c21c640ad84412456111470b8e8d02da170401982491ca510f66c883510186056c21e939726d510f603083291b221b3406180b70e32056c1e491ff02da00cc07480f7049210f406880c926da37442e08e2b2462373a1e4c0610e32375470f4351885202f405b8d9100c2056c02a80d51b320d4419483c926164d0c6f491ff02da00cc07480f71c9e37ec6f2806f0276029c96e86c905ae49221e4c0611b320d441948d910d9a37aa1a8c0c3016e018438c8351088a4b2c1e44deb81aa10a406180b702b601546f491ff02da00cc07480f70492393c71d8dfb1bca01bc16d813b248110f621480610e32015421e806f014e1b243ea86df1bd6170471e8dfd1ba6379a6f5c0551c0a37b46e98e46887b10a406180b700aa10f47198df500e20b6c0539243251937a60308e129bab4c249524d99818602f405b8d9100c21c640ad8d9923fe05b401980f704924d0c1ea82210b1237542228dc11bc70ec406a8429018602dc02a8155087a) (q (ReplayFast.packedGroup 6 0x1f5436a47618fca4d023a4c7e50ec11d1e3a487468e631d24398472d8e921cb238dc7490e351bfe3a486fe8dd71d24375479b8f3a1e6a3c6c79d0f191de63ce87788ed71e743b546fd8f3a1bf23d5c7cb0f711e963e587b08ed31f2c3b447958f961e92313c7f90c4d1e4e3fc87b28f071fe43d5473d8e7a1e0a3b9c73d0ee51d4e39e87528f231e543e147818f821e4a3b2c7c10f011c1e3e0870680331f9c00c474d8fce1d32340c7f50d011d8e3f986808eb31fac34047558fd21a02399c7f10d011a863f786808c4f1f4431343198e660c6200cc6a100311cee18481a904fe0cb239cc0ef00ae48ca39ac05f25b91cbe32986ac8e53195433a471f80ee473a388c0e52341024e0398092843f017c10f43dd80f20f721f0c07907c1089e02f82268447017c111422180be0882112c05f0449092603b8248848701dc121424580ee0912123c077048d04de02e8136812301cc048408f80e6023a04ac0730129059e03a816682cb01d40b2416b80ea05aa194c1a906511c360308db48de701846d946f180c236ba377c0611b591bb60308da48dc301846cf46df80c2367236dc0611b351b5e0a581cc8d9b06d4364c05d24251b1e209847c8d771f2c39445c3882e15222dfc33b0d1e179410843df8d3a45a21a8c05d036a04da18ec31d02e605c47a9431d9f0a05d47f842dd8d3a45aa153c5e908390a86072847c82db1e5439d415b8d160d02053c73d0ec9025e3f286ec802f0b6400b809700c2056c6d88071036648840c4816f246247fc0308da91b3e4a246cd8d9d04f2015c0d6804102da01fc35d87e70d8e1b6c0538db3086a462c6db416d80c2092c12792af1b4d056e0308db1002e056c98586e10d060d1404b807123fe01846d492771b3e368c02b81ad066605b46ce80eb02720a840dd8db7086a486a150c06123fe367c02b86f1244105b60308da71b52362c34292ab01ee366c13891f1049e4b145ab81bb167616fc2e182dd1b6d056e0308db1012e47fc31a862905ea1a0c00b83451b1a054445c83cd00e239fc8ff82a100c236946d492771b3e368c16d81ad014e1b243ea86df253203ce07581390251005e079805f012e47fc03a86350c52005c0d9816d00664b74177833725e9005e04b91ff02a218d4314801705de056a00bc09702a2005c0adc8b901e64c2c0308db11b4e056c2e08dba852b00d41cb401781e60a2c02f809700c236c40ad8dbb002e0f7c0b4c075037610f200bc0612616369c2e0843704fe47fc6cf80571b46068c038828b1b660a5405386c70fce1c7c3b182f702d2092c11e801707a60fac96d8d9a82b7056c11d40f3812e01d407981b302da00cc958809701e647fc31a862905ea06cc91081892462054445c91ff0c6a0a9c16a42d980c236aa153c3371b1a018434386851b4a36c46cf8da705b60f2c2e082a71b764b6421140f3812e47fc31a862905ea03ca153c31d17890a8602b80591be503ce0a888b923fe01d40308da51b62368c6cf828303460b6c0798dbb0b82369c1448249006647c40dd83de81e701c402c8061051a4b646d982950856029c36487d50e1a03cc10b81ef03e209246d340f3851a49a204bc0f32616025c1a882930c0e166470e409785b2025c079930b00c20a843668daa854301846d48db11b760a848c582a68d9b07dc149805f0c5218cc10f82e325a50b6604b82d901e51b16071828b05710b66071828b05b20aea1f1c1b501890b6603083371b55056e14585990c0d025e0308db101e6025c341834502b5073e0fb821082b74c2c0308da90dde4acc0ad409785b203cc0e7930b00c236ec6d384370b820c2463380970fce1d5c6d78437069e237c64185f50749073e0e780f305164a8211dc0611b71073e1f180f326164b640308da706121b32079c0f308c10586148860e81e70b640308da500da06a40b08e7f01e608ec0e785bd0e32016421b918b247a029c36487d50eb201848c58db300b210dc6d7834f0b1a0e7c1d78db4863b0c7c36242a780c2369c6d983090b824b1a150c06107bd08ee0308db102c203cc38c823b00c2368a11dce7f00c236942de81a900da035c02c8437014e1b243ea875900c249546d741cf81e60f8a0adc0611b76369c6d185c106123a3a079c31d269601846d881610dae073c11987190612462c0b08e7f035201b40308da501e6463c6db805903e210d40ad87e70d8e1cd4053823b054e30ba11dc05d061206a4036832f26a60b5c09b80e902c61bcc3e08721054208ea0e7c0611b4a1a0c0b083450dae110c73f87110a4e14a40e7823306121cbc0308da31b6a0ccc61b8c2f079630ac20984731b5a30a41d58dae8e5f058438c41cf80b21a1c3428271032e073c38c80611b464ca46cd471980c236a20e7c1a900da39246e38e2302e6033419981cf15aa2b3438383cd25bd1b2e36580a68e231a0c0b083450ddf01846d38da91b46463c1848c648daf058436b46db885649f236bce7f035201b40308da51b66369c6d4805901b610ac18481f1014e1b1c3f386ef0e3e08ec125824f1b3601cc02486d7247603746ce808f01da05bc0ae46d786121a1c34186cd0892155429346cd8d061a1c2a88061231e36dc6d98da30a623182362cbbd176a0f2c5d8469380c20b6c6cf45bd80c236ea230c0611b4110f6073844101890f8e0308dbb07bf1a546db4161a612) (ReplayFast.packedGroup 6 0x1a2c1cc8de487f343c4084892f00da01c403583f91306396c279883112be143c288894b10ba25cc22a8e590f161e3c3b486ff07f619f40c24e5b8732396c717cde512bd220617e872887f31bec4d783f911023a6418b831310ba24240ef82fd06850fe64978e9b07320fe44c885e70d1e396c31984ab12bd0fe64978e9b00e201ac717868f0b9e17a44a589a913460d941fc4e2f873224bc3198e2f09560d9c4af4e9980e201ac03789a90bba0a8c12c87250f263a6274dc5091062257a1ccc3991cb6257c1c4899106be38be4d185d30ab638bc747c5711cbf1e743db47678f563a6a1ccd0f112960e643b385071cbd0fe622b8e2f1cd20fe23b3c35f00d601c44a58e8f07fa1d9c3c9915b80e201bc74d439992960d7c038806b12be140c1cc8e8f07f90e6603680710ece47548ad438f871e008c1cc51998e664656355861aa31f0384049517b8096102c8bcc353072143c649790f112be396e03680711cb6456a150c43f0541457634c868e9cb726a43c587ab00e201bc74c483189e6396c4c18e390a1614343c4894b12e621743bb8363090e20c42514e5b80da01c472d915b9c5625ca418c10d1061396e4b987870f2e131427985171cb614da878c06d00e201ac4b98e7d09e6143c284894b1306115472c878b0ed23a3c1fd4ff18a2e13d429c46fb8df63ee63ec92d08df71bec4c8920113463a7e2e98e2e9d3b1dd43d085710c4a127237dc07100de1bec3ec92011d3726a474cc9a31cdf17447374e6780da01ac73381829d0b0e2425846fb8df624bc3238e851306134433045c98bae1d543c985c89d2f19742614e958cba0bba37dce8513061bec3238661098e257c746c3831d0f12342574e858df63a147468e871d270e0c2594e918d3a152a747c5db13513a362848e8792be3a1c3334e858c8e24bc74286609d171ccc3d585ca9d0b1bec265895f1cff142473ec48d095939ee3c987248df725cc37d84fb09ee39ea37dc10900da01ac73e867d0df6061473f46fb9d021bea73ece851cfa2174744c31111b93a1e26788309d0b25cc084863f00da01c403587550ec6475437e8e2b030a39ea741c6a11d031f6c9684e7f90ba39f64b981090242257c41884cf1ca539ee42e812112bd39ce72a849e9cdf17c42e44e6b8d3a077c1a14e698f261d9a733c1c31061398e24186609cc30e0c8e44e5f8242217272dc45f1351396628b84ee9cab1de43f086609ca701b40388e2b090e1e24727c777093d39361b7874d0edd392e3ec86609c931f6c24f86230cc1391e22c8e438bb60fea2b3c5670aca00e2718c5011c61390622685369c7f01c403785d10b9138ae27b8e2a83af07740eb80c49c7b1f6c8af4e3b854a096271cc06d00e213cc28489731c56257a71ace190cc138be038806f1c5d38ce3ed87b69c6301b40358315038a060a717c55b0b9538b634e868e9c57121c2784e2980e603740624e2780960242712cdcd269e0d4c8d24e23a4e61d5a3eac0570faa46ec0974e2182f201fa70ec50d0335386e01f83ad073e385e2c580669c23383487b83b921dd38361d683b321e1381e7e1858d1f71381614684430c11380e0dc80fd02c938062f484248aa702c4057860a8a9b154c345854c9bff06e409b4dfd835a0b6c0944dfb81ee06cc0c481649bef084416282d49be7033c02183f3010537c615c80c308f937be07382b89bdb15b431e4deb8a221a3a6f4c54903cd379e19e868e9bcb12342554d8b84da362a6f1c3390d1d378624384ea9bbf36ac35e4dd981ce0aea6ebc42f0ec1374e2a181ea9ba300ec1db83f31b97019c6e2d301010137060de81369b7f0a3415a4dbb851a0ae21f1c05d07c536e605f81e29b6f0a049304db58a1e1a3a6d9c48d23dd36c629a84649b5f0d2c1ce4703a4e61c0a6d6c7f1072936ae9229284822303b40884da987e602026d3c50f0959369629a81cc9b4748e49424da184de1a3a6cfc037072536760fd82109b374a1491c86d09b331d849114d958ec24dfa6c9c49b0225364690681cc91bf237c09b4d8f86960e7a2e1c0910b8607a26c6c54903d5362e20b809298cb1d1c3404c458bb21d625dac76d08c929468d8857091bf03fc16a42ad8702179415685868ff3160c1ca47f581c2104c04947f381ca07923f8c35706aa18f23f7c04904de106c04947ed81ca11ea39cc13f0e711fae077812e85e7197417642eb85d618bc17947218e424cb419643d580d60f522ffc2850bfd055621981548fd301bc97e47e781aa4e923f2c42f26790f5e03883d68e1f0a0c38747dd80b64a4a3eac43524a11f4607693108f9701ac98147c38a224712079c1a101e51f060d093668f7310b49c647b380d64e523d8c3bb2379019e02a80668aeb19042ba415d80da0572041c06b010508f6037823c82bf01b40af416380da058a1d0c05b07410e7e02d839e80ff01ac03f43d380e20f4a1cec05b07390e9602d83a48747016c1d1421780b2085a097c057025d04b602b812c8253015c09443d180e20f42040c06b0101128632184a0894b190c25244a38c86128a24fc643093d090603782408cc718fc33146678c7e199a24ec643093908fe037823e8f5f45748ad45778c8215da2b8c6410ae115ce32085728f471f743d747178fba1c5a373c7dd0dcd1e763ee87a28eb31fb43ac47278fda1c9a37cc7ed0df11dfe3ea877e8dab))))) (q (q (q (ReplayFast.packedGroup 6 0x1e844a692691292236c42d494d90c2253446dc31110ad221617e9277112a192c44288cf8fb2198a442c80710e60b4c92882fd24ee225441088470c9602d40398077005e01d43d0821f0cc61f7c6fc888504e20a5c19b822b1c7a0b6c7e4817102ea3d82442c5cf0bce239493488da90430b4c039807700ea064c0cc8337102f1a34138480785fa49dc7249251016a00bc4038895043e208441288d7110a25dc3ec8817119d25de03980750a2204840cc482580e601d441248178eea192c03c807300ea221427e84c70fc21e6c40b88d5090e199424e8109032606640df85130a7623341f383f31eca0b6c7c84821909a18fc42383171042235c2808e19110b192c33148538cb212fa426c5d711c92086423864b109a429c46788d50d3a2084347850b119a01f403c8073102e239408683cb1ea5213634e864b0a122354347882189f60c5c2e791fc900f0bf493b92511042201c4428077016a00bc10f80b3015201cc169899b066e07947d0850b12ee2134429807d1f2a3a9c1148f8a90a701e403b8843206a214a4cdcf811335221605a824b01520ae44424e3d80e601d493e4885900e1a2c92882fd24ee20841a2823912ee02cc054807300ea0b4c430883303ca14242858963129a043403e8f42900f494417e927710420c3c1258e49100e0cdc71e8fa1047222127d0c0b5005e087c03b807520ae417c1148ee29c7b2084184833b0d1e007419b80b5005e087c125807300ee0b4c10885bf0b0238f47d0807700ea05d403e8fcf1ff60b6c44f4f9580e601dc7ca8175200538f603b886505464352442c8bb10c2192c19d868f0b9e007401785bf129a215e28391fc900f494417e927710423fb44038fdb061e092c71e888510ae055c4b788a90a0249c242bc30f00ee210c42b88650c960a8c33191fd21161f7c29991949fb708e44bb484d909a055c4a1480780ea201c11c82d3106621844c481c3203e3f6c09d8ee0900f01dc03a902100ee01d482682d31f023f7c09c8806a4e3192c8fec63f23f93fb634e824b016a02a415c83449f0301dc9388f8102e605d47f64f81a4e201cc03b8f4902e23e02724c079002d38f6125924e92ef25dc430482180e601d441088258a1a077c0cb4821904a2084289928a904b02d4017821f061e18fc2f192971c7a14444128e49098e460e35087db0ccd392603c8077115e25bc81a89889c7b4a5c2f1830f0c7e01cc03a8199021204844128e49105622bc2678e3d0d41392631f84c70ec61a843bc8e48904b18fc41288a512b238648c1529780e601d4279850309fe0664090895890430c3c31f807300ea208444f894523061f6c94b86a109e613f40cc8121127d4a5e2eb894ca52b0f2c275529389924a3e243849e9f933f247a081731f953f3e7e783091f9149de93b88eea14f00b400e8124a06b08e41e5903505b6429a946c3cb0b954a2e039807505a60662944c68d032d49f693e82db1f92407c0bc8f5ea507164c31e527d80e601d48258fdd02f23da293cc7330d56184a3e4c7c90e6549de19388c4a4e301cc03b80751ed641340bc8fdea4df09c4933c0b524cd49a62ad8572a4cf02a415d499b864e210a4bbc15712ed22164cd89b50bba22124cdc5d10bae222a4cac9950bb2174c4da4995932a17444cd52658bae22ea931c4810845496628b84eca4af00ec03393010f65495645284c7115d494601680b3026d3dde0bc81711eed493e05a80a90571493635587329c9f393c3504e358c7e38d2925c1751f11492614781ff0441483e9078128a4870a2c91e523f80de09d495c523d83ee088221bc437069e16341d2523b8b1a0e8a919c071086a1d82918c28303624982917c143025948ae28584090d1d488e19b82b6a437038c0db80c4a43300d44d491590249485e2ec894aa42b15dc909d1730cc5483602e84c0a40f156c2b851fb80a236b24a3d1fb12320d9c4a351fb86d20d8c49551cf9c66171a8e2c615237b1aac3ef51a1869e10cc1d98e179c2e0e728cdcf5702863d028adc4dd0e7a1ada878c2291e8d3a6e11490329d33039406e8f549d2700ec1f580809d130ec41d14e67849e01fc9728dda9cb71e6c3b14d93808a364a729c49b09b11b4e1dc849b00ce1b4c0894e39820647c2717c057243526be0288038935315a44d1c65b0c7920063c688010f161eac2f885c50bfb188434b426d84da0af606f8092856f0af405782b68a3b14742fe86969323144c046819a930711248c949738bea18524afc7f70d2d252e2ac8572925f164442ec7830f3d20c634d868e8ecf142471646fb8a1212aa22ac0f702c90e6637d885d1d12456c3dd845507321ef437f806d00d61bec42e8767030a04243c6876b0f5624bc4c18e3910621ccc321895e87331d9c37e806b0df621740368183037e1e341cc892f130638e42aa89a908e6176c4a5492f8dfa1d9c37d8e6710b91d9e37d885d09f625ca37dc6fb13221d9c4c1850d12e601b4038806f135217644d18e6f0ab61edc3dd879d0f1a15c4715835f1c5d2426314868e8df71d9c4c186fb135e1a641cc85af23591d9e4b9806d00e201bc27a8e590ece1e2a46ec4ab0c6e161a418c39900e201ac2598e9306be0dfc4c8894b0bbe0ff222ac8dd0df626bc34d831f12110fe6070847e87331bec4d783f90d32260c1cc895f09fa43c4084892f098a394c4b9439987f2) (ReplayFast.packedGroup 6 0xee41dd9129227a4acc94c50c581761a74862914b24fa150487c527da11643d41dd90f6a2971a7405d83b1076643fc2a0908b21f943fe87f914aa18b017c86283b1076608a486685412191431602f8229218a15047625179904e45e41698f16a01b4b6c806868f0afe49f2806c02b0036403296dc02b003612a4963c50b07213c5e78a8f19075e3c5a8bcd195241a017c2a08543258e3c5477c8f1922f21ca441d864725a2132c3eb88230fee169434b858d105d4b6679883ab1e494b1e1698826a4fb169493e85b0a56700ac00d840f09520e4294cc68f251f104423e5277849e0f52861c0bd0056256e9a78016927b251c49e836512b5406627b928ea02b02f4055840308f94046015801b072a17941c8500d872a0e442f292c6a01711f42f285ba92bf19844af87d69faf0b4c8864fd585a6443a762c05f218649dc860498da27e0eec8a14827904e3b144c692b3202926364138ec520320e9c96990170772402c762805d1faa405c0a185431fde00ac00d8e7f072240342098fe103264b647a84827931a0ecc80d898d259a3f5c03288269faf0e9c4c683ad07660ec47eb500d817a02e4055802702ca1b1c70e4fd79cfe3f5c3fc90109faf39fc7eb87f920193f5e36f805d0056006c2a08543201e3f5c7fa9299072204fc2098ee11eae064c7f392d982e620124c6c98d232a195434c8ec70ce20eac96b8ec2931b4b3476383ab1d923b0c96b882709ae263296bc3a71cfe1fe296ac75b24b646e4930800d25094b4e1d3904ea59b14a48ca52cb8ab6174c2b952c98c6e18ac25f52c7804e006c8bf8124a4ab15642b845a58cb249522d0c5a50c561682962c50f1cf94b0605c80ab03d54afe88f83b322211fe6015801b0ff1414695f905102ea3e0a95fc17902e23dca959c3bb202d4ac609f8fd6a5570174814813b1fdd3a16246850f1d094aa63238696a53717a404684268d4f1a9c1d2521d834e4872770c0b9004e45fc0b24eb99d4a3aec75081731d713a9694d8ea502ea3b8294dc17902e23a8a455d29b11554a9627e8538a54717842bb529b88be22f2711ce2301014a66015801b0afe0e523b1c65705f61d8a94bc5e70d1d220634d8880a113195c17c9088a5270aa419a528b917a08544d34e1b8696386a93ec65524a949de02f83af07763bf244bc897055222f2932cf3d0b1a3cb27e6ced1027a3afa767c05f00ba499476781491f99499602f8143027a3af292ac05d091a12fa87fcdd921fd43e66ec90f8a32b483405e80b90a4d45e6777805d21b33c640a08ed2a1ab085c908812ea1231a3c28885130721422e05d80ab0575407e80f8ef6a113017c02e82c305e1415e2b185a2a09f02f40558480a06b1ad43ad83b1073a0024033502186960eac1ce501fa12208a48444e67818202c40f546f5816202bc30746bf881608061a983dc82bb080410f40078612093c003815d000a004c73340078dea48d439186bf0fd2001c03f500389ce058a733c2751ccd1fae0d387ea9ff703740c5808e9fdb124c1ad863c9fb709f410b44778a96483423b4fcf832e387407b91f09f931ccc3d585c49f4b1eac3c54fa180be088401780c49f2b1f643d085708f0b1e140c14f8b891a3d8632e863c9d1f123c1c94e5b86ce481a2a8c50d0aa11ed62e885171cb6189431187b50b89396e28b85d11002266a724c3671d3923162b188c49c7b161c02891789c33197425c49ab8bb217c42ad8e8f0b89266e27a851709d526262f7855f0b8925662f4808d04e10e1e1bb838700710a5600f8294929b1784189829f04b920861a082970c2918264108608917f0eb485648af8bf61642304c2510c1208342d94609816a00bc10f88070c1222fc42689aa8c13201c05b80b500f201dc45790dd222e18244d285c1224522be05a8807016e182405a802f043e2134457912292931e743e348af8bde22ea426c215216d211e32987638d3619ca128c763115e23bc40388950c96198c423863f10e621343ec875911d221cc05a80a900e601dc15c82a31f4a094486948479292235c412884709f623524a4c4f511a9236e86e8fb1049e43aa3b1c3270ec523162d585869167115c30948af8d36201c05a80a905720d02454c0b701521202452c63b05a9216e72d853890871a6c39447638ec62314410c69b100e1ca23b1c80710b61d8c4108327108622a40ab807700ea418411c88ba910b11cc2aa482192ee209403c80771042144c4a2896f131208e41e590d890db1de424e4821904a256441588af0c9601cc03a8199021219944b7476390b620843b1480f8a26108a3b1c807064e14a4187863f24ca210c4bb9255114a13f43b187790f36203c27e807300ea21b40df8885032521b627e807900e614ec4598513113e22a4243886d093922ce27e807300ea0664442c109252622a2410c807064e22a40ab816f0a5202cc05480751042203a436c3f307ce3eb2410c1e50386413a403d25105fa49dc40388851042216e193886c9043236c4a6885b041a22cc2ec882110860c4443084fb1151218632391fc90b7236c4a680b5005e087c19b820d1042192c16986630fb21e844a4885b0bb249a4430494d816a00bc10f88bf066e0b4c0398075032621944a4cf81061238f246dc07300ee09c42e7868d0bd2179c31f928b11b61884325889f1166210c2b983110a0e46c246dc6630fb2)) (q (ReplayFast.packedGroup 6 0xd8c022881f03da101475a40539156209c6c88ef500be3bfc0c782db00a503ce06b8e2e80a7200c0d0805f1dfe03ac1d380bb0156014c07986dd1d56490406c80cb01ae3cdc75a8f0f0d8e3c8c1a580451b363c0c13082b89d57017c1418efe9b230e9c0c78f2f1e6e0ea47918d91258e209c0848eaa9b23377c0c78f2f1e6e209c07588ab085a4b0402f8eff00a60cdc787827701b60b6c0d68803248122ae3868ddf031e209c1d380b9015604e477a88ab1e460ea479b8f3b1b223ca40f54ec58bca45fa6c8d04f1dfa1522455c82702723bd402f8eff0e1a377c08483a7017202ac015801b1b223cdc76281e503d60cec16d9091074e017c02e868d202212b44558ed78c5a18ec17a4ec5874e4b1c413810902723bd4755ceab1cfa4042755c70d1dae1a3a6c8c70d225236426efc8271bbe3aac09d813d1e313aae0c7805d1da60ecc81e4ddf9e2e3b140c78ddf22823c626efc3a7017a02ac2408ef307ca209c76283a70d8e3aac020805d1da603ac7948eef0342377c0f64ef3904e04241d380bd015600ac00d847b1cfe0e42363c0bd01561b1a762cf17031e0eb41d9910705b20e9c05e80ab0056006c89492bf0b060e4c207868f238612026fec3ff08f936ae0d792848ff34b84333418f831e36ac3fc83a721c23ca48274dab8ff2063c1d38dfd1b563b1487b83bb1de643d2762cdab0ff2063c1d38ef304523b12779d1291de536ae3fc818f1e5e36aa7c1c2a506260cd2797d2d31e53150c9064efd85fa402a779c0bd0156120437885489dd344ac1db913e9bfb02ec8ce4dab9b560eec1dc91249b57449c1db913a9b2302f4055854909011fe60c788270ff2424c6c8908d1b5609a405d80ab057136ae08492ab007a3e0c0648dab1bfa1af403f824b00ba40a402f9087017602ac15a82f705b6202a6fec05d205203ac02f908702124aac9228dfc9b5702e4013816f02ca41426c8c18f0ff2017c11490868ff3063c02f805d1b563ba46c887f9034244b481847f9831e017c779818f104e0514068803d074e017c02e83b7259a073438286d51dfa08a481890bb0ff2431a77ec05d21de43ec81b87f98ff203ac24b81129b233bf4966818f07763ba4413814501a200f479480eb03423642794c05d20853bf67748dab031e209c02f805d21824104075908b065e0b6c9774ee99b56063c413816f02f23ba47dd926d00be3bce89e90c09dd3209c0b7818f076e3ba405c802702c93ba60b8816f0de202ac02f801b20a2416c83790770122106420d9179045241b26d5cdab034201740d29045031e209c0a286f102120e9c96991910a7a3bcc94c819b100936ae1d380bd015612040c788271dfa1c14794814500be0174774903101d636aa774cee9028a04241d380bd015608a4402847d017602ac4c8841305723842794c18f104e05140848e1d1de6201277ec529031e209c0a280d1039a3bce413818f1dd205e41d38ef322523ecc1dc8fbc9de71bc48c8920c9dd305c40b780b90156009c00d80910826059483b83b920f9063e4138f15031e3cb20f6c17903d9366e03781f1003107b60658080831f0e9c05c80ab0056006c0c7849709363c741c88d9b1dd207b428581e49dd302e401392e502ca3ba20f6d0110de207b276bc5452419366e1d3818f092e00ac00d849b1e3a0e44808805d1dae04f407585131b363bcc084819a9de71bc4347833b1faa02e40558f2f0a8a07aa6cdc3a70056006c1c885132022017c77e805d1dae1bc48bd8413011a3ca47958071085645e4785827701b638bc0d081a71de63fec774418f80ba3b5c09e81090172009c6cd8eaf25be3ba40b2818f1cfa208a96fc05d1dae04f46cd8eaf0de202ac00d92df0122023c97292f50bd207b602e84c10d1e0cec2a281eca5eb105420c8f2b076a3c72972c05d1dae04f4779817110094b7e02e8ed7027a042441185111cf9366e02e8ed701d64b9477481a71b364b7a972c0b9004e47c296fc04102ea044a963c02b0036142496352dd8a1e123425852db817a02ec30652b38b0216ea94cc0bd0156105c23e493d874e24f2947c667237a184a93ec6590985402e05e80ab201549de1148f4aa2f3378c8454e558c8e39528a1c63b0c5e130a882d1411e2a0ee4882514187660eac789513d845243d2706c2291c1944b61149036a21b08a487450f9a37a4b42413cfd5104d3c5e78b90e1a1c20ecc1d8911aa1c3443c1dd910ca18b3edc79d83af1e71405689583b922853f5e1d683b3226d3ede1d98fb69fab14549064fb787624532413c3a70176209c8ca9179218a3f541d883ad07663f5c7db9015223646742aa5015874e0ec41d683b31fae4314030900d817a02ec055927708f93f5e96d91350a7a44c27dbd1791faa46548628fd707660eb403083a7017a02ec055805f00ba014c014868f225244d481f90bd1c1a150c80a80d304ee426c23e912d03420f942f484170866090c7db913d21c13f5e1d983b100be432411490fc9fab209c8ca9179218a3f5480683bb1fad40364c68061074e44ec1db900d224d3f5687c8fd5104d44a605e80ab251d43e68bc83b9232a209c87c853d218a01841d380bd017602ac23e91292282384493bd1a30571450602f8229217544f601d9276a25302ac1d380bd08fa4654413917921f214f4862841100c21a3a87cd0c500c20e9c05e80ab2282) (q (ReplayFast.packedGroup 6 0x174c994532f8abe17ec2e2532ba65617842ef8b76a6572e742f18d1ca653175c2ea8b72a6471a0403e86ff030d4c86029889aa63b012404853199602141c6855317a2e6199a7fcc779094915b61ad856c9fd33fa47fc81731eb94c4e21f83dca623177c363530d86462fca983c55b0ba64c0e8d885729f93156c2e98fc8a087410c2605301887e120297fc1c5038229aa97ec6590b4d4bd69a7843f084d43268648ad0947b134426a8a3ca5cb07144eb4e639cc614e2970c035269d4b7e3db879d240d4b5e029893891e3014c478493180a624c2969c033006a0924061934ea58302fc06092c0a59b17648c152c7892600e283bc48101ca065a467c55f0c921f4c4674fa589463a2e3bc87a68b973a2c30e861f0b963e942784e8b8eaa3a2c8ea9076a583092495fc037269d3a068f587fd9d021ff2955c6370c5612e294dc38111894a660728480a09f191c82787b6a4a73fb49a7524b838a061a91dd20124631f1430951eb8c9a17d434b514ba29635228e1c655097145e666985f51999452e2fa8d4499ef17c42fd8cf69ae317c42fd8d709a8f17c42fd8d469337121c4cd5141892a18f289ec49502663a5a89ac28707a944b62e98cbca25704343325129817e07aa241c4830ccd17362af85fb0b99257e2f8895e99f70c7c63d498d931a33ea87fc4730a9543f60d980c4a1f7176434050f78ab6433287ace5f0ae543be2e88d80a1c30d9c90a50cd8c8e45d2864c1c31455212e029884aa18f38cc73750c580a6247a849c641212543060e28180a17b06cc0f450bb8ba2174c6b550938ba6156c74550919b1217646bf5035a18645e27e7c50d1f9d001e13c8006a05301148144efd81aa3bf280ac0d52069400e02c92308daf034436b47d5835e1f520aac0d502a93cce2e98f3299eb113467a4ed986223b626cdc0591b353f5e7eb90148f6b17c43da41ab8356400a72dc5d31cb520062e88800a0b710ec91d4da9819e36a2710c0411c41396627a8e589ba3033c6e847e984fe1fa23f2c0d90fc90f5e21983d68fbb0a043ee47d1828a1f423e5c03b0f953bce0288ef29d5710ac7554e1f8376377a70ac1bb02c907b602081ec9c27144c94d4e0b851a46724c4c5d1131137fe07e8dfe9b1703846c547b381921eca704c06d00e23854709806f1c164c2c70493051c3e18c4314905aa11b05ac01a9221210f03044ad507d83763832133c6990e51090e206826720de024c01080230486030c1ee50778c4a13c2837c0af0162090c01b83dca0db112414880c4a0b716342d38398a0ab116429b504f8fb6198a823c1f7043d41168b78258a08738643665041931248043e28614a07f17844a5503785160892818c7a10e2940a624d8114a0234e0c00180111c2d40360fb8222a01700441ce4fdb8bb215c27ddc61b237a199a7dbc63b05e13ece357806687430d2c1d0409581c202520b0c44702c13e560f88fda9e4f13dc7934f67a22e448c2e090dc9e670da49034f2f9e5e3ccc2ed85d91a393cce7978d7d0bbe3492797c5d10baa174c68f4f29970617746a44f278a0a140c5734f1f939e272c26589da9007200c92590549e2f14242564ee994aa13ec4e74cf587623ba24c6c5f50be233d23d8c98d1e721ec479d498d9f6e2632781c9490c293bf61dd853508d53bee5458a9306d22a32779c25f0b063b9e0fc82109dc306ec22a4ed989f647aa75ac56b0071257e323895e9d570d341f383d08e3f07fc38f4e0d820a47c26f9c1b501ba494a6efc4450a4d36461618fec925f03d417081368c0f19642ce46058c0a030c30348ab8ab2485c2fa892e904f0a2c1104823876a0fcc02180cf085a0d2c810875724b61d343b8836d09921192402c34b085a37cc35e925b07391b862ef85708d8f19242ac8f950cc5063e2ef917480a702f4055805d074e063c029882307660ec4823848100a6063c41383a700ba208c1d983ad207e0ec482386c71ece0424370902b02f2051470e88048dc30e9c41183b300ba0ec482383ad207e44a43708548904701741d38edb075e0eac76c8ed522524654906805d0dc2464240fc5130335150628784b0893b13dc243849c8a7b1764309439b821239fa079c1a101e50d8e6ed8723247d014e1d39195031e014c1d883b3075a0d8c89892c700be43246ef80bb1faa0e6c2aa853d233a43f229ec05f045243221cdc18f0452452a1b1d19500a6063c7ea83630a7a15041d683b300c20e9c02f839b232a014c7ea8363074e01848949190900705e40b88f7886c70e9c0c783b3075a018489a9129258e38b41b1439ba17a40347064363831e0ec41d980bb00be433411490fe80a7014c8ca41678a4e1302029c18f00a60eac1d781671e424314413810925ad059e4138053031e059c02e84c10a8646520b3c13d075603ac08483a700ba130486191950a8239fc1cd8ef103424a1436e86e5248a49cc98d870502ce0d8a1cdc02b00361b1c894839b1dc20e421cdc1091d4a064c402436387560e9c05e80bb00be3bec1b1882f0b1a18347934363817a02ac2c483a508fa00241a783e503da3c7c2028eac82cf01741d583a70172017c015801b013e0e6c41785a50cb2208c25f84c5099618dc0e6883b0b4605bc0b885a902ce0e547734053904e03ac0c788ab1b223bd40d08053085a0e6c2198f37105e4a1479985a50dba0f6c41192731e46) (ReplayFast.packedGroup 6 0x7e41235489a186065c0cd8075210e03dc027801725630d4c01c4edb9db63fd49588ec69a6f085469b548781d64a12815c4c714213b6ea428edb028a40aaa42c13902763bd2a41c5c10479421e01b8033210e47c2a40c35907b94f9e7b0947127cd51fe16982d8a8fb08a4867547b85860bca7b0c2c31ec151e68c293e928f1518e32d93b10c792f56a318bd4a8f3046416a5477863e2ebaa3ac7930b8d51ce657831f18bd51c632e9140a8df046401c53e9858a0b1c01c53b185924ec27e7c05f1f9d1fd602587f4a7630b2c01c53a9888211ea673d3a9146e135467353a9899e131c51d4bd598760c9c5ea511ba7624ea49f48d3ca22b446c88a90b3221e3c648909073050a16340d4815497a32f442fd8bcea8db197424a82cb0c7951ae78d90eb28d308a485b411b8a22456401c811b0959203e046880ea8cf197431d82eca023016c8085465985a0c9c5e3546386460c7c5e054618a1a457207cc0f901f618f2a2fc5131c0151760f58192a8b703fc25f4e659cca46627e7c05d05d5075e0eb80c5010a3f3aa2cc5db23f91ff63fe92a8a8af14347165455803600ac1cb83bea8a7006c0158397078151463239212a89f191ca0f51aba35638941ec91ae96cf2d9c26584cf13c52d9e5b384d713cd33a667484cb099e2902674cce909ae296aa26c36727f150d624384f72869512e25f8dc1097121ee029887aa893156c2e25447888e4adaa22c31323f9510e867910104523ceaa20c69d03be1434442543f89ee140c688543d9a6213e4684543b8c8e45caa1cc5f1238a199a966c64125991b1e1af86c688eb0da423a54378d3a50da918c7a1246150262f89408a86f17ac347543589da1d5273dce7b04b11ab632986990d5950ce34c88849a1750cc27b84f91a1550ce69985031a2911d61b38ce488df11d423780c4a8631444256542f8abe171aa16c6590c7a3ad62b48eb4a8574dd401c54298c96507aa13c379096150960288393284700dc10854218ffa4e6aa0fc55b0ba645d298bd3170ae550761af8576a2e7174c8b9541b80a23672a0cc2a30461505e2f890f4a82b062419f5413892626a2a08c5e10ba62eaaa07c51714d14c1e2f88d4ca5bf4bac23250f58bc2190487a9306a4d34b7c9fd436384ea0d8a8b9c66122e649a2a01c2ff05a93a2e7458f32a2ab1ea438d91548f030be4a0145218d961e04290540d85f2502e2d691a8a813174c1548f0324d1207e044881ea80f0b4c0cd52b780f24adaa02c79d242d43d6934894921e917f62fe85c6a807048416a5401809a073a8b1c62322c543d62ad8615049a43d49fd53bd8eb21cfc9de53ff827640e29bcd3790ba2175c2e98b9ea7fb13f49af53fb8ab6171a9fcd1b1240d4fde27e84f51a614fd627e84f51a5903c6078861aa06340c411853f39292186a865c21521954fc62af86510bde4fbe10a8590a4a7111c929532b8fe20e4a994d32926554fb63209306a7d73a2c2bb415d852605729f4c4d319d54f9e2499184a7cb030423f53e385522d429f0c73f25e539562ee85f51ca90d76249835ca7bf195417c8676a7bb11146e653db85461852947c5f1251d4f66249863ca7af10fc6e653d588b23eee1518fbaa7a717c49c853d1a4121d5a3e4c2a50f914f3e17c91e889db475427653cd8f121ddc24e53cba776012c0cc53c9855218529e3c29f0c294f163448346a78717c43278696a78311141ee53bf8fbe1e942c846078ac6181a9a3c6070526087a30bc3eb0c2d34ae9a38d2aa77b0a9419a53bb832a066406e8092a773121c8b253b78be2184a695cd2b09fe13d467f4d2b9a0213e469549a38ac6268a9daccd909fe339a92cc48724b12dc69da85d50bae2dc29dacd170bc62e5a9d8d3b127514ece26384cb099e28ea8e7d1cf0cc53ca679485d10bae2e129d8c4c9099a33ba72ac2a32721128672a84a0a75f1b3425d53ad89fa13dc6aa53ab89fa13dc65853a994e229142628a5ea4c701cc03c80a9016e498a40dc05310354e9e27a8d32a21b42cc8868f18a74b157c2f785c6a6b71444246935aa74707ac0cb53a189fe13d452452f5832a066406e81eaa4174bd421241138226482c0e6539b8be24aa29ccc3cb0f694df69be85d50bae17445bc5397a72e358c2eb8b90a72f17442ee8b8ea70b4e142eb85d117594e569ca85d50bae2dea9cacbab0bc6349a9c9c1db06892e662e885d717314e468e292d0a71f17d4309529b8bca4a6a9c6c15109e14e2e3ac93878e7e0cd29c2cd890bba2eaa9c1c4fd09ea34ba9bed37d1a4a178c5d453818a0213fc577537f86a60f829bec5db0bba2dda9bdc48d23854de69bc85dd0bb22e729bccd7d0bc22ea29bbc047011d430628090c0a6eb196c2b5863ca6e718dc316821b0b4d4dc6255835f24254dbe8b98660a09f413c99751838c7e460a9b6c6590c794cfe2e9933ea6d74dac64c8507159d4dae27f850115914d9e3db87a30b214d86028804d09614d7e5be84f516fd4d669ac84f509f62bda9accd2b0a022bd23ccc7990ccd484e2e99213240d4d5e2f0875890db21b43d353518a0a4d429aac4f70a06343a9a9c4f709fa35429a8c4f709fa2c0a9a6c5fb0c9a1a5a9a4c3691d394d1e27b850309fa34329a2c4c718194d0606e808ea67f175c5ad4ff99ff21e9a99ec5030e651dee2ac864922e91bae3bd86eb029d4cd63248662a653)))) (q (q (ReplayFast.packedGroup 6 0x2eea84ad497164e0c9c59d5027a12a3bbc0a19026a9db2f2c1938c309f97050c0a4814b1f954a060689280880f101c6f149e793ce53b2ab2c5130839558e6ba84c91a9555860288396a4af032492b446787ce119aaafc0d5077611ac39b8066884338bc210955d802a0e72aadc1bb24414ed69da89f6aab30c7caabc323176d40068038ec904524002752c1491d4951de1919476aaab0c541868ab2a95f0c4c18a8a889e4b0ec41d48f249a0b14142838d04a6db12349b64fe7863e23227c0c6bb04b1254e2f289529117121c086849e90cb01cc03a819310ca222c7c0496f80f201cc03b807500fa3e6c7b583cb02ae2392401c8031fcd254e2878389297125161c18de491ab235446683cb11c9250e4a9894509ea250a4a9c4f909fe25ba49fd4af12a613e449f55538d164e8a7e4c6411f9155462f4917eaa9f18bc31c859ca8eb527411c94750e49225618f8894a0a3496ca6b4f7f82ea3dfa7f0d0511fc12256191889491d305cc0e6488b911626d411c88e8aa9b17c4a61554b8bca161aaa4c5d50a0e1d629b7d36f240d26ae213842306be0f1c4d55547862e14043ac55458bb21852aa1ca7108b2294a90ac5d9242955062d983c2aa7f48a43be458b8b16535aa9ec40501c210fc23e553b83be153a3a5d2290e95465e8cb94d6aa73104c7134e23819e535c1f58e22aa6f1564528553581aa385a9fcc5d327f154ce26384cf14dd54c632d82f4a7df19449f751cf8abe17bc8e7545ba8b6512aa97c45723315276187949caa5b0bf415b4e9d9d3a392a6cfc0211b3d54ae2878389095551c6a388038a9771124a5d53f3a7e615daa94c05501a609d436552a98a2e4aa2089c0eb0342044a2c8c5110b21549e024918eaa4b256ca91c353002d548628884b0a37b05e40b88f68986b30d41938bcea2c7068c06c86ce9feb0a441244fef8a2e1fdc8ea91630d2d3fae32185050eb13f867f08f509fbb3f747a34fe79eae3f9c0b98ff49fc33fbc0b98fe09fbb3f740b98fea8e0746f430d41d3819605e40f6870303a543661698346a07b43640a5813f2079547ea8f814b027e40e2a8fced102823c3aa8ec0310725546e01d807eaa3303bc942415f81de057aa8bc3b3203554561ab8392aa27165431e55118e0e0742a87c0e708f954361418760aa170d3c219839eaa1300ec0335507815a030423e550580fa27ca3a9c01f0ea5540e037806d1ed51d4e01a83928897068422581288d871d4c36155018d3215528c4c1bd2311369606c8da4a9ff07fc147821ea5eb4bd40da8194a9fb073ca7dc2c305ee013416a43f587ea0972a7cc28d273a464a6d8c3af1b6153de1a993c09d57184c7559358844b0a4c11254f5899e141471a44678856119aa79c6992359216e280885aa9e3195433b54ef8ad2168aa2fc12123d11bae37584a493cf517c4f584c713cd53b65c38b9b099227caa2fc4d5099e2dfa9c7c5f124624b2a741c5f512961e84410c7c5104138fe22b83650c262524370478185861e026edcc6d064e3032467c5f124264d641f386128e430b0c1764591a2b212aa2c7c21305d9139624a84be87d30bdc8f443d186221d620f9c63f0622141c74140a78be2191c31f855f25a21ff49c894c30fb21f7c0d882a905360aac90087a50d5638fc4c485c70b1e16449c7843500b60d3c10a86cf28be07cc0538301119e3a0c27283e907a107ce18381f30e42376aa75c55b0f2a15caa74c5f1068a0a5c9c8523ba4761712a73d1af0971539602892b087f310141fc54e38b1a4442a70c1b302c9537e2f482b68793036c1e454dd831a0592a55c03d01da05c4068815f2956019aa6dc439204153662169020a9af10cc1a7839ca9ab03b40cf815e9b970ee41f68dcaa9a714bc0d286d6a9a303f470a46d3807a1b4aa67c1af025d533627f8758a0ab13fc82a5133875a44ca8d8d1b10dc1532e27e84c71cc546f68de86629def04ec09c8ef6a993017c02e86390c560bc2a63c7fb298b1e8490b545f8bea19242e889890abe171c9c79391086a16440f8945ea9870a8c2ee9390a8bf036c1b150c1862a430287fc50b21fd22ae32688aaa02b10b480a54498272530aa19c08d28bd4fee2859432a6b3174ca2453518ba64fea96ad35126b1481e2e992069c43032c7105219806e48622e1c0e10b85490602b92408843015c96a441f88421a3420f54c38342521a70bc3b7007e019a3e0c13f202a0ec48dc87c1002a001470b53578c824d5aa60c6410eb152fe15982b1018952f627c86a0a38f013c8e381248723013c1c854bb851a486a804d0091e3204ec81e53a380ea01cc9d154b980e601e421254b79fae3ceaa5ac13305e151c69d89470a96718b43178106a96315941be8586a95f13dc2818942800f033400354ad8c7218ac17747f98ff20cd2a55d22d0d6152a60ef8e1ca94f121c25153b5863e27d266ed3b509fa140c66e54a58cb6168a894c0af2251528e0d991f0a8f3373400b53d98cba4f629e6c20f28f1266e9e6899aa933066c0cb81192931528616189a89a031354680549f85ce18f2a4ec23904a9526e1be848f0961450632c9140a93301d401c4fafa1b643a41278faea74702a405993a2a56301e4958549786460c7c592549589fa14eaa49c0a9016a0ad2a48c0e303d55236061948ca91f0a7c118521f817e487aa46c0b1056936a60218da8a917) (q (ReplayFast.packedGroup 6 0x3d4402b919d0852111c22186cf1ea63d5498d834f23ee0e720a8c1510fab55bc7a3422782a23d1cabb82271ea205447a3858d01fa3d0414495891e91089e7a881511e8e163407e8f41044e0b6c0d5422781fa3d040a88f4705b6089a2cbd3891ea5089e98a8f5083573d4407e8f4101d2009c0168063018e04b40628f55088210fc7ac87d51ea50546019859702a247d44138f4a82a305442cb8227006606ac91142279ea203f4019843b1eba0a4c11382cb092a041a2cbc0fd02a252cc0198597025a47d47aa8f4b0e6a0a2c6ec82cb05de3a8419b80d11e89165e2c48f5b0b32165c7a88f5d262b10ec911c0fd1e8201b40d380e9233a1a922cbcf511eba10ec07e8f41034e01b402b919d006a00cc16b85971e9647d410f86cf01864c6c9a78f53069e0e92908c0fd1e8200b403180e7244e0b6c7a3511ba4223e522cbc28b0066564a120c6a503570b5c11140fd835603f47ae810185263d1c146957681fb55ac0d580fd1e8601b48ce81011e960a2c1208ea11ea23d1c02c843b262a04b40688f5524463d12120c0fd1e8606ac0808f4b05123d24184828b1e8e07c4061919d006a49ac12085c1269e3d4a080d56f1e8e00cc07f81011b7a3d6c7a682e30446166ca8941ab81fa3d0c074803322364cc491a85970892111c7ac8f5303560c249b94597a236040407f8dbd26ea165c7ad53758c1a446a998d11b267203f47a181a926623d1c02c806d233a1b2cac0911b01fa3d0c0d4806d233a4cc47a3805926721b2c016802700c6567c7ac8f55087a55da99cc027005a018c063812d018a110c7aa511b804e00b40318f5d2672031c09680c51eaa110488d537384923d2299ccf5d01fa3d0c0d493311e8e01648ce8035006609247a481f106124ce412085c11ea646bc88d533980da4674935958726294cc6aba8033043d46768ce82871eb947de1d88ea0a33b467413980332b0a08828cecf4704fa3d241398033049109de1428f5d00c6110c13b47b9834a47da164c2c926e64dd2372c1ad027e1b943dc86af24724cc23dcc12d033b067403346e5835a002400281290dca490c98d85890f723d426f7c0591e9201bc35787611b3706b47a081a91e8603f403191f08e3b1abc91486b1074e0ef47a88f4f1eae0d2c99c8f4903e2366c074871d051a3d7421d858d073d1c7699c8f490d6a1c1c357871d00c637646f7919d065e092c7a287e90296068c7a1957d03954ce61449338ab3b55cc7a2549f85960404a4f529f851a4a7a978c34b08760eac2c4839f26361adc01f925f1e8a4bc47a392232aef55bc7a552f1807e0d2c21d83ab0b120e7c98d86b724b6016c9788f4b01a6019c8cd82e329fe4a0c9748f48a5e30eac01f925f25e23d1292fc0d10296019a911c0e700c636f47a69223066e36361358d8c9d1306c421d828100de497c744858d2b393a2603782810876016c09686cf26363a2292fc05b025a1b3c98d83b10b120e8a195c3a924bd08fe14582b904961114abb8f5327121d5c935825f1e920a042e08155065608faa41c281290555de2c495772b3b490c7a355778b1216344c18f5c8bff480c7ca419d87763d5a031c0631ea104b606a8ea080c7018c7a385ff1e820a0c0ce81b91e8601b40968f55036a3d1406c80591d420ec4216926124b6030405f9576ab370ea46d755778746416c2c49576a6bb4d747a445ff825a3d542ff8f45085a0364accc7c11d4117fe0968f55085a018c7a381b31d423d0c06a870e825b3a840318f47033a02fc141812d1e8206e40de81b51e863d647a2806d01a25674acc8f4b2b36568438085feab43018c7a38059033a1d84acfc4391ea1566e1978dd8ab33018c87845ff83a214bc7ab412dab3a018c7a382db033a04b40318f4705b6067406080bf0dc646e490182291e963d346f7919d04be3d147a480d100de07c47ca85ff0b12464c7ae533984be37ba8fac0d31d41018e0318ea12b324ce47ae4063817e48f47ad85991eba566c7ad85991eba3d4421d8ea123ea3d447ae8589033a0b5c09686e526360e8c1d28063002200541439240a6734ce47ad559d9eae466c0a581b51e895666acc813f2b373d040de911aab333d140db911aab2f0ecc7ab559584be0ae2ac9c2d7043d564613c82871e963d740738443244d563e2228f58ab1b038c1f1558b88560d341e950d5885a1dc492d9020802706b402b82db001e498435292910026085a007c00d001e4352ac4c27305163d1c0f882db042e48443f5558788763d42ac2c5991eb5560e0738f552b0310b47a8557f827e04dc7a051f7885e47daabec16f02c955ee0d182790ec14ba6037827f24c109de13b827d1e964ba47a449af8fe226baabccf4d05c63d02abbc60d1eb955ce97687bf866e3d323c8d56f1e8e07dc06d87bf24b61e4421d805b2ae616249248f49247e06b47a082232aeb0b8c7a65573876255c621d83a2aadf08a475053b38c22036c216956f073e496c3b8846b0a52387c9d9556f869246baab6d25b07454a0e9418f4506a255ae07e93b383523d0a941c19f1bfe3d0a88dc6951eb13cde13487f48b2f165c9414085810a066a673cce71e460ec48984ce787520eb479b4a57a236339c9d984d709a2295aab4c9cf13a6131c4ed5567a3d2525e0268124986b133c26a8d3497732ee45e6832718652ee6191831f17712eee61a8323063e) (ReplayFast.packedGroup 6 0x3c0319575026d03f621f828081e703cc3ea80f323ea3a8402a800f1b7a017c07e80b504e60a4c1478f5d1e9201bc0968f55086218447a883b11eb607dc3c8812f0b12166c30186950b823d347ac8f5302024ecc1958f4e825f3a8407991f501fa09cc1498f5d051e3d240968f551ea210c403782271e9904b67ad8f511d4204b407e82931eba03cc0d58f4c825b03f41498f5d016a017c2cd82191d42003c6de8f4d02023d3c9788f5682030b344d740fd80be03cc8fa8ea100aa018c07e8f55248e3d4c0388f5108660d3c0808f4d1eba48f482382e304f616247a081ad0d4d03f67ad80f31d42018c7a8923d0b1216647ae827b1e9a411c1718f410d2a06b47ac81551ea6111495b40f39e961b8c7ad8dbd1ea208fc09681011eba0544079847d01fa05a409783e508763a841448f490dca100c2088f531e9e17041d683d31b2e0e7a0b4c34f06963d4c1408f4e81e70ef47a7834b1d420ef47a7803f1eae0e9c21d839f26361adc079415988fa03f424085e91c59054613b8f5b025a08fc7a88ea102a23d4c1408f4f075a3d447ad823f025a05447a982811e9e0d2c0808f5d08761b8c7508055073e496c0ac82bb1e8a0a24068816885030ef46fe4159825a018c6de8d8d056d05467a8812d02023d7421d86e3069e05441cf875724d60aec15b828904963d240f8948282a3565c750412d847e3d4437180631eaa04b47a981511e9201dc93a92271e8e01747a08ea1035a0a0c0aa41519ea21b8c7508f55025a3d4c9c4875d240605447a3827d1f2a10dc0aa82d725063d020a8cf510dc63a847aa812d1ea64e243ab875f047e3d6c0318151244e3d7403a82810b820f5c7a1815502b2239213bd2e31e8d04b67a88f55085a3a841d8812d047e1b8c02a827708de3d246cd956d25d111be031908b24e909de11f806300f2489c7a38f510dc609dc7ae828d018a01747a0935d086f10b4750812d00aa366c16d92e925223e5213bc42d1d420ec409686e300aa003c03182851e9a0cdc7a281a30d9e3d246f792e924b64a441cf87dd00120b5cabf8066847f3d44061871d0576138c21486e31d4208fc7a387bf1e8a034413b8f55086e3d74224844708de3d647a9925b00e2400a21bcea1050a097c7a48d9b1d12055435242779d421efc7a280d10852030c05e80b700aa018c080843d087e09dc7ae8f591ea60694038926124b610da237cea10202111c2cb8f54847f1b8c21480c31eb6490c2cc8f5d047e3d5497d959d1d4203442378e1b1e9e0ef420784790a12160c1c7423f81863a8411f8f591d123d24a7f957304823d1238ec0c3057209ac0618dbd0e391b966de86e48e3b0aec372cde31e9903ce92f80f28dc71b8c7a385891ea216343028f5c8dc7162492146cf85125652352d58f1ea51a8e21683a91b1d17fe940957d1e8511be09f95788843108481b444b9b823d62210c0e31e8a039c7aa82419e9a0b5c17186e51e8106ae21d827b23ea06ac7a4806f0faa089e7ab83b3201a0b8c7a0919b035a10820d5d2490fa905a67a481a325d104060b48ea102023d2c7ad844321e202bc99b416982023d2c7ad844300c61f540a8c2930b323e82080cf5b088636f4073828d1c0a040423e80fd025f3d340738dd91bc617a415c41018b323d1c75083a7077a3d5c7a7803f1e9a382c7a280d10e3a497a07ec47d0a161202079c7bf1e8902960d2923280af039c94f40139d42004c02b8f4b1ea210cc7a98f4d017602ac2148dbd057209ac81a9191080211fa009c0a500c6004c146843c814b01e47a984331ea1015e02f90f080273d147508f4b002604fc04f80a5085208a47a3833300ae0b5c0798529089607447ab860d000a1c142cc86b31ea2545c92f40f38852018c29340579d42411c009c29321e1003e031802d004e00d47a881511e86003c214843b087210cc2168f5d1eb23d4c7aa83dd1c3e0404237400f82a23d0c07e8f41233a03a4013802d00c6003c7ac812f00263d741138449018a015c7aa8e9902d23d147a58ea1027e03ca02bc0131eba06ac7a3800f1eb2009c01680571e8a52ecabb4057825e003c7ac80571ea203f4acc8f40802704bc0078f5901fa3d040d58f4700ae46740098f50825f06ac7a38f5101fa3d048ce812f04823d74009c58d002504be06181ab1e8e3d4407e8f4101d2026c09691f51eaa3d2c908828d051204bc7ae8f490dc616342ff424183563d1c07e8f41233a03a41488f49035a0b6c6ea41ab835605447a18105020636f432c86a2835706ac1478f4900de46741458f4b23ea03f47a081ad01d200cc12041ab82a23d0c0828035003e009c01680331b7a087c11081ab28c51a8e31e81ab8b2a3d6a02bc027005a018c063812d018a11047aa400f801e3d1c01986a300ae47d47a5828b03561624110405781d203f47a086a3299e49140078f47035e015c8ce86a525d23d2414782268d47003c7a382d701fa14540a88f43020a00cc93e8222801f03f47a082db2ade3d2c7a886a31eba163436780fd1e8206bc8ce80e90356003c35246cf81fa3d0407482891e920b6c88d94ce8d4755bc7a580fd1e8206bc8ce80e9051a4ce43518227806601bc9b94151844e05447a54227844e3d7407e8f4100da3d448ce8027005a018c14693390d9e031407180e71d423d147aa813f085a4872367c2271eba03f47a081a700da))) (q (ReplayFast.packedGroup 6 0x174c611513ba27629d42e98a7ca27717642e88a72a24f0a0c13f90a49e9f3d3c6608b11038229b2892ca6f146207144ec511b939643fe56381c915c123a60cf88e89e8317749e348af8bbe3d02445c4f71115193632688ae948f067c523471d807e1c72878c5d72939438603795289ba706dc6e940078352001a82dc3e72b15385e0738e169d831a74760503d885a566a21bc659086d40de13191de9b7f039c6df50358a1e509a813c0c92a11404632c94ee87f310fc1fc500982e25352801c69921fd1a9e0c886a69fa701aca814fbba3e200d44ad4fb781c254e27d0c0312431364632e8d90900b0ea44024f5d8bc64f527adc5dd1f753d6609e9484910b142c4424e4789fe391a7abc52927f93d562e992689ea713dc92c4f2b809a478a474c0cb11d13c860d395189e3b142c2aa8689083937f6127951a99cf10fc6fe4291852209121dac62d1f6d0a061408ce707660ebc1d58f2085030a0478e83b9076a3caa78ed12507763c72140c281224d3d4628585e508e60e0420e4f4f9e9e070c0e48ad49e9f4b945174e9d89fe0da42638e9c8907135424191ec8a6f14dc275844d078e5592497c92f0e513d362078de28dd7043437548478b5a211a7a5c5ed0ff915062ed85409e93072426492a481e3176c0784f47a98e47aa7a2d1c50cc53d0e28691d29e83140c9a4439f8c860e7a779c659091a12e2739c10d1ce53b4e2ee88609d831434a9d4ea18bea3a662ac93ee9d130c543504281850244ea727c5a90ec5386e2e894389b0f386c6c385fb1b11386e2f885f51b09385e22184809c170bcc09b4def8ba617845af48af8abe22ba6ebc31700fa141c8b7825c8ae30a8c2b84dd58ad609226e0c5d90be248c490342778bea09da6ded3af0a9d36e625f80f52895366e31786749b2f0aa48754d8f85fa099a6c6c55908dd24be2468e7d0956013c1c9803506ae0d4c25c84bf037a04dc49780171f151f1e16193e68f471f1c3d193ee8d87010c1b686c301012ac62fd942e8f8310b43e041a183420732523c145295525262e9944c8b3316641124827904e2a1c1868a84904f0c4c1878ab0901f0c5c18a8b588fbb0c5c1888b4e87a711141e94021804200cc09247d5815e36e23dfc11f02323ad23c8c04f1b591d762f893508e7310e4297839d2a7e136204fc7570d620e7404f8066822f126c08b471d8772534c943925e8dcb03b436946e3809a01240cc42198472086207dc0fb258d1b1616194a128551a9e06e8091808e0242352cd150bc62e4a078c45701e1180e2ec90e08bff00dc123459b898e38d22cbc033003e08422b8c5dd0bea3c0c81f454188b2184a271c66305524bda237c3690dc10e2e1c5854088970b0c74a820b026600e221bc5690b39108686e830920e90f5e16182f706820d0c36282ec87a70d4c9a743c9862a0c3455c439f8a0a0434727432b8d120d02174c47323490b960dd91f085bf402416f8fd302923b4a16fc143027a3b02147ca471496131c5294289a65e157c9b3428199ce0edc79642778bb2156430989490ae104be02f812e8483039c8cf423fa07a409a113c48d2a5508662e893a483ff0d7c1e39432835b4eb49d38d3c83571a2c344841d084a0384047419d8c8650d20b4c5e9101d05462ee85ef0abe51d2096c42f03621d82094c0f729b903ce9da832300c70c9c5054013880a463c0119312801f03646eb4005800a003c1418f46801f003c7a2800501e602a4750806304f256447a58f5504824bea007c0f301c63d2c13c8005800a3d440968f4101e610b421d84391eaa3a647ae80131eb100160968f4101e6031c7508055035a04a47a580e701c63d547a2813f001e3d1c16d80051eb5003e0948f4b001e4bea094c00f1d4208a409481f71e8d04a607980af1d4208a410f8f46801f03cc055800f02523d1c0a8806f00e23d247a981ff02d253947a7416982a2003400182d7025a3d040d680f3018e3a840b48f4b01ce038c7aa8f45076e04fc907806682d305440368f4300e23d4c0378f49001a0b5c0968f4101e63a84007806302d23a647a283332afa4bba0b4c1692452067492441699d420edc07980b11b7a1db47ad92491e9a16642ca865b05be3d7431e83c907ca52020a8c2d7025a3d040d680f3018e02bc75080550ec24984380925b248a05a40a88f4f247a06767a885890d4505a60968f41035a03cc750800f00c63d5474c80e71e8a3d2c39c83330bfd054607980ab0152003c6de8f4d05be0b94097c1f7135d04a616b812d1e8206b407980c71d42015409782291eb63d2c0738f55000b04a43b092410d5e00140ce412981e6039c7aa812d1e82031c750806f001a3d240948ef323723d3c35a8e16825f04b47a080f31d4204fc7a280e324ed04b60798ea1025e038c7a2812d02963d5a096c12d1e8e05a40a880f3025e038c7a280c71d4201540d182830ec201bc9848f4882d303ccac1812e825b55d40b4812d1e8d05a67a88151245203cc09780e31e8a039c7aa80c71d42003c1d8842d20b6535c1d18f5d1ea616240b08f4904fa40440d2844a82a33d5c0798ea1025e05447a384210cb21abc0718f4501ce3d5406380ab0152003c6de814b1c2e3d3c97d81f705d226ba0a8c6af01e604bc0718f4501ce3d540638ea11eb63d5c1dd814b1c2e3d3c7798f4904fa3d442168d9b202104be7a587d5025b) (q (ReplayFast.packedGroup 6 0x17d497e89ac8a7f133c4b28e811ba6257223bc0270a120b4c73e42dfa41a00ac01390c30156077c2a1853f231a00941e183bf0afe00ac861801b005251542f485be857748340158027218602ec055805f00ba0aec0ef8543231a0f0c1df857f0b664b2495092fc8577017415ac2d31db5009e15a8027106a483428a80b99d02374c417402780560174013801b05be08fc0ef8125004b1424015869d017602e40128477128a16942a19540856b00ac34e80bb01720174013801b004a26f441d82df047e077c092850908ee25142d28515133a3d1c4d640bd85525512015c2bb102602f447880bb00ba00ac15a82d31db64bb444382a9127218b42d689a725b624f2316c2b5017a0aec169805d10263b6c05d92ed110e18b448185b29273204c15a80bd05a602ec02e8edb25da221c02f8939045204ec7ff488780ba3c3c3fcd3ff20090ad615a8813017a02ec02e82d325da1fe444389478292050c7e8488780ba3f323fcc813017a0aec01582d31d9e465405c80ab056a078c28688f105521fe44de85ad05f24a2a3fcc8f10552204c2678e7d12c918b6478829f0552083444342b5902602f402e82d3241e251a015d19521160ad4409805311e2430c05c80ab00ba00ac00d862d0ff2265c0f1850d126a0aa47688f0b027a3afc90681910a8615147548f0d0d1e554441185e707263c224cbc62d1026014c478805d126a0aa4a8f8eec8ff318b402988f10ff23c3a316c813017a18b449c813b132e0b4c8024997817a017c11482d31ffd24e602f805d1d3640e2316c05311e218b43fcc2a9126918b64098143029202f402e82d31fa10ad640988f1017602ac02e82b510f60a7ca8f862d1dda40940a1908e8c5b1fe405e82d30c591fe600d8029042118b605c80ab03c6143405580bb056a017440988f110f60a7ca8f83130576014c86185830b0212cca3090c51272133c3fc42bb902602f405d80ab00be0aec15a82d320023d2c15d88f105520a7c44342bb902602f402990c3017602ac02f82bb0c5a265c49a82d320024654844901f0a920f0a844c05d0272051476e499791e20aa402f80bb01560aec40980bd05a63d2c800462d80be02ec05582bb102602f447885cf0d121a342f385e905a64004316899705523d2a316c0bd05a6014c4789089055224d431689bd0ef6269c2d294528c5b19c431684ad28a5422605d80ab0576017c80088131e970174788813b2075204e478831f10253ce62f78f409d3b10b41ce4dd380ba483496485151e71251e02e8fcb1d9a04f475d493d80be499477f491f8c9217442f78f448137026c03349138bbe3a72306c5df0ab246c205ec0bd11e2017c02e82eb0646202a0f5c1a5039902f602e823f123e244c30690c3017202ac0f581e30a1a24f408480bd12d248344bd8dd30a8a13dc24383bf0d1e0d7c2c285cf09464fac4ce40bd9e9602e405581e3127a06240f5850d123e244c86180bd0176017c9068dd30a8a0efc1e1868f0afe5154915860b1f9e445426788a0927b017416f491f817202ac02e891f03c6048416f491f80ba08fa452c121114a5482489cfcf00a63d2c44d460da1123d2c3069320912f251c49e891e8c1b23c4a7885ad0176244c05e860d01560aec7a588b50bea225c8764f4b864623c2489c3231179243e2ac93be920f13ec1e848f1a32a23c4487490380be017417f82c32a6123c6478805d241a4b2428a8f4b122653cc34c872f0b5e241c7a389029e973ce474089069e73017c7a592fc9e630c3c1888a9a99eb33d479c9133227d057631c862f0c6a18ec2d1815d2a9d37de0288df69e4b0c3c1888a8899eb33d47928f30953b2c9418b8a9ca5e30e04aa548dd8b5e0e0c33886890d1623722f9c5f308a6184a84ec51109650fc61f88612a0f718ac3168e609167176c4594ff3a40e397e72f93589f0f3e1c0ba81731fe53e1e00281711f0d404e84e907b02e2404a87ec07521f943c639690f0a5df357428b8d6c9eeb01ac0388f74a2cf459c22a40a58a620292975c65d097e4b24319863b253d4b9614f82a917594b8e32086431a85020e21583eb08ca4bac04152e180de01ac0388f9a9f13033c06c8f88a58f142425952b7a2b212c2952c32718714a7e9ec94708f6b35b46c08d7f0f6a357292ec05b08764972948c49b008a0dc21acc3592941474e31b91d2a39f10c4308846a883315540db854a84fb1064713423d8c92473a0f8c1f104fa08f2941c5af29e14a066b88d72a2731c7c176506d80ee41b2052c42b01b202945da512f815a030424043f187e20f9c2e250e3a272438c2e0912e8b6316c488f5277a63214142818af2a4d70c5c5a04193a3fe064a8ddd1bb1e4149a628183691ff211ba92cc1bb088a490697091f0a46750445d085d71afd48c6223820089db13b437b52278c8217641e852238c824fe2744c5d91d11477e8ef87d8a43b116430d5219898e4062908c01d2a39483e7e581470283050475b52038be2174493c41078266041a8f1d1e30e092a7ea4084be879f2a7c1e751f782ea001a8f1d2451e412a7e18f8327153d462e8c591e287ab0fac1ea51f5891a1bea1eac42b07a9478e24684baa3bf1dd480c51d3820e3ad2816cff71dee40b28e2c63905dd34062678d00a34b35dc2648d4c94db29ac2e98a6ca33b34d42e98d38a25b44b4660519b8392070455d516f9832) (ReplayFast.packedGroup 6 0x12aa80fcc9f0bc62d82802c0b1011d179e2f38e2c9fe717442ee8ba294bb54cc69d84d514b93f6e2818d128573038c15c4d839b06175c5d24adb815e030c23f4a899512178c56d4fd5a63a09c27e8c65d091a3ad27e7d11b158e4bcc5444d1b901615943e3455fa652346c5b98d1d0bf6157c2e38239189d3e86189831515253d2e2818aec9e572d6c1878c329e1b4744a364a5994d6131c52c411b86ea046a725c5df2999209e4138e4b06220c5c59d4f09806e008c1084ed18cb63b3e16182f729fa0bb275fc1db03293ad631e868709593a6e18a95489d1f0c4c5a2482f804620ba740d40105a939ce31b8569095a33ce0918cf29c970c544134c6189ee13f46304e29861e31fa6ebc0f702d5374e17b945e915f559c0108133115d36f62f18dd699e7047401c4cf18a0a13dc5824cdf8436529266dcaa10a0e2f5a44bc493112d2b7e07b8124927b1eb405d43ef87de4a8a49cc93d12722b7a56ec4cf15b930fe43d8ae0987b17c42a04139899e39ca089c13902252f8e246850917c530a61af91f497c736f473f4bdb862e4d5a528c50b0aa926de2e994ea935f0c3c9ab48c18242230478b4935811a144c0cb4931935e24d41938930926b29444db8be317be176449a8860934f230425649658d3e45fa498c9b7188631242ec8965126221824b2cbaf0c96310c6248965134d26de4db8327134e26dc3258c43141a2f6c26a8c4123ea0d7c9098c4697b729444db89a7141a4b443f0879b1566310c5ed8c4123da145c61f4bdb8c9647d41af936f188d2f6628b905495c31a7495a4a51a3ba269a4b2c12112ca42724dbc9a723ba26da4dec5ed25f9269e4d789bd134e0c9c4d649a7934e199c3ec87a1064e4b2c5f049bd988630f44de86670fb21e849658c46937b133c50649b7975e0c4455049af97ca0c9c62549ad97b2133c4fc44eb8a2613aa4d3c32717bd2676a3b8bc328ee265e1938c2892f7190452847858f0a13c24b4c79f0f264d424b2c35f242925762468896929f2b944e584d515c124f627d850719b524e627c8ada926b2a8427d8bda92632acc27d8c3e925712c4492c491091e082c48cc20500711a5eaaa86971851164e2c98f8a8c9f02c406081e286db0db43278cde85770aec0cc4913a31e1552481c121213a3c5c0288e8e91e337fc97a48c1824218eca0148bd9bfe412245bd03f053e455200dc01b256d22d600d906c9163006c87e48af80364baa453c01b23a5228600d929e913b006c795444b8036112a07dc01b01f5226e00d8eb4912f006ca1647bf80361efa362c01b0d89224600d92469117006c4d7410180360402443c01b29c9015e00d80568acf006c2b345918036164243dc01b297d21b600d92b090d7006ca4c484b80364f323e3c01b0f8d046e00d811a9083006c9f4483b80364ec20ebc01b03ad0e1e00d8386906b006c93a482f80363e8240dc01b2435204e00d8e28887b006c21e480b803646123fdc01b230d031600d80c48073006c01c47ad803645623d4d2010f59151e18a81c106690d1e67e8ce5068e151c67746e1a95e2b1c18b8b508d2f0c341888ac68c9f177c2e98ce28c5b19fc311c3690a7e1884311886d1fb516fe2f488308b4b140c1b489130c42188c43686e08a8f1164898453f915e392a275c08d286606641e3938c88ef11dc96544a18bb253aa23bd0f10f5111d698f827088b70f2c7f943b581c211f21b6c5db0bbe33c21a3cceb08ea33ca15dd4a3033502ee1bc82028057006c08f946e803700ac00d82fd0056210c00d40b986960db2055c5e507bd014e88790b30b1a4482012c68b068d006e00d92d7003600ac86180ab00a6009444d864b01764314267915f0fb21dd48ca869d0576212c286868f017217a42f38931112e484c49542bb899e222c49240bba32a014c00d80251136192c01590c30d3a142434780b9252e17a449589311232156c0c740b98b9e014c00d80251136192c43d893505463d142f889308157006c40d405f8a2a3b0202ec10907d1009e22d92248037006c8ca402580560bdc7e7401b8056006c17b8026803702e445e88c1004a210400d88b10bb200ac0ef869d29d222da00dc02b03be143434e90c3017602ac00d868f0bce179415c8093068e00a616994a8804b02e4014805d004a0834458402580ba02e40158029117a202c460869d2186176402f868f0bd2227445b855b0576228401294e88577133c086926880bf142428588a71142227424384cf021a0da4250405d8576430c02f805d08ee0ed4a648f6088ef00a405c88bd1182202c10688b10bb21dec45a85a51142133c282889106224b32014c477017602ac15c80b900561a74861801b00520844347850909d60bdc45e88c110d6202c45388a10bba0c5c2678487073d13ae015869d00be51ac1a385830a8e0efa23bc477017602ac15c853f017200ac27582f70172202c0868025114113ae05d80ab057213ac29fc05f003600a4a358581042113ae01582f7037e173c460886b0c7e0c5c275889d0a0e4c8a275c68d0056430c00d80290b7d11de2e780bb01560ae405c802b0d3a0d1c15d888510d60c5c460889d05bf191c42b42bb85ee00aa05ccfd5057620d405c883a8577483428a802b0d3a017415d82df08ee4b2429f89bd12f625a432784870c5a2214685894f0d2e1fec3c384eb079626da316c05f0bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c5a2f9c2a91c35043e00c943b041a2f3200cc01927120c8c0878a3080330c8c2f985d1003245cc32586610fb24e2443a882710f23fac93248758c9619843ef87a50cbe0bfc43a83a527e244549c64879aa9a2a1a43ac2b70ba2192c33087e30e8e1f7c3d287d90c7e079c9f8887510f255349af48799f9e2a1c567845f1eb521d643a88790b5643ac84b82a31317070c5ac4879997e551c5ae4875950e2b4c15185ab21d517ce19185f28fa7158c9b64757931638c443145f380324e243d791730c962b5c5b0935919864a7c32f82ff074a4e0464943a58a12251215fc1c124d5043eaa689e080330064079410b80ca3c1a00cc32326e645cc32586610fbe1aac3d287d90cbe0bfc9c482b716c24a949f89375271a553432f82ff0c7e21d45aa887710f22d4442585f300ca00d4011834905b23c545ab8897074a121c33282bf0eae043c08587d30ac200629c6c2b70b722d7415190eaa6eb4dd487482a316b94e261069172a7071964a25538180ca3c629bac5ab0412412a103c5ab040d4dce8b9936f8cbe0bfc45253678b72447a452c8a512ee0df442551739772192c8b9464d842a19329afcb5916a2070c777c0651ddd4d76709886d02d137de0908df711494d662809182a6ab341c27f8d388a7f31dc29f8c5096c3175c2e88b60a6a72d546568ca9043230b29a8c30d06262cfa9a4cb53061e30aa9a3c62f22b14cfe80d8f3b028a428297fc5d72a8d34166828ae6a4d72b5c0e48b12a19349ac97f90c91979372e0648dcaa673197c49845a5898e16928e7c0db239d37f60648dfc847b174411e4db181b236c23e0c0d10f81029e2e880a68fdf25dc3f746078b56181a88dc5ab22353d0e34e8f4296d325dc5b4507b8b5e41ea99bc687291141b62b2906c9eeb01b47ba52e38c7e4b8a29bc4f50a6d3aae2ec8eaa925f195449742898bf60a222cdc4fd0b3548ee2e8923a9b97010c6e54117808a045a372c1490dc94cc606b957a801f06940074e3f8bbe38fa6d8c42d1b614cae2ec938e8da70524369516fa2de17642e88c16a25b3d3c2e9926b25fe4324896526b95a227540e48b0e97070c5c5c14ab7956e0c449354ab7956e0c3c5465323a6460c5c1878ac095070c44541532396960c4454b532186260c344ef5319a632133c2658a20a633289426b8c88a62b4c545aa830f18594c56189830d16814bde97b8315061a271a984c9c9062e2782407c80f159d4bde4e4831114154bd6567831118614bae9758b5f061e30da975c313061a2d2a96dd2db16be0c5c56a52db86260c5454b52d7a5ae30dc1888ad4a5af0c541868ac0a56f196431c85a6a56b4b4425087dea563082c99552a18cb2338e246944a8c4f3c5c37d44998c7e156c90984990c4d2ff66718bfc94df304c1938c7294cf299c27a8a6ea53f28c465694f515ad4a5665c928b98120c6c634527d8276412293acd390a022bf21e9c01707a6130a90ac4f50a022c1281ad0350a0a13dc553503597e613ec55242c58c7640d4162515fa6a648521c5c03522bd0b161628cf3071621023e8d081203642843e88f3aa4cb0c8c8aa52479712491c9a9823918c1491e90a8239244b315c27a8c58a4374fd469a5215a70634e2410c5f11041292e2808a4aa41b483458484f915dd483627d85071a2144c69c091310a0e345a78bc38506ea33cc3d68f16928713cc4a184b389564834259520f8cb212346dc8e86a41b123c6794b7983be1434a5480f7032d13ae1af84ea95e32bc418b8b78957b483455e8317168d483618783111525422e8458abd062a30ca4f6c9ed061e285a54cd20d15860c3c54c520d86220c5c5a6508b861a0c445684a6b94d614044ea4fdb89ee3f6a671c32718b91fbe0909521041e338a042c5110242230478b92c70d3a077ca54863321161a3c04287eea3db26cc74f8998857b09a415e4e61870612bc730856519e543b60a68515090a049c93e50c397fa133c5034f4ba1da141c8614a019402131c26a89fc9a0b13d45744afb95f634147a55089a1122bf42818aeea11314142838d069eff42247bf51bd8c0e446c14992a6a18b4e64582453b838614ea103c2072097158c9a3911a9fbb0c8c5154f7f9a12141c57f4f579fba46f47bf904a9a074d5468184f91a593cae7ab8f2a940328042678bf49f43121c94a4a2d9952133c5164afb9a0a2bea55fcfa1218a2b4254acabf152a0c445a44abf862e0c3c55f51d3a3a62a541898ad2a3a70c5418b8b5c986b303c2638bf894b330d452c51d18a2246128d8c30f1861465616a9187870a0dd442051858cb212346dc8e7c80c7018c4fb515f8926512a8acc63b28b500ae015884105a944ce89985010a0e2faa8aac327185937be6f7933f198d44fe89f82d495ef133c57b513f8b2e525a899caa309fe2aa2898d3811621446e32c9056a22b19642468db91cfd338e10487ac96d31444090949b095a12444054b6599c62d942ea8b6899c7175c2f18ce2a1fb17a46da50f1a1e22bc427c8b0aa1e3141c27d8d12a073158c81c4be98a0e13ec5f450ed960a13e457550c5862e2d6a861c4fb1a1d30e661c830d06262d3261ccb61061e30e2847cb37061e2efa845cf430fea52a2844c5050a062bc27abc30d06262d1a5c4cf5726be13dc5c4506d86f6552a82ac0f902493fce024804d0335360e7f98d82a0730e24aa550258f5a) (ReplayFast.packedGroup 6 0x2afe8a8898d99ee2632551c84115450de6254837924c633ca51ecabf126127568598143205d273e8828a3c938b42b41d890b08c0727644ea89db138a273c3258602986f1ec44984c2999ea24c260ec2151ead303e39a8344967b013c82a4b2996520c9c59e4c0d809e0e523fccc0d04521fe2606cfff027640ca3f9c5490fe527e6506832713f12fe602681fb0c7a22742b2821097d7160c5ef4be994fe29f45208a5b14e6191c3014be785fa19e25efd4230729109e2138dcc97bb4bec1a04bd788f21ec22e0c5c122a12f4601a802302492f3605780bf03c9277e18889de915311e445482069787221c1a9820907292dc672f92ca96a300f401d800495ff3ab475983a91d5d2ba679a8f050b823cfa56bcfd725b12b4e220854e95a34dfc00b480785ee201a567c0e71be12b2e8a990e70b82451a55fd11d1e360edc8844aaba2a24404308914c955310446da4aa59e3644741d891108ad318e42b4856b154733cc16a4a3d947a441a550c505021a0d9c7fc8e5a94db08e45c34a6b8a0a13dc58649498c822522526c2d5009a469a525c327184929262d99122947b3c641d6910e945b37e41184a2b984a0c9c6424a25a37e4a62501d00d28d51e8e3d1854093fb34c427d8afe93f73f6ca1e49f789fe13e42838b0293bb2a342838b6c939b273428384f9151d273654584fb16dd1b863708c9709f62b224e5cacb09f6328a4e4ccf11a5a13ec57c49ad89f613e457449a792b2384c0b481f925a6221a4cbca3d09aa133c652493997d22a8c27c8aa6923f2aa427d8c0091834d145fb48b3a4ea13f42828b1090f34d5428184fd1a2d21d603b836180e649ba013c361004d215e263949489d7406424e810909d50c6e282831a901f16ac82546e18a0e13e456646c7a62a131c031c063061a3a3a2f9d21b27ea13dc6a7455f9a9e13ec58744e181aa019a18dc4f715990b7e2f888b2840f41b4405410fa58e081478b4063a3622d6200cc01900c6043c50284d7099e13545f08bfb182236cc28491f5222a2fbc4a2835f183a4c4460b410f80c617cc0318019099e081c00c84d509ae0c8c0318c91198236cc88a850923ea3274666894506be043a103ccab0636316a087d311198d018e00c8063021e081ca278a0313fa0b7c270880f10c1138627b89fe85bf27dc189820d13b9081e031810f13ee081c11389fb0baa1b844e2831505bd081e031810f13ee280c37089c5062a191c2e991fd09f627fa087c0630032133c0878207178e203c5528315206a2182103c10f0032135426b8063040e1384113855f0a1225145508cdb17ae0c5443c455f844e2aa45ee913317d60c541c185d5241e47f43248c0e89c32f0c1d28bca840f043c00c84d509ae018c270820723ea0d7c2af945117bd157e8fa835f0c7e36cc323866324261f645558e9b17d9081e6068aa9040e174c18a84f3244647f41af8649241e303a270cbc317962f348fa8db3222a0d7c5e28bd108b62f22087c019099e135c031810f0dc226b42af86c709c2203e2e890c289c34b443ed863f10c213845fc929b17ce52f45f944e1a5a21f5c3fb87d924024cbc9a684e126191b1e189820d1655157e03192d10fb21e849658bf6840f30342e991851bca1b1c607410f97862f1c9ad864706be0e0c9098bcc80c70c8c03183230032133c8aa8323101e157c08782070c9627844e493090bae089c42b8a22901f4dbc2afc10f040e192c2af86630fb21e8424691dd101e28b4101480f90ea192c994880f24e121d618a83131385203e33187db0fb218fc407954909f62922407c9d1297a2732370c65f123d157e08794291455043e103864b0032197c26b84d5021e157c18d880f0a12089c4a28b6511821b8449c91fc901f089c5b88c41070625149ad84f324e20c541898a908abf043c00c84d509ae081c325855f0a1225144cb455f96b221d42eb84f30a22203c8fe410f8646006426a84d7040e192c32f863f0cc61f643d09201134e247c08791f506be481c55f8c8d2a9236cc88a855e934f322c6d991dd1932203caa48ace840f0c8c10389a71396192c4e48a250a0a4bdc8fe85d1146128f651284c71451272e10689cb134e192c33187d90f4247d4516c35f240e3f724e5c20d134e081c325801915a2123451689cb062a292c93885d3147a29b2525c4f326e229aa4e5c9d309a2272a516c64b0cc61f6431f8db3145a293418a91fd2a92292a526cdb3145a274c4e684ff14992b464e48a29145614042e98a4d8c964bdc8fe49a7864629344d38018949b0c8c106801909ae4ce43258207149a043c33187d90f4218fc568954923ea36cc1af920719352b4608786630fb21e8418891f506be481c619410f821e2b42526c01909aa133c526832319492936191801909aa135c103864b191636cc9b58c990baa4bd48fe4a2d8ba61754526420786460064569865f123e4c6432592d10fbe1e94a0f8a2b040e28b49f88a3095a7197c00c891f134f133ca32491f8a2204844d348798baa218243ac9451915043e61492128033006408792bc8be728bc18d8a1a858b0b1416a410f864600641938c368033006408789f70be6281a087c10f0032197c17f8875056e21e448f829f21d1247e59b82a91b2e247c59985ab02162ca243cd43b177121d60878019164e55345e9410f841a043c00c916f10ea17cc60c48758ab6)) (q (ReplayFast.packedGroup 6 0x8240ca8f011bfe1042136c26d0326006c8ee82d314861c3a136c2fd0b760a220c9c01b04fa0cdc19c83d505fa201c00d829304fa064c1368479066e477452b85830f62083479a426d88f20464090811f059e0e4452b88970b721ec43028abe83270bf4403801b04fa0cdc14982d303261a340cd8ff304d9064e166820f04120af47808193082316e49648586880f007c8f843d58a1a15542a780e7088211f21a3ca57050716ec757427d80362b84141827d0036201c17e82f7059a083c10485830afa3a6c80691dd14ae510a159d01b24fa3cea141c01b15c20b4c00d827d0fde201c17e82f714ae11e4166820f0412083478085b919ea28d479a824703b6406c79d8093027622f4672427d80360bf417b91dd04fa3d0c52b8eb3068d09f600d8ae108f1006e17b801b03a718cc314816582ca005a0b5c5bb04750596a25803529cd006e00d833705fa0bdc66c816502d6074c203827d239a02ac52b82d30f62200c3e8427d803605940b5840703a6336419c833705fa0bdc5288411049617a415991a31b6a09f452b92fb229a428479d8fc5219e45147c481a300aa00ec14183d4882305ac0b282d300a24b145ef44078812101a0e9c4111e9905ae0b28cd90036201c0b5820720da02acaa5849524da18ac96494e7083e4624955416b82ca336400d8339066e0bf417b816b22d617a46da8a57226e428479d80d100aa00fc61483372142068c159824b07ca056420a8e1708523f1489a915082d7336417e82f71852165c00d82f701ce194400d81650b82039c169859705ee4bec9368cd9066e0bf419786cf12623a1c1f287ed0a5205ac21b901b1db63f140e990a08fdb385c52b8edb2092433c0f082db140919469b18136882b105c20a8de28b83100c2008de283c345142e090e482cb336400d8337100e0bf417b82930fda194416682d324da4bec1078209041a16147808de309e61ec44fc880303c21f4473f854d13060592401cdff2ab613020f0c1e1129e3ae4752814b1fed05966238b6517c22ca40b28ce115b91fb61498cd900360cdc40382f7059a0b4c10782091e02194467a87ed0a9a27e4aad8523232626343e8901d02923cfa3f6ccd90ca233d414982d31d0e083400d833705fa295c79a465185260834567801a8527336417e82f705a60a4c1c78e7f0c0711e461b44378fda3c7a149ccd905fa0a2617b8f5d126107864018ab315122b94792918282cb33e45f28ced0ca20854144412f8cb236e200dc1e10476078400d82d305fa0bdc301833b025e082474280ab14ae397ca21412f8c060cec0f0801b05a60b3440382fd05ee05940fb904729fe40341498e5f0186196449884371cfe45ac2cb81cf025e5384024934f083e11346728be917ad059617e86030676078400d82d305ee4b144988a0715ae0f7c8b5859702ca33d4387c05117bd05961a881d90822150c20181650e1e0ee485f822921e52b5e51287b0940f0b4c96282fd06760bdc7648f3b14ae45ac2cb8b6706a23b746f8813d140e2814aa68a088e1f3cec88090cf228a453c824908101a610d4387460383c2006c16982cd100e0bf417b8603041e082474280ab1e02295c36fd00d288504fe09f902c8c070bf41a2869d03c2006c16982cd100e0bdc9628a5712623cec80d90a1028a180c0b8817921023f146ff8049288607dc80692c91d3504fe0a2813f1fb1078600d82f71d66083c10685830b02336431986290d0e512c01a895b200a482a00dc2d3003639fc36f81e115ae1a143188e3d002d2b5e0f08209041e1b7c00d8cfd03b20b3440382f71e02403478287f30b0a3d7477b41e18dbe08ec169801b1cfe0e3c36f82fd05ee30a4169801b1cfe0e3c36f8cfd03c24c740ec82fd05ee1fcc66d83511bfe165c132893115ae3396880908121ca406c8fb8fc48dbf006c67e81e1263a0b4c759820d19b2423423087190dbe1b6ca458175000e08ca66cceb30412083c16688071d1d311e66c84cf19c92f865f08327188d3d7656b94b69d1f3c047474ce19d4a3f847ab80051fd2163403e8ce09e3f3c7c26684d7160133f667e801a97d3133426b8d4b1a864cac6a64bd797d2438c1dc8ae88fdb404c1dc8eb880370b3440382fd05ee006c3f68a570e1a3d745e690471f9e083c1048f0117ae3bda7e7ca571d5d3d7617e87ed14ae006c16982f71d5e08345eb8f35a67e28d2783c2091e03158c74d4eaf88f20d1a3f6c01b05ee3c045e691bf0fda411c7578f058f623bda757c2f71e022f3482391bf091a006c16982cd0cb240444ad87d31d5d3c0616983450d1639f277bc605131a440c79f822921a13ab61698e8680370b3440382fd1d66083c104857b0036295c3868eac80373acc10785830af6082416982cd100e0bf400d868726da16e2144c3cb05113ace17e85ba9d5f12bc75a80512a290d1e1c783469d5b16e474dd141112e00e2747c2fd0b7133be2db847919ea4ce45f28cef219633e267ec69d0689336e38884c096cf2d9c5c384cd13e50d1e66d83469487144c4c8833b234528d651a8a43148a28ec7ae89e2868f4ce41a343d9a25e11e401a953d07b247c483b434788f20d1a677ccfd19ca11646774e5f981e2f3410f4e5b9dee3b726f8cedd05b63c024e2c9c51df134b63028cf519ef26348914cf1a4860d0266dd1371e760edc8a64cbf80a20e4a64cc37d1545) (q (ReplayFast.packedGroup 6 0x19463288327064630aa328cbb1063e2f1231acc7b04722e82315d3010849180e30182ba8c4717d453d4603812602b48f845c1861e0c4c61d45b1969e0c345b142c78ad213f49408d71058d161e6a58a6d18bd15a66a3914a89774d449a44481862a2a6a21bca6b1a6613ec580431b8636272a213d465063e0c8c5d94347868e352a20ac88f047223ba208c31706262b621ecc1c3038233121ebc7ad0c4d0f5653881c514650e3634c867483a706d40e9437d8a0234321bdc64126050de6513851714510d1e1b48d2686732eb418b8b22858f17d46b7427d9a32131c68442518296425a103cee90a0a13dc4e841e186ea0f020edc191084907668d28a808327350480c8d5a82bb0da46a640318d160cf40cb4021990e0c9c613401d862e0c3c4e3401b80360084735801d0042006c01881930ec60fa40ae86830232197416194fb03b216a467882ec83b30764125820504d2076c8da895a83b71b6ca9186f10d0e18c4377835d100a0f6437941d989d23c244ad415d8d060d02018c01d0cba008400d945f058653ec0ae820d1b5a00c403c80a9016e50cc0ac884314ae16ec67a81d880630074a7d82c30cba008400d945f02ba08346d68289282616d43b1803082bb008400e83e90232197400d945f02ba346c05a80b70c16076c34d83d683b702a405b848100f2493c52b81e10b060a0403980771f5e21fa0ecc93b126e2474496892319ba188a0aec01d0042006ca2f91e502b900c63028a570b763d7455f401d8042006c735801d041a076200ec01b0042007431a82d5032619e43418bdd0b6a18c4314863325fa4d2c94e827c803b0764106801b1086076401081db003a00c405480b712ee081a0edc01b00420764144825103b60b1a144c205041600aa0edc01b0042076c49881d9006e00d4011828912b24d740ac80c304910a262dd8288858f006c19f425183b2008419c868b067a09441638347011a0814105886a867355441a3826b1bd50b1e2dd80370e6a4044010801b058e09462888121259d076600d884304a2008400d81d910961fec010801b114a295c9b3803527050bc69958a5a83b3076400d884302b90b1e52b85b083b3008400d8df68043006c010826703b20b1c00d81d90c6a0b5402680210d3a099c1a0816b0412493c19c86290c66469c25f42c7841a05aa0ecc0210d3a006c1a082c70cba0b0c010869d00360de40ec82f107ae47d48b5820d25610de6010869d00360d0a178c65d058653ec1f4956720aa293401682f12486158c25e82830a4621ea163c0210d3a006c13382c7041a2f742dd946b0036008413382c7041a16ec34e826b0686006c1338549186d0b1e010869d00360b1c1a04339993247d2163c2c700360b54317863b00421a741a181d903a612fa163c04d05a20944010869d00360d0c36682c701563c1c56783390b0a1d9c8e3433984ce16e469642c784ce16ec89f893123161ec2010c01b05b200820adc6870d0a005ca9284268043006c42180210cba0b0c00d815b058b2934177415b80420b14102815b0bd2197416183e9003612342878f8b023a0de4a5c856906f6289419c42c5804253ec1f4815b0036197416182c5149a4b2482a42c5891a04740fd8bf912a60842141c2c3227d078603b8aab03c226d2120cf310fba2b120aec5bb050500860ae824100420b1a120c01d006202a405b8251041a081e0ac85bb072a30a2010c15d0036090416a804d0042081a120c65922b1081e32c80fb1b7105760ad801b02ba1824162801b02b6057430485b9023a081c00d815b02ba40341be811d0b7212343d8912f026e12ec120946a86fb16e499c8cf9109a2f921bdc1fb17f2222c31e889d0bd20d6c20e415d8a1e123432c81fb06f616ec0ae82d526da048c2b482110bd2498a1bdce8505a21f4a0adc01b108611e40ad85b90f62006c2dc860519ed0ce61769243067d056e0ad94fb07d2006c19c82c308f23e2c3e985690b761ec44938933126e24749cc89288673049401688ae82b7006c421815a84fb1b24261415b82b609f4163c01b0b720a0e52b911e82b7006c32c815b22b20b520adc15b0506158c02682d1041208349278e9a85070d1c13ec01b050609f430485b905aa0b1c19c828912610a0e13e815b02460474141820d249e159c2dc820d249e1234405837d23910a0e13e85b90c0509f600d815b25f609f416a815d05aa12342dd820d0b0612c495b868b1b76038c1a1427d803611e4091811d05a225743e992110b7628f20adc01b02b64d1c16a415b82b6006c13e8282851311e455242838b720084111946a84fb19640ad8a570506158c026905482b7006c14482d502b608342dd815d1405056e00d82d5058e09440ad85b904fa0ce640594b10d1a526a0adc01b05aa057424685bb0b06056c258428985a20a22166c11d19c50a2608e812300360a2410685bb059a257450142cd80ee02a40598fd503ca4f12144c01b023a048c128895d0b7211e413e880b06fa34b213ed00d284a33ba0e9c6cd11bd006e17b81d3003509b631981648327477452b870c8037006c0c9826d07be09f41444293859e1e4213ec69d03be144c2aa854f082a149413e428980362b84136427d96f247c4944426d8326006c40382fd05ee09b4762833b067209f41c4837b071a295c42082090b063c0436f427d8bca144c16682d3041e) (ReplayFast.packedGroup 6 0x1f7c6fc8647119e26d415189e4919f50ec95d4749968255345fd832718b508f62b7937925a21f7c3d287d90f42191c467823d14de166c8478749159e290a3a4c559157d08f696887d90f42233c323856f26f21f7c35587a507ca006c1d38749259a293c7a28985054629b459a8b33060208f24c2ce99287628d23a4c4fd058e13dc3fe8f450c261d2421781b104f2036c4c289870a41293e2fa85f1146b31f41878ba2919f2df453544e989d2464a147c65f1a020a3a45dca51146a316245cd2d10fbe1aac3ec92010c8e233a459c1571ea504e609c8018831f0dfc34e916d0df504e6a27818f11762ab445c8a4f003636cc96887d911662bc409c8b8315d904e619384c725a21f8437487df0f4a191c6418a1b1d42120c0e18139021a43b463e4af198e2489c6b94a4f8ade22e45278311177922e600d92d10fb2191c34e916b22da22e48f78af102ae286c8958c5a95e3358c6338d2f0a0a489a556caad064e2b02576c641116631146a44a4f982245bc280886091774b443ec87a1259622ea4c1c11d13051d26323921325a21f7c35587d9240217c4a1093d30c263aac06d842f0e922ed245dc8bb2575247e6d9801a9177191ca0f891f25a21f645ed84fb062e22ec1938c0693cb45d44ebc22b0bda155c5eb491f8c8e2334a27832715592336a0f8ac091774b443ec8647117613ec9ab88610ba62d2a45dd41f18cd192e48f85010c95227e44f84f509f62c4a44fcd530a022c2a325c4f5154d14ee90c8f5302e23fc20c7c53b0cfa15bc0c7864b0c82191c96891750fb2156c5b2453b8ade192c44f853b1239227e2b78f2e8a7743dc898418f8bbe192c32392d1031e1f842ad879b2262227c0f98c71143614ec641489fa5a21f7c355864716222c7c4eb854108b2135434a91ca8c97006400d864b1176081410589e507ae227c19388cc93cb192c797864722ea18942ad8d0715de04e452748bb9176142499492d10fb21e842bb835f0df618cca1b48bb8c964ca43bd864722ea155c3128afb15e22bb445d831716da04e44f248bba6524b443ec87a10aee191c45d8efa95db2dd418b8aec95f74ca432391750aae1dec48e8f7f13ba2bec45dca7b05462f72325c0191176192c2ef818f0cc6156c3ec87a10aee0d7c1b4920d123a47d457e8b838622316a503cb8315f922ee00d85df1272247450382050416177c32392d1031e1f642ad87a1117615dc1eb836917f507d62e281f506c52a2e8ef866689470da4251427d8bbe176413e49dd93ba140c2828a8a986f27dc68249ad85864d1a247c4f5135902ee24780ba91bb41ec46e4c358ba253a2616c5d91d0530a62d591bc8273141409c478589f61e123dcc0d90f712fe62b58e7292072da44814bef854636f2412c3270a7d11c64128f431d8211c42928c3e97d315a495445a59ae634942d28d4887e317c41f84be5864e30625f0d12b14e9247648e91fc97bf0a8c90e4bdda5f217b45ebc21325f92f161b4857697630d7c6f24b7da07e2d06595832716812de609982ee8107033c0414b678bba176c5a94ad395a615525b2d13115de0f446284b298bc6344a580c5d127a52a560538a9495ef43e461e4add89fe4662295c52b0c250ff628383fc95af006400d85ab237a0f0a567c30f17492afe1938abf18fd1ebe8e992db014e1eba55fc64d273e4fba1b0c07727461a341b04a9d816601d41f48a9c955702b49f24a9d80e602a4a2e4a9b8fe21b8a548cc55079631aa546c7f12ac11c2e56d8dd883e31c2c0f84a8994d20f2c5294a05a5ca335c9728a04950734846ae83cb1afd095e151825694f717744da496992d24b2a371c1fb1bd9187637193ba860b1e1c9008759060a4ee22e3d2010eb2190c30e8d4b0b0e171a024c1210a222da42cb82bb009202b48f88ebe809301240494a6da5962ef2535d43b1a890af602482bc94a313548154a4398f2252c63f4305860a45da51ecd3908b2341a43dd18310f647f251ac4cf142928a6ab484d515ed289610a8a248a77116426a853a944b0c0c82e47a987961ea2503ca9d061e2a0a502c2a316c5280e5018b0d09f22bca501c50709f63452453c639114d262660b8bfb182216945f7453f8a7e316a3d4c9890f524fc24fec5df1a1118361b4860c9397082c1028aa2936b0a8c7a2455fa42a157a0a8c2a302a1260e091895c8c070aec30193ca926324c456c831118751f262ee87c8929f42442e990ee8cf3352c2828b20884b3fb421241ab8d1206aca5c8678927b50143504937880a0efa311c623150124ce2469195095d05760ae8d288c6b18d46bf4931862a0c34562492d824624f467949298bc22a2a367c11d024600e43f886ce924f163c45548038392200a48ec62106f522f618f8c5c915f0c7c5a048a593fa141427b8b0a909b213428284fb16f9225e44b85d90bc22d3244bcb470bba31e243dc6490c9630d2301c04b0c05213654684f7151d210661884fd185920169fb8d5309ee34ea401c1c115211fbeaac94ec87b30f643f781c9162912062ef85e116a51046208848116c51fee32095368903104424047ef94660f6456c47ed93b6140453847dd863e0c8c5df47d186d23e9423747c986261f223b3c37519e51d8e3fa85491c391c3e53f85f115010f561ea89da827f04fc72d8ec88b6317042d846df8832078c2aa46cf8246409233ccfed0071)))) (q (q (ReplayFast.packedGroup 6 0x39c85480af00fe3ff40bc8e211bfa11da236c245214901fe358927308da42e477c80e11f1a00ec072908501ce42a406380ad176626ac03f4bb382de05cc22a90589713495c420c24b049e21024d5cdfd0496210614890a490633be40729085100b052c8594477a14a092c122446d81ce42a477c805501c23e3401d806b01ca4214856843b21660ecc92f93310d5d0ab61ed90ae83ff19042ec875481a71db438080d30a6a07441548efc835b156c04689ab089a07fa0b2c165055a21020b2c16508ee0c7c0b282ad178d0596156846d04960adc23682ad02ca0a7c402824b22be491c5808831035926d617c90ea9063195c16182f92272434a2f9c2790c2911de5d984fd176d0ab6695846d055a17948af88050be62ef4163c2a308ed0ab600d8d2b08da4b5433d88310be64a6c15681ad0c8e201416389b4855b1a6c2d782ac906313cc5ee81ad05fa0b64418446d88da2e2410681ad17ba17ca295c67b0be214ac9cd48478c0a448a236cb8917b611b42dfc2fd108e006a236cd2b17b64b5427985bf041a17cc04685e9002e0f1c8af855b09e62014163846d24752f6e5ed816497bb201495a915e97b70c7c5de4bcb85ae00625e3cbc709fa2f2a420c327064621025ebc1b729212ef66309224976b0be416c4baf8ca619c215fc2bf224920ee41d82f2974f4b048f8492b8a220484495490f9902243c18f8cd0970b51e43474b7583862dd25c1c64117dd29269f9844d1e85243e4878c21064e3202487cd8705ee0bc46c28c81121e2e9c11c860521bd243e106860514910bc616182f70cba0bc239ac0d11b311bb625c84c1092a0d42349cf2d213e051480b46298c92243c99a459980de36da0d5c0390fe206aa111c223002e008c01a803710da118637886ef07561c32111c349006a00dc11d86292616088c2cc8735043e08cc9a185890b7a1c6400b80bf0de201bc93d91f124ba06a423046298d0600d401b86ed0c523fd49a58553002e08cc8f89447133a1184146834506120d443498bae8c5318c431485bd0b4e26325bec01b00310fd633f83f496f317749ed4b7796ee0c7c6244b778036324a5bac4c913352db617c826696b71f149e448878bc24f6a1d8c3b1110d290e5218cc905462d6a41bc29f172120ce419882d1b8220da5a8cc95063e312a443cb5100cd119e1938a1e820718f40fd8103110d0d361f38467069a393244ec7f11139180e8e084c0857f49ac0e182bf198512462889431213a12443014b67a4a6169a211c07300f2108a49ec5d912792d963558b4096c30c5c4c24b418c864cf21fbc6410bc61e84393875925460fdc12e4b35861a1cca58fc9f30472287a589c4b5096e07ea137d52704de46423a9d2110ea6367c08047e788560f9c3f34b11a47248a421c955d1b5528c65188b1113c1050676d8fcb02823d640a38ecc82833f2c0a08eba96230aa414f89f095f72bec15482a316a92bee5c2829f195928c6151829f146109ae13582b695e3105c2aa4aed81864e72567d09b213e0eb477a49af833626bc0cc4abfa92202fc9764aad856604f40a48edc94df1a648b54a6d9fda0f72535ce67253129462f29168949f43fc0e181c119150e3632b838c8f87015402d8f14804b1f0c0124917a15a10e485a48ef922e0c7c4774415882a26ea2b2d1e9009a08242b287c684e306441384a43853e47823daca830f6928f630285bc9403550c54049f79f0e414c7c38f771fc9279641d80391142423408345658aca197441d8b790071277e28b91db2031266e4cd8ff0935f06cca48499ba3b240622d2c65d0b4926265b3901e820f0b2c08349878cae1a64339453786be14da45cc5dd0bea22e24c2c5dd117349349ed487996c22d7c2ee8cd2903f16cc50282b7103d209652f806519d5207e3028d8722051d2e283952e8e931904725462d9c2605a41af83c7133518ae32b838d016e02cc293937a83ff37040ff923a8c1b18ac23c45a5859652d22c8cfed07c114fe74584a2891f1904281860c88e3369c1c984ae88db11344d5434393ee0d0a00ec01d13be270a1bec4d109ea4e846d98a38868730dc247837c82cb4eac0b240b98e9602e2083c495020d0cf603b807304e10b1632d82c305890cee10291e917a2112a178d30b05d90ad631d88a08237046c2c8428f872a303440f427d8092006211ec3bd223d059665184f51949012609c804902ca0756238801a82cb04e48ee816503aa09f432392d122ea1f642ad87a104fa15dc2d2823d1a7228f426a82f0847b131c1b48d1683ab15bc0b286670fb21e8496589890c8e2092024c1650272012428681df1fe61a741a182d32952024c15e939283a70ad411f404982ca04e40e980490cbe15bc994828f13ce297445d864711720c3c43c91fc83a704e40b2856f26524c5c310855b0092199c3ec856f2652169443c853f23fa1d244d7862d16ed059609c823d119e006c4c281d502ca0cec19e81d312b208141058077005600d49ae846d02cd05962f485132aa246044848164930b233c0468513003626440cb80751bfe0b4c14483732866387c26048cf811a17a400d869d22d6077c99b82e8847b04e400d94410272006c11e88cf06fe4d6a467ca01064e22ea11ec01b1b6615bc9bc92d10fb21e8411e864717fa29bc27e859b211e233c96589af1905233e1938b4c847b08f42b7937925a2) (ReplayFast.packedGroup 6 0x467c05790b08207197c39486890d161a6c77c90b52166002485580a5001e38dc01f83b9020642140ed852d2162183489780470322170a0edc0a52166002485583b91475040e297915b24bd002685680a5001e42cc77c83b303da0f940ed91b908da42c421684d101aa4214004925b26361dc435b8465204e14b47c690b5032206dc00d81e880130f94856804f0172029400794d7073a42bc004917b00ce3e34358810324e641640408f2102de18068d3902e89a310b41d98db10ee2496c359839d0012497a236c0a508260ffc7c68321215d07b685683b301720294007839106a642bc19094d71f1a1d6c3538e27031a1c1c842816f20b2534c0cf90b51b4a4ea485841db8d6a02941d99015204e42c42098f8c8207062400d90bc81cf1ad43b284d8817342b423690b303b642c424b80a5001e0ebc30084d10a6a14b484290b5036e07b43668ef91f1a20740f280b9007605bc85580e7020518060ed90b1205e169677c80a5202a1f048dc90851e42162e6fd905889a342cc0ed90b1075e11b40528a3a88db0e9c85981db2162125c0528db3215a11b49ad83751df240543b284d90a6a42143538f8d064212de1f090ae88db076c85683a7216642c424b80a5001e3be480a876509b214d42969085216a06dc0f240b9a07a010c1f980b887c71adc1b7d0271df10d56007836e83b7076c007835506df10fc23f435586aa3be41d381db001e42b48598497215e0dbc85a844108fd0dbe1a780a50e720c8484286a71f190d560ed847884070c8477c41db83b638dc554820286430ecc148c58b204d076e24b81db210a42cc101837f07fe3be485790ad014a003c1d9834f0e72467c85a4203891a080a0edcdb30a1e02940ed83ff216642bc38890b51bf641642738a6114721344534884314d5076e3449299087e076c8df428da8f61b320f6c01b1be5029605289d51df105561f5919681bb1a5485c40a581ba42140da81550d9202920ecc28d088e0f8a052cffd014a3be20aac5a501ba42140da82c31c15052e71b835506ae3d82081c04f1075039e71b8d91215e388c85640df94ba076206ec8051df1031e1f986c2814b0524859407f87e64b7c6d4400f80fe003a041c17901cd01fe03f90b1010642ac05280af9df254d43579229207a42b2052c083215601fc85890ad085a42cc41180dd1f19020e03f90b101a6020c31c862f0c7620c405880af015238dc06e8f8d014a421440d8ef9215209e485980c70352416485680df204e1abc91494d7020642ba06fc1491bf63ff2063cef900aa01ac0418831018e1d84357902702920b447fe40a59df2068c06e8f8d00d620c403f90b1018e015401d90b30a6a052c052925f0d5e1ad491c87610e0e0c8447486d7245e41640b78e03205d0376418807f2162031c06f80dd1df242a48428333034642cc05280030159029629a814b0d22497a041c83100fe42c406390b31df202947c680df01ba42a484285350296020c92f86b50666068ca8840d3885a42b2041c083215602947c680dd210a3be4007807f216202a471b803d1ffa42b43e08155205d02b60a5805503464cc40694083a1663be40528f8d01ba42140a58082814b42cc03f90b103da42ac05288232159029605680a90162003c05780a5210a206c8548ef9106211b492b41ed815a02a4058800f015e0294842881b21523be441881ed24ae092c12790a500a23b9c2c1946884eb10ac85741ed8152003c77c90b31c6e27540a48ffd02ab03d425b80e3896a2272056c00f00fe42c41f283eb07e642bca7b90aa814b3be401d90b3001e20c403f90b124be1ac493980a5215602b41f283eb010d02b606380ad03da039c04040a59df242cc01d883124be1ac4939807f216202b41f98da903da039a043d4f7215d020e77c90ad1062031c01f80670d5e01fc85892292079003e03f90b1216a003c29690b2801f42d485680871f1a029484280e3001e020c857400f9df2038c854800f00fe42c42178831018e0554232876f24e621043d9415580fe42c405883e507e61bd2052cef900fe42c42178831018e02c4052877108ca0f941f583f30dea42ba052c03b10621acc5d9400fa172029485480e3210a016c418807f2162003c2fc87e50ee21804418925b2ae1003e77c803b210a01ac03f90b11062003c3578bb2814b01ac02d807f216220c4063827b239e04b43b64087a15a016c85a883100fe42c406f80dd2152421404390af00e2029485c827b0c221ee2052d0af069e037484280df21523be402d807f216242d441885ed014a055485540a5807e1f9c1f387710ede02943a7875f04ea0dba0aad0af01ba42140d280df21523be403f90b1177a429413a829102a92ef602580df04c63b9c2c1946a810f01fc858842f1062031c058808708ca0f946e646f5840242aa148c5890de9021e06e908500b601fc858842f10621dc43b6925b010e402c007408781be42a4058827b04ea42e4852808707ba00dc7fa408781be42a413a90a504f642e40438290976f05cc82c4bb3a4be42ca1b7d05b12d20dba041cef9007642a403f90b1106202bc041846d8496093c23649ab80aa3be2418c07f13890ede85983bb1df1039e5d98ffc81c30edc77c407f818e039c0708f8d1df200ec418807f00ce039488644779dce4292072c3b3215901fe35892731df2039484280e11f1a)) (q (ReplayFast.packedGroup 6 0x4684856403b881e11ec284838e802b044482c400b801651ac00590a91df2005402880a50b0627143e5824b049e11da005c9c51df2005402880011ffa02ec076905900ea03ac817800b01d242c40678041014a003c0ed902707ca0fac35990af06a621b49e081f9216a4294217803b210a076485c81b10b3102ee00a80011ffa010405280c701763be49879026818f42cc85880011ffa010405290af07d63be41dd81da802b42c485580e1216242ac05280011ffa42cc6d486bd0daa033c24d8d93002a031a01dc0011ffa05e4298803a81770e9c00783b719ce42c2057c0011ffa3be406886e50159024606b8dc280af10fc294800f012242140d988b104e606c4859806b00f202bc06690a900ae0372057c43900b6498492d94db015b0f6c855409180d610e402d80011ffa029400781a5019605e46cc81cd04e61c1444892450372521c817408380023ff40ba90b300023ff407680a507b642aca6d93d11b25013e0008ffd014a06f40db81bb205e421482c81710341011ea9a87370fcd010e77c95350d6248248144001800242b2004c03f24bd00060008009009e47d2004c00900863e340238601024e0244007800900863e349bb85e9009e42ac00080a51c6e130429281292322416408190b0808700240008529014a02b48588043205e020c2604091801e00240488f8d015a42c40008529014a010c81780af122e020e2a1908501063b8482c4083a3c623a2021c0ad216242cc02790ab0756002400080a51df2409c357922929b642d42a181bd29a242140418042815f003c00480911f1a42cc02790ab075602946d7931b07c502b6859804f21560eac00480010a5210b405780cf21aa1192043d0ad21660ecc77c404fa166002405290ad009e42c47db8f8d010e080c8574087809e0f6c858404fa15a42cc00480a5001e0ebc02787710d6602b4857808706de3e32043c40b0121013e8568087017642cc1d7842d089a013c00085291df2035423283e507220e5c2c183c2817700245e840ada1660ebc8284087a15a42cc1d7842d00120004294800f010e0d4c05d90af1c4e3e340678154810f129c24b90ad21660ebc216844d000214a405284d90efa1dfc914877129ae42bc04390430a99021e22293c10d7e0f947c680cf08c9002604390ab00123e340c89085031a41640cf800102de14a40528ef9007e03440e687050d6622fc033408780123e340c89085031a41640cf816f0002021c77c8529014a03440e68707015902e61d990b2815b1fd42098e371e6e098c13790a9214a245c870408780123e340c89085031a41640cf806d02de000429480a5216203640e687090ee642b402d842d1b322714043846b05360af4854408787ca102c13a8464807703240529027010e1ad485a870703d5002601d90851df2000485980c902de14a405290ad0766409c00486b480773be401d80ad215605bc00080a50312416405c902f0d9a038c858814b138a076c1f283eb096d038e05283db216642bc19090ac817302940d380b90a8642d479086dd245a057c27382ac817303bc0d380a51b4642c477c80a50d5e409c1dd90b2815b02b48594043a0b2010c0008529014a0ee40ed8dd11b96409c1f290b1215e1ad421f870711d242142a186cd0cba520425c40ad82de42b41d580ad07ca0fcc1f690b127ae42ba056c043014a0792004c70703460732000c0a500120e9c00080ad2156038c05c816f02e60f942028f8d0086079677c81dba04e03246e2417380020d5407140b981c6000400780b9080a024205ccef91f1a02e407b905900120e9c05290270d6249cc06480ad2156010c00080e3087e003c23f81db07ca42a492b8081049e092c0b990a5210a2f3412241db81ee416400483a7014a409c3589273019202b485580430002038c21f800f08fe0f9492b8081049605cc9b281e5210902e605c949681c742cc77c90af00120e9c05290ad01c642bc0048001215a10cc05690ab001e076c77c803f00aa01c41d3807303da05bc0c8818d210a4164068925f0e3a067c35790b50ec211040de80c584e603120f6c0470172469c0edd0af015a42ac00483a7014a40bc85990ad1df200fc14894d71f1a1d6c98d91b90d6e3c8492f9059210a06cc09440e385223e32056c00900020ef485b40019c6e42c485981db2156013c0f690b5000214d484281b7015a03d4366865d05862c4c3f880d3a36a149a056d02f21621694856400183da42d40ed90ab2162029471b80ad01c640bc069800081c703d4366882b0cba0b0c0714001815a42b400081a70b15000685990b100120e9c052800103d21abc2708ef883d348a491c839d002a4a12056d0b1210a076c855804f21663be414680ad03d23e32056c00f0122102c8578071085649b405690a8851b3be4858908503da42d40ed90ab00120e9c0b78087051a3e32043c0d9014a00ec81386b124e6020474983e5010d0a360b78ef9216642c4052818d20b2067c2688da483db42cc858846d02de3be40f685c3210907b60f6828d205d170e05294d309a31c1c80a90ac83db42c485981ed001111b685890b303b642ac02780090172469c81781ed9df20e9c05290ad01aa06bc0008b111f6507a605c80a515be2edc4e941db86be0efc0044103a37640f2057c00f07ca0fcc0488f8c801342cc05c8a570206002485580a5001e) (q (ReplayFast.packedGroup 6 0x2ed48f4808f040a0244a09844a8123083432b85b50ced00aea05802b29e1023e1b090a680cf082c10291e905860b141b087bf114100ae10685b5041a0e9c8f3868b04162ed432b865f040a47a416180570c0a15a478691212ace4e8c45080fb005615b48e28e19069244640de8515222610cc1ce875b0eca136c03381c92132399c29340679952329c7a38cac80af019c44080571949021e15485d929821c542c7822a81074034000406780ce34d469e804f04f9019e033820d16fd013e62c804f194a34f40338b7f02ca0c34106919d10c1013e69e804f1a7219f419782d700ce2dfc4aa89571a764b4458085f10fb21f7c3fe92010d5606c413c8613085e036c365932d065a0c043ae8082809f34ec0338b7f1a7a013c2ec8083841a34d2033c0831a7a05940338ed31a75020e02b8ca500ce020c17d8d391a7605942f890f51a6a393c3028e771309020e5fa8d391a76015c65281650be216fc3028d37201a39144c24067861e316202bc31f18b1013e0b2886080972e645cb85dd1ae5011e16c85650096446c0278001008e02dc05a804b2236183a027c079016e01dc4d2946b23263d9a025c3a7009616243e1804f00ea01dc03980791f623c6c86e9117222241d4064950b0866496c0d492e8809f012c2b181f7101e0b643e3404ba01a48f405a82d90ac9011ea7191228087190c4c24041a35a19543418041092a139407f863d0afa0f02020d4f30caa46b4341804107820e041e1844108fe02a43018387096a07ea020c3c106ee53c426082f924a2202a01ecd630a2e35ca00acbc9196e4fc465c400f899203ca004c75102560452000d0ad1df202e40008ffd007a003c0b78041215e42b41a78009210a0294148809f1f1a48240c58014801f010c0078009210a06d400088de801f0024842800f008606d40f1800107d1010e81790ad008242bc0008ffd014a3be401e808729ae1d6c98d91b90d6e026ca43400b8766019c0f486ae80130294007804f034a0024858800b01b214c47c680472156010c1f28e2702de073402b8704808726ac0278009216214c406c8041215e10d40d2807100023ff4052804b1b3205bc0b89059001242c406c8041215e013c21a81a500e200047fe80a51c06010c817404b8096015e00490ad138a0104857834f24b6002474e90b0809700240058f8d008e42ac025804f216214c406c81a5008242bc052800f0e0a1dc40e681d108d205bc14e808f04d242a2023c009009e42c42988041215e02940238ef8808703ac717400980ae010485780432156013c21a81a500e200248594057813a010c77c80571df242ac02780011ffa0294859852f09360ee451d92c7146d015e0008ffd008642ac022804f014a0e9c03386b50eca42cc2978e528087013c0d280011ffa029402b8091205e51249228705008609cc04e80828087013c048902f00023ff40758041215e10d40d28071014a010c717409180ae3be4048905900ea06e485980d100aa0104857804f086a069403880a5001e14bc05d80c50e69024677c80d100023ff402a8057008242bc0278435034a01c405284e7201248d404b86cb0e0209cc041c1cb065e0a646ec90a880f7497c94386d680af00047fe816f02f23edc7c6404f808242bc02784332159013e859808300f642e40d190b3216a0104857807100023ff40078ef9007a034492f80570d621ad413c912724e61c1c85488b50122013c0dd8f8d0a6a416413090b102e21b943fa90aa8123068c0008ffd014a05e40058e210122072c12590a9065e36fa02bc05500ad01ee859807b0107039477c407b850e068c8598041215e01c40008ffd1df2015401e80d100af48dc92f40099df201541dc80d1246e0022005c0011ffa05e4005404381a23be2020c04100ae42d2020c00100823e349ee840b21563ff403d905901da101485880011ffa42cc052804280f7015c85a81bb00f605bc910407b80f642c485980411f1a015c85a84450d7e42ac0008ffd014a47fc81780eb1b261b4491494d92159015e1e3807b21623be406a805680f701049028f8c808342cc0008ffd00f601040419085019605e4063800b216a02b482c83db2156126c057902f022614a470f40afa9a2387470f40ad810642140008ffd02f2002c05790b2810742cc0008ffd1df20324041905902ea1b94056800a81073be405290b3215a0ecc81386b50eca1ac43a686af245200047fe808307b642ac24d834b20420e8426d9291087618a2041c3c7010642d477c90b3215a0ecc22280c900023ff4858800b02de05f40bf94d1236e40bc0528529019a42d470a8035235d03362168b110eda1df4235846509ba176c43040c7878e020e77c80c900af42cc85780011ffa3be401e80a500ae42c41dd852d085e019caaf86af0d6a1d9406380831ca642aa063d229215e111c85690b90bea55c2041d0b300ae42c42968ef9077610bc05280011ffa00f403386b70ee611941f2820080af42cc77c800f087e015c23f80011ffa00f4052800f1c6e0f94202840107fe100c7c690ab0772076c0b7817902ea421482c90bd1bce42a45c480dc80af42cc0008ffd1df2029402b847307fe4b7485583b9093628da02bcef9001e031c07e946b057a42b47c6805701064162063c529216600047fe803d014a42ac1dc849b01ce019a05dc0011ffa00f4052843f215e) (ReplayFast.packedGroup 6 0x12fa131c0592a19093e07f8495006a007c1278e8684c3160c8fd424f9d6a15e4238424d849a3f34787424d928e1fe208bc49b022e137c39e86d882ab15640aa420385460aa45af420196ee0a8c9f141f9858647a441789ca83db0c54632854683d72efc63f8c1d158507a60f489c313c207144f541e99006262c54341e59662012459c41db92ee24aa0e8c655059e0be43c8848d025e16d20dac29f00ca072411886a925e5019e0e880bd008a019c4e38501036a282c97b81c503ca287415492930e7e1d0c0ec86ab142e074405e80450b5e16a407e8a1908be17d430c41d98c8231120dac0450d36006c17e81d917cd019e02281e900ce1a6c0ed406780ce07a40e880bd008a282c990832313ea1e0432b82f9058628440b28a1d036a021c2628a170b5e03f2033c1d1017a0114033820d142e07a42d68a19143a531c8f58517142507a60228be703cb4f7c079406780ce03f40e880bd0e1a13148ee8a1080cf006c50581d1008a0c8c4fa91dd05f208349ef80670b690746022869903a201145f380450d32076e00d82fd03b316fc2d78a19143a30b450b41d1a3ce03ca0d0c5091e2e12ca022c045141e07443ef86ab034203f450e82df1435068650e81d10fbe1aac0228a0f0342285c0ec80bd0a8217b42fa8607143107660228a0f0bb607443ec81a1142e287c31f83a51422140c3ac8a1f03a21f5c3fb87df0d561f649008045141e20445098a1b0796176c2f8939b0b8a39bc309861503621584126845d08a20d8a0e8d2d1143d01160d08a17143e286c02280bd143a17440e8929b1ea228641e3904e83a3286c0d08a17143e011405e8a1d0ba20744508863f102a204407e84cb0cce027c4af8e1b0fb2118c22981b104f21dd429084f7093a1d641d4833114161bc405541d18342089c50b41cd8bbe1e845e241a1943e4b443ec87a12596286a0b8c2a902e101160228fb90f4206849658a74834301142f887fd0a2e4ad453140459f72011410689f10be21ff428b89e8808b18fc2eb81a1061e1d6497f92d10fbe1f5c35587f70a562764294824b00890686aa68a1c808b175c0e686470c7e1e843ba878703a2284c27a87590626282c00d83a7259627b45b488bb14221e64545895f1cc612740d080d9008a0d320e8c5d70c7e0c3c3ac816506fa257c53341cd8c8e145c4f48a130bae0c3c2cd8a55064e27fc18f8dd306f103f652089f901fa2ddc0e889e3054607345bc87c50f424b2c08181d9147e16a472782b7136907660e889e316ee2de43e29201043228320e8c01b16ee2884106940902050736522801b14422ddc0e5c2a9160100ae17c802a821f25dc090810f092106e6a0e935a836b0adc51890e8836712340fd86ce835b13e47d040e78d32039a0d3c10d16e9069628184a2810b374c042415f8626057a0d0c4f71bc1067e2b58cde82fb13dca534027889e009a0bdc5d1104105e62e883f082eb124c25f41738bb62f7a0b8c5db2439057e2ee8e3a82ab140c3e8414b9bca295a09dc4cd154104ae0288bea825301445e14115928634aa089ce7d0d1646b2088c45915b9040e081831f1885040e00d8c8c81fb17c45bb409d8eea1e1c04e40f18baa4a32077c377118903b67e4927907ce25ea075d03b1e2204ec80340e995da543a05ec0bd18ea03a463692d10fb21e849658c7081d331cc05e8c75041a2d14076864701d20a8c53d80e50bda181c63740bd817a220461840bdaaae0cbc0758c7525a21f643f187270e8e02f4636820d168a018c14f92f301da218412e816502f62da455d40ed8bba31ca05ecc7301d631d496887df0d5602f42f88c7081d703a417c80eb281631b417c865718e60b0c4938c6e81d70104074c0eb18ea31cc074816501da006c1068b4500c63b4a075cc4118e603ac5a282a301de31bc50a806504621c6c3e780fd1e7231c2077cc4118e6285403280ed0b5203ac5a282a31e2254b478d40eb841a03b2074c0eb18ea310407880ef18de192433087df1bf203b400d820d18622d1414f80e9046103be07780eb18ea03c407688d70cce1f7c6fc801b041a0b0c107820918622d143d6829f1346018411840ef81d6006c07740fd803630c2078c0f118ea03ae0768a15003647746188abb23360c5407540f19882135c50a40ed803603f407880ec81fb310450a8065003630c46368c7509ae199c3ec87e101fa1ba4081835f06ca313496e81090242466c0a7410398ea191c9098c7081fb285426b8c6d00ae0594724809118e503c600d8c3118820be4078945f142a079c8cd8eee81e30be46208c6d00ae0d9c50a80651e260be432b82c305b247ea077c01918e903b6aab8c3081d723741138c41189a31cc15480f081d3019450a40e78d361fba072c5f52721038e18f8cd680ff033c03f40418b5e0102070c5a9175d037634091990e8e113419a81bf2a01035e74c885d24a903365908b0d07962bca065ca8914fd03264d885fb1375031e2eb8860818b2a4464240bb94a654144ed40b9969e0c7c5b140af8be2144c2f481ac815b006c28491f31c59029632c84e52541027e2e8928e8137523490f883481234de42e885db0bb234742e885d91a7e024404d867b0cce1f643ba8787013a17442ec8d58813b121c2754091812244ec2ec85d10c8e2c5c8958d588137133c89d40918bb2174469f408f8a164572015c02b0586))))) (q (q (q (ReplayFast.packedGroup 6 0x2ea30869900f6076c0058191110a10240c48f7483b701ec090811f28c201c4035806f01420e3c1ca8409083617fc7cd40a18afe53ca03dc12128c2173c0ed807b014206340cb81e3056e07820f1c1e300ca206414f880883c701c4035806f15fe3ac4753843f20de11f20f0c06b1f4e3aa41d68fa8832f01ac03788f310fa248448d8313053e3e045a040a18a1a01b4035806f0142065c7b58ea303ba1c7c04d8f6904523db2050c07b0a1a047c34c80a080f7076ca30869929be1434294816f00e201ac0c881e1031215542018fc100f63ed41dc8eb0832314340c88af083c301b40358f791ee23a8c7b683b90401076e00580a388e60efa005c69923ce143408f81190142002c0c482e50a9d028635389128017026400180a3014201b403581971ef23a8c3668f5f0286002c7b9407b80060284038806b1f823e1403d8eb08263231c1918892815b04c46c780ac83734b4c5d34175a11a3822056c07100de26e44df80ad12d606e43dd8e6e815b04c40ba899f03c602b20bac9b902ea219c74f87bd0e62078444681db11d9078674f87bd0e5a174c0f041e38d1a1a142e789b902ea219c098807100d601bc0f1899f0bce22344df83171cde0a8c73d41e393723a7c3db879d25950786035806f062e096a0edc17510ce04c434e806d00d601bc188830b0582230c17b83e91bae0d04936825f1ed506e603680710f1a38ac4be4175826239ac17b81748263220441e8131110225f427a806d00e201ac00d8e590f1e1bfc0dc896b004a47744468867062e070c0c141b9826222044be806d00e239643c4877709ea121c264849f02120fa40bac8c3064e23b2098c881131d0356038806b00de391c7348e6e805b00b401a89cb0b2d0336066804925a21f643d080d50bc215bc2bb835f00360b0c06940cd81aa178406692d10fb21e840dc40cd8c8e0334098941f15a904c632380cd063e233206ac24b0ade09f432e8ecf01aa0c4c4cb943b04964baa06ac1650bc22182066c3170bc22474866816509e6188433187d90f422ec42bb40c9904e47f2062c13f016700645ea40a9804a006a052d0fd004a4a5c4974025804a0e0c09f848d23ba029401680b3254204dc30481db015202cc0f1802d026e0bfc11f883f027220b2052c20501924774012838506ea0e0c1af81751b660e9c09f848d19e600e48c38627126639f4346868b03c2162432c80a51de61cbc9b685911bfe04c428a91c1231a0bfc2ab85271c4e303c21480c50092033406a8b0f15d6431458c40d59d723f847ab89f704520e8c06a931b0d6e0ec42418b011ad503366b48a7309062c5a062cf2f06861ed42ba897b0f3e47543c980c503d62c846b2831d09dd03160668311018907ae2e285f1004107860128375070605d424691870dc61954064954083b7195425f40c9804a26b48ee8fb7077a0dd41c181751b660e9c09f848d040a0f6c0648e7f1cfa0b5408982ff100e076c05291891de5076e17f86e30c8a403422681db102e0a5c19b82b11c0a2aac910843d03c228ac6c38ae91596428c80e90832292139c52341e19e5e0d0c02491fd0e0607ac60c8a251af5076e56d824881930814012838306be36cc09f848d025e36e43b3860900320322012c13f1bca3a1c907868d0d16076c19e802503f60bfc10689cb0b660782012cde503b63a1c169802483b704fc90781db027e3a1c6f2868b03f6483c8fa8db3041a1c2c2d983c483f70b4c39441db910208342d983c0819319540648951134225fc22d89ba82eb36cc34382c4827f0b0c106813f1b66034c1ba817507c2005a0bac2c3041a04fc069865d091a07ec54d88530266222c0288375236a3bcc09a8f8b06be149c73f82d302ea11341de823d0a8620cc1288f1a82eb19741e1859505d9034e32e848d23ea37947438687009a07ec06986e3097205d48c483be81a712344298ef3135204cc09a80d2827f04fc10681070586197424681db02b22a6a0edc1db027e083408382c30cba123400d81591f162a6c2ab91f50522079c2db82cf212d0a46246865d0586083409f810702b22a6c75641598b6e08ea09fc20b058619740ac813f02660bd20acc2cb052217a4287848d058626a432e81fb12ba46d4054842302b221d2167c2ad219244b48664291858604fc32e92e705960b0c24689a9041a0e4c743413f891a0b0c16589a9041a0b3c2878cbf091a197416582c313523e2c2ca82cf0a1e144414885090b2a0b5400d82e303ce12f48e093a919ea04fc07e429183f60134169829115450b3e16182cb1f16165424682cf0962260c169807300f2380414842cf85961234106936100360b0c4d483930bd2468c167887513050b3e0838e7f0d3d0b2e083820d091a0b2c318865d05b20b3c17183d2859f16ec2d142cb8d0e1234a3f84b0858b123456884aa820f041c162838915a20b1408382c30afa3e2a162c2c5058639f432e8bb505f218ac0d942c5820e0b0c32e848d0d161a1c25487f10dc61cbc0288470820f379434591e6803f04cc24a8853058a041c8468f0d058a00d400f802d006615f44f242c582661974165933a855b0f641ea429d80e601dc03a842111b621ca148c07900ee01d421088d5222d09d613a8d32851b253c106938484eb29a42648d5484e719641c5426f86e600d428989370575069623786250349093e246944b049e) (ReplayFast.packedGroup 6 0x263ec9201001247b447387d90e4e01ac037820d11120c3c12d85d713650026004800b0fb201b4001804913260834034406da40201c40378e6e80d31f64900807100de39bc3ec872700f6220a005c7d90e4e01ec00487d90f4202242ec92011d3e220c005806900da01c403594fb05ee0b0c1f48205129615cc1cc85570cb618f404d90711f5a06348b3400b801605d204dc65b01f20d6401c40898fb21c9c044820d00f6004c441407b8bba01ea044c013132501ee035806f04ad004e001807100de431c9684009922201c403780090fb2480403d4009a5a2000a002d2d11c663a7a001c005015a01c4037891100061c943c9807a800702b40028009000621dc18b806b00de17741518258800b000c05f8009062a01b4035806f053e001400982590cf6060c37e874525e50016002800903820c8c40640138d761d0c97940058006004c00280ad00da195c04482a5056e0be4161906b1c060bba044c009062a004c002806b00de0a7c129872b0dfa2db43ab400d85f20a0a001c00d015a029400189010112015c09f8323115902264b680ad12020c54036807100d6121c3c281c11051000e0098699014a01b4038806f01821eec3c680f70006026c27d8e2b01120c542e590930ba22662044c0130d3200140ba80ad011223e204dc0ad0135000e05280130d3203043dd878d01ee1dac3de86ff0f5600140ba80ad01aa23f44bc800314a2250206ac0a500261a6406087bb0f1a03dc3c9800502ea02b4036807109f638ac278861f011223e44b383150ba21d52060c0130d3201c403780c101ee173406a80e1073103de036807112ea13ec71584ef12c2145409f8be281ab01c403780d4818301c403791d5041a030406ace6f23d90306056890b12ea264c18a84fb03fe26ca052c00d000a01c40378855014a1e2c3d5885f1cde218a052c0130d320014428817500da01c4715884f01131424052400d800a01b4038800d10a239643c587ab000a083442c8e9f10bd0036056806d00e2022418a88fd1cb21e2c3d5890b015a3a7c00640898a0202b4036807100d6022447e8e590f1e1bfc0c181c310310226280806d00e201bc71886f723aa39641068971212625d2019c64121f5004618f88e2801b08344824009800a02b4422831f1091000e2e88011001a000c036807100d601bc18a850707fa2d047219093030a060c22b81c100120dc2002c005002702b448a831f11d90016056800500660be4019801300da01c40358fad01aa41c2019c0330111004e0098089002600ce18f81308027004c0198e1f0cae3824034806d00d64f3c08c82f905863dbc7f6880b206d004e0198e1f00da01bc009808905f24182044c0c1118d004e0198e1f0026022418f887100da01bc03381c9053e41345eb905e81830c9c44c40bf863e21c204cc06b00de26cc0af890a80f739bc485403380f600cc0608099017e03560c693ce8133030404c80be81830c8c99240bf91320c7c449409980d601bc17c8f9680f706e4019c0130066091412380c3257d00ce036806f20d23f4c1fc9065011214b48334013802601ec7ba91ff0066130203dc099088e01ec06a40998066004c0608fd3017e02644ac932701ed0266037806b1fa6371c04c40f7a3e200d407b92ed13220f7205fc0bf24810356009803301a90306982807b837200cc009806d00d63dec34a8f7c8067004c32a8033018206ec0db81bd1eea24d454f40338026377c32a807100d6373c7ba91f11c7241f4019863d0a4e01ac038806f1f36030c2248dd500f60e6206ac06b00de3e8c34a8f9e80f7381c1108f9080270224046801300f62444050c31f11cd026e47e831f11a502668ff86552286130c53680c11c190226480831f017901ee06a88e3063e242a009c8f7063e232a002c00500261a64005850d1b41004e34c800b2aa2143400992e10d324f749eb854a8027002c1329460801701c4035806f1c12002c6e381b91b9d002e7049087011a002c124801701863732005ce0923fe01c40378df51ca249fc92c8e56800b1a64038806b00de001470492af1b8e3944956920524b21542002c69902de02b4a30800b00f6004ca458005081a105c20d808903123fec78e400582de01ac00292e124560262009d4610016173c48181970bd6240c04d850d0d32038408780130142066c1508280802706640098280821f05bc08780a10311043e302807100d600147da8fc11f86126c2b440a18a1a1a640c5950115a60ed204dc0a1071d01ee056800b0a1a1a64356807b021e4f2c08b809b0fea062c2aa409b8a1a01c4035806f033607747cd8eb12492026c7c882291f55045e34c94f706a64c4c2a5410f815a1ab403d810f07320e9c00593cf28c21434294816f00d601bc0c88199000a37fc08b81db1f3a1c7c0b08f931f8e16347de41db80d601bc0ed8f991ec61c7c09e8f8f042a20320edc0ad093623e419188a2822f01c40358fb51f823d9409e811681330264006806b00de3a9c7ce86d31f3106460b78099001a01b40378191031606241218fdf20ce418c3698ee283231434a93950083130264006806d00e2064203dc6ad0016518434c816f01320034036807108e6221480194df00f606240c5840d032341fc7758fe30da641e20c4c41f04de46ba03dc60500e201ac204841b1f823efc7e180051d623eac308814914f1)) (q (ReplayFast.packedGroup 6 0xec4234011802200b40288ae4802300b45bb80fd003605bc0288c9505520c540e08335016e1cfc3a0874702061c9c38b820d045608c415b80a516d6084c00882d30bba0974340817f200102de0168b7701fa006c0b78051192a02d427d8cec80a30be44c38050816b176432082a903d902b687b8c90814b0adc10090ea80a300b400d82f901fa079c5279096807700b44c6402f805a03f400d802f23ba295a017cf3b223e0b4c54e82b3267e0b8c8948e672b1a01c2016c02f05f200b47ae92b3005e00b417c8051014a0a04056803b1e460b4c9638ec300361524778814700264c649688333145a1f7a01dc02f05a600b47ae802f05f216ec01780b7015a00b47ae8281014a014417c801b041a160415b80b50a9238441d98a310076051480740b7805a3d740528051005e0be405b40ad805a3d740528051005e0be405680b78a1616ec2c0857b29721f1a056c02f005a0be402880a5015a0b4c05acf5d0502006c2dd80e9041a16042a480b51462281426b8692816b384478540ad805e0b4c1d583ad005a3d7414080a500a200bc17c82c3003602b428585bb0b72083410782090b0215ec528865b056e1524a5c8f0f1462074c8ff949f032a06aa056c02f005a3d7414080a500a20be416180ad0a1a16ec2dc9507041a083c2c089a3277615248b091f0815b00bc0168f5d0502029417c82c3003616ec2dc80e92a0e083410782090b0215ec32d8f0f0fe628c40e982e30b4e228405a92a6814b00b42304051805a00bc17c80510d0e052c3864051805e0be400d802d05a60a047ae844d00a2079c052803b055a16ec10681e91eb60afa052ce8714ad0146016802f05020be423c8f5d003616ec2c08964807700b4567402f939e00b6056801b016e196c016802f05c6160c82b402f8ac6196c16182d9134647a416187f1041a129c59e884b0b06524c14e402d816e00ec01682f90b7500b6028865b05860b643f882610b2600b4164802f007100ee05b80bb0cb602b4161816b014a0b8ca5285a10aa61ec422192a7007602d45fc91fa81770be48d440b7858602dc2da823b015a02ec17391fb027e01442da823b017d02ee8f480b70b6a02b405d82e3014902ee16182d305e502de05d82d30b0615f43d88583017602b405b82e30476527c454801b041a0adc16182e70412161408088ef0ec637a4a2188651fa24c640e58ce88177160c052d111014a3c6a05bc2f9130e2a9445480f5279d02b632e80b7015a15f416182f5247a02d406195250f8d02b616180b7015a0be40ac91fb00a202ec05fc48d1b3902ee1618159027e47ea05bc051015a0be416180b7017605ac6d640bb816e02b409f805105f208442dd819e805f014400d802f242208442f48874816f0b0c2be85830b3a02dc81c9231002e1f4a05bc57d0b06529410e859d017602dc30540bb8afa160c2ce8209058602ec4458129002d02ee01a80bb002e111c4ad40bb8afa1f1a056c2c31d2902961d9911e814308fc1698140813b0b64450409b8926470a04cc099038607046584099944e07145304089906e32e2041c2a305522d5a03dc2fd0b7e020a038d47d220101be17080ff06a101b64408ca3063e315a034c20d16d201a44a9888f10d225fc4a8841512dd01a6746848d023a048c2b383830df636cc4d691f31f16202c1ae83bf155610fc364816680cf176406b401380ce01c40098a5300da29dc320806f13e601a44ed8bef150101be0098a5300da29dc2ef801b00ce20fc2338a0929f60bdc102806f07ae39ac52f89db24ee0da418891b280df01b453b8a81002628049958a7e80db019c10689f3150201b4487862300dd01b600d820d13e62a04151801314a6178c41f820900f6297c321850300da29fa03dc5ab041e1eb47304013802629dc03d820d13e501ee540801b002629dc94d890f0c46019c037cb790f8a480410c8a7e80272a04033806f00ce004c4ed8311013201ec044409980ce004c4ed83110036063c21b8089a7da29fa009c01314d101be4f982c714fd004e0098a5f09ee01ba03dc7ed00260592013c09d0c5a1e5c7204013950229fc5b48a770026294c05789f3058e019a009c3e50e1e29fc540883f14ee156c71f8a4500f6297c009802680f7140c037c28d0e1e29fc540864300f6294c037820d14ee0da422d8a6880f7019c03d8a77041a27cc187898480f7505c05789f280e30c7c519406f8a06190c03389f3163e0a8c187904516821724355861680db27cc0338b1f061e45c2034c9f314a6178c034808514be0da454082a3149101a64f9806d26b60d7c034406d94a6297c1b4806994a6178c5408a0105464fca013ca7713e6294c013806913b62e0c5404069810a28cc18f8066804f27cc013830f00cd009e0018a7114a613fc53b8a7f0ab6174c32088390e661d543b487ab23aa01a452f806d13e625ec1af836b26b629a4065940f13b602ec8be80f11cb20fec2458235046e054c013406d94ee29fc529806914be01ae05480c480d329c427f85d30c82016639987951e65004e1058205023500463208103041a006c64a86410206190c412806105862dac14f82b70fa616e4736400980b2015411740058bae2ac2001c0130006001400880088027000c004832f0026264c96887d90e4e026410688828027004c0508008801717443ac40098006002433186470005) (q (ReplayFast.packedGroup 6 0x2640328eec82bf47d40e88e7e82b3006c0878a8f159a2c0c0da89d08113033c00d8011056e0354041810f00ca3c42041c08301110356513832313fd033e0678011235a53c433582cd0225033e00d8011019e225447f40cf802208140678cf304460b4c16887290d1619a436740cf80fa033c10582050f5a12b4257868b0d0e0354336875281ab366c16a40cf841608143d6892d1b4d01f61068071028201f40678b93161a359c03482a3086e34cc32188b9121e4a6c6de8d14819f010403e40cb9e4e33fc2838af480fb006c065807d019e1b8203ec01b002201f494a4095864632e203ec0cb00360adc08781410106033c5ab8989159a325c03e84570e96399404a8dc88197006c06580cf044e0c6a065c01b021e01c40a080cf16ae32e465d80830bba089c01586431172466465a845f019632c2067c01123f101c60388141019e4e5c43040cf89e6033c03880d502b2083c10485e500324a6c1c081492972227c1eb88a482b3033c4e481399b66006206ac67b019e191c09c92d100221f64a0f8db302d1033e03880cf016f273405b90f0819f033c0a08860819f01c40a0867b0c8e033ca2c85dd16dd033e5948b9080e3057c03880cf0bb231a418f815880e3057c0a08861019e01c406a813f1149035606a92b51abd01c60a08861019e4b443ec87a100e24b2c906407182be050443084f3019e4b443ec807102ce229495a816982822c247f58d2e82cf004423985e90846196c16181a117f247bc1bf821b0c662d9c15340cf82be00441068141019e21847a58db31391033e1068c63019e057e106815e82c30c9c6014071841a01c40afc13918060c9c6314071841a18fc96887d900e2318c582855f07a2033e18f80d3196501c609f815f25a21f6432f814102ca21840ec85df019e0c7c05e804518ae043403840cf863e2ae2038d2d10fc61d1c3f0879b0fb21be400883a70c8e0c7c0e290c12496234462b83352996215c0d480cf053201c20afc0110282056443081651b660d0a0acc5d901a632e20a5c9cd1b6621320a4d39701ea0a8caa680e51abd0516603954d165905061e48149062230bc0a0888118d505060a48311028a05046334149879205245668b0511022c3496887d90f424b2c5844149841a051454783111685051618783171571050696887d90f424b2c631820d1685031e18780c681eb2e3c0538b8c81a708344ca820d040a0fa4a7d80f5007205041ab82c30022034c0924141840a53ec07a803902820bdc1f482c305b220ba0a0c205041a220417b94fb058616cc73a88a081eb081417b83e929f60b0c07a82d9295a2282098c92915d504b6034801082535034008411da60e352a08dcc870be2321208cc8cf011a17a423981691c4a2bb44d340278992009a08bc01117a9009e28b802680674a4c3a3803280e31464038410f803600444ce40ed8ab603b200cc01b00220062081c4870a2e14dc24e40c1820617740604103969a17445a5410181ae13dc5ab40ff8096131c79440fd89f61d6207cc8e105c903de3f8842481e32b042eb8a8481d7145c05e40e983e23e5206dc02b195e4b443ec87a1259632aa06bc02b195e4b443ef80db195a083465384a1195500ae06d80d71952109c07486ad005503a6008842681b7036c5aa80d71952109c65682b70546038617c80110b5a43aa06dcb55195632bcaa68cac81af32b42fa80d7194e08342c48cad16aa32ac9a992010f8a2de2023c0db085e011a06bccad01aa32bc45584270cae084c17c872081ab17643bd40cb8b5253ca060c5d7190502ee31f8758816f553490640038006098a056c00302590296001852080ef000c8b1407180063652028c0030ec1011e00192b88077000c157402f8b56011a008c02f05f200442dd80510ac600b400d820d056e080438c803b0f8d014601782f90b720042017c02f002200b4161801b0cba01c4a2f80fd05b2098403b8079119223d449d805112460834a19830d0c8e133c1b6893f1c6901dea3d82c300e207dc16c91e90232047c01780111142346c2ca85b680e31974a3d802f002247a4038820d027e16dc105859505b24152038c02d00a247a4a3d82c31d2a04cc16c804d1a36073a028c01b00ea01dc46488f510fe524c14f8050805f0b0c32b82ed005e0b64008820505860b54026820d003601c434488750b6a165445040718cae19d2017c02f0cae0b0c74082ec80a341ac18490d2805f00b400d802f00773f9c47a402f805a006c10082b71cba1592008c02d16ee0b0c00d823b002200bc01d80a5041a0b5408185d90ef61a5c48e80511b2e23d45638c8f0a0a07e46444051814a49b4993825f1f62115483a842102ee2aca01dc02d16ee00ec1548011005e03f496881cb0fc61d1c2a38ae2807700440168b770076083408185d9003602b201dc2d3005a03f400d82b704023c448038149220100be008802d16ee006c017803b04022c04648403b8022006c016802f16ee083408185d9015900be008865f005e00b45bb801b055200ec87580a524ce2bb4993947b0516075a01dc0110cbe00bc286823b00360b4c01d82b704d609a43478e1d03321514976828b23fe3b5c74b403b85a600b45bb82a901fa3c44075900705c605240384011802200ec016801b16a100ee11d802d0036195c17c8987279e19cc052804d0232554c10280fb0d8a) (ReplayFast.packedGroup 6 0x20e90087a10ab605e4903407b9b660042036c6370569019e96887df1bf2197c4cb80df055208c2019c025017d00ae2ec89fc801b0034036802b1bb90036006801a80570044006c06d00662204033800d025232d2006c03300da220465c807b1966019c2ec88fb0bea3d1c08381b10056003464b83691b1a09dc3d0842f08ba11643e285f301490036006803300da220403d8cb3197215c40418b5680cf0254006806700662204036807b196632e4041c0af196d019e019888100da32e403d8cb300ce32c464b8459001a477401583691b8232da033c033110201b4006809523ba00ac5e4807b196632e43568083196a325c2fa836900cd0256019888100da01ec6598cb9001a2d5c04a80970ae232d204bc6ad23a2059204ac033110201b45ab807b013232ca03dc041006501b68fc803305f20044941807b063e319c006803323f2195c2b782c3012e2ed43c0832f00220be404a8a8d279e0424036809b2812344a04dc2f90586195c2b7850306d23ccc29f87a7090a1e6c094838d0dc6181404d910b0a2a17c453c8f491ae1025e1919333001a00cc2b78657279e0be408f8bb51b3a073ca3340958a2617a4046808301ee4e8c144408789a6043a041c08d0bd2400c23991aa8067020c106803280e30cb40b68046806701c401980871966356c0e58d58810f00cc03892d10fb21e8496580948107021c019807101062c0404accb7063e319a043c07119720c7c634407f80fe0972038c03300e24b443ec87a1010e4b2c6b1408780e21764019804925a21f643ba87a10c8e00346e983e905ee042473592cb22ea18940b28a651a5e354426a849e80e301c4043809500664b443ec9201041a2e446b18239064e006c0028c090112358204ac03325a21f6c106800d0c7e4e5c04a869d03be30d45c794c3061e17d43508d5f0036021494d943f1a5d025601992d10fbe1aac1068095171e35440b9801b02924a6c68840958be20c9c01992d10fbe1aac1068b79028a03d4008808985ee00ba043c071041a00cc6348c672a9a2d0a038c033001a01c434e81df1ab230d46ad407180e2318a03ec297089a269a038cd5b00e2353c0198647001a198c3ef86ab1ab230f45808d0f052e0584178895880e300cc5c58d5b2a9a3562019cd65001a01c401980891a1634cc6358d1500fa35742ef86411e66156c3ca8b3519760bdc1f481091cd6021a038c07118d502268ee800c810f09d4934407d841a01f45c98c6b1aca08e46b385f1061e00cc3528d150546021c68585c70b9241143e28616810f01a4096801b17a901f663586431a660c9c0968c0a8067359c635803300e30c9c605403398d600440198d5d1aca08345c9929b02a2243a019c00d00662e4c63582c71ac900ce0578d64802b0d9c087400d80e222040388089001a021c00a872f0d16461200ac141002a00cc00680710112021c356807d012a059404b832316ae026665c9417196d025e5968bc918020a7c9ab81c5270d025604a8c02810f01f400680d5010e30141918cb4810f003400a80871722302445b8cb8810f005404481410ae217d45ab814b01b5003600a807100fa0be41618657056e020c72e800d0c56479c34581b31cf900ce00a807100fa2c145668a8f053e0c8c55382b7161615c40708b06802b01c406785bf01964a540448025010e01c406785bf01121ab4065801507ca092c0a080dd013205942ec8033084e32c404b8a2681bb01c406785bf01962b341918aa6819f01c444080cb1bba032c94580710196021c00a85e90282033c2fa80db09e6037434c8a6f121209b206ec3230c95036e2ec81d916b5033e06583231809032e00a85e900e2220417c8875027e0cea043c07100fa2204659807b863e318a00ac07100fa050400a8d0f010e300c04a8d57042a01ec06740958b7e033a043c1291ab6176c4408cb30552355c09f85f500da2d9430a401580e2050406d80150686025444082f90cae04fc06e82c30c82021c49e8cb4812b00541a180db028202542ec81d90f8a045c06d8015012a0d0c0a081ff0f0601c44408bc91d4232d204ac0711ac2302410a807b0129005606d80710d3222048f380cb0a124a5403e8f2f00e21a648f388810282042c3708014821701f479780710d32479c0a08015064624e2065c0710d32479c44080db0282032c06e85d903b21f140858117a7920c8c2f88c068217325c213848f196903766898d61091e34c200ac8810c8207fc3c180dd002a32d206ec2a901b9036e03880890d5a0d0c2df814101b62b9c64b8d131a1a071401940db811201c432086ad0282177c3ac87c501b6042c5818d53016a2982085c08900e2036c0b88071011216b419193df1811036e35685bf196232e461e8cb6812f190434086ff0d421b9c0e184c9021a060442d839f029e05340c381af09121ecc35e86b9248a025c3f5832702c501c603880890216036c5018db3086d042e038807d1aba17646b340db828201c403e8d5d0c82359c39984a11ac90226038801b022e006c008807d0112035660180cf864632ca044c089021e0504067820714aa252453240cf8112006c08780cf159a036c09d8cb6819f043c044806500220c8c553903517e607041b384cd0dd50226067801b0022043c15b80d50106042c044807d0b6a194c00d80cf0106043c00880d5056e09b40af81e702b2)))) (q (q (ReplayFast.packedGroup 6 0x3d0c76082d3110a06548c780f88003007c0248001027e002200fc0090cbe0314000400984fa002400f802b006e00c46288c53039630aa01bc01f25a21f643ba87a1006e002496887d90f4200ac9658c50806f01740d2402b803e4b443ec92010fb600242b7863f1e5e00ac018803700721a841868c9f06021d7201cd2d10fb2191c3eb92010012126418f8c9f060e1d7201bc31f193900c696881cd0fb100ae004801f25a21f643d0944f019e0fa408482f70ade3cbc96887d90eea18fc0069219120e345c7358aee803f4b443ec87a10012007c9658d06803f007c004803105860004105802b25a21f7c35587d90f4200dc01d8205259615cc2ab8963114100de06b830d18ba020c62d4031803e000432f92d10fb21e843a4804f03aa035c965831f18b5007e004802b25a21f643d0863f2596007c8448758803f4b443ec87a1259619fc00f400984fa002400c8db3000200c40118bd107d24b443ec87a125961f6c006803d0071008e1b980350a260234a19809f06b6008c01b82c30139002696887d90f424b2c004403d89f6191c01e912b195602d46a4403d945e029453e403995820c7c56a4009803200f4239850b000209f40188051040a011404580390bd2002420e91af227900260048000807b000400c827d0062014400c8db302ca4b443f0879b007a1f62022c001003236cc13e92d10fb200c402887e10f3617a403982e902ca00f602292d71e9e076400f8d73007a032a022c00d02ca197c00092d10fb20fa4069804510c228a418888ba80e70004105800880a30a2408c82f704160234289820505a621ac4d79129263e2562018c0191b66000496887d90f4217a403a807300f20cf400b92cb11ca0c7c48683e9214e00c48bf404582121dd480c801f98b62bf49138d488013007c48c4001a5a21f643d092cb00a21764022800900924b443ec87a105ae15bc32f94fb05ee53f41088ee7242e15dc00081ef03fa03a486e85b300ee1c4c98d89bd25a21f7c355853d0d46435a03bd2d10fb21e8490b87df0d5637e416b82170536026caa24051808a4b443ec87a125962ea2022c0cd001201242b7803f8d3a0bdc161834129fa165c17593651c150026028807725a21f643ef87a10d5600247a092cb063e320a004d2d10fc61d1c3ef86ab1bf21f643d08051019a14a401f83e500320e9c03b80d50cbe0c7c02280092596320a004d157054a17e42fb81c708ca0c940044077801a01dc06a856f0272036a03bc051019a14a401f405181aa15bc31f801900ee14a496887d90e9201440688db302ca0382028c0770a52006406a856f1bde014404a886080ef006406a856f00ee37bc430803f1b66040203bc31f00320e9c06a856f169a225c4378b3b0552191c96887031e8a21843f185f70bf21d1c949853301b201dc3b99369007d014606a80cd16b24b445a987490fb100fe01f808101764b443f187470fbe1aac6fc87d90e4e1e8401f816f01aa00641d3805101ae07345118b53193e0a8c44384cf0bee4a8c03f8f5a80a3014405f81cd117902fe18f8c5280a300641d380bf01a20a947a091571f0610c406c8465050e068c004c76d00120142068c31f167d02fe3d080d50c7e07343ac88af07de455a05dc977017d02062b79378807f035400c803f1b66020405d92d10fb218fc07e800c817715bc9944081803200fc6d9856f0102177c09840818c7e035496887db007e00646d9808101ba0c7c55a408189020374564403fa5a21f643d080bb007e4b2c56a403f81762f2c06a803f063e2a1201fd2d10fc61d1c3ef8df90fb21c9c3d085e1254640fc979829f291e25342b983f704aa08ac01f80d10102157413f86c1042d03869bc875881b737bc06d80d68177035496887d90ade4de405d87a10a0a03849658a5a81c3035496887d90ade4de405d850501ae1f8c3a381c115f60cd206ed4bd0019036e27b886081ab4b443ec87a125964baa067c5df1789032e263853880b70c3caa68c7880770b64197801700761a1c19b8269280d00ee378805b04961c6413c927b01964f5c6e693dd0de610a42238329007618442de40cb8d0e02344ac92d3013f0b4c15d405f8066057499583468067003467d8ccb18f6004c02f8b1b02ae033c00d865d05860fa417b94fb1bae41cc7078ee50066050c526902280bf33ec665809f00be4bba04fccfb199631ec04f82f7019d027e0068cfb199647746a184f71cd635b404f80270195033e1938c1a8197350c0068d7f1a422a0c0d688011b0102fe0909431124a124204fcc7b2466350c27e92e317420c3c39987550f561fdc9198d810a5235fc31a85f125de17f2035c06b15ee313a035c06b09fe0c9c5f6406b8c7e0c9c5f6845924060c3c32f852917da2cc403584591182027a03dc63f0ba24b443ec87df0fae1aac3fb8071189e2c04295831f052e002c1e883030602326c57582f707d20bc4a0a906080e34b443ec865d0c7e14a403880bf001601ec0b240bf9d9e3caa038d2d10fbe1aac3ec82d70c7e14a42e8813f02ca002c05f88d90be24edc58087fd0a360cc413c8070817f14a409f8a590a5204fc0b2863f25a21f6400580bf21160bdc1f494fb05e20c0c1808adf20c102fe05f8297160102fe4d3844d013d02963208e88805b0e9c016409b84f60a14115409984062ea204bc281077e043a04acdb302c9) (q (ReplayFast.packedGroup 6 0xc01480191b660072016c001041a000400f8b69003e2df46d980310c8e000c00ec34326fa00748fe401f805a007c018cad7000100b600f800302ca00b40148d8310f628d40188e29174900c6aa68b49064e2cca016c01f0006000410692d10fbe1e9401692bb014e00c41938b36805b191c0b2802d006e0c3c8fe85dd064e308a01bce55190500b696887df0f4a05942eb80a7005a21ea018c64d164900b6326908e803f000c96887e10f361f643c3877502ca001c000863f041a0bdc1f48109003e00b43ac80370062003201bc65f13ce0c3c45d4031803200bc96887d70fee1f643ba901917d2015a016c20d0b9e4df402580ff1e5200ae081800c803f001c00c800105ee00bc1f48109041a000c96887d90eea059431f801d0eb203fc7949019001900769918a951531001e0018001000e173c2f28585003a082408a8860803b000400385e5041a4b443ef86ab0006018c97584bb187a30e2003c0070002000c00e84f3041a4df44308001003e2da40008003003a083496887e10f36018c25d8c390d8e2f64006401f80020834413401d89e6083400c92d10fb218fc94d8db30a26003400e87af0eb1007602588791e520c7c01580f0800f0004106801925a21f64001863f000e00746d98165104e1d6443c831f018100760038001041a000c9be882706862182004c0b102b5001e00180090cbe001c058869f1709001e004800116d20834a45820f0126000c0b2816f25a21f643c3865f0c7e1a7c15b937d0d1e1d64006871904661b6c0319315000e3d4a004c00116d2000c32f896500c2019c38640038c8e00240148003003e4df405b80c88007000c00083a50031000e3238001001200a40168019041e00c49be91fd1532191c0008009005200b400c820f00624df48fe8003062e530caa68e55163a17b43034003801a191c0008009005200b400c820f00624df48fe8003160200e2001c64723fa00641d3832f25a21f5c3fb87df0d5637e43ec92010f0e14a4155829b007217c49cd93b70a3a06c4001822d00aa02b4023876d0e4611941e5803722ee17142b087e880074b443eb87f70c8e47f401c939b036214743ef86ab276e000c3b6801d08c900e654b8a07225627ba01bc5f10796459431285c4803b191c8fe92d10fae1fdc3ec863f26462adc00e85f12736147489583050362000c18c40318d3a17941c082e926822212016c01925a21f7c6fc8031005a17941ef80612832052a016c4f3003225140164031803243c46d988a4805b27747bf954d211100a61068000801300041068001003e4df40048019005a530c2f680290c0e4b443ef86ab0546186c72a954d29861f6439386471a4645e41fa944480532b8473582bd005100b600c801f001200049be802d006e00f496887df1bf200c411540378c8e2d7c04c84e300630394109911b174500b600c801f001200049be92d10fbe1aac0e58b01014e4edc14b844d15c22d742d583c2803f006400f80008013000400c8009003f0e04051400980022da4107801926fa27ec430800918710006000801f005a00c401f8039006e00b44308139265100fe27d800c807300b400f8001157900de000801f005a2af401c802d006e218400f802d000214140184037800200da01cc02d26f100de5c08d3f2a9a3502018cb171526553458c402d803e000431f92d10fb200b458b8d7d006234fc282809107a231da018c13f004a2df2016c01f005a006496887d70fee1f64900824b000218fc0188f2f001a3d2c012803f120e00dc575803915f100fe323851d000231e446c8c4f27362c042f883cb22ee147c15581f4806f000458c81f31a3d00c696887d70fee1f642858db308e6191c000800d139200c4000863f2736002c28a8e91211500c60008b1917c23502016c02d003e4b443eb87f70002003495485170be22c642418a74805b007c0008d6b21762c3c6ed92d10fae1fdc9cd8b01053600044c081b10fbe1aac9db804702da0aac056876d085e072c16b832d03e600b4232401f803e00dc0ea800125a21f643ba803f18f201141f48dd3006204240c9404580022f9201fc001007e31dc00f803703aa00fc02292d10fbe1aac58085d1276e0a5c22689a7017a00040354045a5a21f7c3558001017a31dc61e807a807f191c00f8037000200fc02283e91ba629cc0848d3f0cca0032022c001064e305a01fd2d10fbe1aac0ea8001160217449db8297089a0c9c4d3803f1bb630f45f6403f87d20bc417b833f065609c201bc0010cbe4b443ef86ab006e00fc022804905462e545ce8c3d064e2dcc03881e4809300046be8b9f064e0122022c32726f200040228d7d173e012660c80c71ba60592022c0011602039460b8ed11af100fe0008037007a00fc1938c171602306201ec29715c100de8ee8001168e4b443ed9379000218fc01b816518ee016c3504037800231e434e81df000230d463b401f8002007c5218001007a2c0401b8cc6807b0004022401f800200f400f8045806e332200fc0191b664b443ef86ab0002024400f8037863e00da00fc01f198d00f60068f2f25a21f6c000863f0176340c3508f2f25a21f64000863f006e0c346638cc91936035c01cc5f1060900de0008c7718f2072c61940318002477452c402b898e199c3f0879b0fb21e1c3ba853a803f4edc03e8b0080131a7473581df0a1a) (ReplayFast.packedGroup 6 0x8e61e800680431f1400280ad0c260c9c00c401f801a00841e3800b003e005c16e401f800e08340198021079a00142f8801f005a002c19780ad09424b2c9f689690ffe1e7c3d080230f8a1854155802701223fbc014803902a61cec0b6923e804f02f4188806a80470c9c07593c28043001c00285f1041a2dc4019401f800a02640034019817a11640234005800a00640338311007d006600580050cfe0064056803f061e016c0ea804f004601c41068033003e00841f4810901be4fac25240238026009c006400580a2013c0b280190c8602b401f800500ce1d548ea88b30019001601f8005001601cc01183270061008e03d801b05ee008c144407380a200fc005805b000e008411c82f705e2037c86d4051800a142c005869d003a006400d847300a222140068f43037e00fc27b854b00ce3b6428a815709d9016600d80ab253601fc51e4051890e0032002c071000e00640028033015a190c2818058800b02b400c864300e2140c39987ab0016006c1068005007e0c9c0448030800b016c00380a5000a08e401f400b8152001c028807d0c8602b42f8802d0136002c39987c50c2a02044db809e80a301d405480ad00a201cc045830d0076011c154820d0066001c0588f031e6501ce028807500e60c7c04a407380e6014403a80a9015a01f403c831f008d01e6321808c80e70214053405181ae01d403980ad00f2140c04280510c8602a4046c0070be203b404f4079810a01e403a807300a2035c0548007011a027e1068032811b17c41b483011ea9021604680d700ea01cc05480ad010a01e45a087ab000e17c411c91770019025601d8503008d02360548075000e17c418f803b008e190c28187c880eb023405480b3015a00440038095014a01fc302809901020adc04f8e7100ea0f1c8204099841a02bc0194095800e004494d8033015e001c16380a6811b02a405980ad002201e41548007016218543e29201011a4a6ca048032811b001c052932f078e005c03a8033015e027a03ac5e51ea22592034c70d0b5a1bc406086f307b6005a02ac17d0019009602a80250035015606380b5016500960638055074a01a406280a5006647d41af80251b6602548ee802d01321fea034c0c9016a12340974055819202d4246812f018e00946d98095016a029403480330ab2477401680cb011a17d42b8805500ea1e8c01b40cb806615641bd40c99cfa1a1c24694311d0e3a3401280c701921964a0d40c980661904016835f1b66025405292550f2a020c39940c78caa02d41668655016a044c1278e7d0d0e3a1c0638655091a0094a0d40c7818e044c2c18e86818f195416680b5818e02d446e8010816b02d4063c65d027e1234063812328fe3672063c65d027e123473e8e870d0e506a054c0a9007d03162d9801d00fe181489182d320390076440839b02120fa40248881018a04241f48013021a007401440c59d8204240ef869d068a52a47a181df0a1a06540dd869d15a63eeca2b84071b1503061d7810e80cb019408740bf899a043a05dc3ab021d02e6262810e80db01b470c40b782122ab2036c63300d901a646e8068813b0a3c1c7409186063fba030c4f7001900b600684fb0052018418f802c80c3024448f809c803b0c9c00e404980be0c9c01d40078092001c18f80608003000408e4033800200ca05ac001025902c6000811a80d3000403440138002004a056c001051902a600080e2814f000405c40a58002243a051c0010829027e000881e813b0004501409b800224c204cc001082102560009394812700042c34091800210da010c001004102360008338811700042d8408580021702041c001048102060008a0480ff00046c3407d800251ca03dc001138101e60008c3a80ef00045f8407580022dea039c001194101c60008d2880d7000458a406780022c8a030c00119a9017e0008bfe80bb00045c3405b80022eb202ac001173501460008b62809f00046bb404b80023052024c0011909011e0008c54808b00045a7403f8002321a01ec001178100ee0008c5e80730004475403780022ce2018c001184d00b60008ad880530004562401d80022aba00cc0011a99001e0008c85003a352c5258001000e00b4642800d00322c840ab83111376067428a94fb07d2081407d8e18803300046c4801b001a001c0ea803b1aea13d400980291a4e116400c83e91ba604246a5956313bd00b6000820d129d00a6000800d000e0b746d98d7502ca352c01381a71641007e0008369041a00ca00ec0a9000f00045d5801b000e2c8400e80691a9619e4321801f1a4e2fbc6c4401d80022eac019801d121e15c46c4401d8002001c4dd801929f60fa417b82c30b2e226c09282d91f1500660008a2a800f0004003801b003201a40b2801f272a007200fc001003601a46a5864317563214187929b1b1222e4487401d8002006c00c80691a96190c0038d751756321418781650e661aac69381731b11006600080071b1200045d580330c8248cc6ba801b190a0c3c1518571121e04446938db302ca1ccc1bd89851bf2275a003c0071e8600046c480851a96190c00d8bab190a0c3c2398d270a0622e4193890f01123092003c001010a006c5d5803324663d0c22684731b120a8c02f93f280072cdc1548b2680030004003802d0006022400c4003803e00045b48647003e))) (q (ReplayFast.packedGroup 6 0x240078047008a00540018035092a1b8a004c00100a2148c0048001000a01149bc80050022019c035802b002d002600084730016002200dc011002601c4243810d000a0044033806b02aa01da00cc001008a006c002829700220064033806b0bb2005a00dc001000e04f40938011008a006c00f8ebd049a0b6c01280270c0a008200dc0112019005e818894a800f000402286050002005c77f8f2d000e011479e858d006617c402140178002004402282251e7a009c033400780220004022801900ce0aa4787805d004e3cf2002c04100030044014802f0026006c0008031000a019c154802700710006000803a800b00bc018801100ce00a400d8065002602fc302808b0bde3cf2000c02f0022006c00980bf0e1a01940238001006209cc0038f23000a012400b810d00e100b60088066804b00b41548c1e80470094011400b807a002a002c0250009001e0128006809700945464049804a0272009c0250025011601e8052807f009414a4009807a17a402a805108e6020c285807500da06dc409800900f100e605f8038807b01a4017403b8b6a00ba01cc0651e1e017479e402b80560062017c01d005e00e40868011021201c402d803b00e602dc017403b8d16013a01cc0250022004a017c05b004a00bc01f80370992007c80d4037802201ea017c01100f600940088013099207244cd800c80570a8c0304029802200663ee8018804f17d401385fb0022308a013c3230bf617d401b40238036004c264807a80433b2c76f813d1e7900161498004800701bc0024001804a00040108003005e00c41c780968003000c0008005004a0084001804b0046004401d807500da09cc285841900fe204c017934f0256107a011c005004a000c0178023009655440954023812e0086001802f0e22011400886ec800300bc38680010dde02ec378400b9c265494aa84003800a0b4c0088045009a01240438003040a087c040803b00be002c02c86890c16167c10588a7031611d2001c0250005002e024803b0d16023a001c003007e011402680490042021c15c801100c2002c00cc0890055002e15191010992006a001c045009a0064024803b00be008c0088165037e000c00583231655002e189800b06462fda001c045009a0064024803b002205940df800306260182001c045009a012402f8023004e4de4321938b0646000a013c643053e0cd4070873e8047001434586830d1201142b1802701de202c169808d0c390086022804d009200440b281bf00ae190c0108063064600a2010c045009a01240b2801900ae008c0318045009a012401085dd0c861a843ce8041007a4b2c01c402998262cbc2ee93bc80330044022804d005201240438019010a440200cc02900fa00648239442804f009c97840918092153a047c6cd00e5023608291d6810b021405c801280d3012c002401580220d42003c013002a01aa000c0690001000e00380028117001c9614089800e4a92043c007225102160738000808301040004083811e0002040c007157d01fe537800080fb001c518407b800e1fba03cc0070dbd01de003865080c7001c0314075800e193a039c00711e101c600383ce80db001c3ea406b800e2ee2033c00717750186003909480bf001caa9405d800e53e202dd4f3000101660038e6680ab4fec00040538e5e0002028d0030001013e8d68000809b19c4000404b8cde0002024c6990001011e32a8000808b194c0004043800e333201fc00701ad00f60038cbc8077001c0f34039800e330201bc00719a500ce0038cce806316a4000402f8b5a0002016c007179d00ae0038bd28053001c15b40278b5e0002011c00716b100860038cc2803f0b4c002401d8022006e00380f2803302fc0438056802f01947634013800e109a008c00105f20012007c0010caa18cc00b93dd0971002e9ab93e0800b00044408004800f220400040058002001c008940d0002001c161865705de0bb40008005004a1ca409981350d16559c0fb923d27464f3c061804d0a4e01b2003c0070016001c0128427000a1fbc05c8f18801701940794007800a1fbc0038025084e003c00085ad1776403400594f900a5002e00085ad201a4432003d4f1000100161338001804a00140058019000e17c4000865d1d9e002c17882f700360064017860521be39e405185648003001400385f1002600140008019064e00dc02f830f0085004e00280010032001c02294170066004c05e801d0016001402c8047000e006c7a18e6b18520bdc052800d0f5200f200ec0050032011400080070be200ec3218b610051004e00280070be200ec3218001003202b400e87c50eb2020c00280070026011c9cc800c802700ec00c8045000a000400394170066004c26485f1003a1f343cd87c50f0e1dd42f2802a803b00640228005054602b430a400180160594000801b288200b2000c061000e002c00d802d012a059434e81df0032001402e809300020b1c193803300be0fa417b82f121b200bc27490de8033001c002820d0066007c2f88969265600740b2801906024fb200ec00500160074106803325961e8417b869d02f500760248023064e007c023820d0066007406787a10046007c0588020803b033c3d3877906d200740054023800a0834019801f001601dc1b480cf0f4e1e843bc87c50046012c00ec01d00a9) (q (ReplayFast.packedGroup 2 0x25cca6287c4800f08a44554005800a00440354003800614a40088023000d000e01b8001008a007400180550142002429280910a1a006c0064009800a004400381370d9200fc009806b00ee0da477881471d85000e00e80190012000c0028011000e003c023801f135a3adc0258ed50936004a001c001000a) (ReplayFast.packedGroup 0 0x4022802d0006001401485d9000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36716 : (runProg 6 (evenMask 217) (s36716,get4 s36716 0) p36716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h68 h76 h82 h84 h90 h93 h94 h99 h107 h108 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36716 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R Z7105 u52 52),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z4806 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1952,(R Z5481 u109 109),Z1952,Z1952⟩,⟨(R u63 Z2843 63),(R Z6220 u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z269,Z4235,(R (R Z7393 u52 52) u108 108),Z269⟩,⟨(R u7 Z1145 7),(R (R Z4901 u76 76) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),(R Z5579 u93 93),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6628,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4443,(R (R Z7728 u52 52) u108 108),(R u65 Z428 65)⟩,⟨(R u31 Z1449 31),Z5019,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u62 Z2364 62),Z5710,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3469,(R (R Z6816 u52 52) u68 68),Z3469,Z3469⟩⟩,⟨⟨Z675,Z4649,Z675,Z675⟩,⟨Z1750,Z5271,Z1750,Z1750⟩,⟨(R u82 Z2599 82),(R Z5860 u120 120),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3729,Z6934,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4008 u76 76),Z7176,(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z4826 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1973,Z5501,Z1973,Z1973⟩,⟨(R u57 Z2939 57),Z6300,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4330,(R (R Z7484 u52 52) u108 108),(R u7 Z308 7)⟩,⟨(R u20 Z1194 20),Z4954,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2160,Z5606,Z2160,Z2160⟩,⟨Z3319,(R Z6713 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z485 90),Z4475,(R (R Z7765 u28 28) u108 108),(R u90 Z485 90)⟩,⟨(R u31 Z1558 31),(R Z5052 u117 117),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R Z2423 u43 43),Z5741,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3522,(R Z6858 u68 68),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),Z4688,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1789 u43 43),Z5301,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2662 u99 99),(R Z5968 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3776,(R Z6980 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4062,(R Z7273 u99 99),(R u1 Z40 1)⟩,⟨Z1049,(R (R Z4845 u76 76) u117 117),Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R Z5525 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6436 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4362,(R Z7613 u99 99),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R (R Z4975 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z5634 u117 117),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3378,(R (R Z6738 u28 28) u68 68),Z3378,Z3378⟩⟩,⟨⟨Z553,(R Z4523 u109 109),(R (R Z7827 u99 99) u108 108),Z553⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5225 u93 93),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2488,(R Z5776 u120 120),Z2488,Z2488⟩,⟨Z3616,Z6884,Z3616,Z3616⟩⟩,⟨⟨Z770,(R Z4724 u120 120),Z770,Z770⟩,⟨(R (R (R Z1868 u68 68) u99 99) u108 108),(R Z5429 u93 93),(R (R (R Z1868 u68 68) u99 99) u108 108),(R (R (R Z1868 u68 68) u99 99) u108 108)⟩,⟨Z2735,Z6040,Z2735,Z2735⟩,⟨Z3823,(R Z7023 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4108 u117 117),(R Z7333 u28 28),(R u20 Z158 20)⟩,⟨Z1105,(R (R Z4876 u76 76) u109 109),Z1105,Z1105⟩,⟨Z2048,(R (R Z5559 u93 93) u109 109),Z2048,Z2048⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6508 u99 99),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4406 u93 93) u117 117),(R Z7663 u108 108),(R u71 Z364 71)⟩,⟨Z1370,Z4995,Z1370,Z1370⟩,⟨Z2297,Z5658,Z2297,Z2297⟩,⟨Z3427,(R Z6764 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z623,(R Z4575 u117 117),Z623,Z623⟩,⟨Z1718,(R Z5244 u120 120),Z1718,Z1718⟩,⟨(R u57 Z2525 57),(R (R Z5829 u109 109) u120 120),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3661,Z6902,Z3661,Z3661⟩⟩,⟨⟨Z804,(R Z4771 u76 76),Z804,Z804⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5450 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 Z2790 62),Z6128,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3863,(R Z7061 u99 99),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3983 u76 76),(R (R Z7133 u28 28) u108 108),(R u1 Z7 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z4811 u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1956,(R (R Z5485 u109 109) u120 120),Z1956,Z1956⟩,⟨(R (R Z2874 u117 117) u120 120),Z6244,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z291,(R Z4243 u120 120),(R Z7421 u52 52),Z291⟩,⟨(R u71 Z1158 71),Z4925,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),Z5588,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3201 126),(R Z6644 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z440,Z4451,(R (R Z7746 u28 28) u52 52),Z440⟩,⟨(R u31 Z1461 31),(R (R Z5032 u109 109) u117 117),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u126 Z2386 126),(R Z5714 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3475,(R Z6831 u68 68),Z3475,Z3475⟩⟩,⟨⟨Z679,(R Z4660 u117 117),Z679,Z679⟩,⟨Z1755,(R Z5285 u109 109),Z1755,Z1755⟩,⟨Z2613,(R (R Z5869 u117 117) u120 120),Z2613,Z2613⟩,⟨Z3737,(R Z6942 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4023 u76 76),(R Z7195 u99 99),(R u65 Z26 65)⟩,⟨(R u20 Z976 20),(R Z4831 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1977,(R Z5509 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2954 121),(R Z6324 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4340 u109 109),(R Z7578 u28 28),(R u71 Z318 71)⟩,⟨(R u20 Z1200 20),Z4959,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2180,Z5612,Z2180,Z2180⟩,⟨Z3333,(R Z6720 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z514,Z4488,(R Z7800 u99 99),Z514⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5210,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2454,(R Z5750 u120 120),Z2454,Z2454⟩,⟨Z3531,(R (R Z6863 u68 68) u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4699 u120 120),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1819,(R (R Z5307 u117 117) u120 120),Z1819,Z1819⟩,⟨Z2694,(R Z5988 u68 68),Z2694,Z2694⟩,⟨Z3783,(R Z6985 u99 99),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4071,(R (R Z7288 u52 52) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4851 u76 76) u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5529 u93 93) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6452,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4376 u93 93),(R Z7623 u108 108),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z4980,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2255,(R Z5640 u120 120),Z2255,Z2255⟩,⟨Z3385,(R (R Z6746 u52 52) u68 68),Z3385,Z3385⟩⟩,⟨⟨Z561,Z4532,(R Z7842 u52 52),Z561⟩,⟨Z1659,(R Z5230 u93 93),Z1659,Z1659⟩,⟨Z2500,(R (R Z5783 u117 117) u120 120),Z2500,Z2500⟩,⟨Z3620,Z6889,Z3620,Z3620⟩⟩,⟨⟨Z777,(R Z4738 u76 76),Z777,Z777⟩,⟨Z1876,(R Z5435 u109 109),Z1876,Z1876⟩,⟨(R Z2743 u61 61),Z6057,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3829,Z7037,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z194,Z4116,Z7340,Z194⟩,⟨(R u82 Z1114 82),(R (R Z4881 u76 76) u109 109),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2054,(R (R (R Z5563 u93 93) u109 109) u120 120),Z2054,Z2054⟩,⟨Z3102,(R Z6520 u108 108),Z3102,Z3102⟩⟩,⟨⟨Z387,(R (R Z4412 u93 93) u120 120),(R (R Z7693 u28 28) u108 108),Z387⟩,⟨Z1381,Z5005,Z1381,Z1381⟩,⟨Z2313,(R Z5668 u117 117),Z2313,Z2313⟩,⟨Z3437,(R (R Z6772 u68 68) u99 99),Z3437,Z3437⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4582,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1729,(R Z5254 u117 117),Z1729,Z1729⟩,⟨(R u121 Z2547 121),(R Z5839 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,Z6919,Z3675,Z3675⟩⟩,⟨⟨Z808,(R (R Z4776 u76 76) u109 109),Z808,Z808⟩,⟨Z1926,(R Z5456 u109 109),Z1926,Z1926⟩,⟨(R u126 Z2818 126),Z6152,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3873,Z7067,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3993 u76 76) u93 93),Z7149,(R u1 Z14 1)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z4816 u76 76) u93 93),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1962,(R Z5490 u117 117),Z1962,Z1962⟩,⟨Z2888,Z6264,Z2888,Z2888⟩⟩,⟨⟨Z295,(R Z4314 u93 93),(R Z7442 u52 52),Z295⟩,⟨(R u71 Z1171 71),Z4930,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z5594 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6664,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4459 u120 120),(R (R (R Z7752 u28 28) u52 52) u99 99),(R Z461 u26 26)⟩,⟨(R u62 Z1510 62),(R Z5038 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2393 126),(R (R Z5728 u109 109) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R (R Z6837 u52 52) u68 68),Z3505,Z3505⟩⟩,⟨⟨Z689,Z4675,Z689,Z689⟩,⟨Z1760,(R (R Z5289 u109 109) u120 120),Z1760,Z1760⟩,⟨(R Z2635 u52 52),(R Z5926 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3752,Z6965,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4031 u76 76),(R Z7220 u99 99),(R u65 Z30 65)⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R Z4835 u76 76) u120 120),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R Z5514 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),Z6348,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4346,(R Z7592 u28 28),(R u71 Z322 71)⟩,⟨Z1210,(R Z4966 u93 93),Z1210,Z1210⟩,⟨(R Z2187 u122 122),(R Z5625 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3352,(R Z6725 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z532 107),(R Z4498 u117 117),(R Z7808 u108 108),(R u107 Z532 107)⟩,⟨(R u31 Z1608 31),Z5216,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2463,(R (R Z5765 u109 109) u120 120),Z2463,Z2463⟩,⟨Z3596,(R (R (R Z6867 u52 52) u68 68) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4704,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1825,(R Z5420 u93 93),Z1825,Z1825⟩,⟨(R Z2713 u120 120),(R Z6008 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3789,(R (R Z6999 u28 28) u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4091 u109 109),(R Z7300 u99 99),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1084,(R (R Z4856 u76 76) u120 120),Z1084,Z1084⟩,⟨Z2033,(R (R Z5538 u93 93) u117 117),Z2033,Z2033⟩,⟨(R u57 Z3033 57),Z6472,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4389 u93 93) u109 109),(R Z7632 u52 52),(R u7 Z339 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z4985,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2259,Z5645,Z2259,Z2259⟩,⟨Z3412,(R Z6753 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z599,Z4548,(R (R Z7851 u52 52) u108 108),Z599⟩,⟨(R u1 Z1674 1),Z5235,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2504,(R (R Z5819 u109 109) u117 117),Z2504,Z2504⟩,⟨Z3637,(R Z6894 u99 99),Z3637,Z3637⟩⟩,⟨⟨Z783,(R (R Z4743 u76 76) u109 109),Z783,Z783⟩,⟨Z1893,(R Z5439 u117 117),Z1893,Z1893⟩,⟨(R u62 Z2774 62),Z6084,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3833,Z7042,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4199 u93 93),(R Z7356 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R Z4887 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2061,(R (R Z5568 u93 93) u117 117),Z2061,Z2061⟩,⟨(R (R Z3118 u108 108) u122 122),Z6532,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z404 1),Z4422,(R Z7708 u108 108),(R u1 Z404 1)⟩,⟨Z1391,(R Z5009 u120 120),Z1391,Z1391⟩,⟨(R Z2320 u61 61),(R Z5695 u120 120),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3445,(R Z6785 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z653,(R Z4627 u109 109),Z653,Z653⟩,⟨Z1736,Z5261,Z1736,Z1736⟩,⟨(R Z2581 u52 52),(R Z5844 u120 120),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3691,Z6924,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4781 u76 76) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1936,Z5462,Z1936,Z1936⟩,⟨(R u63 Z2827 63),Z6176,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3877,Z7076,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3999 u76 76),(R Z7155 u99 99),(R u1 Z18 1)⟩,⟨Z956,(R (R Z4821 u76 76) u93 93),Z956,Z956⟩,⟨Z1968,(R Z5496 u120 120),Z1968,Z1968⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6280 u108 108),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4319,(R Z7452 u28 28),(R u7 Z302 7)⟩,⟨(R u20 Z1187 20),(R Z4934 u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2141,Z5601,Z2141,Z2141⟩,⟨(R u126 Z3302 126),Z6688,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 Z472 90),Z4470,(R Z7758 u28 28),(R u90 Z472 90)⟩,⟨(R Z1521 u26 26),(R Z5044 u120 120),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u63 Z2409 63),(R Z5735 u120 120),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3512,(R (R (R Z6844 u28 28) u68 68) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R Z703 u94 94),(R Z4683 u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1764,(R Z5295 u120 120),Z1764,Z1764⟩,⟨Z2646,Z5950,Z2646,Z2646⟩,⟨Z3760,Z6974,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4041 u76 76),(R Z7244 u108 108),(R u65 Z34 65)⟩,⟨Z1032,(R (R Z4841 u76 76) u109 109),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R (R Z5518 u93 93) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z6420,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4355 u117 117),(R Z7596 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4971 u93 93) u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R Z5629 u109 109) u120 120),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3372,(R Z6732 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z547,Z4506,(R Z7817 u52 52),Z547⟩,⟨Z1650,Z5220,Z1650,Z1650⟩,⟨(R Z2477 u64 64),(R Z5770 u117 117),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3610,(R (R Z6876 u52 52) u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R Z4715 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,(R Z5425 u93 93),Z1833,Z1833⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6024 u52 52) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3806,(R Z7016 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4099,(R Z7322 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1100,(R Z4862 u76 76),Z1100,Z1100⟩,⟨Z2044,(R Z5544 u93 93),Z2044,Z2044⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6488 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4397 u93 93),(R Z7646 u28 28),(R u7 Z343 7)⟩,⟨(R u31 Z1352 31),Z4989,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R Z2264 u43 43),Z5653,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3420,(R Z6759 u68 68),Z3420,Z3420⟩⟩,⟨⟨Z615,Z4564,Z615,Z615⟩,⟨(R u65 Z1703 65),Z5240,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R (R Z5824 u109 109) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z6898,Z3645,Z3645⟩⟩,⟨⟨Z794,(R (R Z4748 u76 76) u120 120),Z794,Z794⟩,⟨Z1898,Z5444,Z1898,Z1898⟩,⟨(R u62 Z2783 62),Z6108,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3859,(R Z7051 u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4204,Z7371,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z4895 u76 76) u120 120),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2077 u120 120),(R (R Z5574 u93 93) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6568 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z4431,(R Z7715 u99 99),(R u65 Z421 65)⟩,⟨(R u90 Z1424 90),Z5015,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2356 62),Z5700,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3452,(R (R Z6808 u28 28) u68 68),Z3452,Z3452⟩⟩,⟨⟨Z663,(R (R Z4639 u109 109) u120 120),Z663,Z663⟩,⟨Z1743,(R Z5265 u120 120),Z1743,Z1743⟩,⟨Z2589,(R Z5853 u117 117),Z2589,Z2589⟩,⟨Z3713,(R Z6928 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4801 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1947,Z5468,Z1947,Z1947⟩,⟨(R u63 Z2834 63),(R Z6196 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3881,Z7081,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3895 u76 76),Z7107,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z4807 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1953,(R Z5482 u109 109),Z1953,Z1953⟩,⟨Z2848,Z6224,Z2848,Z2848⟩⟩,⟨⟨Z270,(R Z4239 u117 117),(R Z7397 u52 52),Z270⟩,⟨(R u31 (R u7 Z1146 7) 31),Z4922,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2082 u120 120),(R (R (R Z5581 u93 93) u117 117) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3195 126),(R Z6632 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4446,(R Z7732 u52 52),(R u65 Z430 65)⟩,⟨(R u31 Z1450 31),(R Z5029 u109 109),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u62 Z2365 62),Z5711,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3470,(R (R Z6825 u68 68) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z676,Z4655,Z676,Z676⟩,⟨Z1752,(R Z5273 u117 117),Z1752,Z1752⟩,⟨(R u82 Z2602 82),(R (R Z5863 u117 117) u120 120),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3732,(R Z6939 u99 99),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4010 u76 76),(R Z7178 u28 28),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z4827 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1974,(R (R Z5503 u117 117) u120 120),Z1974,Z1974⟩,⟨(R u57 Z2940 57),Z6304,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4331,(R Z7488 u52 52),(R u7 Z310 7)⟩,⟨(R u20 Z1195 20),Z4955,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2161,(R Z5609 u109 109),Z2161,Z2161⟩,⟨Z3322,(R Z6715 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u90 Z486 90),Z4476,(R (R Z7768 u28 28) u52 52),(R u90 Z486 90)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5054 u120 120),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u107 Z2432 107),(R Z5743 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3524,(R (R Z6859 u68 68) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4695 u117 117),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1790 u43 43),(R Z5303 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2663 u99 99),(R Z5972 u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3778,Z6981,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4064,(R (R Z7274 u99 99) u108 108),(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),(R (R Z4846 u76 76) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2013 71),(R Z5526 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6440,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4363,(R (R Z7614 u99 99) u108 108),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4976 u93 93) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5635 u120 120),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3380,(R Z6740 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z555,(R Z4524 u109 109),(R (R (R Z7828 u52 52) u99 99) u108 108),Z555⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z5227 u93 93) u109 109),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2489,Z5777,Z2489,Z2489⟩,⟨Z3617,Z6885,Z3617,Z3617⟩⟩,⟨⟨Z771,(R Z4734 u76 76),Z771,Z771⟩,⟨(R (R (R Z1869 u68 68) u99 99) u108 108),Z5431,(R (R (R Z1869 u68 68) u99 99) u108 108),(R (R (R Z1869 u68 68) u99 99) u108 108)⟩,⟨Z2738,Z6044,Z2738,Z2738⟩,⟨Z3824,Z7026,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4111 u120 120),Z7335,(R u20 Z160 20)⟩,⟨(R u82 Z1108 82),(R (R Z4877 u76 76) u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2049,(R (R Z5560 u93 93) u109 109),Z2049,Z2049⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6512,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4407 u93 93) u117 117),(R Z7665 u52 52),(R u71 Z368 71)⟩,⟨Z1375,(R Z4998 u117 117),Z1375,Z1375⟩,⟨Z2304,(R Z5659 u117 117),Z2304,Z2304⟩,⟨Z3428,(R Z6767 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z625,(R Z4576 u117 117),Z625,Z625⟩,⟨Z1723,Z5245,Z1723,Z1723⟩,⟨(R u121 Z2535 121),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z6909,Z3663,Z3663⟩⟩,⟨⟨(R Z805 u76 76),(R Z4772 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5451 u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2792 62),(R Z6132 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3864,Z7062,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3990 u76 76),(R Z7145 u99 99),(R u1 Z9 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R Z4813 u76 76) u93 93),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1957,(R Z5486 u109 109),Z1957,Z1957⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6248,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z292,(R Z4244 u120 120),Z7423,Z292⟩,⟨(R u71 Z1161 71),Z4926,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),Z5591,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3202 126),(R Z6652 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z444,(R Z4455 u117 117),(R Z7747 u28 28),Z444⟩,⟨(R Z1472 u61 61),(R (R Z5033 u109 109) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2388 126),Z5715,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R (R Z6832 u68 68) u99 99),Z3500,Z3500⟩⟩,⟨⟨Z680,(R Z4663 u120 120),Z680,Z680⟩,⟨Z1756,(R Z5286 u109 109),Z1756,Z1756⟩,⟨Z2629,(R Z5874 u68 68),Z2629,Z2629⟩,⟨Z3738,Z6959,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4024 u76 76),(R Z7198 u108 108),(R u65 Z27 65)⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R Z4832 u76 76),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z5510 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6328,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4342,(R Z7589 u28 28),(R u71 Z319 71)⟩,⟨(R u20 Z1201 20),Z4960,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5613 u117 117),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3335,(R (R Z6721 u28 28) u68 68),Z3335,Z3335⟩⟩,⟨⟨(R Z515 u43 43),Z4490,(R (R Z7801 u52 52) u99 99),(R Z515 u43 43)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5212,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2456,(R Z5761 u109 109),Z2456,Z2456⟩,⟨Z3533,(R (R Z6864 u68 68) u99 99),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z720 7),(R Z4700 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,(R Z5308 u117 117),Z1820,Z1820⟩,⟨Z2695,(R (R Z5992 u28 28) u68 68),Z2695,Z2695⟩,⟨Z3784,Z6986,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4074,Z7294,(R u65 Z68 65)⟩,⟨Z1076,(R Z4852 u76 76),Z1076,Z1076⟩,⟨(R Z2024 u99 99),(R Z5530 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3022 57),(R Z6456 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4379 u93 93),(R Z7625 u52 52),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),Z4981,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,Z5641,Z2256,Z2256⟩,⟨Z3386,(R Z6747 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z564,Z4535,(R Z7843 u108 108),Z564⟩,⟨(R u1 Z1663 1),(R (R Z5231 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u108 108),(R Z5784 u117 117),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3632,Z6890,Z3632,Z3632⟩⟩,⟨⟨Z779,(R Z4739 u76 76),Z779,Z779⟩,⟨Z1879,Z5436,Z1879,Z1879⟩,⟨(R Z2744 u61 61),Z6060,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3830,Z7038,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4194,(R Z7343 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1115 82),(R Z4883 u76 76),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2055,(R (R Z5564 u93 93) u109 109),Z2055,Z2055⟩,⟨Z3104,Z6524,Z3104,Z3104⟩⟩,⟨⟨(R u1 Z389 1),(R Z4413 u93 93),(R (R Z7695 u28 28) u52 52),(R u1 Z389 1)⟩,⟨(R Z1388 u95 95),Z5006,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2316 u61 61),Z5670,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3439,(R Z6773 u68 68),Z3439,Z3439⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4583,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1731,Z5256,Z1731,Z1731⟩,⟨(R u121 Z2548 121),(R Z5840 u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,Z6920,Z3677,Z3677⟩⟩,⟨⟨(R Z809 u76 76),(R Z4777 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1928,Z5457,Z1928,Z1928⟩,⟨(R (R Z2821 u117 117) u120 120),Z6160,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3874,Z7069,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3994 u76 76) u93 93),(R Z7150 u52 52),(R u1 Z15 1)⟩,⟨Z917,(R (R (R Z4818 u76 76) u93 93) u109 109),Z917,Z917⟩,⟨Z1963,(R Z5491 u120 120),Z1963,Z1963⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6268 u99 99),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z296,(R Z4315 u93 93),(R (R Z7446 u28 28) u99 99),Z296⟩,⟨(R u71 Z1174 71),Z4931,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5595 u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6672,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z462,Z4462,(R (R Z7753 u28 28) u99 99),Z462⟩,⟨(R u62 Z1515 62),(R Z5039 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2394 126),(R (R Z5729 u109 109) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,(R (R Z6840 u28 28) u68 68),Z3506,Z3506⟩⟩,⟨⟨(R Z699 u94 94),(R Z4679 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1761,(R Z5290 u109 109),Z1761,Z1761⟩,⟨Z2640,Z5930,Z2640,Z2640⟩,⟨Z3754,(R Z6967 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4036 u76 76) u117 117),(R Z7223 u108 108),(R u65 Z31 65)⟩,⟨Z1023,(R Z4836 u76 76),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z5515 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z6404,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4348,(R (R Z7593 u28 28) u108 108),(R u71 Z324 71)⟩,⟨Z1222,(R Z4967 u93 93),Z1222,Z1222⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5626 u109 109),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3353,(R Z6726 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u107 Z535 107),(R Z4500 u117 117),(R Z7810 u52 52),(R u107 Z535 107)⟩,⟨(R u31 Z1614 31),Z5217,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2469,(R Z5766 u109 109),Z2469,Z2469⟩,⟨Z3598,(R (R Z6870 u68 68) u108 108),Z3598,Z3598⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4711 u117 117) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,(R Z5421 u93 93),Z1827,Z1827⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6012 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3801,(R Z7009 u99 99),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z88,(R Z4092 u109 109),Z7302,Z88⟩,⟨(R Z1097 u18 18),(R Z4857 u76 76),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2036,(R (R Z5539 u93 93) u120 120),Z2036,Z2036⟩,⟨(R u121 Z3046 121),Z6476,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4391 u93 93) u109 109),(R Z7633 u28 28),(R u7 Z340 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z4986,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2260,(R (R Z5647 u117 117) u120 120),Z2260,Z2260⟩,⟨Z3413,(R (R Z6754 u28 28) u68 68),Z3413,Z3413⟩⟩,⟨⟨Z603,(R Z4560 u109 109),(R Z7852 u52 52),Z603⟩,⟨(R u65 Z1692 65),Z5236,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u108 108),(R (R Z5820 u109 109) u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3641,Z6895,Z3641,Z3641⟩⟩,⟨⟨Z784,(R Z4744 u76 76),Z784,Z784⟩,⟨Z1894,(R Z5440 u120 120),Z1894,Z1894⟩,⟨(R u62 Z2777 62),Z6092,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3835,(R Z7043 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4200 u93 93),(R (R Z7358 u28 28) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R Z4890 u76 76) u117 117),Z1129,Z1129⟩,⟨Z2067,(R (R Z5569 u93 93) u120 120),Z2067,Z2067⟩,⟨(R Z3119 u122 122),(R Z6560 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z405 1),Z4423,(R Z7710 u52 52),(R u1 Z405 1)⟩,⟨(R Z1392 u95 95),Z5010,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2348,Z5696,Z2348,Z2348⟩,⟨Z3446,(R (R Z6786 u68 68) u99 99),Z3446,Z3446⟩⟩,⟨⟨Z654,(R Z4631 u109 109),Z654,Z654⟩,⟨Z1739,Z5262,Z1739,Z1739⟩,⟨(R (R Z2582 u18 18) u52 52),(R (R Z5847 u117 117) u120 120),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3696,(R Z6925 u99 99),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z828 1),(R Z4782 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1937,(R Z5465 u109 109),Z1937,Z1937⟩,⟨Z2828,Z6184,Z2828,Z2828⟩,⟨Z3878,Z7077,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u76 76),(R (R Z7168 u52 52) u108 108),(R u65 Z19 65)⟩,⟨Z958,(R (R (R Z4822 u76 76) u93 93) u117 117),Z958,Z958⟩,⟨Z1969,Z5497,Z1969,Z1969⟩,⟨(R (R Z2904 u52 52) u64 64),Z6284,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4322,(R Z7464 u108 108),(R u7 Z304 7)⟩,⟨(R u20 Z1189 20),Z4935,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2151,Z5602,Z2151,Z2151⟩,⟨(R u126 Z3303 126),(R Z6700 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z473,Z4471,(R (R Z7759 u28 28) u108 108),Z473⟩,⟨(R u31 Z1554 31),Z5045,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u63 Z2411 63),Z5738,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3515,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3515,Z3515⟩⟩,⟨⟨(R Z704 u94 94),(R Z4684 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1771,Z5296,Z1771,Z1771⟩,⟨Z2648,(R Z5956 u68 68),Z2648,Z2648⟩,⟨Z3762,Z6976,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4042 u76 76),(R Z7246 u52 52),(R u1 Z36 1)⟩,⟨Z1044,(R Z4842 u76 76),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z5519 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z6424 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4356 u117 117),(R Z7605 u99 99),(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4972 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z5630 u109 109),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3373,(R Z6733 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z548,Z4508,(R (R Z7823 u99 99) u108 108),Z548⟩,⟨Z1651,(R Z5222 u93 93),Z1651,Z1651⟩,⟨(R Z2480 u64 64),(R Z5771 u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3611,(R (R (R Z6879 u52 52) u68 68) u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R Z4716 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,(R Z5426 u93 93),Z1836,Z1836⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6028 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3808,(R Z7017 u99 99),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4100,(R Z7325 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u18 18),(R (R Z4864 u76 76) u117 117),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2045,(R (R Z5547 u93 93) u117 117),Z2045,Z2045⟩,⟨(R u121 Z3059 121),Z6492,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4400 u93 93),(R (R Z7648 u28 28) u108 108),(R u7 Z344 7)⟩,⟨(R u31 Z1358 31),Z4991,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2266 u43 43),(R Z5655 u109 109),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3422,(R (R Z6760 u68 68) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z618,Z4566,Z618,Z618⟩,⟨(R u65 Z1704 65),Z5241,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R (R Z5825 u109 109) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,(R Z6899 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z798,(R Z4749 u76 76),Z798,Z798⟩,⟨(R Z1919 u109 109),(R Z5446 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2786 62),Z6112,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3860,Z7053,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z247,Z4206,(R Z7375 u52 52),Z247⟩,⟨(R u7 Z1139 7),(R Z4896 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,(R Z5575 u93 93),Z2078,Z2078⟩,⟨(R u62 Z3191 62),(R Z6604 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4437 u109 109),(R (R Z7716 u52 52) u99 99),(R u65 Z422 65)⟩,⟨Z1427,Z5016,Z1427,Z1427⟩,⟨(R u62 Z2358 62),(R (R Z5702 u117 117) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3454,(R Z6810 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z667,(R Z4642 u109 109),Z667,Z667⟩,⟨Z1744,Z5266,Z1744,Z1744⟩,⟨(R u82 Z2590 82),(R Z5854 u120 120),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3715,Z6929,Z3715,Z3715⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4802 u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1948,(R Z5469 u117 117),Z1948,Z1948⟩,⟨(R u63 Z2836 63),(R Z6208 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3882,Z7095,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3974 u76 76),(R Z7124 u108 108),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R Z4809 u76 76) u117 117),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1954,(R Z5483 u109 109),Z1954,Z1954⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6232,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z287,(R Z4240 u117 117),(R Z7413 u28 28),Z287⟩,⟨(R u7 Z1148 7),(R Z4923 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R (R Z5582 u93 93) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3197 126),(R Z6636 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4447,(R (R Z7741 u28 28) u99 99),(R u65 Z431 65)⟩,⟨Z1455,(R Z5030 u109 109),Z1455,Z1455⟩,⟨(R u62 Z2367 62),Z5712,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3471,(R (R Z6827 u52 52) u68 68),Z3471,Z3471⟩⟩,⟨⟨Z677,(R Z4657 u117 117),Z677,Z677⟩,⟨Z1753,(R Z5274 u120 120),Z1753,Z1753⟩,⟨(R u82 Z2605 82),(R Z5864 u117 117),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3733,Z6940,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4012 u76 76),Z7191,(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R Z4828 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1975,(R Z5504 u117 117),Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z6308,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4332,(R Z7568 u28 28),(R u7 Z315 7)⟩,⟨Z1197,Z4956,Z1197,Z1197⟩,⟨Z2162,Z5610,Z2162,Z2162⟩,⟨Z3326,(R Z6716 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R Z488 u76 76),(R Z4482 u109 109),(R Z7798 u99 99),(R Z488 u76 76)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5208 u93 93),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R u107 Z2434 107),(R (R Z5747 u117 117) u120 120),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3527,(R (R Z6861 u52 52) u68 68),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),(R Z4696 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1791 u43 43),(R Z5304 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2664 u99 99),(R Z5980 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3780,(R Z6982 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4067 u93 93),(R Z7275 u99 99),(R u1 Z44 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4847 u76 76),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),(R Z5527 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z6445,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z333 71),Z4364,(R Z7615 u99 99),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4977 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2253,Z5636,Z2253,Z2253⟩,⟨Z3382,(R (R Z6741 u68 68) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z557,Z4528,(R (R Z7838 u52 52) u108 108),Z557⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5228 u93 93),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2490,(R Z5779 u117 117),Z2490,Z2490⟩,⟨Z3618,Z6886,Z3618,Z3618⟩⟩,⟨⟨Z774,(R Z4736 u76 76),Z774,Z774⟩,⟨(R (R Z1870 u68 68) u108 108),Z5432,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2740 u61 61),Z6052,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3827,(R (R Z7032 u52 52) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4112 u120 120),Z7338,(R u20 Z161 20)⟩,⟨(R u82 Z1109 82),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2052,(R (R Z5561 u93 93) u109 109),Z2052,Z2052⟩,⟨(R (R Z3094 u28 28) u64 64),Z6513,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4408 u93 93) u117 117),(R (R Z7683 u52 52) u108 108),(R u71 Z369 71)⟩,⟨Z1376,Z5000,Z1376,Z1376⟩,⟨Z2306,Z5661,Z2306,Z2306⟩,⟨Z3430,(R (R Z6769 u28 28) u68 68),Z3430,Z3430⟩⟩,⟨⟨(R Z646 u93 93),(R Z4578 u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1724,Z5247,Z1724,Z1724⟩,⟨(R u121 Z2541 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,Z6911,Z3670,Z3670⟩⟩,⟨⟨(R Z806 u76 76),(R Z4773 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1924,Z5452,Z1924,Z1924⟩,⟨(R u126 Z2815 126),(R Z6144 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3866,Z7063,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3991 u76 76),Z7147,(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z4814 u76 76) u93 93),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1960,Z5488,Z1960,Z1960⟩,⟨(R (R Z2876 u120 120) u127 127),Z6252,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z293,Z4247,(R Z7437 u99 99),Z293⟩,⟨(R u71 Z1165 71),Z4927,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5592,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3207 126),Z6656,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z453,(R Z4456 u117 117),(R (R Z7749 u28 28) u99 99),Z453⟩,⟨(R u62 Z1504 62),(R Z5034 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2390 126),(R Z5725 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,(R Z6834 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z683,Z4666,Z683,Z683⟩,⟨Z1757,(R Z5287 u109 109),Z1757,Z1757⟩,⟨Z2632,Z5878,Z2632,Z2632⟩,⟨Z3739,(R Z6961 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4028 u76 76),(R Z7200 u52 52),(R u65 Z28 65)⟩,⟨(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R Z4833 u76 76),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z5511 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6332,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4343,(R (R Z7590 u28 28) u99 99),(R u71 Z320 71)⟩,⟨Z1202,(R Z4962 u117 117),Z1202,Z1202⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5614 u120 120),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3337,(R Z6723 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R Z518 u43 43),Z4492,(R Z7804 u108 108),(R Z518 u43 43)⟩,⟨(R u31 Z1574 31),(R Z5214 u109 109),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2459,(R Z5762 u109 109),Z2459,Z2459⟩,⟨Z3534,(R (R (R Z6865 u68 68) u99 99) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4702,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1822,(R Z5310 u120 120),Z1822,Z1822⟩,⟨Z2700,(R Z6000 u68 68),Z2700,Z2700⟩,⟨Z3786,(R Z6995 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4080,Z7295,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1078,(R Z4853 u76 76),Z1078,Z1078⟩,⟨Z2030,(R Z5535 u93 93),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6464,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4380 u93 93),(R Z7627 u108 108),(R u7 Z337 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z4983 u109 109),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2257,(R Z5643 u117 117),Z2257,Z2257⟩,⟨Z3388,(R Z6749 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R Z569 u28 28),(R Z4540 u117 117),(R (R Z7844 u52 52) u108 108),(R Z569 u28 28)⟩,⟨(R u1 Z1666 1),(R (R Z5232 u93 93) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2502 u108 108),(R Z5786 u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3633,(R Z6891 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z780,(R Z4740 u76 76),Z780,Z780⟩,⟨Z1885,Z5437,Z1885,Z1885⟩,⟨(R Z2745 u61 61),(R Z6076 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3831,Z7040,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4196,(R Z7346 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R (R Z4885 u76 76) u117 117),Z1118,Z1118⟩,⟨Z2057,(R Z5566 u93 93),Z2057,Z2057⟩,⟨Z3106,(R Z6525 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z392 1),(R Z4415 u93 93),(R Z7696 u28 28),(R u1 Z392 1)⟩,⟨(R Z1389 u95 95),Z5007,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2318 u61 61),(R Z5685 u109 109),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3441,(R Z6782 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4623 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1734,Z5258,Z1734,Z1734⟩,⟨(R Z2556 u117 117),Z5841,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,Z6921,Z3689,Z3689⟩⟩,⟨⟨(R Z810 u76 76),(R Z4778 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1931,Z5458,Z1931,Z1931⟩,⟨Z2825,Z6168,Z2825,Z2825⟩,⟨Z3875,Z7070,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3995 u76 76) u93 93),(R Z7153 u99 99),(R u1 Z16 1)⟩,⟨(R u20 Z926 20),(R (R Z4819 u76 76) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1965,Z5492,Z1965,Z1965⟩,⟨(R (R Z2900 u52 52) u64 64),Z6272,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z297,(R Z4316 u93 93),(R (R Z7449 u28 28) u108 108),Z297⟩,⟨(R Z1177 u95 95),Z4932,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5596,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6680,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R Z464 u26 26),Z4463,(R (R Z7755 u28 28) u108 108),(R Z464 u26 26)⟩,⟨(R u62 Z1516 62),Z5040,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,(R Z5730 u109 109),Z2401,Z2401⟩,⟨Z3509,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3509,Z3509⟩⟩,⟨⟨(R Z701 u94 94),(R Z4680 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1762,Z5292,Z1762,Z1762⟩,⟨Z2643,Z5934,Z2643,Z2643⟩,⟨Z3756,Z6971,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4038 u76 76) u120 120),Z7232,(R u65 Z32 65)⟩,⟨Z1027,(R Z4838 u76 76),Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R Z5516 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6408,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4350,(R Z7594 u28 28),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z4968 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2228 107),(R Z5627 u109 109),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3355,(R (R Z6727 u68 68) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u107 Z538 107),(R Z4502 u120 120),(R Z7812 u108 108),(R u107 Z538 107)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5218 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2472,Z5768,Z2472,Z2472⟩,⟨Z3608,(R (R Z6872 u52 52) u68 68),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4712 u117 117) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1829,(R (R Z5423 u93 93) u109 109),Z1829,Z1829⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6016 u68 68) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3803,Z7010,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4095,(R Z7303 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u18 18),(R (R Z4860 u76 76) u109 109),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2041,(R Z5540 u93 93),Z2041,Z2041⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6480 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4392 u93 93) u109 109),(R Z7641 u52 52),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4987 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2261,(R Z5648 u117 117),Z2261,Z2261⟩,⟨Z3415,(R Z6756 u68 68),Z3415,Z3415⟩⟩,⟨⟨Z606,Z4561,Z606,Z606⟩,⟨(R u65 Z1694 65),Z5237,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u108 108),(R Z5821 u109 109),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3642,Z6896,Z3642,Z3642⟩⟩,⟨⟨Z787,(R Z4745 u76 76),Z787,Z787⟩,⟨Z1895,Z5441,Z1895,Z1895⟩,⟨(R u62 Z2780 62),Z6100,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3854,(R Z7046 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4201,(R (R Z7360 u28 28) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4891 u76 76) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R Z5570 u93 93),Z2071,Z2071⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z6564 u28 28) u52 52),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z4424,(R Z7713 u99 99),(R u65 Z415 65)⟩,⟨(R Z1393 u95 95),(R Z5013 u109 109),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u62 Z2351 62),(R Z5698 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3447,(R (R Z6789 u68 68) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z657,(R (R Z4635 u109 109) u117 117),Z657,Z657⟩,⟨Z1740,Z5263,Z1740,Z1740⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z5848 u117 117),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3708,Z6926,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4799 u76 76) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1939,Z5466,Z1939,Z1939⟩,⟨(R u63 Z2830 63),Z6188,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3879,(R Z7078 u108 108),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4004 u76 76),(R Z7172 u52 52),(R u65 Z20 65)⟩,⟨Z961,(R (R (R Z4823 u76 76) u93 93) u120 120),Z961,Z961⟩,⟨Z1971,(R Z5499 u117 117),Z1971,Z1971⟩,⟨(R u57 Z2935 57),(R Z6288 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4326,(R Z7466 u52 52),(R u7 Z305 7)⟩,⟨Z1191,(R Z4952 u93 93),Z1191,Z1191⟩,⟨Z2157,(R Z5604 u117 117),Z2157,Z2157⟩,⟨(R u126 Z3306 126),(R Z6704 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u90 Z476 90),Z4472,(R (R Z7761 u28 28) u52 52),(R u90 Z476 90)⟩,⟨(R u31 Z1555 31),(R Z5047 u117 117),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u63 Z2415 63),(R Z5739 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3517,(R (R Z6856 u68 68) u99 99),Z3517,Z3517⟩⟩,⟨⟨Z705,Z4686,Z705,Z705⟩,⟨(R Z1787 u43 43),(R Z5299 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2660 u99 99),(R Z5960 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3763,(R Z6978 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4043 u76 76),(R (R Z7253 u28 28) u108 108),(R u1 Z37 1)⟩,⟨Z1046,(R Z4843 u76 76),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z5522 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6428,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4358 u120 120),(R Z7608 u108 108),(R u71 Z329 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4973 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5632,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3375,(R Z6735 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z550,Z4514,(R Z7824 u99 99),Z550⟩,⟨Z1652,(R Z5223 u93 93),Z1652,Z1652⟩,⟨Z2482,Z5772,Z2482,Z2482⟩,⟨Z3613,(R (R Z6880 u68 68) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z749 71),(R Z4722 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1856,(R (R Z5427 u93 93) u117 117),Z1856,Z1856⟩,⟨Z2723,Z6032,Z2723,Z2723⟩,⟨Z3809,(R (R Z7018 u99 99) u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4103,(R Z7330 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u18 18),(R (R Z4865 u76 76) u120 120),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2046,(R (R Z5548 u93 93) u120 120),Z2046,Z2046⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6496 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4403 u93 93),(R (R Z7650 u28 28) u52 52),(R u71 Z362 71)⟩,⟨(R u31 Z1359 31),Z4992,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R Z2267 u43 43),Z5656,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3424,(R (R Z6762 u52 52) u68 68),Z3424,Z3424⟩⟩,⟨⟨Z620,Z4570,Z620,Z620⟩,⟨(R Z1706 u99 99),Z5242,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2516 57),(R Z5826 u109 109),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,Z6900,Z3649,Z3649⟩⟩,⟨⟨Z799,(R Z4769 u76 76),Z799,Z799⟩,⟨(R Z1920 u117 117),Z5447,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2787 62),Z6120,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3861,Z7055,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z267,Z4207,(R (R Z7379 u99 99) u108 108),Z267⟩,⟨(R u7 Z1141 7),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),(R (R Z5577 u93 93) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z3192 62),(R Z6616 u108 108),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4439 u109 109),(R Z7723 u108 108),(R u65 Z424 65)⟩,⟨(R u90 Z1433 90),(R Z5017 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2360 62),(R Z5705 u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3456,(R (R Z6811 u68 68) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z669,(R Z4643 u109 109),Z669,Z669⟩,⟨Z1746,(R Z5269 u109 109),Z1746,Z1746⟩,⟨(R u82 Z2596 82),(R (R Z5857 u117 117) u120 120),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3725,Z6931,Z3725,Z3725⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4803 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1949,(R Z5470 u120 120),Z1949,Z1949⟩,⟨(R u63 Z2839 63),Z6212,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3883,(R Z7097 u28 28),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3976 u76 76),(R Z7126 u52 52),(R u1 Z6 1)⟩,⟨(R u82 Z897 82),(R (R Z4810 u76 76) u120 120),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1955,(R (R Z5484 u109 109) u117 117),Z1955,Z1955⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6236,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z289,(R Z4242 u120 120),(R Z7416 u99 99),Z289⟩,⟨(R u31 (R u7 Z1149 7) 31),Z4924,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u57 Z2089 57),(R (R Z5584 u93 93) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R (R Z6640 u99 99) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z436,Z4450,(R (R Z7744 u28 28) u108 108),Z436⟩,⟨(R u31 Z1458 31),(R Z5031 u109 109),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u62 Z2368 62),(R Z5713 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3472,(R (R Z6829 u28 28) u68 68),Z3472,Z3472⟩⟩,⟨⟨Z678,(R Z4659 u117 117),Z678,Z678⟩,⟨Z1754,Z5275,Z1754,Z1754⟩,⟨(R Z2607 u122 122),(R Z5866 u120 120),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3735,Z6941,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4022 u76 76),(R Z7192 u28 28),(R u65 Z25 65)⟩,⟨Z969,(R (R Z4830 u76 76) u109 109),Z969,Z969⟩,⟨Z1976,(R Z5506 u120 120),Z1976,Z1976⟩,⟨(R (R u57 Z2948 57) u61 61),Z6320,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4338 u109 109),Z7572,(R u7 Z317 7)⟩,⟨(R u20 Z1199 20),(R Z4958 u109 109),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2171,Z5611,Z2171,Z2171⟩,⟨Z3328,(R Z6719 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z493,(R Z4484 u109 109),(R (R Z7799 u99 99) u108 108),Z493⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5209,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5748 u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3528,(R Z6862 u68 68),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),(R Z4698 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,Z5305,Z1818,Z1818⟩,⟨(R Z2665 u99 99),(R Z5984 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3782,Z6984,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4068 u93 93),(R Z7283 u108 108),(R u65 Z66 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4849 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R (R Z5528 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6448,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z334,(R Z4371 u93 93),(R (R Z7616 u52 52) u99 99),Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4979,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2254,(R Z5639 u117 117),Z2254,Z2254⟩,⟨Z3384,(R (R Z6744 u68 68) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z559,Z4530,(R Z7840 u52 52),Z559⟩,⟨(R Z1658 u94 94),(R Z5229 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2495,(R Z5780 u120 120),Z2495,Z2495⟩,⟨Z3619,Z6888,Z3619,Z3619⟩⟩,⟨⟨Z775,(R (R Z4737 u76 76) u93 93),Z775,Z775⟩,⟨Z1871,Z5433,Z1871,Z1871⟩,⟨(R Z2741 u61 61),Z6056,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3828,(R Z7033 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z163,Z4115,(R Z7339 u108 108),Z163⟩,⟨Z1112,(R (R (R Z4880 u76 76) u109 109) u120 120),Z1112,Z1112⟩,⟨Z2053,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2053,Z2053⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6516,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4411 u93 93) u120 120),(R Z7685 u52 52),(R u71 Z370 71)⟩,⟨Z1377,(R Z5004 u109 109),Z1377,Z1377⟩,⟨Z2310,Z5665,Z2310,Z2310⟩,⟨Z3434,(R Z6771 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R Z647 u109 109),(R Z4579 u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1726,Z5248,Z1726,Z1726⟩,⟨(R u121 Z2542 121),(R (R Z5835 u109 109) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3671,(R Z6913 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R Z807 u76 76),(R Z4774 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1925,Z5454,Z1925,Z1925⟩,⟨(R u126 Z2816 126),Z6148,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3868,(R Z7064 u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3992 u76 76),(R Z7148 u108 108),(R u1 Z13 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z4815 u76 76) u93 93),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1961,Z5489,Z1961,Z1961⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6256 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z294,Z4248,(R Z7440 u108 108),Z294⟩,⟨(R u71 Z1167 71),(R Z4929 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z5593,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6660 u108 108),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z455,(R Z4458 u120 120),(R (R (R Z7750 u28 28) u99 99) u108 108),Z455⟩,⟨(R u62 Z1509 62),Z5036,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2391 126),(R Z5726 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,(R (R Z6835 u68 68) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z687,Z4667,Z687,Z687⟩,⟨Z1759,(R (R Z5288 u109 109) u117 117),Z1759,Z1759⟩,⟨(R Z2634 u52 52),Z5890,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3741,Z6963,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4030 u76 76),(R Z7217 u28 28),(R u65 Z29 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R Z4834 u76 76) u117 117),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6340,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4344,(R Z7591 u28 28),(R u71 Z321 71)⟩,⟨Z1206,Z4964,Z1206,Z1206⟩,⟨(R (R Z2186 u108 108) u122 122),Z5615,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3351,(R (R Z6724 u68 68) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z519 u43 43),Z4495,(R Z7806 u52 52),(R Z519 u43 43)⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨Z2461,(R (R Z5764 u109 109) u117 117),Z2461,Z2461⟩,⟨Z3550,(R (R Z6866 u68 68) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z723 7),Z4703,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R Z5419 u93 93),Z1823,Z1823⟩,⟨Z2706,(R (R Z6004 u68 68) u99 99),Z2706,Z2706⟩,⟨Z3787,(R (R Z6997 u28 28) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R Z7297 u28 28),(R u65 Z70 65)⟩,⟨Z1079,(R (R Z4855 u76 76) u117 117),Z1079,Z1079⟩,⟨Z2032,(R Z5536 u93 93),Z2032,Z2032⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6468 u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4384 u93 93),(R (R Z7628 u52 52) u108 108),(R u7 Z338 7)⟩,⟨(R u90 Z1317 90),Z4984,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2258,(R Z5644 u120 120),Z2258,Z2258⟩,⟨Z3390,(R Z6751 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R Z572 u28 28),Z4546,(R (R Z7849 u52 52) u108 108),(R Z572 u28 28)⟩,⟨(R u1 Z1672 1),(R Z5233 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2503 u108 108),(R Z5817 u109 109),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3635,Z6893,Z3635,Z3635⟩⟩,⟨⟨Z782,(R Z4741 u76 76),Z782,Z782⟩,⟨Z1888,Z5438,Z1888,Z1888⟩,⟨Z2772,Z6080,Z2772,Z2772⟩,⟨Z3832,Z7041,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4197 u93 93),(R (R Z7355 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1121 82),(R (R Z4886 u76 76) u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2058,(R Z5567 u93 93),Z2058,Z2058⟩,⟨Z3115,(R Z6528 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z398 1),(R Z4416 u93 93),(R Z7705 u99 99),(R u1 Z398 1)⟩,⟨(R Z1390 u95 95),(R Z5008 u117 117),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2319 u61 61),Z5691,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3443,(R (R Z6783 u28 28) u68 68),Z3443,Z3443⟩⟩,⟨⟨Z652,(R Z4624 u109 109),Z652,Z652⟩,⟨Z1735,(R Z5260 u109 109),Z1735,Z1735⟩,⟨Z2560,(R Z5843 u117 117),Z2560,Z2560⟩,⟨Z3690,(R Z6922 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z811,(R (R Z4780 u76 76) u117 117),Z811,Z811⟩,⟨Z1935,(R Z5460 u117 117),Z1935,Z1935⟩,⟨Z2826,Z6172,Z2826,Z2826⟩,⟨Z3876,(R Z7075 u99 99),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3996 u76 76) u93 93),(R (R Z7154 u99 99) u108 108),(R u1 Z17 1)⟩,⟨Z943,(R (R Z4820 u76 76) u93 93),Z943,Z943⟩,⟨Z1966,(R Z5495 u117 117),Z1966,Z1966⟩,⟨(R Z2902 u64 64),Z6276,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z298,Z4318,(R (R Z7451 u28 28) u52 52),Z298⟩,⟨Z1182,(R Z4933 u117 117),Z1182,Z1182⟩,⟨Z2136,(R Z5600 u109 109),Z2136,Z2136⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6684 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z466 u26 26),Z4464,(R (R Z7757 u28 28) u52 52),(R Z466 u26 26)⟩,⟨(R u62 Z1520 62),(R Z5043 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2404 63),(R Z5734 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3510,(R (R Z6843 u28 28) u68 68),Z3510,Z3510⟩⟩,⟨⟨(R Z702 u94 94),(R Z4682 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1763,(R Z5294 u117 117),Z1763,Z1763⟩,⟨Z2644,Z5942,Z2644,Z2644⟩,⟨Z3759,(R Z6972 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4040 u76 76) u120 120),(R Z7241 u99 99),(R u65 Z33 65)⟩,⟨Z1030,(R Z4839 u76 76),Z1030,Z1030⟩,⟨(R u7 Z1993 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z6412 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4354 u117 117),(R (R Z7595 u28 28) u52 52),(R u71 Z326 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4969 u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2234 107),(R (R Z5628 u109 109) u117 117),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3359,(R Z6731 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R Z540 u76 76),(R Z4504 u120 120),(R (R Z7813 u52 52) u108 108),(R Z540 u76 76)⟩,⟨Z1649,(R Z5219 u120 120),Z1649,Z1649⟩,⟨(R Z2475 u64 64),Z5769,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3609,(R (R Z6874 u68 68) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z740 71),(R Z4714 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1831,(R Z5424 u93 93),Z1831,Z1831⟩,⟨(R Z2716 u84 84),(R Z6020 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3805,(R Z7012 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4096,Z7320,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1099 u18 18),(R Z4861 u76 76),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2042,(R (R Z5543 u93 93) u109 109),Z2042,Z2042⟩,⟨(R u121 Z3048 121),Z6484,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4396 u93 93),(R (R Z7645 u28 28) u99 99),(R u7 Z342 7)⟩,⟨Z1341,(R Z4988 u120 120),Z1341,Z1341⟩,⟨Z2262,(R Z5650 u120 120),Z2262,Z2262⟩,⟨Z3417,(R (R Z6757 u68 68) u99 99),Z3417,Z3417⟩⟩,⟨⟨Z609,Z4563,Z609,Z609⟩,⟨(R u65 Z1695 65),(R Z5239 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z5823 u109 109),Z2507,Z2507⟩,⟨Z3644,(R Z6897 u108 108),Z3644,Z3644⟩⟩,⟨⟨Z788,(R (R Z4747 u76 76) u117 117),Z788,Z788⟩,⟨Z1897,Z5443,Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z6104,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3858,(R Z7049 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4203,(R Z7370 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4892 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2074,(R (R Z5573 u93 93) u117 117),Z2074,Z2074⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6565 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4427,(R (R Z7714 u99 99) u108 108),(R u65 Z418 65)⟩,⟨(R u90 Z1421 90),Z5014,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2354 62),(R Z5699 u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3451,(R (R Z6791 u52 52) u68 68),Z3451,Z3451⟩⟩,⟨⟨Z661,(R (R Z4636 u109 109) u117 117),Z661,Z661⟩,⟨Z1741,(R Z5264 u117 117),Z1741,Z1741⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z5850 u120 120),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3710,Z6927,Z3710,Z3710⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4800 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1942,Z5467,Z1942,Z1942⟩,⟨(R u63 Z2833 63),Z6192,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3880,(R Z7080 u52 52),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4006 u76 76),Z7173,(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R (R Z4824 u76 76) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1972,(R Z5500 u120 120),Z1972,Z1972⟩,⟨(R u57 Z2936 57),Z6292,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4328,(R (R Z7470 u99 99) u108 108),(R u7 Z306 7)⟩,⟨(R u20 Z1193 20),Z4953,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2159,(R Z5605 u120 120),Z2159,Z2159⟩,⟨(R (R Z3315 u120 120) u127 127),Z6708,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z483 90),Z4474,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u90 Z483 90)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5051 u117 117) u120 120),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u63 Z2417 63),(R Z5740 u120 120),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3519,(R Z6857 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),Z4687,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z5300 u120 120),Z1788,Z1788⟩,⟨Z2661,(R Z5964 u68 68),Z2661,Z2661⟩,⟨Z3775,Z6979,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4044 u76 76),(R Z7268 u108 108),(R u1 Z39 1)⟩,⟨Z1047,(R Z4844 u76 76),Z1047,Z1047⟩,⟨(R u71 Z2007 71),(R (R Z5524 u93 93) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6432,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4360 u120 120),(R Z7610 u52 52),(R u71 Z330 71)⟩,⟨Z1235,(R Z4974 u93 93),Z1235,Z1235⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),Z5633,(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3376,(R Z6737 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z551,Z4516,(R (R Z7825 u52 52) u99 99),Z551⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5224 u93 93),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2484,(R Z5775 u117 117),Z2484,Z2484⟩,⟨Z3615,(R (R Z6883 u52 52) u68 68),Z3615,Z3615⟩⟩,⟨⟨Z758,(R Z4723 u120 120),Z758,Z758⟩,⟨(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R Z5428 u93 93) u120 120),(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R (R Z1866 u68 68) u99 99) u108 108)⟩,⟨Z2729,Z6036,Z2729,Z2729⟩,⟨Z3821,Z7022,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4107 u117 117),Z7332,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1103 82),(R Z4866 u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2047,(R Z5549 u93 93),Z2047,Z2047⟩,⟨Z3071,Z6504,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4405 u93 93) u117 117),(R Z7651 u28 28),(R u71 Z363 71)⟩,⟨Z1369,(R Z4994 u109 109),Z1369,Z1369⟩,⟨Z2268,Z5657,Z2268,Z2268⟩,⟨Z3425,(R Z6763 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z621,Z4571,Z621,Z621⟩,⟨Z1712,(R Z5243 u117 117),Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z6901,Z3651,Z3651⟩⟩,⟨⟨Z800,(R (R Z4770 u76 76) u93 93),Z800,Z800⟩,⟨(R (R Z1921 u109 109) u117 117),Z5448,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 Z2789 62),Z6124,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3862,Z7056,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z268,Z4208,(R Z7384 u108 108),Z268⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z4899 u76 76) u117 117),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R Z2080 u120 120),(R (R Z5578 u93 93) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3193 62),Z6620,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4440 u109 109),(R Z7727 u108 108),(R u65 Z427 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5018 u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2362 62),(R Z5709 u109 109),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3458,(R (R Z6814 u68 68) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z670,(R Z4644 u109 109),Z670,Z670⟩,⟨Z1749,Z5270,Z1749,Z1749⟩,⟨Z2598,(R Z5858 u117 117),Z2598,Z2598⟩,⟨Z3727,Z6933,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4805 u76 76) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,Z5471,Z1951,Z1951⟩,⟨(R u63 Z2842 63),Z6216,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3884,(R Z7103 u108 108),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36716 ok36716)
