import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29327 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900814492534374444) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 16107044904) (lf 12013854883) (lf 12013854883)) (node (lf 1044945627757707400) (lf 8855491117547673960538) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974899) (lf 909828291207708714) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 1035944471588290644) (lf 1269899) (lf 1269899)) (node (lf 130303739125925) (lf 9150593961442522431532) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698602707) (lf 127555697967112) (lf 14698602707) (lf 14698602707)) (lf 3375385)) (node (node (lf 14161240211) (lf 8855337958876459368472) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 119859250413626) (lf 12550824083) (lf 12550824083)) (node (lf 14967070927) (lf 6125057705276382412822) (lf 14967070927) (lf 14967070927)) (lf 3375445)) (node (node (lf 156132597514252) (lf 9150539909450900865052) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115288670369) (lf 8634031099575349706824) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117024664621465800) (lf 130852219371546) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3539325))) (node (node (node (lf 1335435) (lf 1080963975187660854) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 1117015860944044072) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465227) (lf 101166076616740) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 122057602613296) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 1117015861950873696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 8855301946572114755638) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 6493929530858903093260) (lf 52232641372183) (lf 52232641372183)) (lf 3227941)) (node (node (lf 47832447000599) (lf 8634085116382599184408) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388647) (lf 9150620990736868098106) (lf 12282388647) (lf 12282388647)) (node (lf 123709958095008) (lf 1071957876451164182) (lf 123709958095008) (lf 123709958095008)) (lf 3408225)) (node (node (lf 1319071) (lf 954857684640038952) (lf 1319071) (lf 1319071)) (node (lf 5704818755) (lf 8855473093253559795784) (lf 5704818755) (lf 5704818755)) (node (lf 1071985919098699946) (lf 936849888300892192) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 963853892201398296))) (node (node (node (lf 11074117765) (lf 13422362631) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 8633913990591875072044) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 13959651408) (lf 14966972615) (lf 14966972615)) (node (lf 1958111) (lf 111063828348996) (lf 1958111) (lf 1958111))) (node (node (lf 1187857) (lf 864774695634141208) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 128655075131446) (lf 26941055115281) (lf 26941055115281)) (node (lf 12765696388194831515674) (lf 93467883945996) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211569)) (node (node (lf 153933305790472) (lf 1116978477548240924) (lf 153933305790472) (lf 153933305790472)) (node (lf 1414197357163462698) (lf 128655746220096) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 23891558468) (lf 1071984264730230806) (lf 23891558468) (lf 23891558468)) (lf 3441003)) (node (node (lf 53330676293657) (lf 900822184887795752) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 126458870415456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194343) (lf 93469494558756) (lf 16175194343) (lf 16175194343)) (lf 900805696441352220))) (node (node (node (lf 79790579942186610048679940) (lf 1117002667811340360) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167022243) (lf 119858310889516) (lf 129205167022243) (lf 129205167022243)) (node (lf 132505178546321) (lf 7674566185375712411656) (lf 132505178546321) (lf 132505178546321)) (node (lf 3178765) (lf 130855440597066) (lf 3178765) (lf 3178765))) (node (node (lf 11879456905) (lf 6863008534118911098904) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 9150566945342316298294) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101304989) (lf 130851279847436) (lf 15101304989) (lf 15101304989)) (lf 3506497)) (node (node (lf 85232590831888008332066826) (lf 8486367050803601473564) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1532087) (lf 9150593972437638709312) (lf 1532087) (lf 1532087)) (node (lf 131407143526567) (lf 93468823470106) (lf 131407143526567) (lf 131407143526567)) (lf 3252619)) (node (node (lf 123708011454617) (lf 1116998268757737512) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120453701) (lf 9150639019429028773972) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192107217) (lf 1044928583178731558) (lf 132507192107217) (lf 132507192107217)) (lf 327687)))) (node (node (node (node (lf 548899) (lf 837769595309211702) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 1080980466318344232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 9150621011627589025888) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 108863060230186) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 981902375571374166) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 102266795671606) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 111059801817096) (lf 14698569875) (lf 14698569875)) (lf 3195163)) (node (node (lf 1286297) (lf 119856968712216) (lf 1286297) (lf 1286297)) (node (lf 1515685) (lf 131953878499386) (lf 1515685) (lf 1515685)) (node (lf 8265145767599913156766) (lf 6272640665065582018582) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490133)) (node (node (lf 10805813389) (lf 8634085118581622439964) (lf 10805813389) (lf 10805813389)) (node (lf 5033730115) (lf 8265105225299742343240) (lf 5033730115) (lf 5033730115)) (node (lf 13355992209000575549482) (lf 1044925284241145888) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 117656804573195))) (node (node (node (lf 1597603) (lf 963872583899070522) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1117024657037197352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 101166479269930) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 127556503666756) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433745) (lf 1117024658043895920) (lf 1433745) (lf 1433745)) (node (lf 1450159) (lf 7896107283534492270646) (lf 1450159) (lf 1450159)) (node (lf 122609976631495) (lf 82472767504396) (lf 122609976631495) (lf 122609976631495)) (lf 3309863)) (node (node (lf 84023517438318590189256710) (lf 9150620972045170425880) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 828762948696850582) (lf 7822320312737077985344) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1859683) (lf 1044942875756363798) (lf 1859683) (lf 1859683)) (lf 3539297)) (node (node (lf 14966579355) (lf 1035922479140667432) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 123159530176596) (lf 117111478853827) (lf 117111478853827)) (node (lf 131957302050988) (lf 107762877497376) (lf 131957302050988) (lf 131957302050988)) (lf 1053925884748972056))) (node (node (node (lf 13221798021) (lf 954873081225707592) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 7822284272944942678060) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 76974940848136) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 130855037943876) (lf 3195139) (lf 3195139))) (node (node (lf 5435957261) (lf 963853888912687128) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446953) (lf 8043735279319965663286) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610245066955) (lf 96766418878476) (lf 122610245066955) (lf 122610245066955)) (lf 3424567)) (node (node (lf 12416393367) (lf 6863008536317934354460) (lf 12416393367) (lf 12416393367)) (node (lf 12550758555) (lf 8043735284817523802176) (lf 12550758555) (lf 12550758555)) (node (lf 1892455) (lf 7305631313796454940698) (lf 1892455) (lf 1892455)) (lf 3342703)) (node (node (lf 87046201075363972785569808) (lf 981886979388424232) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 127007083520195) (lf 131956831289446) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040943847) (lf 1044931881579446308) (lf 16040943847) (lf 16040943847)) (lf 963856091224653852))) (node (node (node (lf 110511187435657) (lf 15033491552) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 7896161321232462676012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080978823360086160) (lf 7231862342004387381256) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3326221) (lf 15571075166) (lf 3326221) (lf 3326221))) (node (node (lf 14027202705) (lf 102264782405656) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564880016) (lf 9150639002936354357302) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332690034775) (lf 84672461881366) (lf 53332690034775) (lf 53332690034775)) (lf 3162439)) (node (node (lf 102814874558611) (lf 109961632350236) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499295) (lf 116561655005256) (lf 1499295) (lf 1499295)) (node (lf 1071984270166999206) (lf 1044931880908357658) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3449251)) (node (node (lf 8265006124671624773784) (lf 981894675969933352) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 114912455614661) (lf 9150566962934502342742) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057856721) (lf 12349390886) (lf 132507057856721) (lf 132507057856721)) (lf 116557292929064)))) (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (node (lf 24741763391493) (lf 1080981565829988392) (lf 24741763391493) (lf 24741763391493)) (node (lf 120410416439491) (lf 9150666050922397696102) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859763) (lf 127555698294832) (lf 1859763) (lf 1859763))) (node (node (lf 95117487743109) (lf 1080981567373705302) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 8633913996089433210934) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 22817710162) (lf 122054918258696) (lf 22817710162) (lf 22817710162)) (lf 3391773)) (node (node (lf 1745053) (lf 131951596797976) (lf 1745053) (lf 1745053)) (node (lf 1396146124410372118) (lf 9150539925943575281722) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 193520556818464) (lf 828755799991205910) (lf 193520556818464) (lf 193520556818464)) (lf 3424599)) (node (node (lf 1302559) (lf 8855491083462813499420) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 8486484168583169130568) (lf 14161584323) (lf 14161584323)) (node (lf 131407546245291) (lf 1044926383752790048) (lf 131407546245291) (lf 131407546245291)) (lf 83572212170776))) (node (node (node (lf 4630585349) (lf 1116994971498381370) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 7822239236948668891180) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 127555160989744) (lf 7449731143) (lf 7449731143)) (node (lf 2039992) (lf 127557308973136) (lf 2039992) (lf 2039992))) (node (node (lf 1695883) (lf 7379400274593406222360) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 8633977046484216512566) (lf 16040452267) (lf 16040452267)) (node (lf 122060220809366) (lf 7674539165976971395084) (lf 122060220809366) (lf 122060220809366)) (lf 3162411)) (node (node (lf 6715326495144419672198) (lf 774704900767809564) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136902151184567) (lf 8486403099391829803072) (lf 136902151184567) (lf 136902151184567)) (node (lf 811043) (lf 111060741341206) (lf 811043) (lf 811043)) (lf 3457381)) (node (node (lf 1318945) (lf 900819985864507432) (lf 1318945) (lf 1318945)) (node (lf 954873085387358340) (lf 136353669906516) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076833839) (lf 111061412429856) (lf 61030076833839) (lf 61030076833839)) (lf 1116976279800709144))) (node (node (node (lf 319495) (lf 981894675969933323) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 109962706092076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396644407632502259728) (lf 1044917586049024008) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3514795) (lf 8781560015069509140550) (lf 3514795) (lf 3514795))) (node (node (lf 3288604689) (lf 1116976278524985368) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 9150539923744552026166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 999920078253867162) (lf 107761535320076) (lf 999920078253867162) (lf 999920078253867162)) (lf 3440955)) (node (node (lf 12416393353) (lf 9150404801462079504412) (lf 12416393353) (lf 12416393353)) (node (lf 12953542815) (lf 8855401031261475225664) (lf 12953542815) (lf 12953542815)) (node (lf 13208400238163494748198) (lf 8781370839695903424538) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3482023)) (node (node (lf 123705863954585) (lf 1116994970222805032) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023044291) (lf 136355548954736) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911023) (lf 111061680865316) (lf 16040911023) (lf 16040911023)) (lf 94567060045864))) (node (node (node (lf 900803497552822404) (lf 15704612970) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055131661) (lf 8265105209906579554348) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 91268592222216) (lf 1728595) (lf 1728595)) (lf 3260687)) (node (node (lf 1237139) (lf 105563317338136) (lf 1237139) (lf 1237139)) (node (lf 1499315) (lf 8633941019886220738618) (lf 1499315) (lf 1499315)) (node (lf 15101321435) (lf 6125039690877872898070) (lf 15101321435) (lf 15101321435)) (lf 3293511)) (node (node (lf 6862900449933387776138) (lf 8265042150715703230492) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 21475369008) (lf 126457259802696) (lf 21475369008) (lf 21475369008)) (node (lf 136905372803303) (lf 7674728324857902694426) (lf 136905372803303) (lf 136905372803303)) (lf 3187075)) (node (node (lf 2617548835) (lf 1080973869248479272) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147913) (lf 9150621006130030886998) (lf 128106595147913) (lf 128106595147913)) (node (lf 1085498367919587536) (lf 111061815083046) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 126452897726504)))) (node (node (node (node (lf 1204359) (lf 981884783385329718) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 1117012562409111592) (lf 11611185285) (lf 11611185285)) (node (lf 1053962173398212746) (lf 10067337238) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8121147479) (lf 108863462883376) (lf 8121147479) (lf 8121147479))) (node (node (lf 774698310208405636) (lf 1117012563684425818) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719403) (lf 105565330604086) (lf 3288719403) (lf 3288719403)) (node (lf 14832804037) (lf 5903633720499123699724) (lf 14832804037) (lf 14832804037)) (lf 3211553)) (node (node (lf 30238247673875) (lf 9150539907251877609496) (lf 30238247673875) (lf 30238247673875)) (node (lf 1396180759362191382) (lf 8634058113476532584506) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 123710025212065) (lf 96767089967126) (lf 123710025212065) (lf 123710025212065)) (lf 3440987)) (node (node (lf 6375596059) (lf 837764092583575592) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 8486511190180933402696) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458690250) (lf 96767761055776) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 900803497418096664))) (node (node (node (lf 1122437) (lf 12885426187) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 7084387488397454164012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040730831) (lf 130854232744046) (lf 16040730831) (lf 16040730831)) (node (lf 1007675) (lf 15973417070) (lf 1007675) (lf 1007675))) (node (node (lf 1433759) (lf 8855139800492854706200) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 117659958689846) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 90169349013516) (lf 1794139) (lf 1794139)) (lf 3391789)) (node (node (lf 7896026205551422750854) (lf 900805692213231644) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622809) (lf 117660629778496) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 8781587010278994346006) (lf 15504007331) (lf 15504007331)) (lf 3408231)) (node (node (lf 35736342732825) (lf 1008906378532012072) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687899719) (lf 136353804124246) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192090855) (lf 130852622024736) (lf 132507192090855) (lf 132507192090855)) (lf 774704907143184412))) (node (node (node (lf 1368199) (lf 1053952273028038728) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 8265042159511796252716) (lf 102815948431523) (lf 102815948431523)) (node (lf 132505178595529) (lf 6051252706886319079432) (lf 132505178595529) (lf 132505178595529)) (node (lf 3211529) (lf 130855172161606) (lf 3211529) (lf 3211529))) (node (node (lf 10805715085) (lf 8264916047727113371672) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607919) (lf 8634040096878999814198) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305051) (lf 8191264172823892541452) (lf 15101305051) (lf 15101305051)) (lf 3375425)) (node (node (lf 50031738724379) (lf 9150422815860589019164) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581239) (lf 9150566950839874437184) (lf 1581239) (lf 1581239)) (node (lf 131407277777095) (lf 1044926383350136858) (lf 131407277777095) (lf 131407277777095)) (lf 3424627)) (node (node (lf 123705863938193) (lf 963875879145439272) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466154191170060422) (lf 8634058127770183745620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 202317723713616) (lf 15570599972) (lf 202317723713616) (lf 202317723713616)) (lf 102263909990440))) (node (node (node (lf 221195) (lf 16643981323) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 8634058105779951190060) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 96766150443016) (lf 14430150867) (lf 14430150867)) (lf 3227927)) (node (node (lf 10403111059) (lf 9150449835259330035736) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 8265042167208377647162) (lf 12550856883) (lf 12550856883)) (node (lf 15101321375) (lf 87970996813846) (lf 15101321375) (lf 15101321375)) (lf 3342667)) (node (node (lf 8043618172539877081226) (lf 9150485866255372320796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926222913568) (lf 7896161336625625464904) (lf 175926222913568) (lf 175926222913568)) (node (lf 1117024664621465800) (lf 8781541976481743814682) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3416479)) (node (node (lf 11476967587) (lf 14630469672) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035209) (lf 8634085152666482901082) (lf 128107132035209) (lf 128107132035209)) (node (lf 1085497268139327664) (lf 15570616358) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 136348770959400))))) (node (node (node (node (node (lf 286725) (lf 963864887317676076) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 16643981352) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747592) (lf 9150639022727563657306) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1007715) (lf 999900283755282474) (lf 1007715) (lf 1007715))) (node (node (lf 1400971) (lf 1053958870097805396) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 9150620983040286703660) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134467) (lf 107761266884616) (lf 14430134467) (lf 14430134467)) (lf 3408153)) (node (node (lf 1253523) (lf 9150485864056349065240) (lf 1253523) (lf 1253523)) (node (lf 12416606373) (lf 123157785346106) (lf 12416606373) (lf 12416606373)) (node (lf 14967070879) (lf 6272631657866327261206) (lf 14967070879) (lf 14967070879)) (lf 3391829)) (node (node (lf 10805813403) (lf 9150548916650155622428) (lf 10805813403) (lf 10805813403)) (node (lf 106115221553312) (lf 8855392028460266979400) (lf 106115221553312) (lf 106115221553312)) (node (lf 136355549880520) (lf 6125057710773940551712) (lf 136355549880520) (lf 136355549880520)) (lf 3383707))) (node (node (node (lf 1597579) (lf 1116992772206690358) (lf 1597579) (lf 1597579)) (node (lf 56628540153895) (lf 1053968763756265512) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 101166210834470) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 15570698288) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 1080990363466727526) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 9150449851752004452406) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 828744804203675660) (lf 65426780905495) (lf 65426780905495)) (lf 3162407)) (node (node (lf 47832446984211) (lf 8855446045267516456984) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388631) (lf 9150639005135377612858) (lf 12282388631) (lf 12282388631)) (node (lf 1013431976714698912) (lf 7305793441184017317910) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440993)) (node (node (lf 14966595743) (lf 963864884028997672) (lf 14966595743) (lf 14966595743)) (node (lf 5704851525) (lf 9150620998433449492552) (lf 5704851525) (lf 5704851525)) (node (lf 16175177963) (lf 12349341728) (lf 16175177963) (lf 16175177963)) (lf 981868290710913048))) (node (node (node (lf 13221601413) (lf 13422878792) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508196) (lf 8855274919476792344620) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714439) (lf 1900667) (lf 16040714439) (lf 16040714439)) (node (lf 1949918) (lf 114362363281476) (lf 1949918) (lf 1949918))) (node (node (lf 1140957193) (lf 900803493189976088) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672361) (lf 131953610063926) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610379350227) (lf 1044928581433901068) (lf 122610379350227) (lf 122610379350227)) (lf 3244337)) (node (node (lf 153933775577096) (lf 7379472334386467536924) (lf 153933775577096) (lf 153933775577096)) (node (lf 1414197357163462682) (lf 131954281152576) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 23891558436) (lf 6051252716781923729434) (lf 23891558436) (lf 23891558436)) (lf 3457387)) (node (node (lf 87045020344130017658339344) (lf 12482723880) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768226848774) (lf 128657893703776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507192058063) (lf 1044928583044513828) (lf 132507192058063) (lf 132507192058063)) (lf 10470088732))) (node (node (node (lf 79791760533807327459983364) (lf 14228185172) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6862972516324592599178) (lf 123156845821996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353681) (lf 87970057289736) (lf 132506252353681) (lf 132506252353681)) (node (lf 3195149) (lf 122059750096976) (lf 3195149) (lf 3195149))) (node (node (lf 14026940553) (lf 100065759117336) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 9150593966940080570422) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803997) (lf 6051225692985136201750) (lf 14832803997) (lf 14832803997)) (lf 3522881)) (node (node (lf 85232590957989897410068490) (lf 8633941003393546321948) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532079) (lf 9150620994035402981440) (lf 1532079) (lf 1532079)) (node (lf 127008828350631) (lf 828759098794573850) (lf 127008828350631) (lf 127008828350631)) (lf 3375481)) (node (node (lf 123708011454609) (lf 13422362664) (lf 123708011454609) (lf 123708011454609)) (node (lf 40136939708425) (lf 9150666041026793046100) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192074449) (lf 828759099599880230) (lf 132507192074449) (lf 132507192074449)) (lf 1105960)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769595577647158) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1117009263874179112) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 9150639026026098540640) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 114360618450986) (lf 811059) (lf 811059))) (node (node (lf 9887580933094851559428) (lf 1008923973335646294) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130303739076749) (lf 7896044233139708969014) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 114358336749576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244315)) (node (node (lf 1253509) (lf 123155503644696) (lf 1253509) (lf 1253509)) (node (lf 12349489316) (lf 136351925076026) (lf 12349489316) (lf 12349489316)) (node (lf 1843297) (lf 91269531746326) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 14832378013) (lf 8855446047466539712540) (lf 14832378013) (lf 14832378013)) (node (lf 5033746499) (lf 8486466154184659615816) (lf 5033746499) (lf 5033746499)) (node (lf 13355992207350703931434) (lf 6494001599448057430048) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 123154362793995))) (node (node (node (lf 7158066364012550996100) (lf 981886982677020730) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 6863008545114027376684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989323) (lf 101166881923120) (lf 6375989323) (lf 6375989323)) (node (lf 3080313) (lf 13289062470) (lf 3080313) (lf 3080313))) (node (node (lf 1695889) (lf 1117024658312331376) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 8043681236124437119030) (lf 16040468655) (lf 16040468655)) (node (lf 118211661586583) (lf 1044917586317459468) (lf 118211661586583) (lf 118211661586583)) (lf 3326247)) (node (node (lf 84023517546408279781031942) (lf 8855491081263790243864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 7896107289032050409536) (lf 12953526455) (lf 12953526455)) (node (lf 843875) (lf 7674737329858134196246) (lf 843875) (lf 843875)) (lf 3375461)) (node (node (lf 1302679) (lf 1053936877918584872) (lf 1302679) (lf 1302679)) (node (lf 116561655931074) (lf 126458065109076) (lf 116561655931074) (lf 116561655931074)) (node (lf 1957999) (lf 1044942876427452448) (lf 1957999) (lf 1957999)) (lf 1053925885017407512))) (node (node (node (lf 1105927) (lf 954873081494143048) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 7896071249239915102252) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192783) (lf 5682272789415183171592) (lf 62128917192783) (lf 62128917192783)) (node (lf 3318163) (lf 7674755370644922777670) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 1008889885857480728) (lf 2214731785) (lf 2214731785)) (node (lf 62125695639569) (lf 8265096208204882935862) (lf 62125695639569) (lf 62125695639569)) (node (lf 122610245066907) (lf 1044931879968833548) (lf 122610245066907) (lf 122610245066907)) (lf 3522871)) (node (node (lf 101715631349911) (lf 7379517370382741323804) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816283967642) (lf 8634031095177303195712) (lf 102816283967642) (lf 102816283967642)) (node (lf 61029808136231) (lf 87971265249306) (lf 61029808136231) (lf 61029808136231)) (lf 3375473)) (node (node (lf 106113677910173) (lf 1008908577555300392) (lf 106113677910173) (lf 106113677910173)) (node (lf 118211393167559) (lf 136354877866086) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943823) (lf 127555698196516) (lf 16040943823) (lf 16040943823)) (lf 981870489734168604))) (node (node (node (lf 684626317392527492) (lf 15436144742) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 8043735273822407524396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069898670224) (lf 90169080578056) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162383) (lf 130856782774366) (lf 3162383) (lf 3162383))) (node (node (lf 7674638256168252833928) (lf 8633913979596758794264) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1080969475564863632) (lf 9150666024534118629430) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332690034767) (lf 1044919786011836438) (lf 53332690034767) (lf 53332690034767)) (lf 3211591)) (node (node (lf 120407060603027) (lf 7822320292945868685340) (lf 120407060603027) (lf 120407060603027)) (node (lf 864793395251757214) (lf 117661166649416) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1044962122311188646) (lf 12349292570) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3473785)) (node (node (lf 8265006124671624773776) (lf 1008916274136809512) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128106595147973) (lf 8634085150467459645526) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057856689) (lf 127555698212902) (lf 132507057856689) (lf 132507057856689)) (lf 117656804573224)))) (node (node (node (node (lf 1335429) (lf 12214951990) (lf 1335429) (lf 1335429)) (node (lf 3020234789) (lf 1117010363385823272) (lf 3020234789) (lf 3020234789)) (node (lf 129207314768067) (lf 9150666053121420951658) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 107763951239216) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 1117010364392734806) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 8855274924974350483510) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 22817710148) (lf 15570370568) (lf 22817710148) (lf 22817710148)) (lf 3440925)) (node (node (lf 1745029) (lf 136349643374616) (lf 1745029) (lf 1745029)) (node (lf 1396180759362289702) (lf 8634040099078023069754) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1585320401457250336) (lf 93468555034646) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490135)) (node (node (lf 2214846491) (lf 9150638988642703196188) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 8634058121173113978952) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962059) (lf 828755800662294560) (lf 131407411962059) (lf 131407411962059)) (lf 819738704125280280))) (node (node (node (lf 2483134469) (lf 900825487650652224) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 7896026213243641315372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 108864000188486) (lf 14027448523) (lf 14027448523)) (node (lf 16712007864) (lf 1071971072872398928) (lf 16712007864) (lf 16712007864))) (node (node (lf 1302663) (lf 85772107743256) (lf 1302663) (lf 1302663)) (node (lf 1433767) (lf 8855337975369133785142) (lf 1433767) (lf 1433767)) (node (lf 118211594469526) (lf 828750301761896460) (lf 118211594469526) (lf 118211594469526)) (lf 3195179)) (node (node (lf 7895918115861830975622) (lf 819740897712603164) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136901614297241) (lf 8633977051981774651456) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181492323) (lf 1044946174291296278) (lf 7181492323) (lf 7181492323)) (lf 3506533)) (node (node (lf 18144022470681) (lf 12214255656) (lf 18144022470681) (lf 18144022470681)) (node (lf 116561454579844) (lf 119861129461846) (lf 116561454579844) (lf 116561454579844)) (node (lf 110620845065368920025317422) (lf 114359947362336) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85770966990876))) (node (node (node (lf 581639) (lf 981894679258415176) (lf 581639) (lf 581639)) (node (lf 96218878664867) (lf 7822320301741961707564) (lf 96218878664867) (lf 96218878664867)) (node (lf 12396716465226540187664) (lf 5903651732698609958920) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3547567) (lf 114362497499206) (lf 3547567) (lf 3547567))) (node (node (lf 5436088337) (lf 7379472332187444281368) (lf 5436088337) (lf 5436088337)) (node (lf 91882494649641645491159056) (lf 8043744286519220420662) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 999920078253801626) (lf 1044942875085275148) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506491)) (node (node (lf 101715631349897) (lf 7379535384781250838556) (lf 101715631349897) (lf 101715631349897)) (node (lf 1581243) (lf 9150548936441364922432) (lf 1581243) (lf 1581243)) (node (lf 131407277777123) (lf 6272631660065350516762) (lf 131407277777123) (lf 131407277777123)) (lf 3539313)) (node (node (lf 106113677893785) (lf 900825483422728232) (lf 106113677893785) (lf 106113677893785)) (node (lf 127008023109831) (lf 8634040113371674230868) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 114360215797796) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 94567328481320))) (node (node (node (lf 900803498022609030) (lf 16107233392) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 8855401020266358947884) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1044926382142177288) (lf 5839167571) (lf 5839167571)) (lf 3293455)) (node (node (lf 1269907) (lf 7822284261949826400280) (lf 1269907) (lf 1269907)) (node (lf 1532083) (lf 8855301948771138011194) (lf 1532083) (lf 1532083)) (node (lf 123710025162959) (lf 828750302432985110) (lf 123710025162959) (lf 123710025162959)) (lf 3342663)) (node (node (lf 8043492070650799079562) (lf 8486403079600620503068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 21475368992) (lf 128656283091016) (lf 21475368992) (lf 21475368992)) (node (lf 132506789404873) (lf 1044942876024799258) (lf 132506789404873) (lf 132506789404873)) (lf 3219847)) (node (node (lf 2885984291) (lf 1117002666804314152) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035269) (lf 9150639020528540401750) (lf 128107132035269) (lf 128107132035269)) (node (lf 1085498367919587504) (lf 114360350015526) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 128651921014824)))) (node (node (node (node (lf 1335431) (lf 1008906381149601846) (lf 1335431) (lf 1335431)) (node (lf 94569074278532) (lf 1035951066443415592) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173196812426) (lf 101165405528090) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147447) (lf 1044943977012838448) (lf 8121147447) (lf 8121147447))) (node (node (lf 774704907479523466) (lf 1035951068658057312) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719399) (lf 7822284278442500816950) (lf 3288719399) (lf 3288719399)) (node (lf 120960574963908) (lf 6051207673089068548108) (lf 120960574963908) (lf 120960574963908)) (lf 3244321)) (node (node (lf 47830433718291) (lf 8486484142194890063896) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107957911) (lf 8855419042361449857082) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025113761) (lf 1044931880639922198) (lf 123710025113761) (lf 123710025113761)) (lf 3473755)) (node (node (lf 6375596055) (lf 864785690750451752) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 8634085142770878251080) (lf 14161633475) (lf 14161633475)) (node (lf 1071986469458690218) (lf 1044931881311010848) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 10201653272))) (node (node (node (lf 11074084997) (lf 963875882433953856) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 7379535393577343860780) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 13154345028) (lf 13893198023) (lf 13893198023)) (node (lf 3113082) (lf 7674737355146901635140) (lf 3113082) (lf 3113082))) (node (node (lf 1695903) (lf 9150287705672744402968) (lf 1695903) (lf 1695903)) (node (lf 62125695688745) (lf 119858981978166) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232909840411) (lf 1044925282898968588) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 1253401) (lf 954848888546983964) (lf 1253401) (lf 1253401)) (node (lf 1116998273120780440) (lf 119859653066816) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15772442819) (lf 122055857782806) (lf 15772442819) (lf 15772442819)) (lf 3457383)) (node (node (lf 53328528777241) (lf 1053942375476805672) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687883331) (lf 128657491050586) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175194347) (lf 828753601907441700) (lf 16175194347) (lf 16175194347)) (lf 819740903148535836))) (node (node (node (lf 1630343) (lf 1053952273296474184) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 8855337969871575646252) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353743) (lf 6125039683181291503624) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227913) (lf 114362765934666) (lf 3227913) (lf 3227913))) (node (node (lf 11879456909) (lf 8633850929201975492632) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 9150548930943806783542) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853205) (lf 114358605185036) (lf 14832853205) (lf 14832853205)) (lf 3408193)) (node (node (lf 50031738740763) (lf 7379562406379015110684) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581231) (lf 8486511185782886891584) (lf 1581231) (lf 1581231)) (node (lf 131407277777063) (lf 6494019610548032061466) (lf 131407277777063) (lf 131407277777063)) (lf 3473779)) (node (node (lf 123708011454621) (lf 981890277923356712) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466157489772093574) (lf 9150566961834990714964) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 202317723713584) (lf 130852890460196) (lf 202317723713584) (lf 202317723713584)) (lf 105562176487464))) (node (node (node (lf 352267) (lf 16644137080) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 8855419034664868462636) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 8191147077034557440008) (lf 14698586323) (lf 14698586323)) (lf 3277079)) (node (node (lf 12013723795) (lf 109961363914776) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 9150485882748046737466) (lf 12282388643) (lf 12282388643)) (node (lf 122610245099727) (lf 8191075027137100775446) (lf 122610245099727) (lf 122610245099727)) (lf 3178833)) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (node (lf 12953526449) (lf 8043735289215570313288) (lf 12953526449) (lf 12953526449)) (node (lf 136355549880550) (lf 111061009776666) (lf 136355549880550) (lf 136355549880550)) (lf 3441021)) (node (node (lf 12013838499) (lf 15033172008) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476249747652) (lf 9150593986731289870426) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1007735) (lf 1044957170481479718) (lf 1007735) (lf 1007735)) (lf 819749699241558060))))) (node (node (node (node (node (lf 548869) (lf 1116987274648551468) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 981901273039798312) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249731208) (lf 9150666044325327929434) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1007699) (lf 107763548586026) (lf 1007699) (lf 1007699))) (node (node (lf 1663115) (lf 1117009264881107028) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 9150638997438796218412) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1044942874816839688) (lf 14430134419) (lf 14430134419)) (lf 3490073)) (node (node (lf 1286291) (lf 116558433779736) (lf 1286291) (lf 1286291)) (node (lf 1515699) (lf 126456320278586) (lf 1515699) (lf 1515699)) (node (lf 14967038159) (lf 6493992586751244533782) (lf 14967038159) (lf 14967038159)) (lf 3424597)) (node (node (lf 10537361549) (lf 9150566931048665137180) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 9150539933640156676168) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 6493992592248802672672) (lf 61030076604459) (lf 61030076604459)) (lf 83571943604235))) (node (node (node (lf 1335443) (lf 1116992772475125814) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 1117019159478976552) (lf 56628540137507) (lf 56628540137507)) (node (lf 6376005711) (lf 882796794684669990) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 130853695766576) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187975) (lf 1117019160485757030) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 109963377180726) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672326) (lf 7305586270103599759372) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211559)) (node (node (lf 47832447049751) (lf 9150593950447406153752) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 9150666026733141884986) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709957996704) (lf 7674728322658879438870) (lf 123709957996704) (lf 123709957996704)) (lf 3490145)) (node (node (lf 10671579287) (lf 981879282806915112) (lf 10671579287) (lf 10671579287)) (node (lf 5704818693) (lf 9150666034429723279432) (lf 5704818693) (lf 5704818693)) (node (lf 15906726061) (lf 999900283084193824) (lf 15906726061) (lf 15906726061)) (lf 1008889888475185176))) (node (node (node (lf 1351813) (lf 13422362635) (lf 1351813) (lf 1351813)) (node (lf 1333088032240467976) (lf 9150422824656682041388) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040845519) (lf 15972917358) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 122058944790596) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 10200875032) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 136351656640566) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610379350219) (lf 828759097855049740) (lf 122610379350219) (lf 122610379350219)) (lf 3359031)) (node (node (lf 10805780631) (lf 8264916049926136627228) (lf 10805780631) (lf 10805780631)) (node (lf 12550824107) (lf 136352327729216) (lf 12550824107) (lf 12550824107)) (node (lf 195719646969892) (lf 6493974574551758274586) (lf 195719646969892) (lf 195719646969892)) (lf 3285391)) (node (node (lf 87046201075363972919820304) (lf 954865381221548072) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 113812943986883) (lf 131956428636256) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175194319) (lf 828759099465662500) (lf 16175194319) (lf 16175194319)) (lf 10470121500))) (node (node (node (lf 79791760605864921497911300) (lf 14362402902) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 128654404042796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080987069898670280) (lf 1044923083607244808) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3244301) (lf 15570960464) (lf 3244301) (lf 3244301))) (node (node (lf 11879587985) (lf 7896026202248525037592) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564880044) (lf 8634112154473037873206) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1008927827197329564) (lf 828747003898052630) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3547567)) (node (node (lf 102815008792731) (lf 8855301932278463594524) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532063) (lf 9150639008433912496192) (lf 1532063) (lf 1532063)) (node (lf 131407143297191) (lf 7674638252865355120666) (lf 131407143297191) (lf 131407143297191)) (lf 3408249)) (node (node (lf 7084274890716363292816) (lf 954873077803057192) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 44535120453641) (lf 8265123247394833252438) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192074417) (lf 96768163708966) (lf 132507192074417) (lf 132507192074417)) (lf 327691)))) (node (node (node (node (lf 1106053) (lf 864791193073483830) (lf 1106053) (lf 1106053)) (node (lf 24741763391523) (lf 1008923970718318632) (lf 24741763391523) (lf 24741763391523)) (node (lf 12175328513094792527882) (lf 9150666047623862812768) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13651140118577370775602) (lf 15570649130) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 9887652990688889487364) (lf 1035945571099918422) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 792728653582860428) (lf 8043618185729653817398) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 8191291192222633558024) (lf 1744981) (lf 1744981)) (lf 3277083)) (node (node (lf 1745049) (lf 126454038577176) (lf 1745049) (lf 1745049)) (node (lf 1499191) (lf 8486457139288823463994) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 1044926383081701398) (lf 53332689952801) (lf 53332689952801)) (lf 3359063)) (node (node (lf 14832345229) (lf 9150593952646429409308) (lf 14832345229) (lf 14832345229)) (node (lf 13356277955) (lf 9150548940839411433544) (lf 13356277955) (lf 13356277955)) (node (lf 131407546245347) (lf 828753601639006240) (lf 131407546245347) (lf 131407546245347)) (lf 128652189450247))) (node (node (node (lf 872488965) (lf 1053944576446644282) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 7084369473998944649260) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 882802292242808880) (lf 7449731147) (lf 7449731147)) (node (lf 2040040) (lf 127556637884486) (lf 2040040) (lf 2040040))) (node (node (lf 1302667) (lf 702645107438092312) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 8265042165009354391606) (lf 11745452199) (lf 11745452199)) (node (lf 122609976533143) (lf 6051225687487578062860) (lf 122609976533143) (lf 122609976533143)) (lf 3457321)) (node (node (lf 118209782161559) (lf 9150638986443679940632) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 8043681241621995257920) (lf 12416639129) (lf 12416639129)) (node (lf 876643) (lf 108861718052886) (lf 876643) (lf 876643)) (lf 3391845)) (node (node (lf 14966579351) (lf 1116987273641295912) (lf 14966579351) (lf 14966579351)) (node (lf 954873085387358340) (lf 128657088397396) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129856929895) (lf 7674737335355692335136) (lf 62129856929895) (lf 62129856929895)) (lf 1080947482513244184))) (node (node (node (lf 73735) (lf 963880280480464968) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 8043645201829859950636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192777) (lf 5903633718300100444168) (lf 62128917192777) (lf 62128917192777)) (node (lf 3449251) (lf 111063962566726) (lf 3449251) (lf 3449251))) (node (node (lf 3288473609) (lf 1053925882802274328) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446929) (lf 8634031089679745056822) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410684874907) (lf 12349177868) (lf 120410684874907) (lf 120410684874907)) (lf 3359035)) (node (node (lf 10805780617) (lf 100066027552796) (lf 10805780617) (lf 10805780617)) (node (lf 12953542839) (lf 8855392024062220468288) (lf 12953542839) (lf 12953542839)) (node (lf 13208400242012121219142) (lf 8191075029336124031002) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408241)) (node (node (lf 123705863954589) (lf 1053944574500093992) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007486189767) (lf 131957099724906) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943791) (lf 107763145932836) (lf 16040943791) (lf 16040943791)) (lf 1080949681536499740))) (node (node (node (lf 7379382255801213173892) (lf 15435874315) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 8855392013067104190508) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906933904) (lf 1044925282630533128) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3211535)) (node (node (lf 1204243) (lf 9150422813661565763608) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 7379562422871689527354) (lf 1466419) (lf 1466419)) (node (lf 53332690034719) (lf 8781343815899115896854) (lf 53332690034719) (lf 53332690034719)) (lf 3227975)) (node (node (lf 120409073885339) (lf 7896107269240841109532) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 119860189937736) (lf 1581121) (lf 1581121)) (node (lf 1071984270166769830) (lf 127555698114586) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3506553)) (node (node (lf 8265006124671624741008) (lf 1035937872303685672) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 128107132035271) (lf 9150593984532266614870) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057660081) (lf 107763280150566) (lf 132507057660081) (lf 132507057660081)) (lf 117657073008680)))) (node (node (node (node (lf 1597573) (lf 954863185621057590) (lf 1597573) (lf 1597573)) (node (lf 10773096719422698307588) (lf 1008926169741606952) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 981897982089117834) (lf 9127813128) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15168323762) (lf 1044942877501194288) (lf 15168323762) (lf 15168323762))) (node (node (lf 6346382602072256233604) (lf 1117010364661170262) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 9150422830154240180278) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832804051) (lf 130851011411976) (lf 14832804051) (lf 14832804051)) (lf 3490077)) (node (node (lf 954848893111255172) (lf 8043735262827291246616) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1396180759362289686) (lf 9150548933142830039098) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 193520556703776) (lf 1044928582104989718) (lf 193520556703776) (lf 193520556703776)) (lf 3359067)) (node (node (lf 2214846487) (lf 9150666010240467468316) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 8855419050058031251528) (lf 13624729795) (lf 13624729795)) (node (lf 131407411962027) (lf 93469226123296) (lf 131407411962027) (lf 131407411962027)) (lf 837753102634795032))) (node (node (node (lf 4630618117) (lf 12885426183) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 8264961094718503436332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448519) (lf 1507451) (lf 14027448519) (lf 14027448519)) (node (lf 1007723) (lf 14899675230) (lf 1007723) (lf 1007723))) (node (node (lf 1433735) (lf 8486204919017992585240) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 9150485880549023481910) (lf 16040452263) (lf 16040452263)) (node (lf 122060220711062) (lf 7674566187574735667212) (lf 122060220711062) (lf 122060220711062)) (lf 3260715)) (node (node (lf 7896026202252887867526) (lf 837755296490520604) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526425) (lf 9150485886046581620800) (lf 12953526425) (lf 12953526425)) (node (lf 15772475619) (lf 114359276273686) (lf 15772475619) (lf 15772475619)) (lf 3539301)) (node (node (lf 53328528793625) (lf 954863182198259752) (lf 53328528793625) (lf 53328528793625)) (node (lf 116561655931012) (lf 128657222615126) (lf 116561655931012) (lf 116561655931012)) (node (lf 13503521126143398363182) (lf 122056528871456) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 85771235426332))) (node (node (node (lf 1122439) (lf 1008916276754251848) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 7896107278036934131756) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553901350691461298454544) (lf 6051225685288554807304) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3383707) (lf 122059079008326) (lf 3383707) (lf 3383707))) (node (node (lf 5436219409) (lf 94568200896536) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 8265105215404137693238) (lf 106114751783085) (lf 106114751783085)) (node (lf 990912328639266970) (lf 7674737324360576057356) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522875)) (node (node (lf 828750302635278472) (lf 8043618171436002656284) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953510063) (lf 8265123235300205346880) (lf 12953510063) (lf 12953510063)) (node (lf 128108608643271) (lf 90170288537626) (lf 128108608643271) (lf 128108608643271)) (lf 3359091)) (node (node (lf 123705863938201) (lf 12885426216) (lf 123705863938201) (lf 123705863938201)) (node (lf 7896134315035445444742) (lf 8855401042256591503444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974385) (lf 1044949473765752868) (lf 1974385) (lf 1974385)) (lf 100064618266664))) (node (node (node (lf 1138699) (lf 16643981319) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 9150548925446248644652) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 93467615510536) (lf 6107603027) (lf 6107603027)) (lf 3326223)) (node (node (lf 1466515) (lf 8633941001194523066392) (lf 1466515) (lf 1466515)) (node (lf 1466531) (lf 9150449853951027707962) (lf 1466531) (lf 1466531)) (node (lf 15101321431) (lf 7305631311597431685142) (lf 15101321431) (lf 15101321431)) (lf 3195211)) (node (node (lf 8043618172539944263818) (lf 8633977032190565351452) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926222913568) (lf 131954818023496) (lf 175926222913568) (lf 175926222913568)) (node (lf 136904835915977) (lf 7453376403172240179226) (lf 136904835915977) (lf 136904835915977)) (lf 3375485)) (node (node (lf 2886000675) (lf 14227767336) (lf 2886000675) (lf 2886000675)) (node (lf 114912455598217) (lf 9150666042126304673878) (lf 114912455598217) (lf 114912455598217)) (node (lf 1085498367919390896) (lf 1044949473899970598) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 131950455947304)))) (node (node (node (node (lf 1597575) (lf 1035927978913873974) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1053965465221333032) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 747685507328426016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798679) (lf 111062486171696) (lf 7986798679) (lf 7986798679))) (node (node (lf 774704907278172292) (lf 1053965467167572064) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449485359) (lf 8265006136212335362102) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 6124994649384040972300) (lf 1761367) (lf 1761367)) (lf 3277089)) (node (node (lf 30238650343447) (lf 8634058094784834912280) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639143) (lf 9150566947541339553850) (lf 12416639143) (lf 12416639143)) (node (lf 123709890896033) (lf 12349259798) (lf 123709890896033) (lf 123709890896033)) (lf 3490139)) (node (node (lf 10805829787) (lf 900814488306286632) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 9150593976835685220424) (lf 15235375299) (lf 15235375299)) (node (lf 1071986469458493610) (lf 882806692772347936) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 10201686040))) (node (node (node (lf 13221568645) (lf 1035933476472012864) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 8043618180232095678508) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 13288562758) (lf 14966972619) (lf 14966972619)) (node (lf 1941725) (lf 108864805060676) (lf 1941725) (lf 1941725))) (node (node (lf 1695919) (lf 774702701744554008) (lf 1695919) (lf 1695919)) (node (lf 62126769446959) (lf 123157516910646) (lf 62126769446959) (lf 62126769446959)) (node (lf 12765696389844703002698) (lf 91268860657676) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522861)) (node (node (lf 18143619768329) (lf 1008892084880736284) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 123158187999296) (lf 1531963) (lf 1531963)) (node (lf 15772442787) (lf 15570485270) (lf 15772442787) (lf 15772442787)) (lf 3359083)) (node (node (lf 53330676293661) (lf 1116992771199516712) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687948871) (lf 131956025983066) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192090831) (lf 91270471270436) (lf 132507192090831) (lf 132507192090831)) (lf 819740903416971292))) (node (node (node (lf 1122313) (lf 1080973870792310856) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 116559775957036) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353737) (lf 6493974564656153624584) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260681) (lf 8191291228506517274698) (lf 3260681) (lf 3260681))) (node (node (lf 14026940557) (lf 8855211858086892765208) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607917) (lf 8634058111277509328950) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853149) (lf 122055186694156) (lf 14832853149) (lf 14832853149)) (lf 3440961)) (node (node (lf 50031738707987) (lf 105563585773596) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581215) (lf 8634085138372831739968) (lf 1581215) (lf 1581215)) (node (lf 128108608413863) (lf 828755800259641370) (lf 128108608413863) (lf 128108608413863)) (lf 3506547)) (node (node (lf 106113677861009) (lf 1008911876090232872) (lf 106113677861009) (lf 106113677861009)) (node (lf 8486466157489704943750) (lf 9150593983432754987092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 202317723467824) (lf 1044957170347261988) (lf 202317723467824) (lf 202317723467824)) (lf 105562444922920))) (node (node (node (lf 614411) (lf 963886877818667092) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 9150566939844758159404) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 1044931879700398088) (lf 14295916739) (lf 14295916739)) (lf 3293463)) (node (node (lf 14161207443) (lf 8043681219631762702360) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 116560715481146) (lf 12282388627) (lf 12282388627)) (node (lf 14967070935) (lf 1044923084546768918) (lf 14967070935) (lf 14967070935)) (lf 3211601)) (node (node (lf 18143888236557) (lf 128653330300956) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526433) (lf 8265096218100487585864) (lf 12953526433) (lf 12953526433)) (node (lf 131957033582792) (lf 114359544709146) (lf 131957033582792) (lf 131957033582792)) (lf 3473789)) (node (node (lf 15235063971) (lf 15435874344) (lf 15235063971) (lf 15235063971)) (node (lf 936859236700815496) (lf 8855473103149164445786) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974947) (lf 96768432144426) (lf 974947) (lf 974947)) (lf 819749699509993516))))) (node (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 1053958868151468072) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 8855473106447699329120) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 7674737340853250474026) (lf 1007667) (lf 1007667))) (node (node (lf 1155085) (lf 1117009265149542484) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 9150666019036560490540) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 108860778528776) (lf 14698569923) (lf 14698569923)) (lf 3522841)) (node (node (lf 1745043) (lf 117657945423896) (lf 1745043) (lf 1745043)) (node (lf 1466533) (lf 128655343566906) (lf 1466533) (lf 1466533)) (node (lf 14967038111) (lf 90170020102166) (lf 14967038111) (lf 14967038111)) (lf 3473749)) (node (node (lf 14832345243) (lf 8486511165991677591580) (lf 14832345243) (lf 14832345243)) (node (lf 4765294659) (lf 8043744296414825070664) (lf 4765294659) (lf 4765294659)) (node (lf 13355992209000575549514) (lf 90170691190816) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 9060024331))) (node (node (node (lf 1597587) (lf 900822189115768890) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1117021358502264872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 11141079078) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 13154844740) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302673) (lf 1117021359777448042) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 7822320307239519846454) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672278) (lf 7674521151578461880332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227943)) (node (node (lf 84022336846697872777953286) (lf 8634112137980363456536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282290327) (lf 109964048269376) (lf 12282290327) (lf 12282290327)) (node (lf 123709823778976) (lf 107762206408726) (lf 123709823778976) (lf 123709823778976)) (lf 3514795)) (node (node (lf 1302683) (lf 1008900880973791272) (lf 1302683) (lf 1302683)) (node (lf 11953868501719538221060) (lf 117661971955796) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175177901) (lf 127555698163744) (lf 16175177901) (lf 16175177901)) (lf 1035911486239457304))) (node (node (node (lf 1613957) (lf 13422911560) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 5903588682303826657288) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3187075) (lf 15570862148) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 954846689523728408) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 7896161326730020814902) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610379350171) (lf 7305703363693911605260) (lf 122610379350171) (lf 122610379350171)) (lf 3408183)) (node (node (lf 10268893321) (lf 9150359765465805717532) (lf 10268893321) (lf 10268893321)) (node (lf 12550824091) (lf 7896161332227578953792) (lf 12550824091) (lf 12550824091)) (node (lf 23891312676) (lf 828750302701420570) (lf 23891312676) (lf 23891312676)) (lf 3309935)) (node (node (lf 87046201075363972919787536) (lf 963872580610506792) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 118210990497987) (lf 136354475212896) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175194287) (lf 96768029491236) (lf 16175194287) (lf 16175194287)) (lf 954848891969896476))) (node (node (node (lf 110511187370117) (lf 14630838362) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633913991695816810634) (lf 136350985551916) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1008921229322158224) (lf 828752500516749320) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260685) (lf 130855843250256) (lf 3260685) (lf 3260685))) (node (node (lf 14027071633) (lf 9150404799263056248856) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026328720) (lf 9150620988537844842550) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1826911) (lf 7674539171474529533974) (lf 1826911) (lf 1826911)) (lf 3342661)) (node (node (lf 120407194837147) (lf 9150449837458353291292) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499311) (lf 9150666030031676768320) (lf 1499311) (lf 1499311)) (node (lf 1071984270166999238) (lf 96767358402586) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3424633)) (node (node (lf 8264866511433774596240) (lf 963880277192015912) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535120437257) (lf 8486484176279750525014) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507191877809) (lf 1044931881713664038) (lf 132507191877809) (lf 132507191877809)) (lf 1138728)))) (node (node (node (node (lf 1138821) (lf 900819990092513334) (lf 1138821) (lf 1138821)) (node (lf 2751766563) (lf 1053959967663112232) (lf 2751766563) (lf 2751766563)) (node (lf 99740291233317385788735498) (lf 9150639029324633423974) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 12349472816) (lf 1859795) (lf 1859795))) (node (node (lf 9887652997286160605194) (lf 1053959969609433174) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1062946280693907620) (lf 8264979114614571089974) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 186922681647172) (lf 1044949471886704648) (lf 186922681647172) (lf 186922681647172)) (lf 3375389)) (node (node (lf 1286277) (lf 128653061865496) (lf 1286277) (lf 1286277)) (node (lf 30239992635415) (lf 8634031091878768312378) (lf 30239992635415) (lf 30239992635415)) (node (lf 193520556818512) (lf 6494019608349008805910) (lf 193520556818512) (lf 193520556818512)) (lf 3408215)) (node (node (lf 990879889489084556) (lf 9150620974244193681436) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624713411) (lf 8265123239698251857992) (lf 13624713411) (lf 13624713411)) (node (lf 131407546245323) (lf 91270202834976) (lf 131407546245323) (lf 131407546245323)) (lf 83571943735320))) (node (node (node (lf 2483101701) (lf 1053944576715079738) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 7379517379178834346028) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 11812167728) (lf 6375989319) (lf 6375989319)) (node (lf 16712007864) (lf 13960151120) (lf 16712007864) (lf 16712007864))) (node (node (lf 1433739) (lf 6346382606463792283672) (lf 1433739) (lf 1433739)) (node (lf 1433771) (lf 8486403093894271664182) (lf 1433771) (lf 1433771)) (node (lf 122060220809414) (lf 7453178237092054122508) (lf 122060220809414) (lf 122060220809414)) (lf 3522857)) (node (node (lf 118209782145171) (lf 9150666008041444212760) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 8265042170506912530496) (lf 16711622839) (lf 16711622839)) (node (lf 811075) (lf 1044943975268007958) (lf 811075) (lf 811075)) (lf 3424613)) (node (node (lf 1826975) (lf 864791188308672552) (lf 1826975) (lf 1826975)) (node (lf 109964384813188) (lf 131955623329876) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129856929839) (lf 108862389141536) (lf 62129856929839) (lf 62129856929839)) (lf 1116976279532273688))) (node (node (node (lf 188423) (lf 981894675969933319) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 9150449846254446313516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192721) (lf 82472499068936) (lf 62128917192721) (lf 62128917192721)) (node (lf 3482023) (lf 8191264204709729747014) (lf 3482023) (lf 3482023))) (node (node (lf 5435957257) (lf 1080947480969150488) (lf 5435957257) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 8855392018564662329398) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 999920078253867210) (lf 127555697999884) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391803)) (node (node (lf 12416458905) (lf 7896026204447548293148) (lf 12416458905) (lf 12416458905)) (node (lf 12953542831) (lf 9150539929242110165056) (lf 12953542831) (lf 12953542831)) (node (lf 13208400242012121219110) (lf 1044923084815204378) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457393)) (node (node (lf 106113677910169) (lf 1080966172666970152) (lf 106113677910169) (lf 106113677910169)) (node (lf 127008023060679) (lf 136355146301546) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911055) (lf 108862657576996) (lf 16040911055) (lf 16040911055)) (lf 1116978478823964700))) (node (node (node (lf 900799099506311300) (lf 15436177510) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 9150539918246993887276) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898621072) (lf 828753600028393480) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3244303)) (node (node (lf 1812127763) (lf 7379562404179991855128) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 8043645209526441345082) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195735) (lf 6051252714582900473878) (lf 123710025195735) (lf 123710025195735)) (lf 3260743)) (node (node (lf 120409073868947) (lf 8043681221830785957916) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926222913568) (lf 123158724870216) (lf 175926222913568) (lf 175926222913568)) (node (lf 1071983720075411622) (lf 7305793443383040573466) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539321)) (node (node (lf 8265006124671490523280) (lf 1053952271081603112) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 114912455614601) (lf 8634112172065223917654) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789224625) (lf 108862791794726) (lf 132506789224625) (lf 132506789224625)) (lf 123154362794024)))) (node (node (node (node (lf 1138823) (lf 963870384875814966) (lf 1138823) (lf 1138823)) (node (lf 11611185315) (lf 1053962166686400552) (lf 11611185315) (lf 11611185315)) (node (lf 1053955576127045770) (lf 101165137092630) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147495) (lf 7674737344151785357360) (lf 8121147495) (lf 8121147495))) (node (node (lf 702640716170477700) (lf 1117012563415990362) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 7379562420672666271798) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 1044957168468213768) (lf 14295916741) (lf 14295916741)) (lf 3522845)) (node (node (lf 1237015) (lf 8634031073187070640152) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 8265123232001670463546) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025212113) (lf 7674638250666331865110) (lf 123710025212113) (lf 123710025212113)) (lf 3391835)) (node (node (lf 2080595991) (lf 819749693805658152) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 9150566955237920948296) (lf 14161600707) (lf 14161600707)) (node (lf 129207851638955) (lf 7305703374689027883040) (lf 129207851638955) (lf 129207851638955)) (lf 864774700399067160))) (node (node (node (lf 9463472261) (lf 12886007872) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 9150404810258172526636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966989007) (lf 15570763899) (lf 14966989007) (lf 14966989007)) (node (lf 1007707) (lf 1900728) (lf 1007707) (lf 1007707))) (node (node (lf 1695879) (lf 8633778871607937433624) (lf 1695879) (lf 1695879)) (node (lf 1958063) (lf 116560447045686) (lf 1958063) (lf 1958063)) (node (lf 999917328870719638) (lf 87970325725196) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326251)) (node (node (lf 7896026205551489900678) (lf 864776894657396764) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711688377) (lf 116561118134336) (lf 16711688377) (lf 16711688377)) (node (lf 15504007363) (lf 1044949472826228758) (lf 15504007363) (lf 15504007363)) (lf 3359079)) (node (node (lf 18143888220177) (lf 963870381587218472) (lf 18143888220177) (lf 18143888220177)) (node (lf 1630279) (lf 131955757547606) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 15570567200) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 774704906874748956))) (node (node (node (lf 1237127) (lf 1035937874518523976) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 8043681230626878980140) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085573321) (lf 84671522357256) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178761) (lf 15570878534) (lf 3178761) (lf 3178761))) (node (node (lf 9731940489) (lf 7822194189957278826520) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 8486466144289054965814) (lf 132503030849709) (lf 132503030849709)) (node (lf 999919527894007962) (lf 108861046964236) (lf 999919527894007962) (lf 999919527894007962)) (lf 3350935)) (node (node (lf 1269787) (lf 8264979100320919928860) (lf 1269787) (lf 1269787)) (node (lf 12953510047) (lf 8634058116775067467840) (lf 12953510047) (lf 12953510047)) (node (lf 128108608643239) (lf 91269800181786) (lf 128108608643239) (lf 128108608643239)) (lf 3391859)) (node (node (lf 106113677893777) (lf 954868679756480552) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486430125394151096454) (lf 9150548947436481200212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856716849) (lf 122056797306916) (lf 62129856716849) (lf 62129856716849)) (lf 100064886702120))) (node (node (node (lf 106507) (lf 16644104312) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 8265123224305089069100) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107619411) (lf 828759097586614280) (lf 6107619411) (lf 6107619411)) (lf 3162391)) (node (node (lf 1728659) (lf 8855301930079440338968) (lf 1728659) (lf 1728659)) (node (lf 1466515) (lf 109963645616186) (lf 1466515) (lf 1466515)) (node (lf 15101321423) (lf 7674566193072293806102) (lf 15101321423) (lf 15101321423)) (lf 3244363)) (node (node (lf 8043618171440365453450) (lf 8855337961075482624028) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926222913568) (lf 136352864600136) (lf 175926222913568) (lf 175926222913568)) (node (lf 136905372803273) (lf 108861986488346) (lf 136905372803273) (lf 136905372803273)) (lf 3391869)) (node (node (lf 11208532131) (lf 14362001448) (lf 11208532131) (lf 11208532131)) (node (lf 128106595131529) (lf 8486511200076538052698) (lf 128106595131529) (lf 128106595131529)) (node (lf 1085498367650955440) (lf 122056931524646) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 136348502523944)))) (node (node (node (node (lf 1204363) (lf 1053942377423388726) (lf 1204363) (lf 1204363)) (node (lf 30239321546787) (lf 1080987063388209192) (lf 30239321546787) (lf 30239321546787)) (node (lf 1695823) (lf 10738425888) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 114361021104176) (lf 7986798647) (lf 7986798647))) (node (node (lf 385055) (lf 1080987064931844192) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 8486367065097252634678) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 6272568601973985820684) (lf 47834326425623) (lf 47834326425623)) (lf 3195173)) (node (node (lf 47830836387863) (lf 8486511163792654336024) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639127) (lf 9150593969139103825978) (lf 12416639127) (lf 12416639127)) (node (lf 123709958095056) (lf 127555698081814) (lf 123709958095056) (lf 123709958095056)) (lf 3318163)) (node (node (lf 10805829783) (lf 11543085096) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 8634112164368642523208) (lf 1613893) (lf 1613893)) (node (lf 1062978719843958954) (lf 891813892027105312) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 954846692946640920))) (node (node (node (lf 1155205) (lf 1116998270033264704) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 8264979109117012951084) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 13556998218) (lf 16040714443) (lf 16040714443)) (node (lf 1933532) (lf 1044943978355015748) (lf 1933532) (lf 1933532))) (node (node (lf 7600842271574581133446) (lf 837753097467265048) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 126456051843126) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765696389844703002650) (lf 7453250294686092181516) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178801)) (node (node (lf 153933775577110) (lf 1053928081825529884) (lf 153933775577110) (lf 153933775577110)) (node (lf 32439015923739) (lf 126456722931776) (lf 32439015923739) (lf 32439015923739)) (node (lf 1053968771877191842) (lf 130851950936086) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3391851)) (node (node (lf 53328528744465) (lf 864793387331960872) (lf 53328528744465) (lf 53328528744465)) (node (lf 98530627489893313900199942) (lf 136354072559706) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192090799) (lf 1044926384021225508) (lf 132507192090799) (lf 132507192090799)) (lf 837755301926486044))) (node (node (node (lf 40134926082057) (lf 1080973869248479243) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361715875) (lf 117659287601196) (lf 129204361715875) (lf 129204361715875)) (node (lf 123709085524113) (lf 828750301493461000) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293449) (lf 122059347443786) (lf 3293449) (lf 3293449))) (node (node (lf 10805715081) (lf 9150359763266782461976) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 8855419040162426601526) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101305045) (lf 15570403340) (lf 15101305045) (lf 15101305045)) (lf 3473729)) (node (node (lf 85231410240267290920763402) (lf 7896071240443822080028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550856863) (lf 8855446067257749012544) (lf 12550856863) (lf 12550856863)) (node (lf 131407143526599) (lf 7305676349792728727578) (lf 131407143526599) (lf 131407143526599)) (lf 3539315)) (node (node (lf 123705863905425) (lf 1035933474257109032) (lf 123705863905425) (lf 123705863905425)) (node (lf 1646665) (lf 9150621005030519259220) (lf 1646665) (lf 1646665)) (node (lf 132507192107241) (lf 93469628776486) (lf 132507192107241) (lf 132507192107241)) (lf 109960223064104))) (node (node (node (lf 1155211) (lf 1008922873824018516) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 8486511174787770613804) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 12349145096) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 12013756563) (lf 8265042148516679974936) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 117660227125306) (lf 12550824099) (lf 12550824099)) (node (lf 122610245099679) (lf 8781370837496880168982) (lf 122610245099679) (lf 122610245099679)) (lf 3244369)) (node (node (lf 156132798865434) (lf 136349911810076) (lf 156132798865434) (lf 156132798865434)) (node (lf 12953460897) (lf 8486457146985404858440) (lf 12953460897) (lf 12953460897)) (node (lf 136355080093896) (lf 15570518042) (lf 136355080093896) (lf 136355080093896)) (lf 3506557)) (node (node (lf 11476983971) (lf 15704342568) (lf 11476983971) (lf 11476983971)) (node (lf 8560226109437932765320) (lf 9150621008329054142554) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 974931) (lf 1044931881982099498) (lf 974931) (lf 974931)) (lf 837764098019508268))))))
set_option maxRecDepth 524288 in
private def p29327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c7464ea181ce3a8220ac0850829027603f809c813301fc04c423180b208c220bc085082d106e042841a846b016411a423380b208ca11bc059046d09ae041826a84c7020c131426581060992133c08304cd3a160418e8484d3020c1344591810616421ebc05b07ad04c602b8130826f015c09b413980ae04e2036c05500d901ce02a8072812f01fc04b409580fe025204dc07f013504d602b81348267015c099406f80aa01ba73bc0811ced05ce040817282e302040b84177810205da1ecc05b07b10f6e02d83da87ab016c1ea4f5382923d4a756c3951d593a7601d8e9c9d47038c751423980b208e27b8c2b71e7d3c6e02b819f029604c20e1c1c300c11a360cf8057028a3c6a1eec53b0055058e03c816284a3016c1ee416382c61a3412846b58b4a0a42346c6b50d191be636b86f89d8f00ec7634f6f80ee031c13a803301113db601383b29ed707dc10d4f69879e12ca743c0831d0d3d9e02a803b00dd3d96220856e9ec715cc0374f6188e61bc27afc0e9086e02fa5d9c4a11765191e323808c9ebb175c2294f5b8dd2195a3a9c7530dca1b8c1bc4f598dd61bd63b986f48833021420c4f2f85be02fa050c0a11e5e04a220ec08508393d5e05582e89e6f00b40464f15809a0f941e046fb8df6114a33ac6750141115628684548cd719ac05047579e2a08a235fc6bf05a51aa63bc87570c1919f62f782e88cef013411e802f00c1197e32d86c2800f04f4065823f0536013432f871f0d52089c00380030ced197e026865f0cfa3cda78fc00b01423c7c3244f558bca3a6a7a9c0f11e751bce36b86f29d33179417446478c8e0282336c66d0141115605084551d3219aa7a8cf4706f1070e78b81c29e5707dc7954f4f8cb619927a6c47709d212fa365c0590d95093603d824c9e971ab43b54f49857e0de2367c7790d9d1ad63a286b49e8f1d9c36e4f45854e08c2313c6271e8718ec3b287790eed1ab63a886ac80d7029c059806a9e8311d478346518ca21c22365c2a70d951c5e3bc87168db30b241b846cd8d9a1e0c36c47678ed21d9a339c67301411c0e3bc87028cab0dc432a86cc9e1f03647874f3f887202fa79dc05703560c7c09846b18ee21ac2353c7610d4d3c5e34d865b8ec2196a75ec7830d993a2601c8ebc8cc71dcc33146f18c1a18ec74487548d67183478b872a8d4b01ec02881f51e76093c35286a38ee61aca325c19302fa028404586478cd61dc433042d1818e09d416840058d461aa4323864b0cae1bc400280648cdf02841e0866f0ddb1d843764f3d8d521c7c3784f3b83ea08a279cc0ef0ce13cde0308001024d3a8e01d8ea29e6b02241678f338cc61dcc360406b807201aa798c085086602fa338c671014119e63b086789e5f19e43b0866e8ce319c433d8126800b00141e04f0f80fe06247874f2d809e00bc065813d1e2301840508f110cad3cae1598059063a08c2794c7450d193c9e18e830a9e333c643514f25832e049a791c7710d453c8602a806a8d131dcc34446e98ee21ba278fc7730cd905d604081749e3b029c1714f1b81e204c233bc12700c219dc78cc7710cad3c5e3c187549e27020c789473f8ef21cfa78ac6a90142192c3394f13855e099a788c7710cd53c3e01f80948e9f016415986cb83ee08c2038c05500e1193e327874e87eb00f41fa4179810205e2329c6530d953c3610082030c293c2e09082231a153c262ba862c9e0f1244314c7090c521946328876c9e0b06ec28846d98db20dca781c12d06513c0630b86249dff05640bf464d8ece193436e83709dfb0cbc3184efb8e4a194437083729df33ac401546558caa1b6277bc1f90082086a77ac6d90d8b1e0c3624ef382420c52778c22306251d663ac860c9ddf1a4c382c7690e093bb607383828d0b19443424eeb80be313a38ac7830e293ba62b8862c9dcf15dc3164ee5897e3b8e30687190ed21d62770c7010e1b1e0c3864edf9dba185216cc2e105b202fa76ec025004e14fa76dc2070562099276cc6210242129a76bc2af04c53b563128ed38a1e11be3b387690e45119623280ab08dd3b46239848e9d9f004401383ac9d9b334413a8e1283f707ec0fc834a9d970d2c764c08303f20abc1324ec780aa03840354e95872a3a5235fc6a30ee21afa762c0a7015612cc2844ec3888206b425685089d8302ac05d81e69d7f12cc7534ebd80aa037c0a6806c8cf71d1433d4ebb87ae3ae62aa86149d6f0bcc1854eb5816202dc0154eb38c761cbc3b4877a9d6307ec757c1fd0c293ab602d843b07a93aae07b848a9d53183c2584ea7834614220a9c0df00aa054c0354ea581e204520f7c0a5016607aa0f4c1ef014e07a2751c05507f201ba750c51b1d3f10dc2364e9d80aa03840374e9b81ca0e041744e998ee21bea74bc103042e00aa74ac08508761052749c51d0c7d3a4628b863e9d1f068c0f385190c7d0fa621a805b07d20e341eb43f580aa038c1fa806e9d1b10d41f783d49d1718ec1b887770ef21b6a744c7830ee916462c88e878562099a742c1ff04c53a0e31385431d031d94396c7790e591aee13b863b0d761d443be4e7f8b9e159a73ec45708be02fa73dc6190c5139e619986309cef04040b94e758c1e15ac2b382b5046139ce30d862888ff11f423f802a9ce30b142ee4e6f8c720bbc1a0423983fe0ab411c42438446090a736c44d178d) (ReplayFast.packedGroup 6 0x7dc11950999eb2103a84bc0e908d53f061c68fc0a12b031c0688c46a127069c1a48170a123068405f508f9c4e0f9c717508d88860f6a845c2a504f242260fc8262a10f009c82f847f02293df606f8f7ca10b14b474150838a8e42067408624a0ff0f1c015507380ae41ca83ec481204d41ee83480bf01020d2a83cc3a310853f1e7e3833a9e873d0c7395077858a3a2a838c5db20df193c3b54fc7a0de0bcc838906f034207b40f284e10c620d2c04081691e363f1a83ac4150b413f1e1b184f50c86147c25a84391f8d41c60d081ed03ca138404184f50c86147c7b8907120e7016c25a5071834207b483484f5096a0c66221864286230c443008318a0df06841b5877d015207b2836c58508193ca679486670115057e0cb80ef02bd41ae392877aa0d3020c15780bea0cf0acc118506581fe0d1c27e8178a0c713d4258400b80161962050c04f01414186024802a849b07cc139824ca0bf14dc30a505d817a02ac119801300dd416e22083daa0b3069c1a482af06d50bae14480db01310b9617580a905c9415e1c18fa50a4d415639890538a56150a828c4730921413e39b872aa09b1384290504b89be18fa824c4df0935411e24084d0a08b03cc0b8504388f6126a820c5a30c7d40fe3938740876b039c0f643ab875600541da503d8ebe193c2ee503b81ba026281cc7090ef540de19c8630a06b0cd431850338e061cb42a08609091d40c622e8526a05f09741a5502d8e0a1b42815c4dd204d40a634a877aa04f05b4268502588de1892811c7050921408639087230e06407e3b384910bfe189280ec39f0a81406e23d84cea03316ac321501789b218fa797c2d71e5d40562e385c5017e40442318522a027171c05f4f479e8e0dca808c1d9039a02fa807c2b70ba51a3e75e868ea01b09742cd500b8c7617ec312500985ba17d2803c1f904c940167a6871920071d9c3125001886e118c05f4fff887e174a7fec47509813fee03e842d0cd53fe603f80d9017d1d562a7873b0ea93fde02180969feb198c3754f5b87823d6c0324ff38a6a16627edc0c71fb53fc606380350c8d3fbe01883e307823d6c0314fed9c323fae1f18e129fd30aa41bd867c9fcf00dc04b4fe58556179c21c85d29fc7069407c81709fc3132c73b4fdf829204c27eec0c91fb700d4046417582e205d408084ce9e2b198c3518f149cbb0c141c943dd8a7a0f72727ce4f084a10bc7254e4f9cba108c7274fd98abe18527ebc5e705d13f5629f86149fa7138c31f4fd189ea147a18dc31b1f9f0e641cb86149f9b10d41eb4fcb8e5e1c6425e4fc98b8a190a7e3c05b017d3f16178830a8cfb03a433e4fc3888209427e0c3eb07ad3efe02b81ab017d3ef628d81ec9f7706b40984fb99dea0dc27dbc5cb0c853ed60708f829f67168c7d8c5bb0b393e0e01c8f828bdb17b431f4faf817a119a7d6c0e508ce11a42f68e929f5706bc1b54fa98b4e0a4a7d3c351017d3e9615481af1ebd3e8e08a80f506153e8629a859e9f3f0e1c1df4f9d8b7a02fa7cdc0f102713dc60d580571ee13e661c983b0838700b40be81c29f2f0c8c30a4f958b46167a350c6a10cc93e4e21a83d49f2310d42334f8f8bd218fa145c28b0c7d3e3606e818d012d3e2e1a18ebd0ee93e2601483ae9f0f3ac410d46fb8cd61bea7c2c6d50c193e0e0a88f209f030e341284f7f85e60d2a7bec03b1e413dee1b58f79856e190a3bfc31f0efd3dde1c383c09ec710d41284f3d83563cde07881309e6b1b8c31d4f2d88ba17e2389c7130eb53c560448003049d3aee1c683ae9d2f194c306478381ce079a3c0c63b0dc60dca1c9c393072218523bfcf3b026e03ec1a5877d86d60adc3bcc4f50c851a863508214829b037c0a680391e411dde14d823b0ed3031c01982750ed11dce07384668ee33cf41e0476980ee3cd2323c0770c8d1d5e02887568c970314325476180b63aea002c05300091d660ca8f2c8ea3042c74b474980aa3d8a003c195000d1d1e2118f148e8b01dc79b46a5853e1a92032c04d00c90186026806080c70134031458b8c6a162a2c4c6350b11161e31a8586897b18dc25e415f80f2057a113c051044d023603b808c849f01ec127416180f205821e0c0530781022603b8088881b01f420643bf80a60efa1e1c053078508ae028822a84530144114412b809e04aa094c04f0251049e0278126881701f4205408b80ee022a047c077011d103e03e840e868318e41a044c18c6e130225fc637097d0d0e31c83428e5f1da43ac47118ed21c42364c7690d911c9e3b4872e8dcb1de43bb46b98ef21ae2348c7790d211a863b086a08cd71dc433546458ee21912371c6e50dc51b5637286d48d7b1b9435e46af8dca1aba34bc6e50d2d1a1e37286868e4b1c9c392471d8e4e1c72389c7270e251c2639387088d2b1c9c34a47438ea21d0a39dc7510e751cc63a887308c931e0c324473d8f061cf239bc7830e6d1b5e36b87488dcf1b5c373471f8e3e1d1a34ec7450d39002e3b9800a8d3f1dcc34f463b8f0218ea3bdc77f0c751dde3bb863a8eeb1dd431d475f8efa18ea3aec77b0c7518363af860c8eb71d7430647558eb61832324c7550c19002e324800a8c8b191400541c3819601340e14f75855e16ec1a9826a9e4b03bc0278f249ee7035c01b8f209e8b01647a24f4d8c6e3d3276dc0831db53b5e0418ed69d1b)) (q (ReplayFast.packedGroup 6 0x388c1988e1ea1cf016c02c8055191631c464683310c8215b2289c0b3077a02940f6863100aa0cbc3ea85131916318c42a83091fae08ec63c8fe91925144e05980a503da1f542898855047a0c247eb45138faa016c02b8cf906123f5c11e87ef223a144c25983bb0e4211c43ec87e89faf015c02a8e999a0e31ac09e8d868fab016402b805518e21e1e685813d1b1d0ef619b86308777016c02b847909650cce440822310290cc605b80a51dd215d423641238c620cdc02b8d3b1cc631ec05980a5024607b46da813d00b237dc05a8e990f1d048e02d8e5500b237dc02b8d3b1cc60cc463d8631016a012c1998e990f0e1f54092812321ce190c3168fd70aea0fcc71087f11c8a0a6c0668225077a0eec0188f1ea1cf016c72a833122563ba43ef83b90fe13a6611f8e690cfa3882646c78f22461e4a63dc05519210cc602c8df700ae016c25a87eb0c620cc463d862d0c8602d4052823f1d32388263dc05700b612d41bd87eb047e3882198c62d0c86015c02d84b50c62015464690e70bc63fa42ba889118f61fac44682c9044620ec1988816a25702dc052846d1cc544a605b80a508cd449e406822310ab1fbc0e087da903708ec63e480d90360704406483390aa1e640e08832a24b016c02c85c10ad9448e11187a69faf02d40528fd68ce719cc632512184f20b8a88fc4dd0c7d44763c787eb02421f526e2c23f047a371288dc80f0446215a88cc05900ae0bc41944c8f847a323a873c0b7014a439a3abc29b0ead00160028228a22f3bd41b9511583e2444e15182288817030c21584bb0712102c37b86f90cb619a4032821301191ade75a83d68d57110c1eb46a58a6a1682351c55d213519ce6cd823f1b2116ce78682308257065c077812a85970e7430a4145828a04ca163c04708060eba160c0d700dd093e029854b03eb01f42c281f5049e1d5c11486a50d560b1c36b85b2849f0b0412786b70d461b5c33682cb0b650b0616182c10ce616ca888c1c1221f3d1c315510d8e0a1b72885c51f20e639f2884c0e70a41418e0c780f302f10fa621f8593073a105a191c4f50ef242dc831851f0d1a0c8c23c84af09363f641f45107a0223e82882c75f0e86161a369c6d30e3a12fa881c7430e35440602c8233004202fa87fc76521fb1cb42a04ee58c6e0bbc0ac8ee4a1f7170432150f988f218527b1c4011ec6101287bc03900e143c61d190e38a5a15027d0c4e10a453db60d09068985318f460dc18f007e026260bc0111ed9010e021809c901702140418fa0853f088c6f54163a1e2438c41881d31016186c3de86250c36020c04087650ec61b1437286370c0e18d46148c1718360c4c14f81f5032e03bc0b150f58c6a3ec441750f38c3e14cc37850f19aa6438c43d50ef8426151a876c52b0de143ae2e986428387064c0e150e987163c7a873c5e308d943960108230a0d741ac28850e383a618c2831c47920c543860f083829f63168c7d8475b8eb61c2424750bd8e121d6a6a9c6390fff1b943b2862a8ffb14d42e485a08fb31c0c24841d3866e074c3ec87ff1aa642f43fe50df89ce40842884d5386f601fc0418309051932b603f808305ba434a3ffc33703a6202c3ec87ff195a186c6a988251056437631b86269f1718f414847d9866e074c7c587d910153bce03f80811de51f663ec861b042642a27efc4d91fbd1c7e21685b50ce71c7c339509f85de427a7c5c3371f16074a80fc213218d3f7e042808109e2134a7c5d0bd10253bce27081db031d338e3bd875d0e12407a62ac4e91a752096042808109b6338a3dfc6211de5074e3de88310f7e074c3e781591132209426d8d52904b20c43de87bf03a61f3c0ac8899104a021404090b509a6135444a84e708e211ec4438c551dc3188409084a71dc212426a9c01f001e0cd408a41d38612074c27184dd110e2264403c8071a8b11d42484c55866a1ec2403c6392071074e4128c55100e18e403f8081031e074c08888871a8a42d485788989a8b1ec403f8083112a04846548d0704e6344a671c47b09a932b61848c5580fe020c040828d05260e043fcc63d031d1efe18487bf066a1fe4051807f001e020c04087b11e42084c6568ce31aa63154138837b06fa04f46a247bf904a0bbc403807f01060d0c368872706f60a4414685a50416431c45347bd815a007c09890d9066a02b43df8fdf0f7a007c09c90a50c7218c43e7882511320bbc7c550db805a018286cc0ad015e0daa86bc5530c2943562d2863ea1a7169c14850d18ebe1cc42a050cf8426414a866c7430b11432614880af2191432e03f82912193028c1745071a0e2189285ec61b1ad718e431347bd9fbe1efc08b8d6b217a1ef2852c085010242927d8c08501063ec2863c52d0a85428631c90a0a18b0dc436e90c38ece18aa860c6e50d8d42fe36786c6a17b0bbc30d83150c4a194c3b750bb88ea124485cc7090eda39ca7c5c1591f1542de27a8520a16b0214040848109a942ce01680631e9e1d12858c65109211efe6b587bf1fbf007c0568109026135ae7ef868d1ad542be23a9023a0461d72856d039091d35ae03f80811ad633340be8da2a15716ec2fa50a98c4a1d94853c72d0dca180c2a14fdf803e02b47ef50a5890213f426b50a3854e426a252c5fd0c121292850c249213f1dd475e8340840b08141038614a13b1854103834aa137) (ReplayFast.packedGroup 6 0x3b4e08084cd02f1336e07c8f3a99af0b8c2d382e898f703940f281ed05c60ba444fc4e110fd227612e828e9117185c29590ff0c4921962a591128eaf07c43ab47ef891618523c5c4f509691e2602b8d1c8eb30b141bc46778c7e17ac173466b8b9215ba328c2750119089e0f88226893f092473743338ca218aa065c0cb093e0f7c02d805518fe38ac3f783e31c4d032e335849f0196139c83983df016e029402d80590032003433b84e109be11a408a832d10ca1d6487d833311020ee46f747598196139c839849f0cee137c270800d0032045419c886508e61244384876d1cf621da33bc3df225219ae24f80cb09ce016c44e866b0cee1d6489591391ca636bc28691368eb3139c335867709ce41cc02c805711160f946f98d35061212846e9823d0fd519de05980a50316053c0f3466b8032003429284e109be053c08a449f8196139c24f866b113a19dc895851f01660294445814f224d19de44e867700b644e427380571ca638646968425047e0a6c1848dcf0a3e335c6d7850d0f161d6233bc89d09ce41cc02c805707ca37cc69a8e1f061202846e9851f19b519ae1ef80b7014a015c33586771a7919ae065866b07be127c44f83e30f1212841ef84e720e63f5c63d8fea8f1301647eb8dec8cd70f7c02d863f0cd617a472b466b816e029423440a1885e012c0cd84a10f120006066823f053619ac05086570002018263dc23f0fd5227e1ef80b7014a19dc891449f80aa127c63f805b1c560f7c1f18fd71c4d227602d912f1c560f94717449f893e032a44dc3e31c8d127e27383df00b618fc24f852122520dec25185eb1cae1974445c4e720e6015c02a8c631916313c28684a1111519761f28e64893f02dc05980a5029e0e040f68fad0a3d032e1ef849f1136032c1f283e30cba1fbc72285171c85197644d80cb0cba0f8c1ef80b7014a3f5c72386779f1e11a232ec3e307ca0f7c00e800d075e390a065c89b0196016c1ef801d001a394c1f383af1c79032e02d8e571136015c02d8d2d093e227c28d8daf027a032c02c8def1c563b4c32e86771139197602b805b1a5a146c6d78195027a032c02c8def016e02d4025801d0cae197434e81c706da19f470c829b0c8213c472c8ffb082a39323edc7f5058a1f6a450c2471cdd227e02d8e54913b0c246e7489b80b6015444d8c8700aa0f7c00e800d19160f841d78c829137127c44d8c7a8d831a7c360489b814a0f7c05b84690a2e01547c78c9290ff169c31f475784761d5a3f7c01d001a12641d644a3816a0294174449fa2763b4c09188a100b6016443f849f07ca1fbc89f889b0776222c30c86250eca1dac396864f226615bc2d585c10bb2227a24fc87f22763b4c09188a100ae01546278c15227a125c89f889b0776222c24f84a30c4a016c02c87650e5a44cc2b786150b920bb444e852d0d5144fe1dc83bb111544f61ef80b7014a015464183e108ce322a43fced300aa21fc89e913f0746320a89fced30246228443f839f0c5640cc3b2513d9da644ec1ef801d001a0ec43f7c3e307ca0f7c05b80a500b2391c7218ded08da17bc3f78fea99af02cc052805b029e079c0f6817b03120db43bb8cd6a2773b4c89c805b00aa321c7159137861244dc6e7513980b601646f747ef847e1fba89bc23d0fdd44d63248762a2670e7c29485409da7142c769512f80aa31fa88dc60f0965206e40d8c729da73b4c88d83df2251446e88d80551915192e14e80790c953b4e88d8ed3225d44c62958540a25f44bc88d83df024602dc0528059226211b46f983091ba608f43fb4cdb80b237cc14d823d00ae34d405980a5027604f46d981e703da05ec0c4836d0ed2336a898d131225e446c091805906121fdc899823d048237cc2f78de4a26736f46e9823f0bde371a898c3df016e029488d84671cc93b4e769862aa25f446c1ef80b7014a119c717512d8776224a88dd12d07be446c02d83e71fae38f2896d11b2257015402d8c86a24f0df40f6512380aa324a88dc3e107ca015464183df1fad415626d863e9faf007400683ae9eb7168c20b40098012000c7ad483d8426415241dc2dd0705203608881e686670ccc3f4411d823a046478f47a59fea022a3cbc3370c5d048e1de81228a2708f411f8fd70702371a091c7a5206e048c22480b50166029402d805503da144c3c787df10aa100c2bb8db505d21fd46cc85d70c8236e2289d11b016640dc05281ed0a261e94318862d0f2e1e643ea830910791e5e05a80a500ae15dc2ba82e90f2e1f5411f8d19027a36623cbc0a5016a0ba402c8797191a448c3d645138f4a40dc05a80b3014a016402a8c710c6218b419b81ed18c620cc2bb857505d231e41978c8d224e144c42a47a5a06e048c3188337065e02cc05281ed07be016c02c805700aa0074006912b189e321c6388c6307c2320c3d2880d02420ec408883bb0f9220ec0de888aa257016c02c83e5225637bc3d2c7a51dd23232895c05b00ae0f94696813d1b5d1e963d2844d0f59448e1648de4907b02d4052823d047e371c41e82e8a2370cbc88c50e785920de27f7c3871fdd228e41d82c9112120f67748ee72235144e45182c91079048e318833902450cc611d823d18f1048e1de81230c62144c02c832f21ce0cc46f98df900b21e3c05a867d1bca090488ec3091b790cc63c780b5014a323411f8ee905d2))) (q (q (ReplayFast.packedGroup 6 0x298e1d18b6e943f1cd435782428973287c25c8bc2943f04441de84b914c62ea431a8a1f1dce1d7c39890f116dd48c61e7856c943f18d450f9189042641dc4ee4a1fa312084c50f522f85e629e28d3c32f234d48b60228f6aa457138c8ef52298592176a912c6e50db61d6290ec52d0b11485e90b90c6a13b42748e752178d7a1cd23a9c7530bb9479e1628e7123ab48741b85163874646da881c4a90add43363af852d21993ff6299861f0b5a3ace111854e97b33d34535c71d243d29a628490ea94c31cb487144a7a3aa129a52ec6351d66438a1e5c505079612d2523c43f05961072503cffd2206161a48ec21b1d622456014848a91af0f2c2e944b986a612e408482f3123a0d8446b8915148e05b48fe91cf06ca009408890f70262245c5c08acd140e458c5e94a4782222f6248ac8d70212247424691bd075630ec90b48d789720424179891d06c218d4523891502da47f48e78365004a044487b81312452235c51889a114a6458c534491582222452523c4b902120bcc48e8a470c6a29840b691cf0696081423891c323cd291e31a84b902120bcc48e848d075629844ea8b27148e05b410983a31d96373225cca5d097204245354a5d82122474912863702222972914d189042627d2913c393075d489623a91c30c6e2c9c8f3ca5111f646ac4f1491d9dce24728b9c4e90a211c4623b871094f3473c1a5802514f11c4627487111e9930067e7825094f300a42458204923b16a431f81871239151e8b9854694d72eec31b9216940b088c6f2491d8b5218fc26e84e302120bcc1a991cf06960814238818b123a47ec52e491594d62d2450291ab122929764828b3714ba46ac4fa491d923a18dc811491d85ca408c31a91e71802247453c81c124470b146cc5221856a16ca90fc6350ef5487632786dea00b1864802521b8176119a90cc2bf04852a7685d8a9ca42f29944ff8b412356243a90ac0e703da484e05d846aa4230f242b3520fa0de17728ced19d0c2929864fc8a6112122cec8d5c1c1235618ea906c4752161482e2418614a4131c5425f520789d20704835520588ee13a476c51a389ce468a901c2c50bb51d2e39b874aa40310f420b51ff89ce190a5fcc6370c6a2fe28fec4fd20f947ee31b863517b147e6161827686670ccc24751f7857e0dc26e9cd871bae14346e9479981961e62734ce651b6e143473451f5810200848e751b3887a46ca8f9c5330b5a16228f8c0ab0a1147be2868e1e86030bfc180802aa3db07b40c751eb817a02ac17351e98c6e18d460151e78c6e18d45ab4add8c6e18d456e500b8ede402a8f2c2c915452b5630c861b15a9478e05e85089e73013c79c51e188e2126a8efc479093547762b5856908860f528dbc637236d476e36d8378a3b316ac2ed47118e321c4476c51d788f212ba8eac7110e31474e09884b6a3a314e430a51cd807e036c04a51b58c1e473217cc2f9236a03cc1a551cf86960abc13251cd845a15ba8e5c4db08f6126c1c78047075d472615f8e8aa013169c804464d8c9a18928e3c5f119ae17da840d08121c545d68ba90e2a38b11cc8e1c3a322ea43c28e0c475237f11cc5f451bd87462dca8ddc433083146e639386dca36f11d485651b585f20d2c1af8172a28311742fb50278c7a450481391b3887e190a8d8c4730c9146be2fb856d0a723d128d6c61f0c9146ae3718f48899b133430a51a9817207928d3c5710c5d46961e784aea347190c2d58586a343010404e42cb87360b2a8cfc0e905c546762388490a337010404b5199837a1e028cbc23b06e1465606e8096a2af10cc8ab51938866105a8c8c5710acd40e681c8492a31f0e5421d8416a31b0fec01e8402a31711dc37851898c6a461e29691859d66150a882c6350a5a44128c1c4e920d522de0de88b6a04b40942885181819621828bfc0cb10b145f630c8626a16342c4315517b890600aa7a8cf510c4945e6073818ea2ef3cbc2fa5175891e45ce3848732a2e3183c257516f834a03e40b9516d81ce11b28b5c52b21a145a639f874d0bb1459e0298646a2cb03a4174493f859224fa8b1c1211dd545860de8992a2bf3aac30a515d80560c048adc4850c29456606a86faa11f423c63f5157887e17d28aac3cf2265454e7cd8154a2a3006c05a826a86eb3cd41ba446f88de18aa314c62920a1453e1d18ed0a29b15bc2b4857507a942f629590bc9e8f3d1c739514b81961f02424c0cb109145260de817ea28f1864801514583fe0ab4135506587da15bc2bd424f8532093a831c4e120c5102e017840aa09b06bc832489d8b4a2272328c0330ca1226e44d8e5683ab07548264ee188e63b828a1c4dd22853d561558f54828b067c0a25095819a425283ec4dd20f91d160618744a1eb18e487a42c1806e0b027f0c1a91fc13e3601f8f8c9db7165476d4e85855a3a12813c419082e00a41cd902704d100162a58004a28705b426951418c7a05b4268861306953e860ed8fa0a27f07dc118513d854e08da89dc1f7046944e606680049f8f0df47e35137870231ea004c0dd013500160048004a267120427e84aea25f13f4823512b81d20394292512981c20ba232ecc930cba395a256c4ad0651449e1d189e29fcf035c7f3512383f2086a889c47b09a143fe0d490449ff7032421386469fd718541c98fd78a7200aa7d6c5590d5501b607183f900d9) (ReplayFast.packedGroup 6 0x4a4626c92909d9f011c7678114a53f15b42b4853707a94a760dc8eeea0df17648378e7aa5373e3c316520fa41e189294cc20b048e0a3294bc77906ba0d6c21c80bf01d20e0a1d6c04707593cfe0d082b70a3e039c79f51b985923a2a1b7c2bf219e46e41b7529583c64a4a809c6390dc917162e290129ddf11d42488eef1dfd4a4e1ae835b017d4a462788522a51f10e4321528d837a1442945c29505260b541355289807a01c2943ce850add47b6040807f23d94a16040808509a94a0e44d8c92a50304bc88d468ba48e456a095c15f09421a2c33c812aa4ff035c04c527d8866119a78ac5ef211d19b678a866ca4f73764649823d1bf149e6149829505ae09aa93ac1f71e05417e0c7810524e9411e178905e84ef092413b44ef89de411a93bc5b90b3549d6040802aa4e70204041834aa3db028c05691eca4cb02149324cc1998237f466482731b8d3306939826f04ea3302939ccb904e2370291bc0a3015e0b8a0b5c16b246d49c62408614834b02f40d2526f854a098a936c3091c6d486e053921aa3df47bc6cc4f1d81723c720d2c0ab05c503e60d280f9026149ae23385f4a4d3069c0bc52679be2322411f8e1ca4cb0e3c0154e4f85ba0a52215c42b1c9d498e16e828f24c30abc135525f8736105292ec057035603f48bd8138a4b70ca40d58132a4b331fc707823f1bd1495e7819255856608ca003cdb71926388c69e80071bf1494e1788614a4a33f3435585f6a47b1374244816b247a480426a523d89ba48f4268841702d63ad28dfd027237e2f6a927c16709a1371692386149b77492430a4c6f871a4922633cc6f18ce37146dd524d865203f430a524b820a00aa924c2f505ee00aa923c2fb248d31de240923c98df31bc63b524785fa00aa922c43708cd490e06587dea4830ad411941f5854607d2000c051000131be120823b18dd378e6408e11047e37aa63bcde31b8a31da07ac0f501ee185291fc0ab017607b291ec4dd099d48ee31f84dd082903ee07d84b2a473024c0c75011a02202fc0499062a46f12242685235889a2db27d3c09305210d3e1a78fa6a287003400e805500b60ecc1fe502ba056450c919c487082d48c6006801d00aa016c1d98400a45f0a9417352258882100a90fc3a314b948261e38402a40f12cc7dd84ae96572cac54b812111dd47ee201918d1e4147d62c18e369003032c40051e182da13528dec14d07f9376e28f85e10c8537466e08dd10b0a376a8d8c51f0a4e13dc8085163871a0f6222dc45b08c641ea885c52d0b0d05960888164a0fb11742015079824234720b2c2f302c93f5e1e7840095730d7c83d4165a0f205941b28fd7097247d41b0907d177618dc55c507d86ca18d455ccf430eba2044801907d0c322ae283ec4f5202941e625c84e117a53f1e919830a9d9b18d47a14ba7873e222a0b2c2f302c92b3627a90fa83ab13d40ea416582ca2b3476684b923ea2e9c27084f506ca0d8c8854ba789722e9c5df916316ed3b360b28acd17612f4e2d4863e974f13bc83e4acd8972138431f85a90c5a29e62ef877894d7076c270852683b33b346e641d589c218c40ea852103b23f1a48bd2090ee9219e270863e90c71ce42a646b38d66414a253c3a316ed059643384a7179e219c25390271fae12e48fa84e110ee487c31f8a790e3a16a40ab816514d5129e7eb8a7902ca055c8fa8863094e11d423b8bd2894f12e4270863f0b523b9c1b08637094e46f485644a797a6220c56690150212188427384a7122d218e431847508ee2e9a431c4b909c218fc2d48ee71fae29e40b281570c6e47d4431921f215a1c7483c8a6b897e139c80a486394d6139c431901494d729ac25f48679fae2efc7eb88671fae29e40b284b909c218fc2d491f5202a13dc3168f8f06c6404429350bb87462db280ac4e1202a190a858c6211ec1409e23a847717ad40162d68a309faf12e427084f12286409c31f4bf985b20e0a5aac615169314dc7eb4b47a3a200aa565c39f23c12a7602483af153700a410d44b9822212e253bc573246126d68d8872a91e7120c82f44b986a626d454e84b906c228d225cc4b9136a2a7447991fd14ee42ec54d4a9d953612e447989b506c247f45fc8a9d239227ea54ed1fd153a2d5254dc9b5097223cc8fe8bf906c23d0c56544b9936a12e45e349b591e62a6c4da4b3b8b8243ec2f98fa50be12a6e1a98a9a967318ac3b68685027d2a6e54d8ce315bb18148584ad38a0a190a54dc4b923fa47a45a286e50db604241b981c1122528c6372877523121d3439e85db04de48724dac35315a623cc1b091fd23f626d47a18a30936b47f48fd8add15363a2c15f89b495bb47f48fd8f4295a723cc25c91fd23f60d4c5a786e50db604241b981c1123123ce1a988f2959311842fb48f3a46a23cc25c8bc717f20d8456a8626958f186431448f3a46a12e4479810906c22b1c59c922f02ae2b2456e8ad3200a2ae259cd1e9177e244c0e0918317712b1e5a2922f02ae2cec8028b3891e748d408491fb09720d844798b47245e055c7a18ac6968f24645eb920717b523ce5a78b47169223cc54d847709d239cc76c870d0ec52b4e8be8ad297b307049124ac98c3618943b28703092218146714ac795922b1c5ec8acca46b12e40b6836105e63b2c75b923382120cea253c121094d43c61d18b74975311dc253c4a7097d)) (q (ReplayFast.packedGroup 6 0x21404186a4a67f18442b350d380fe020c86950e9885243a299ec639037a0dd299dc0af015a058c1b551c7815e028c8e3462f865e18ba7bfc08301023dfa917c535245d4ce624084d6a66f18d4372533584ba2274999c2932663036c04b532f89fa190a7a7c0650e8b3d3c3a24fef819e3fba996c65f05a508ae0f8823d04551e960ed8520877f03243d283bea65714147e45329a2d2294a06bc0dd01ae100a993c1df0a4d4c962b4856f079e160a991c5a50a6a166a990c25d04c2086a759c61f1d654c7e0498294a63b06bc284531b85924c6290bd21704ed4c6631c8e8a81f703ec90353178e06414298ac31d0add4c4e26b8fe3096d0806159874f046208041855311856616ca987c39b09921072986c0f500554c2631b86e4a60f13f46df51098c2a3c362b78f0d22114c16301837121fb43f436d527f8b561762917c5c90acd3e260098f88a2130acc1908230a1cb00fc04e50879e8a1b2c775c2f506151a2e345802a9b7f17243214d55888a10f47f94cfb8b9215a2636c48124bd206e67d881b18d933ee67d823f047a372267dcdbf0482379a0ccc1970326066467d4d13819a034406a8c6098e7065c0c98c4c8d8308ec63941f3819a0a640f9802f04de090416786c104293146182834a813f027c1208d5492873e9432147b98c3213a476a47b789b213840b94037806e49fa373c27314c909f613e82e48d63011c24d44cd899a0d2a34ec535210d1a662dc8ff2800b10c40024667856209aa32ac61f04464ac2126c43507b5071e32a8e6e838b372c708823b1bd506b6884851e8323439405f409f805e4c1a031c11100c5022611f8d0a80c71b9c0d680630ed2071c1b6850b0d3209b498780c50066022433086670d621a740e28191013e064c0ca9309208a0cf412683491a251a6637381ad00c61da434c930e8ed331fc09e8d1c8d331a6426f81b10a42149c98283f30dce071c0d884df0a4e14840d680630d321da413980e9206234f409e922f18e91da63db87b91f491a667758063035a06c426f8527038e1b9c1b6850b216e1a6498692cb04ea1da44a1824107e63142986c1b11edf0c241c14699818a1b9c0d68063038e0db42858195027a071434c8c7e9dd706c437381ad00c6137c2938521038e4c3477546998d320c243318f6f25954c3e18492caa61b0f7c982c43726053bae85b81b1018a0db4285838306124b2c7b787690cce1a740e281951dd54b2e9658c6a8ed303147b787690cce027c34e81c4a16f346409e8c788d373c34119406380c606c434d4fbb80460eba34dc4df0a42149c21b930307060726023930480c70db428581c7018a072434d865b0362137c29386e707be0fcc0318c92835b137c0d88521038e0314373836d0a1606b40e4869b0cb642dc078814906563eea85bc4df0a4e148421b838326060f7c1f98063190106b60d8852101e206b409d90b6a543081413141c786a6071a78bc2051dad355632f82ce838f137c0d8852102f643fc9508f1707be0314373817d086e4c0c1b6850b07063d4c9848ce9032a071c34d865b1aaa315a985c6410add355601683091aa94c2662b813d19d1355662b8d671aaa4c1e12080609e2f041c08684df0dce3c5a981c5ed260303a42344f17836214840be836d0a164c049818f16a60b39741d753038a4206bc85b5301835e05ec1a99044a16f42dc09952ff871610a41e04063805a018a78bc0c518ae33a40168195027a3c5c0e352fd814e02ec23440fd81fa04e2950c1b125412586008896086870bbc1a152fb835a04da97cc91325ef2ee40908ac492c3009c1d746e78362137c1fac3f50a4d19a63738668916b169443342ad930e22d40e0896083ff07fc1568230a5eb44fc01d80a91e414bce07082a705d14bc606f81ec887710ec1ca8250a5df169c14752ed89b213c426852eb82924b9a974c2b5046d4b9e0d58136a5cb0ae42ee52e389b644ba94bc1e109ea4a5c29252e1825a055296fc5c10acd114e2108452a4eb040c015525789be117428f50a9865a0bc493a92568bfb42a42fe85fb23094b7630784d109aa0e7490052db887a10528abc613096116f68ab85bd0b314b662b28400a55b0cac7e251698a5a1cc43a192ad0a85161e8b48586a4af0cb492b4c7789fa31da89cc29b227106760ce81709ebb03547ae52d78952081296acf0d04691f4e041807f051a1f4a969c083055a02fa1dfc42907160efa968c26704c6081c2cc52cf8b7617ca966c5bb0b35444e26d9112a59704f468352c9819a0192963c1ed03824b1602d805719f212846d752c38a6a4032960cd190942386295fc13d1b694af602d8057096a205a114c43103e208a2416c6390c6a20b27a6c1591e994aee43f84b89e2f3c5c03152b980b6015c24084fd096d4ade8278550a56b06e4678400b80160192959c6170c4d4ac61778312a55f1cb439f9053255b48741058247051d4aae2d382dd0be54aa62b99124a01b169480652778a6a15ba8f0c05b00aa42041cf83fca1e71594920442b89ce10aa843c5a324ed194626e91e0818f031c32844ef89b213ba0b5c4dd02d5410e26d9042828b03c40a2432389be0c8a432c029210d0476027811c8eff18d4879471f80fa1c7a338c04f0ce11dc60d5877e8453152c3b88864800701840018228a54f00ec77c52a58c7240e2951c2db05aa02fa950c4df0a4d) (ReplayFast.packedGroup 6 0x6ec77750bf837a05643664f33868642fc32a46cd8d9a0d0a168c38d06320f5a063c0c71e660b429eac573049d430e273928c9dff0524258469383763bfc8618692a7a717247f94f6781be3d9a923d247005614f487c4fbb801e3eea9e8c1a11ef54eee0ac84750da71b4c1a150db8186436a03ac17d0326031403a538788f241220d6c1ad03ca14829acc0e326b144be174828c96bb03fc76f817092af07040dc89569313120427e912f1fc612c2491c4fd25c624860d38f7a91ef22dc5ae89890372248245cc92311ee06f445c537587d2133a977c5bb265d4b4e30993668633141418c4cdd8b9241d237eccdd0dfa32420d4c1a909a9327e29a8c9ea59b039c9dd46c184821b027dec1a31f793d762138f5c8b7b168c2de5005804a4012953c45f19853e7e2118f9e864f0c9c9c34ef784fe3bda67dc53519f549e616e92eea4c7168c966524d80b24b4a727c5a71c9d406e26d901a9b1706246c546998b461a627fbc0dd1fed21960118864a0cb41942c1523d80aa4a9a91dc5a724c50bf617e924c9eb7169c93c4cdb9eb648ea518c63514611dc666d8770a00b004491e4ddb8c7a376a59dc6352009093e8928b3a83eb10c4127405180a207d277cc0451df1010614280408eef31c46358c490eee31e29a9d35326ea38f29e7c4df0a3d3a8e63f8ea31c5d23d69c790fa916f22dc0dd81c112c522de45b88f488df11bc7825397a72e18c295dc4dd25754f362d38fd286eb0b241ba4b3982422ce246bd1a5095e0d6c46b53cb83ae0e0a9e4c5011f914f1e1e783fc9f0310147c08402a78b08b410453c385de1efa9e0c0f10265415e2709056922f056448b53bf8b0619729dec39f0925475e1e791d68f4b13843d252e5a5ca0e0a9ddc4391b854ee630b8f06a6eb4dd472953b788f64ed60228f86a76713c432153b1835a11a428f53af83560c9c79b4e85821649d23c6c5011f6d13fe27f878c993f17247f985a10b4a3a1264dc5350a7209aa043c0871936327a9d6c0e503d94eae25980f1240d4ea61118121062d4e9e13082088d370ca4159869aa74b0acc11b53a3865e3f129d0c57d0c591a3e0ac81b91dfe1a3c1a1539f892a18fa9cec4e722254e6e0ac8342a73318dc3c053978392477a854c63906e93bd677a83128d5342a47e2466991e600aa1d3c63905de1aa2045c035074e19a40454f9587ba3e52878d0f1175d201602c805700aa20143fb87af04264b2c62c5395827a3122306c52b0c3a183283fc55b25d141b627b8d0f8b9e190a681c4b1095e04bc83f4c6f80b631ba0d4c17102ee06a42674c69885a41b2043c0871936340c13a8d0e806700b4019803518d14e4e7e783d4a723004c0128114a71f0acc7d551a9815246a29c6c10f020a2d229c5c0471f31449e89389f48137036404d5389866a0c2a9c3c1ab05660daa9c2c3ed1f2143a603e90e8a70702a41b541eb814602b40f551f3849247ca8bdc0f722f548d621a84b4968f0bc48238b46a32b169c82a4f29a0523bfa6fdc0f302e537d601f91949b1703646c2c03f012d360e7e783d898bb02f415582a520e92ef691a8bbc98b715c459d4c5998b2316c62e823d1b15316e120823b18b531666c28c59047e360a0b0c035018a05f479481609853169c6144ddd804a004410d4dd5807601c264bc5a504ba0a4a3dbc7b70c7d323e6478d891bba14346ea4c8f991e325c11e8d910a1a37ea64bcc650a1a325a647cc8f1be94e060dc8f469f3b16e49614f4b8b4e0b742fc42458c4a3d2c12245bf8b7e3e729bfc6210c513a0e3018e82a6fb0114956537b83721e029bcc5ff0bf6408a9bbc32d1f893c0e178832d1e0547568ea85da9987077c2924cbb8bf61ffa138c271199632ec1378cc2a6eb4d4c1f38c86a6e7070428853658b4e11a2848c0e91d3d1da63b48da29bff169412e859e9b870adc848404181b6010404c4bb389762eca138c2711bfe09cc6e4427184ea09c46e1506d871241b29a4c0a90461448615293649e330a94890422b845600bc78c505d80de41749a44f7788460f847bb53718b4a0a529b7c5630c294db62b08614a6d7165430a51b587da3e4a17dc2fb236a47429b4c54b07814b2611f92c89f3f0f847cf5367840a09aa1e1c67f0de60f0a9b2c27905cd4d8e2218250827306ac09c53619f9e0f5a8acc5d722b107d621681f49e333c640324455884a11529afc3f10aba41741eb535d80aa038405f4e8d9f9e3a32830c39320c14d6e0d08c7aa6b30fe40395357819e0192987c43d261d4d5605f85c51f9210dc2fa5353a6a6320c1f28e42a6a70f841f18c8a8cdb18d4336535186164d3e02281149a0b09046ec4ca1927a05da64dcc9b04e609bc6504c9b993609c4682524f812e0a323c6c4dd249d19b631b8639163101d603a82a10b0a10b43c6866ca69b110c8798565005209429a5c56f0afd4d2600a83d6a16713dc7e44dcb80920eca37ec0c32165103622985850dfa1bd420649dd9b9637ac11e8c80927b069c1a541d183a2149249bc1d10a4122b6456893d038206ec49b493d93ba06e449e48ad919623040de88ac81ff03fc0b8534781c601ca9a2c0e100e520be31c8635105d4b7e30792de905718dc31c882a9f5301fc0418fa8802f209400b807f0046007c0078021022a137482f53438c6e47b427190af110d4d0603f80830d69202e2d2880a8d4b)))) (q (q (q (ReplayFast.packedGroup 6 0x7dc01d815f045e0c1c047810902063dac13685570ae615242d5823307f201a409d814d008239441ef805501a2020c89081ff05023bdc986830d194e16641c29093228a0d7c926841f02e60f04377867b1e4a35f20b9c4511c75049e6b88d651fe232c2068c5490b5607dc99180d1010234dc650817281a3398c6be8197009e01e407782b51c0e38ec6d68615261e392c2168c690dee1be433c8675024e034418686cb1c2d0ad62188e431c1618541c3930f0782396c37586f518d104a61e18128845f07dc92a415f83ee49540af808f03ee08bc01d810902060544034814d00aa0d841b48171056a01fc6b68da70f8a333a15acb49005602fc1e48e7e82bf00ec04781f70206015411880af056a2d24908802a8257366c665817d1ad1023e18492f500763c84054909b01c6030405580a3061a01ac7b98ec7029a010408b8e5107be07dc02e80550c9608cc2ab855b064a3dac1838d3722124c341cd838510ca05ec04783612021023e136855b0aae1524284808f05020a647518e0f025639547358e450bae114a095c19b1c72057c715408f852216648a2833d06923534337812b00fa023c7338e5302bf0a7403a412b9c9a397c0958d7a811f013c0af92ff1cb20a74047415f8dd61bb434486ff02be3d746c0466f9c32388470e8bb31acd192e01d8f2101c639449fc83fa8b6b0d848a244539eee1bac37686630dfe3f742298cd888a3013c70b8cd51c9636b414e842d032a3fc21f7c427053a175c2da43258966446c30980c485f30afc1648a86853301ec03b807d197d0a1606480d3196d04061c38074818b482c345408f9ca635dc72c8e1900f24562020c08f028e07dc020925480eb014c218866e808301040fb8101011e00ec02a8109029a01d41e49275010201fc6558cfd0f8a33aa03ac5671ed60204041807f010a1a941368d41195633f46998d1500ea33aa020ce510202010404780690076015415a913f029a15941fd82b51ed603141ac9164818b0fec21c80c506d202fa062c26d0102020c03f808519d634a468d8cab1a5e34cc68a86410332014c21482991fe10106047806902020a141f781f724aa175401d80550a924b7c2e08f6b05661d3c1b083692212169c7988109029a326c82285f3008234546758d41195633f46978d330542064c06280530e3d0a16080808f1ca207dc01d805507f643cc2fb90a307923dac93a9009238d04060fb925504660fe472883df0a920c940a68101050a34d46968d27084a3ddc37686ff08a2034c67c42859e5634d2080c74f064a07dc01d808f065a0bc4086814d021208bc7b5855b0aae15d4034874904660fe4728820b043a017402a864b10e201fc142827f1d0a328c69b9323048a0be41ac81011a3224fc4af896312ce1864842493f994a24fc4c84101994a2bc467c81bd17d6302c0808a1c95e32d5c5788807169532966888d210b0a34c2438c1f700763944047823300d2155c2ad8f6b064a1d3c117814d04da082c02a8ca5050e16941408ce7231221c2673c2f10206042469b82f924d234ec0d780bf083e34fc68c829d19d132960fb808f0e9e01546528ca7810a09147424ca58e9e00ec047822f1ed6156c03487491fe60d641b0912919334514148464b85e2042403483df0a4a06bc30a8fe10c9619961ac91288c9709b4325808300fe3e2c293464b8a1604242a480551d0a02fc1c2841f1fce199467b8d391a2e34ac6928ce7194e014c01a864a8ccb199406480d31931199633284510dfe1bb41e08e191a463f6c6524ce999f234b468c8d2719d232a40c980531fe13cae2868cf89a6f1854334c4890cd1328e8bd8f688cd3121c0154325828e023e04792f5064a00ec79080a92136028c0fb805501e219a49f942458736411a080c6190489023e795808f25ea0bc401d8f210152426c0518055020203cc5a4410180763c8497a80a7014607dc30a8101261a121c1b08178811f00ec79080a92136038c728808f0ab615941fd408fa7f24bd401d8f210152426c2a480e301823dcc72883df00aa3dac13682f11a6e0e148238865073605ec651808f1a6a1084332c6650dda0f046964d3780763c84054909b01c603040518f731d8e3df40fb930d0aae34a469b8d1b195633f46758d411a5e00d40c98427053a459a9fcc03b1e4202a484d80a303ee158c1e4930c9ca30fdc9364d4d822e06540cc819b1a99159e0fb85670a6e3a12210c423084e108472853f7945226b416289e08f8b05f43e253f5832a108c33880ef1afd4fce0a380f100d604ca9f8d165017a4f7a0d1c5270346147a9afc4971d5546f6818845d23793cfe79f8520a0bb3f0c1fe4ff58c6e45aa180c41306013c4605d841498e7118c2fa4c53827a3c42625cc7318a606546254d518b4a14f412d859a99db354467f819319d935460cb81951aa11ad612e86b484670fc49af855d0052417405482329f3f3e7c1a3cff51fb903fe0d3834701fd3c46066804d053a10c478853ef96e20e8c5d553ed81860012236c0a7017611b29f5d34900dd4c3602a803926194fa68938e28a7cf00f41d953e5890212c22bcc5791c6d45662139158a7c706ac09850618c2a03dc83053e185e2185424b8f98a7bf03a423651498c26016c2595029a05245229eec6110ad135566aa8508a7b7096c10453d9a72615ba77acef506e51d6e1d1875aa7af) (ReplayFast.packedGroup 6 0x28441b8347070a21a49bf805b00ae0f043c587ea8783016c02b878b11450d1e3d982c90f99066e09180a10002066c19c8347016a029402c87f705d228121a3c8a9106e0b243fb419b824600040cd83391149066e0cd8575094622a43fb8837059230bc8dc419b891a48c2091c18302460d1c05081231ce61d94381819b0ae621aa0cdc05b00aa4ef4200412381421f0c1e0883700b2048c22e886903de1f8c0de819a8247016c02a83fd073e048a1e0c18310ed0e1641b81bd1e8d0d1e95488a4864311748a1419b8446363a091d0b90925028609181090142205c0c188230336208430c8837014a003425186250eca1dac3278321089239c404b87fb266e404c40f86b510110c863b287030c32016c02a83fd073e3b4419088148337208c02d805508ba100c1fe8573073e222c40e418386720002050c123093a0282091c123021a2052091c12300024144384876d1cf6060a091c83710d24af427381231046043440a9021251a04243dd41838672208a050c0a1102d000631881830002066c3d7879f07761e8430c8347208643743d143478c62060c0cd87af00021e7c1dd87a10c320e7c19ec88b0f4e0ad484087a88337015402b8155033604340009119102a06c47a3883686434f3c27890dd1031066e0008631021a2212000c63110ee060c0cd800110d22b1c15e87a0833700044349119158e015402b8155106e06c41b986dd0ece18947a38277014313d495e4001a232142c19e8001033609dc1908109030620dc02d805900ae01540f78cf31b3e363462f80a11ea1066e02d805721be12d2000c33d158e142c41b81830166029402d805900ae01543c281ed0f2633cc6cf8d8d18be186c73990250ede10bc0cd86e300020dda19ecac7106e060c0d881bd067a0d1c3c98e730eca1c0c0c18d4525721e8a19ec7a102121f22190c2772049060e1af833d02760c8431880b3014a016c02b805503da07940c18385110a0f04449914909de41cc18588971f7a082c23a83fd073e151c24743c18c620e143c481212232208a1c2c1b1106e3d1c05980a5027607b415e833d223209dc40b862910290cf609d80b3014a0d7c08881e486430cf4190435f80ae01543b4432180ae0154190434780ae01540aa433d8c62460441b81b1019644647a3880e864305543b487988603016402a8c66857b13d483942b580b60164158c5350cd50a9e1208c708543137c818429983ae48e214bc16d050a40bc1808650850b184c3348261069509de30c861b102d08be31e822e80fb13a403e42338c22184c2b59221267d08be2cc859f05624a820b9c2af25a5057e7fe81298e96176a093c0f5092e3be2068c2d1096501ee81f910a80eb1af413b4041807607dc020806f27d6375403a80a300aa0bc47e78e8480eb07dc01d804127d601bc054909b00f6156c2b08075024e0d840684127807601040fb835927d5034601d806f00aa028c1788d371baa190405381090c2a39dc23f8471058217049178667148e0a64830866d00aa00ec03780a305e203146ea813b061a038c0608e9d1ece034406990231651034e7238e5707c23992068c08f0cda408c5d78d3d057a395c73293f51b6d023e3378d1880fb11dc48b407b8082375403d81511c5501ee01d804100de02a484d80551baa028c0fb93eb0ace155c9f0807b00ba0544751407b80823754160807b02a2333203dc0410076375403780a92136152403d81511c4d01ee7bb86eb0cc63dac1368fdc80eb01040a38dd48083023c0848fe700aa00ec0fb808f02be08cc03a8297213644fc2ab855b02120c1c02083c107be04ec03483f90ae601f47b5826d061a1524728807b01a239647248ce1068e0d7a068c2a1053a0344792867f0de60d7c70c91211c1103466b391211ac101f673382a1053a382c8908e1e80f7023c03a8297213644fc0fb8055194d01d63a781f724aa057c2b982b500fa023c0fb803b02be49540848103021a3dac2ad85570e9e0c841fc814d01a2139c1198041022e12d4728805522120f0c1e080d30ea20e147f3855b0a920c340cd813b07be0a6409382a700f60a1403a412788563dac1368549033604ec02783df067a049c0b980ef094204a2069c02300fe122c7c584d280fb07dc01d815f24aa3dac2ad85570ae61d3c19082b301a2139c11983f9011e01a402a8ef722420a041e1822f088e2ae203dc07b01aa034a03dc4250336013c2068d791ace35246af85d700f6115203bc07700fa32ba206c0791e710f0e042861507364c320cbc4c9087a497a068c15f07f2023c0a881f701a21d3c0cb833d248238ca19ec55b1ccd065e068819702be08cc0478151029a010401d81f700aa0a9c9208e38854f0c3409d811707be07dc2a485570ab604241838ca7078210846768e2501aa398403e804f0cea19c437980ef25fe35e2117c5991931065e0af90a30d960a9c2b9866481a3057c119808f029a0104728803b00aa08bc2b9855701a20cf40cb86cb056b0d649794197860e0f7c0fb874f0212152409d830d194e0f0415a819706bf4bfc7bb8e40832f065c6ba8d6f07120d7a1e0c081034e34dc6fd435f884e359c6af8d750bae03542064197884e013c03c819701de456433880d381a6365a19ec1f70076057c0478f6b0aae16ac02a81ff0502329c2cc85b4856b1bbc376867b0dfe3c947ae8d6681a3)) (q (ReplayFast.packedGroup 6 0x313c68583090a250cce44883c1279e0cca1e0ce730ed6193c22490190bb10cce09d8001003200347d08114861f10341e082bd06661eb473987630ed6193c30d830d00b6016402b87a1085610bc3cf8473186a34746f48e2b061e323425086491c6a14a4985442f8002137c293844925c910ae000805900aa0dfc92c43c1881a0ccc000805700aa006400687690782076c08a84df0c7e0eec73987650ed61cb4327889100b6016402a841f073e41241fe84010c1e112493f9064883f438c877888f0b4a200a206c3330002015c02a8019001a1ebc3b481db022a44b41e0c1210f110cce000805700aa07840aa422b86b200020c1c4e50c7d047e24e811f01421eba08fc001016601540f0833522a5028600c800d02760452025c4d92081000600083090096028400080b50166015408f8c6b070a060c63c411f823e012c0508001016a02cc11f8333030744dc0c1411f823e012c05080b5016601643ea8dbd18f60e146f2418383060f0411580b5094619f41509142830720dc08f8869038202cc05080a503da012c02a81828783047c02580a1019602cc0528055078207b4419818398c61f540c1823d1b0d0f0611580a1016a02cc00c800d07821034251867d113e31ec29384df0229103602580a100aa10341e0811f019620dc05980a518f20b2442e889f03ca1f040dc8c62881b0004206830906651036025800100b20e1411f911c8113016402b80891a310f0602588370002200415f80a5016a0b8c02a830918f20cce02580591b8e08f46f2422b8096000405a80a500b2015411582e3078108ae05a80a10666012c0598c7b0456060c02c80551b12319411e8d90845720dc08f81c110d206e411585a710ce0f0c8a543338456169c08f804b019620dc02c805506663cb42fc8e930ce606e443387c087830c2440d4333823e012c05088370166029402c805510d207b40e086728457016402a804b016a029417481831035047e050879a8237137c8a140979e46195c964404b8196025c1e0822b0fea016c02c80570fe2046c08f804b06661fac839911b0c824192199c3c10456032c04b87f50fe2047c0258449023639ec3b5864f0bb216ac20f863522f9047e3fb811b8aea1f7a025c09700b6016402b804b02361fac839911b2615046e065805b00aa215c44683fd073e016c02b83bb0966220423883328097032c3ef842b081a016c02a83fd073e012c15a87f280971864312876b0c9e1d9439680970142032c02d805900ae01543d3886d210615042ed85d90a6214bc06a804b190e31c46278423023e1d5a025c05b00ae012c01793570016195c08d86e90e8e34b2215c40d0c4616ac20fc22b0782016c02c857b24ee1fca206c61923c2490a115c3c1012e0284065805b00b2015c02a840d0ada16ac15a856b2236107c21584030f322174426917f0c32421469e8df9192641c409080cd045510ae20f805b00ae016420683c10ad6446c15a856d0b56032c02a844910e610ac426888f080217641cf8a610e9910ae224906e8843048467c441f80b6015c02c840d0ad6446c316856d11261084320862d01421ebc05980a500ae015469d841f192207b495f44218c5a02843d7883701660294273841f258e21a220fc62d0196218405080b32462137c08881ac881b025c3f843c1812e0284065883700b601541e091250c5a215c3d388a508060f0c22488690382145439190210ece220473d83bb11190f063f885732485025e20f83c10fee490c2bb852b081a025c3e8440d8fea02d405282e901421e3c41b805b00ae01543ed840d216e1d4c36d84490e5a40741fe4097a48615dc3fa809708421fca04bc0b5014a0ba4000800d0b4a10ac04b8309052910ae2d280b7014a22d42358fd32285108602d80550c6a16b499b874d0bb211241fe839f22d5107e1e0862d0fed103641b805700aa0b1485b87588787016c02a907c87833c043b6872507820f0c5d3805b00aa490c3fa83fd0892117443488550a290f0e050878e8783032c3ef8f010eca1cb42958541073e1754311854900b601542bd8400870b016402a8241047631c2190c57b10350286000832d0002032c050832106722182190c0cb0142203c30d832107820f0c2f286250eca1c0c084810d229621241c2905110d21de442643c381420f040658321101e186c31287650ed61cb435683c30572032c3ef80a504163c6412190c710ae1a7442c43c3819602843ef805900aa49ea1e0c0cb0142203c1e080cb0fbe20dc400861b0c4a1dbc37191f68783032c05087df0642203c30d8623014a00342d383c10c4a1d9439686cf07860a5408480968787032c105857f218e21647ce869d1142209a1e0c5a70196203c30d805900aa206c10586250eca1cb486392cf10b10c8608680a1019621744078837027602d405287df05d20b24065885d0fbe186c311805b00b2015400e800d0762160c70a8e1b1bce31f4907842304463fba0f7c6370eb90286050818386120002091c39f2085028605a8183014a0ba409180a100b201540f786230c3618943b2810d0fd24cdc40d83c1110507be0918001021a0ce44424183906e0424091810d0f8e02840c188850c36016402a87e9064221a40f781bd18b20ae47a843c1856a15ea1a3c46b2285066e26e887e824704240cd80a11ce61dbc371812306e220da091c19b0246) (ReplayFast.packedGroup 6 0x2e8c199c58319f50ad609480b505e6049408d833313e20ad42e48535258618541728a5b08f643c415f83ab18590ad64f880b506c22acc09482f306ca0d8c30385fb046e2e841118c2306263bd419c86c70d92240434886dd038247dc15a8a5a866704a4318833911f6049405a836113c60b241b886dd0dbe1b243278333068e2ab48ec93b2868f049430385fb06260c543df8223022e0cf45c48b8b09e236fa19ec4fd27c90cce16483710dba1b2405a8361024a181c2fd81c1154a3bd43df822316d64c1c5b842b5824a02d42d2902f02ae05b40b787b712e206e40bf422b858a2672114c5c9258504a631a8b72824b0ad436e8637024a2e3c08d8b2d06e606f44b786370c6a2e4c1148b950b4604a415a86dd04560ae42fa8449024a2e3c2fd8333172e47fc76a4333800218dc05a836115560d8c31a8b9304522e542d18fd316f6214c62d89e9046e2e441d590bb0446309215ac0010c6e18d45c98229172a168c42980b50c0e17ec3b386c90c4a2e5c62d836113d22e447788aaa845718dc08d8371165908a631b811b165a04a432182290c6e18d45c982b5016908a631b85d5024a2e3c08d8b2d06e21b7c3278bbd0bb904a631b811b165a18d45c980b50b5617242dd8b91172a0d8409440b7837a02da092c6370c6a2e4c05a8363024a13dc7db41258c6e046c596822b172e0ccc5ca8125067a18b41148631000216ac0d886370c6a2e4c05a8f55016e295c35a81a11ff102de05b8758824b18dc199822b172e18b4000863702362cb45ca86351726169452b82c510a602d41a387790c862e1c27c8361017e2aac0608124868f18dc31a8b930b9215f219ec63706662e541158b97045218dc31a8b930b922e442d583471cf20cf447e43478c6e046c5968129955627a430182c902523aca19ec63702362cb4433896f0372307a114c0010c6e0ccc5ca88530ef2190c27c80bf018218dc05a836115562e1c08d8b2d0452049631b811b165a214442786350c0e17ec1b886dd0dbe1b2432783150626176c2ee81250546109c33a89e90dae088c2db4333800218dc1158b9702362cb431a8b9310a602d430385fb0b76168c62d89e906c20d945c88aab017e088c639831305723ee2115c0010c6e046c59686351726214c05a85fb04562e542dd85a306ca02fc63982b90c9908ae31b811b165a18d45c980b50bf618943b786e3045616ac3218371056b0b1452b85a504ba40342ce82778a764b6a115c5fb0c6e046c596907104530b244f4411b86a602d2065c5a3259d007626c801c816f1b7c3279202816b18e457b40b39df61452052c6430b560d04305858881430dfc9ad408989423e7a02dc001021e492a02cc22d0ad1003629a85a5250e1682000c001001a0cdc318800c80af0a8c9f64055870e08a200ec4f10a41006e2399022801b1f8c065800d108500662c1881a801b006c02c800d0032015c00e84db0f4618dc8be401d80b2015c00c800d023621a473d87650e06186405b80a500b601543cf8ed1073e0ff420084491daa139c00e864280af0064006811b10d208ac02c8e7b0eda1c943b2870300360284059805720a2205202bc057024234741e08088816721a405980a509c6136c0f387cb03764b1478240a19cf61db439287630e1a13a423b8f051db22b1c3dd84e310290066006849d0456016400d811b10d202dc05980570f5e208c0908019112e142462a40198f5e136c26e80a0801b21dc1158059001a0f0c3c9400d8036046c4348001016a003427183bb11121f241a986931051003600d800d00ae01540c583850ed1003602c8019001a045205ac0590036046c05980a509ba02d40f38384816b02cc052805700aa13740f3876880b3000419a805500ae10ac0aa401d8bc611aa00dc01b016a046c43480b3014a043402c91df0222079c00e40598036446405a810d023602cc052805700aa0e7c02c880d0ed101663d787930c360cf200ec05b00ae01543b4904307fa1ebc3d087a308921ee200dc059003615ec05a83bb00020cd4184811b0166029408881e7056a00041958335014a00341a99151105a0dec927880504ee189a00dc059016a046c00e801b0ae618fc82085df0a7e0eec05b80b30c86142423d83050c29016608d80b7014a016c02c8055080611ac19985ed10350cce006801b060321fc10d40b5814a046c059833306be079c00083350236029405b800d003602d410d887f068d02d608d80a5000202dc02c80550602277405a82dd068d02d605a80a50ced0d7e1998019001a0454000805700aa0cd40aa433380020ccc1be842a86670424115833306be1ebc1e1c61b00020d4c6b5879486bf0d7c1c2c3c107090cce411881506662b1c40b4333a572483440c411fa08212e208dc11f023611742d3904b2285046e08f845d0236047c22e805b00aa0074006801b0c7e410410d83c30ae617ac29f830122860ff418284970c29047e000811f0656446408f430f8c6a1ffa15ec6171e81047e4088001061e0cd43cd8333023e0004187813b014a016c02a83c1070a076c28d8e8f07fa0e7c15e88931ce63a0420f438580b2015c02a830918b242dc1c292ca87830dec0004333861e000402c805700aa0f0208fc30d061e00043d290730666224c090811f09be14841c0808980ae01540448c4e866741cc000805900ae015419983c18242))) (q (q (ReplayFast.packedGroup 6 0x451c391419b800246c20aed18f082e12dc0138130801b0004006884b15ee066c0ae804f081e18f462d8b7f13ca1d7439386c920a6195410593a3154d103e006819b02ba013c4f2862d0eba15c43938b7f219e1302006c40f02ba0034249848109fa4bbc87d84bf08a9124e2498b6a897f069c0b8848916b9129e27892ed2466134a249c04f0035103e0ae819b001a2bdc25384dd10fe294402787751d7a3bf425f8b72880f1d743938b71219e449c898419b8002057457b800d009e066c425840f080e1d7c2898b8109264cac99792930b560b844c490cd0c7a09249944513a5de124e5c2804f0925130631f85a714a5103e5c28b29080e25ac07e840e880f013c2288b810eba1d9c260932f080e31da260cb851cf62de222ac4c109ad066e0cd845516ed142e756856e8983463c899445189ba41020cdc15d0336114402786e50e421d743b38b771e022dc487d84e7164e1304264ca63251a25a2260c04f215a17fc3138b768337129c0cd8af70756013c3ae8b7314a2092478990a11c0a18048018238833700340cd815c897f09247378aa4894f003426e904102b9128e295861d0d650c7e18f92e682bb057424ec3bd068d05d60ba84d282bb2bdc0ae8b8321e24a920aecb27001a057427884e7009e1b943908b6f26e64a3447d810912d1057659386430b56013c372874d02b9101e2d58406892745f45bc448d89e2147a203c407220911561ac8453809e189c30d8aa488a303f40064447800241b4949442d8a5610b2218c00121b2316a217cb99155e42fc4b9442d85de187c215cf85068510a674b8654884f184417a8ed724c5103e5be81bd009e1d74835876709ce3c0487d8b7e881b0cb435443c382b235141e0d02d06850d067b5925a843b46645c740d5809e338a006c00d01aa10342078b7316da2bdc5b483c108ea08742138b70843b0f0c02783410c3e0872213c5710f2d0d062998340881f16ec2d18fb10c860d741ad827707ba435480483ef09ca10dc19b83ba881b03540068b6d16d211d42078b73084e10348d38b7080eb433c10982bf00ea1cd2213caf7154a107c7748b70883f0bbc3bf440f80022c9c42385bb0b46190c0d78277055e0dac1ee83ef16de103c9958e791e5e23ec2fa81c1089202ca207c001108e16ec2d18643035e09dc15783dd07de1424055935521164e8a206c04f0eba1c9c829820b27450fbe00090b3200245da1eec2af25a2049478b434185de187c3978fcb0e82468a13bcfb304ee498a06ac00d01aa2da210ec52d009e1cbc368821d0b0a0d021e1c2ef07830d64552421d809e1cbc32487410e56487486382470492082c93c8a50836f15fc0db40d580022db423a8af7108e2ddc02780d521f6139c0d7824b16e61dd448b8ebd12d20874300861b0c320d048508aa516d6091c52883672656169c7978fa7017d092e2e0853504961a621c3c2231bf1092e74a8125221106de00085a30b7617c40658fb1128506060928614801b00341a38b73070e0ef459340a588ea45d41d281590a5a351477787070e021c2c0db81b30e621d0c38a8ebd0d2e150c26084bf0302084c20484e70c8e092c05243bb80020d7494992a327950e1e5ba8a5d06be449a0aec15d0bb50d1e0ad8b7682bb0b244f1415b809e1ffa05ac15b02ba3c7a006c0b50c1e184c1a38125070e36fc2e493d3193e1ff400685a51dae3f3c96b844122990e2e8678a50870f4e841a34385804a24521a3c3470b060dc69178cfb1d2a327a1a3c0b508e22ddc5b493b916e1049692f81971f6d02d605a863d068e04921afc04f237104969d080b50c7a04941a3c5350b924f4c15ece95221104965b68b7716d20af45b840b5816a3a5409291b3082a0e749d086150b923c32092c0b51d2a2ddc10e8617024a2dc210ec04f0c4d04962c1922e816b02d43fe93a1016a1ff406ac04f01a9046e27a8f3f0ef103565bb92b316e102d6157863f0b4a4a82027c6350236087459980d5173602d4092804f257625d40de83730dc21c941a390c30c850d1e05a8635043a03545cd83611562049402793c902362ccc30385fb0c8217045cf902b12ea06f477a822313dd03560008635043a216c09284f109b2035207ec4d901f90ad631a863707164bfc21490988473129c5c2421d843a049405a86350c6e0ad41d5834709fa13141b08c3f18760e2402785bb0d323ecc622905b047210b461e8c27081e3d649b44347809e0cce2dd8642856b4104027421d824a472c086812509b6209423d811b016a18d480d865109aa13c40f4816f183e0bcc089821d053b1854115c00107b9087645b8b9a8253136c07ec00109e23f7c06acf3f2765013e05a836506c2049408d82f30252013c06a8b3501fa0ce410e8481067a4cbc07c936b069508765958137183103f6027811b01aa18c459a40d58c46046c02780b506c22a5c09486070bf6274c31287630d8a0c4c10e822306662cc2027c129016a0bcc1b28361024a046c15a822b0a92172429a92c3276618541728465090203f48058c19185e311462086e3009e0fbc213829d01aa175c1b986d710be065433a422b856a04a405a836306c2046c11b86230b0202d42fd83470c4a30dc105876f06761b8c0a8837105721b0444e822b13e10d1e2fd8e82856b04a405a83610c0e17ec15a8ab5174a27cc16483710dba1b24189821d0446) (ReplayFast.packedGroup 6 0x8741b2834702b608741b1800d1dd208dc43f84df279a04dc216c969164e07a40279199080f2e644f58b89155a23fc1118121256908761a38efd001a056c1a3821d2792248c20385c10ae223d494f440782b61e3c006821d0f26101c26d847b02222d748e584d4880f3dec2dd85a306d602a415492450be908760068347206e1e3c218815b0f3208742d88111080e16dc596842f152d101e3cc90370b6204442db842d0f424cf415f84068f432e645c7879f155908760ad800d08621e3c3cc834702224e5c31e821c8f33013c57689c1239228ea3c7c3471dfa1e3a1eec5bb0b460f723c7c347206e056c006862d0f1e13e426f81111f1e149c8d4836a885b24e44f48159085916c62d890fa886300340ad8347232a10c23c9c503034e444a217c159085e1e7c21645b792b616dc4a544318f164f342d387931dfa087602784310f321e8410e8b2c8f431e640ac842f154a3ccc02789d3233227aa217c42f16611e7e0ac8f32885b013c4d889e713da11dc216479b8b76190c0d7836b055e09da3ccc04f12e624e44a58795a18219523c9c04f15da254c8cc8af88f1f18b432185e3279d1e2e26f887e8f1313a423b8ee4823f4f3408f478588824e4a08fc4e3023d1d4e27c89368ea343ec0d78d5487bb0f7413b435f82b21c420adc35f077a056a14bc2231ab23f8c686415b801a043414b815b12061d4c3a88afa8ea70d4c1af4751801a013c3ba86c51d7a0d7c1ac8ab527860d0c5c6815702b24b8c5cb4297852e056c4bc474b8e561cf490e435f86be2c9a3a3d327017d0d7e1af810d00190d7e5ba829706be013c8dc87810372230a1afc97706be24e2369c4e708ee0564369474188f21b7a391c61320911bee26d89888b6f25c4458838b12d916c60d791e306d5162605580bb03c9145628280be89db0d6499d868889d7141468744c998ee163c99742d1a45611e416893aa880f29645178a550716234a1f4d0b71b310e2e0e0911727850a5e088800c850b172474341c78492071a06dc0db05d1066e307861327b10606391864281ab4cac344400d801a0d4c06a416589c2066a06acb69164e035414b8165001a013c142818107d21d74393840709fa43ec81c912707164fba203c04f0dca1c84272896916de18fc203928c87d34cac1b28f7f05e6169c43f86290d82139427e92ef09024cbc30a83e926720d2414782170a7e3f3c8994181a6563dfc17991fd030212e42dd85130c8609dc130805a830304241b28f7f06c602fc06085d50b4e060431480930d820a54148820b048e2dbc422884111f62dc45b98b6d038214ac23a90530fb21cac390873d26e614542c484eb09da16c437d44078c5a139c2ef8642850b03540b28297001a0a142648ee9080d13267bf804f0b4e1b043ae86e50e4e1c845b8913109922dac27385b6850b00341b08284880f29440278406850b0d8c774823706ca042409b8b6b154a278c47d8f0b16e100060008284824f0004093432580020c92397c0011a6d19a600086688e47000479f40c58002031238fc001194d1bfe00092468df3000477c46f780024b3237ac0011d091bce00090568ddf00047ca46ed800245ea375c001220d1ba60008b488dbf00045aa46dd80024e3236bc0011a051b460008dba8d83000462d46bd80022d1a2dfc0010b7d1ace0008dc28d5300049aa46978002371234ac00122b91a4e0008942832300040c8468b80024a8a344c001252519fe00092948cf7000494b4679800249d22e2c0010b8919de00092648ceb000482f434f80020d3a339c001202919c6000924888b7000422d466f80024042332c00117f1195e0008fea8c9b00047b6464b80022192323c00120d118be000907a8c530004797460b80023fe2300c001200117fe0008fa48bf300047af42d980020b622eec0010ea102fe00080be8ac3000473e402b800200aa23fc00108fd114e0008e7482cb03540b28297001a013c229875d0dca1d9c3908b771e0239cc2b084e709fa13248db83611555158687d8361155d114e006816523fa114c11c91b7172d114e006836108a50596006816516ed13062d3824e81ab0004006829701aa42cc1b18f7f06ca02fc26084f50ef22b341b0912b1bb616ac2dd89e316e22a945b9852b1d661ce439692af071513065b5800121663dfc1b18365017e118c17993930ac240dc2db84e706c213022dbc4730c860d842d589e316e22a9429587d90b6b1ce475945618b8215c48c8862f235d035606a8b26891f00042b040d581aa0a5c006848f16ed159e2dd825d04ee190a247c547009e1d748a38b6a82cb013c372875d0eca451c73983611551035614b800d02ca23ec027877b0d2a1c2406a823912f206e4247817f08e211d40ab92ed172d0596270889f208205922b0c4f50ef20d942e284631985151e00082f3265613d41b1836508b6330c83d429796d20a5c5934531837a1d6208dc001023514be0d88526852f0d1c81b8297009e25a49bd88fa892706e41bc429796ea0d1c0068493052d144e29d920a852f0d940848363052e47f45b788fb13c62db40e082c908ea1f648ed42979dfa04dc5b78b6b154a23ec4f1812103820b2468c8c7b19f10606000810f1efe0bcc2d2825d205e0a5c0b4822b0302167a249c493068d13065528ee111f5124e006849306c2075225fc22b201911560de840fa2e6)) (q (ReplayFast.packedGroup 6 0x302c5f981bb024204fc34186810d0e1a44386872902fe48147828157273a300a188c13f04461a043628310924f249c572812117dd045e4ba9035021a2f841ac835315d22c8c1779013100e4de43638c03062a045c19e4975a06a2fcc0868be108e625cc1a98b2292e718e48114971866a0784422496fa06a0cd48fa496d98fe0f8c71547238e460c2a304c75f0e620e8c2a08609215905c61b484d906c213c49d98175087e105c253802702e123fe47f896b861e2b024b4c2bf185d259603f90c891ff3b3430d86250eca23fc086870320263d0c31b8bad160e2eec853820b1d6e258c8288bb492c7052419e486b8b4e4f523fdc08300fe0a4a2a3c4f50a8e02b40e8845d0ff5151e27a85471ef51fee8598acd09ea123c7bd886b26c21fea4afd25d0969256e29f869492a7465c958494b9f5218a498f80be873b01e433486510e5e0e74015494381fe1852324c6350a5a15045658648927f17bc6fa829492730bfc12c8937869624f46fd4923821223fe1878ac1061e23fc4874901808a448a47fc901061e23fc9c0897c922b082c2fe4901861e186c312876f0dc623fc48089ff23ee2992480c30f11fe240430d86250ede1b8c4ff86d917992406187889f11fe44445e148ff861e2d0247ecfd9096d23ee0dc888a91eb0b0c70748ef8242268a469c2bf14e5230e1618e10916f0f4490348b18586292a454c1e9115a368a400c801042e016a452c2ef2751228e26c887e8f731ee408a48a189c2046a44bcdf50be919c607d83c70ce11456283851491274d1c1f18c8091230484447d2eb1a79223631a875c911725940e0898a909b3f7c426482988ba20a20adcf7f02b513b61a984ec80b314e402c439187224d7a1a2c0e71f7901e6013900480ef01e403b4173868a05ca444c639122d013631c8f2880170134005405380a643a2442c2f126a1220e31a90cc9103169499a409f819a027a002c2a3000921de11f913887c338a471683e11c6121ce0238fa290e314dc29c849c90d713d43be81ab22ad21a67218e130bae39223d4c4d5082e02ec82287a890cb17ec3ff40ff8c2603fc97648618726217e02383b290bb19b43ff485b8226489a42cc5cf0d11215e1d490488f471ba43d14855a16a120436f485398de1b7a317c36506c618ba2fdc6390bf6181431a8f07161d0ea61d4849c90a318e431a8b06909f11f424e41cb814e072a426c4f120da190c2e886ea909700a41cb845290930f3c24084eb09fa12dc99c8131108f009c20b484582aa20b409c48438c3626da3acc9a10eb2275a420c45708be1a2241bc437251d20ce8078778905b03c40aa482989f24f3a044cda51b4232cc6ce8d9f011233ca413c6130b664f72048c21901220a52411c403080a0f241d947bb8b4e1eec93c434785e60d1a0ebd32b01aa029c0eb8664904337ec765481f8c7218d44e6481d85b217da30bc6170c4d20663f986268c2f186c30b8abe902f42cc1ae88158cfe19923f9c6170fe5204601380150229203e0d39044901b0f3c404c479275513fe27f848102d6474a402c0270906481a401c6ed275503ee30980fa90030c2c08786708ff706bc0d584b48fef0c2c01bcddd269d002600480368feb06f47a447f38c32186c56b47db89b21f6a3f8c7bb051d1fae75b810d0675059e934816709e23dea1a8cc6f04650d3e19a8351069e1fa60ee86648fc718e431a8a408fbf162429247db8c1e13c49ba93b28fab4d8c7e186428fa3172c20a40f581ea04523e6c31d04111f2e27a85228f9311fc24d45ff8a4217fc29347c7815202f423547c5a12e3bb423547c381563e023e0c44323f51efe15681b9037a247a3ddd19b05211bde95586f71e951ee676e80f4806f010c01b84048f6f010420047b38052005410d47af83c240c23d6c479096d1ea6889843d09a9072e0e584dd02ce306a27fc48109fd135623d84db01e706a407984d48f4f4f0419447a388fe18523d0c48327cd1e661b483670ea51e4e9cf86148f1f11ec30a469788fe1a5a3a9c45908c202fa269c3c909164dba009c013043200fc7ad4489890e122420b819d09a5192e00a864a8e8f197400645178c7a145c2f8449d82261272379c10b04351ace2d3809104320a4a2b2c565096917ce3078563096d16de31e85f28acf10d49c9450b8ac21012218d06d06ce10c20bbc0f302ed077e0ef86b2897f3f3c200449d820e00aa218c7530ac21d1a217c4e102ca148427c8560885b19a435e42fd85fa496a203c2f1065a0d1e2ee830a85a303cc08a421d992649ec6828f451c45056e179810f205e05a425f413788261662094c1ff0ad1047e0ed8ef30de61e92027c50b1fe5003624e83471dfa00340ad821d068e04dc094811f09b621fc412847b06c60bcc81b8113276e16cc8208615213a07a4083939725ce29440ab86e9009e274c5978b2b11de256c10981bb19dd013e02782d1085a40a4203442d809e25c48d588b085a3013c4f59199127104de1a39037043a0d1c0ad800d085e04dc9958ee90c5a11e416882f306ca37ec84e85130ec24eaa09bc21d068e056c00682f306ca04dc218811f1bf60d2c0ff8ee9085910c610e834706ca056c00682f3085e137c316863f208204442f58dfb1d96294459389e304260afc6e3442f843a0d1c0ad800d1dd2159c217932b0c5a11e417986151dba481c7e78760885f) (ReplayFast.packedGroup 6 0xcdc82085a30bea0ec47c68e4f06a63b5a2cec1cf005a08741a6939106f60b3e2d1883b07060c2c75b85e524de0b3a1a6c34d039e087401685a30b3a16fe0d080512155167616e8036869b073c1a6821c87631a742bf42cf8c22166a0e7c2cf066a00b410e90410b460ec495693891d6e184417b82f50216058c33c859d03ba07840e785bf0b32104c272459d8b4620ec1c185e524de02121d8d0350c4607740f08045020616742bf85a30b720ec434c459d8b460b742ce4623866a168c41d8383008a040c2cec5e507590ec693e85f4875b448c042421d948208746db837d12e108764b783bd1482291c6499391255a08749738d3d027a23244638ac711a102162cd859d010a08aa018c6310b0500b601890f700590cc64cb88ef117900b61d892ad00624e44833802d24f60eac187d1271c8d026e1d58a2f250500b61d8802d01360df475b409b805a233401883b127224ab4187826906620e041d682a7001a267404d8cc0875b08d4118855d0172003432d86f6866300c41d888cd272209a401692ad061e27bc78783311982419c92c8997117a41e44d1433190e617bc847800c854f0a9c1988c6b047e371a153cde5054e36f20fac1f5047a31241398c7483eb36f465e82731bbd00b60168859001a0eac187935312e606ce2208fc8805b0ec4956803127220c3c2f7906710b20c7c19b8f8f119a0db42bf854903660bcc3ad91cf145e20447c68349198200b452841b3806228bc42c833707624ab400688cd00624e44134857f0a920c3c833831f1f1e0db44088f8d075a00b62f78cc12326178c0168623133a017c62c81f503661dda4cec9ab243e268242cc3b1255a00c4187838306160b842f290870c2618447d18015077a15fc2b7885907a925f693c81730615233618783b100624e441a9923a87630c241d8488fa50600321d8c3b11c6d1eee1ea899d1d811e0e00686f787564d4a0fac05f24ce31e463a8c9503ea321a1d8c031076200da32dc5e900a10ec61d88031061e08642d383bd0afe196c804855301e9197e9a9800c8cb73a4c2e1c0e71d82119a028ce930f0500b62ea85e31f26464c311802d18c631e46278c75192a32240ca805087630c3c018834d86120c1c41d87f685a736ac6b98cd3038632120a2c41109ad0256518800c80630cd40188e3680df32b437b4031866a01bc01840618cbe31c2018c335061e40d401892ad0616184c085806107060774988817324b249e404a8cc1027326b44d18ac71341018619a8031255a0c2c17b8139111d00c60188353101d00c6022830f206a051419a838303ba0d3416983b11e1e49641838ecb103e00c44f28ce313e500c619a813b06da423c92c85d50bc625f2016cfed05360184016803085a70c1c0818045066a0e0c0ee8cad042e0b4c2ee857f0b8614dc4f4856e869b07dc3a782b3069a09ac3dd821a828b0cd446681450cb5233619a888f86fe055232fcded07ce37ca311ca0518e10b4e2d382dd0c9a1fc2030c0cd047e0b4c32f8060861f0c3c31190f6861f0c3c1b68623148e4ab49c88a41192638dc4bb821d119a26ec507888f027a2ce2525c04701e9291e9368a41877a160a311c2cf0b060c3c1b6862312ed28ee4c98be116464eec60143b195360ec2518ce4719264a0c1f3824d1cc928be1268f930a6e005407a4a2b87ce3e4c732475b85e6473c02382d0861f0c3c3ad4a1d860a4672502cded07c637ba4ffc0a90172079a4f8c33500dd1b0e2d685da8d4f3dfc179872e8cb70d6442242cf866a38da001c0cd05360b3c361865b0d4e000a4f7d2e705e21a024f6c21b005207f48ee49eb87aa4d4a3d3c35705e21e9a037c0391d1201bc070838293d33f3c75a939280f701ec86348598162216432184412211161663a8c950b0a32224f3c3db26a500c60188cd093a70e044e6d303086e148244dc89b190127061958f7f03a526de4688a13137a26dc0908d2e936f284c1dc8a2493634e4c4cec4410a3d26467188c8107ce38a24b9c3052725240e5188a2a9123416c84686428eb71d6c1de8891171a2e1448190510e161a1c4b9832b13e64b9c55a812102824e441848d07047a09046858f451a3125ce5c28b8d08e626444b9834d15f526464818b8d25ce41e455a498b8242284a4c4cbd702422b42448c3bd12e20cac2c1921f12322f5c4488ad092e30ef48fa496d92da389a492c92502422b8a3adc75b066a43841ac897101c2042c0374979849229ba3add035066a25e4717875b173a2f748e28bec8eb71d6c226800c92f320dc4bc475b86b20d4c5d28aeb17ea2f8c59284730c420bbc31a852d0eb525f671c8c7f1c1e37a466682a3019a4cb486d4979a7be45b41c146cb8ade44243658613061525de5a08975877a2f3a424c0e708d51a0618580451d4905fe1e780fb09660c2c242934e82af0f2c33f411786b2045a09fc5630651045e08b83bd17c204fc574817f0d0104fe08b83bd125a2fcc1ac8ae90242264c09f8be102ae229c1ac84df15d2188407e818118060d4c2738ba902b22c8a0abc117077a24b44c98bf306b22ba409f815717c104fe09088a720a23b8438584e70d0e04fc0d881bb1816210429242ab8556174a394d06d0d23210433f85268d03264c1a98b2306b6203c1e18c0309fa4cbc7ff933882ff2ba44c9835316460d7440783c31092300a0abc92d1326))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12623c8f530092034424d404988f216dc32084b08063324c69e8db719be35fc09e81c2805b00c4016810921ed00c61de80491c6e00b40188111021e0c147cc406382220eaa030cca9272a32da018c02d022200c403081db0f4a29ac21b84690b0603a46498e471ede388c682912680c300c423280510093160c018c02d02220eac016810900c20254037806300920584018802d00c2025431f811f001a2644066856682c301844474063806200b40308095022218fc08f92ad0616003417a9283019a391c89389dd00c6058204ac03100c2025443f87b30b0a00320b0cf450bed03361268f910bc202a44134095805a0184088800d060a4a0c2b38e47224e018c1bd85f680c74d3493d406180c200c443f8f8f0f6606cc0064061806200b42ea836d02220ef431f8f8f0bd6177c0068043a6a615fc2a4855d054e01848938dcd1906392470991150546033435f4031808600c401684dd09c60414087818b10762472021c309006300b427192ad0062018c18586132622010a031c0310c7a270404a4043a4f60c3a018c02d006200340c58f15070500c61de857f138200b4271810909ba041436e8305006200349a98fcf0fdd00c60c68e4f0afe138c27084dd0c7a178c2f78751097246ec0068f1319822674153855d00bd00b6016810d21ee0584016810d00620cac08381350b72090403189c11f12196c43f849d00860e343a385ed0661196e01684990b7300b42dc82410936003423e85848b7300c44e08063048218f404ac24f012904a62dc81290d390906120800c8c6708f4002424184823e2401680311382213c12081070c661ac472e802a8c6700b424c8240871f23444c589bc84830904031802d006200a417a8337071e12547c781b3a6a606cc1ea438fa3a215fa120c031066e00b44e0857f020e0e3a031c00d00c63e24120433199be388c6ec8c931a7a09d468283308483018c01482410b0b391c9418a2b19250906319803080bf330402f8c750b0a31243738c6a80bf3fb402f82411ba2236a301c9b30b8704844fb4063801a00c4184802d0062170c319806322c619741958235021a041c09a8337073e119426f89d31036180a031c02d022600b401889c1109e041c2e18633065619dc01586e9071a08cc32e8ff708ca12644e9863f00c607fc9b6828d0b4216a2031c65d08ca15b421c93b119be3a840318db68c0726dc30187f30c49180e3b2872d0a82180c3ff4633866e160a2e1c00d006200b44e0884f00620cdc016904908ca18ca1c7c113060a1e8a0b0c309006101461a8800c806300b408690f7006200b402892ad0616184c308816120824c4424c83bd071e15e62bf8094871f168c2dc804e82c300b4028811306164ab4520879702c2167463782330af105860288eb700622904016904306e20252028c031005a188c820849900a101be037883a80a3188c016803100a202542dc869d02264aac89140518c4600b40188631022601442bf91230d39014608685a3209601442dd9008809348b43d3403180924ab401680310b3a0c2c1c783bd02c2137c31f82f5093a16a41c686110c264c4471b85df26950e3e01681610e4601260188a9d02c20d643a78049005a137c08690490c1e11f4318904b071e477404a438f8bbe15fc7c7856f0f76149a024c031005a0e3c024821b060e125c757438f805a0e3c0b0459d9efe058a1c7d04908fa183c31883590b061d3c8ee83d9113600320b0c02d021a0584956830b1d6e4b9c30982f502c612742ce865b071e0e3424c84d5001a18fc33c865d0bda170c1c146798bbe17ac1c18ec11d7e190a32dce370b3a00b4006810d00a2423a2cec02d02c20c2c17a92ad1d6e058c24e859d071a0ef40068465277d195e46f8a7d146e29145408a7506be251a319c58306a3391c64983e71cc905860188a9d0c6600b4018809502260d42077cc57189e32246248c831922312c63184bb01de0582319c0310f6618cc02483ae8c6718c42bf8031005a043431190430226086c31983831d823a9c87d46338bd618fc24a8eb080a317a42f7921b00a20e0a311c63123e90d467b589ec806300c44be83510afa1e5c2bc417382e60e0a1a8c02d0062044c4be830b0c4618f41a841739b1605cc14643518c264ab41de849b0b063eec1a8462386160bd475b928b0c4605cc147462382264cc2018c02d0c461e2c018857d0c6615e2311c217005a043431182dd0b4e20ec0d089ff1d82079c30580e705223dd42fa4623806215f404a91630b7f0034232865c8063086410b802d021a00c42df8cad0b4e20ec23f806f209606842d389ff1d82079c30580e7052217d40b990d68b7f086410b802d0b7e3eec4b0847f060e195a2dfc0310432085c016810d0b7e18f41c181a10c46041c18386312092160c4f4835908a5188e10c821703ce028c3e445bf805a412c2cec4650c620d362c182cf93220032018c219042e00b416e82870062412c0168465001a1974083830713d100c616e803084e7363c6858def1be237dc6ab850d094212ec5f2421d9a0234241398c9c839f27c487b402d805a43dc4f8802c813739b45e8402d859e073c016821d0b76168c2f8809b00190b3e0e7802d043a0b3c1a685a30b7d0d3616781cf069a4e44016821d05ba0e0475b83bd24de0ec2167c21d005a16ec0e7802d043a0d349c882cf0b3a) (ReplayFast.packedGroup 6 0x183c0cd856f0882162421a852284eb0d5c497406180c23a6413a83e8806700cc65c802f18910f9e6d48db307ce318a04dc09b0786390a2b5d08d049a17c22a6c45f0a4d068e0d181e50a4d0ef608983bc80bf017c29044f389e62c2a2a1cfcf1d6a300227dcbe300362fd2279cac514ce127c5e744b38a5615348278542889b2f844bc8b108887038c23542b5987e0ad461e4439a68622621e9c293031a18fa0e8c1af03a10a3e999828e87870e8c5d8422f845e06a21dfc1bb03722d821dec47f10ad0e56295918486af2bac0908bf486ab25fc5858ac5177e1a3c5a2434fa18e414c607434da382408a195d05317910c96344880f02890c3e2d48182828b14040a242d388261352167c25107f9090660083fc83e7172c56941e795c626340ebd3bb17f5073e27e932f0cd24ce420985930da105ce31b86391639058631b8639163504fe8c48c12806b00d41df413d87920e4c3db856a819b0f3429a9074809318442e58643087a1682018c30b255a19c4001c1cf000500b614682950b4a4d9a00acfcf0965000e1ac8031005a167400a800303ad00c60018622802b00c4001802d002a4df402490e105e203344428681090a12cc08f869a819b216c9c3409d8d0211e47c3404986fe00540188003005a0d5c04e92e105e24df4956888501ea1a0400f8329214617cc09f84f30d1500560188003005a0054024859d0706078c06a404980920052031c2f7026100560188003005a18c400a874f0b06018c6f1832307564fa2031c003005a00c43188015019a160c16d828720960eac03140cd800600c406690e1002a00b418383230fed033600a859d0062000c016830706fe03342ce867b0fed033626f85fe80c700344c8846908721de200ac0030616005403183831b160a54037c5a502e5018e01880030c620dfc04e80030b060eac09e93e8802b000c18582f50c263adc018802d0c62167400a83832622203c76b868d1e1e13bc2598063270e160c4ee827100dd00562ce8003061618443098eb7006200b41b691cd0552203c1bf82e7014e0c8c33d877909ea3cdc07a8a4b096e00547d6813d0199027626f809c827f0bc47b58f030fed00c61ac8030823f0bc407a8681027d00c600186310061010e2329127023e390a018c043006104f618589dd05ea3d12021c04302c21604001810d08ca00b409e82f305ea058c006849d10120e344c8413d808604f4089810702c2000c18581e703e6085c7e786b683e747ac3d983d683cf010c0b085810b7d0586001813d005a010c2328113020e058418387411f760d320b0c003210e00b418582f50b0605844ee87e7093904f609e8031808600c20ecc64127c61eb20b0c3d1046504f60868003027a058417a8107021a010c2328003005a12740ec858110120e3416741d988f222da0b0c107022604340218465000600b41858583027a1d0489d8de3001a047c732413d814602b40f38382825311e49da4043800618c41ac804281a31ba42b74063808e31ba021c04300930b84016859d01a9010e001802d0086018c956937d05e23c0c09683550092434c916406380060e0c02181dd005a018c0b180d480c70e0c0ee81a1005a3dfc179834f1d6e1a3403180d107a6110c2bf85f681a312d488d844509f616f4804882080c73e4492284b480870d640214049865207dc19286ed0d463f3c9b792508087000c1c181a103ce028c016868d0086011c7678479020e4eac42980d08087000c1c18ec10ee6080492c908f13c5000e02480630092000c021838109c202764e6852680bf10dc234404380060cdc016804924560764018c58302c1000e024806300920444001813d066e160c2ea80030afe0124088836d0cbe156400683090085000e016804913822284232921b06fa04a4001805f1f2203741848e4f005a012419a89c106560db408283051e6e00c425c8c7724d23f3c3fc824f24a100c6087810520821bbc0c381ff0061017e447800386fa04a423283371f1e15fc2f185e900be15749c280dd061201240888337066a486c195836d1e6e000a02fc4650d320c240248111066a0db47c6829509723c4c006809d00be449a094c46500920cd4195802d086607cc120839507ae463c34e859702510906016832b066a0124232888f03e710cc6368f8f09ba105474a8027240d07664e081d8806349ec01840cda24e033416941d985c20352024c37b0091070e74c823d0f0d06ce75c93aa83171de421c883280930c24024416188ca04f61d58050812b14d487c406f934a2684498899707862662024c337012a160c0248335065600b409e9391075601bc0f1868d001a0d44750923508d101be1d5858306da01ba04ecc831c2637340f98e04812b025409e83ab066a4e44195836d06fa01be7a990671036449c0374095805a0cdc2bf8acd009101be04a806f007e09b404e413d80920c8c016411f93f61134500404986fa0122066cdab190a04f4694409f8ffe26b2024cf53066a0cac1b6804927223b3c83382a7013e00fc04e826d224e01be6938c831bda384c0378da8813f0cd41538ecf1ea60db489380959a4e320c6f68e131b520764037cdcd053604f404f4003854e15fc89385491a4e320c6f68e131b52076409e80028093044c083802d08f20c144e083370dbe15fc23c804908ca0034037865d1d76126a037c49906a1)) (q (ReplayFast.packedGroup 6 0x2736872857b0006044c26f854d0946280c93d913d066115360a6854d1e41128e3f98c430c4d0dbe19d814f0216040c00e836f09461e9e47f8b45140627344dd44a39f62168c2dd8a0f04561e9c2cd436f821a04ae2bd82e502ee43944d587b7094626ec162812b1339087609082230439071e47f880f038e0dbc52849b5936a293a195c57b0416294c5a28b0b0c721d7c3988a0313de0caa529c7f3186e189a4f7c2c913de26724f2c2c9185526d65518b6316a62bd4177861f0a5626d4867436f857e27940de933d06de2c824f2cb1f13ca302a528c947149e46645404a47941e29062dd84c5208128f611a81ff0406498a515ca030fe627ec31287650ede1b8c51589d5145f06f41b94a2ba02624d2507c4f31f6528164b381c7928e0afc0e349ff95c630247998b1e936f23fc40f89b7135927ce51089e1128227449fb933c93e323fc5518b6316ce3ff45b249ef93de2c940cec19d181927be1648bc7037a0de436d9013161527b694689cb0c721d72246c4d90919279603a8c088feb0f7447f866d168a26ec5e38a03057e18ec0e386e30fe927364bf89cd04260afc90b8b0a838f25644a881c71325273659189cd15d1278e4e68b2293a728645058941137a4eec4e849cd98061e7c60749bb931626b24dbca27137a2744124909e894705cc5ac89e1149e2a8c5b18b5315ea11dc10984a293571fcc4d0c6e70c4d267698c8958931728dc5418a45128e1e7c53e497d95be29ec90c8bfc91f323e4591497997b62b445ef8a0b0f3e2c422c7d16118150eb66ee83ac8a4713c426c845d06fa148a221c35b211105d680b85a902ea163c9d9417589b213c41ae817488670fec2008433088524b63f985fb8c4a1d9c2fd875c86bf302c1af892c92e7082c1ee895692e328645708bff163a29f46018223049237824b7cd450e0e1cc41a7496196222b445ef84a317ad255e4ab8913178e25141af89610e56431a4b0c6c512c22b845ff8b1d17d20bbc30f93a892c31c34562920517710d7e5918bf315d2264c1af8c0292af19b440c49459432284c4de894106be274249ec22b010924be17790ec924b206431b863913912486811888317c123f63bc84f511f913be4418b64834f13bc0d3877c923b17242d28136872f14d42e48f970ade0e5c2454701901e2bac5fa8c1317c61c0417784730c4214b47c248f99582264c9cd8c02904317249918dbf04ae20821aac3551225129e83684a690a72d14429891291df4e3c2b448db8dee33ea253c4f109b224842534593901e2d142c98bd0919b097449b48b7924a2fb244cc6530c190d360b9834c8ea320449c887509127203c5888ad1089a427a443c8950036221a403c98f17e22ffc7a68c088fa31f44403898120a2260a403c83f100e41445f4483f97ae2f6c7a68bdc8fa32c448288b148f6f05cc6088bf5164a2f8c575870108e61eda380c995164a2bac9cd8c04878328dc522894714de29d453e8ed102b20f02375c369017d178631c8c1f12ae23b21f0ce2d1c52224c1f044cf899e293a2e3cb6513262c8c6018be1253a24b2279cf13055e1cf2268c589235243aa24fd2251f01105e3bc84f52656171c2f0933b0dd50f0e24f91c109221c0475e84f281e703cc20b9201017641142684239878608e239ec5bb0f15128e17784a28cbf18dc31c8aee81370eac0068465013513563d482cb09a916e6489866d0b7219dc3ba865f0e7a2f445e58b0b23e62f3a3e7ca75003629ba3d8c7db1fbe1cba026c7cf0f6220c441f889903720132042c0850fa2167a27fd18f09fd188e31190f9272217ca44dc60f0ef213d42ca8771096122161b181f3017d220600683d7250521ce006846507ae034a42cc4851dbd127e0b98ad117b62f5c5ef8b11093e409c3dbc2ef0daa183224fcad117c229bc24f8b1082d713c40b586130f6d211e12692828e2319dc4c1898d2306261232fca7514fa460c54044cf946e197c5404489978e2b145dc8711177d067631c91988097012c00e84f109b2162424484a7099e211c0ce4853978e2c2c562838b17711c1643f85a7031a0a5232ed1e90eba1c1432e8bb090772f3c44185ad1795209e6c58df50a4d208627c836a8fdf1fbc407c6390c6a2c8a3f7c63b0daa13ca2dccb670b722d8a3e4c67724451eee4b388f915ea2d645a793d716c11ede0b392ec8b2741dc2c987808f5b2c944978b6715d62fd41c58c0c8f4f3b5c157836b00523c422c9c59311bd03c601586ed01e212c23d2c2f3205e061464b4797910200fc64b478b9f56190a3c3c3930fdd1dde53c88668ee719b4313475b8802223a3a8c53f22bd04de0428083045604dc01544c5898a190a3a3d2db0c851d0641282d385a61272391c7370ee919e60e086788be320942f846f7a71e36fa0b0c6390c6e058451e8aef12aa14c458b46ef89fa0cf40d58f7a8dcf18dc31c8b008da311ec26d811101e51afe23c8305020e044c14e46b78c72185a1eec5bb07ba190a351c2ef0a5644d234cc637256519ee2e485350ef2457a33cc1b9128919de0e081b91319197e52288df071629d232ecd45177d196e22e84df0345188e49b82070be7473c2dec5bd1bf517c6115878e800b318c6cc8db91b1e36bc6d4909507c600121dfc8f9077e259a2dec0b904ca24f22dccb651676293a2c9c1b9128d10d61e780fa87d32c447708b1486af) (ReplayFast.packedGroup 6 0x2c8458e8b15086711dc876421d843a2c7a07fc0ff0011104600485a520aa1042213c30b042e1272208c0090b4a412c4d581730092071c0018163021a03849d2857b06220a5c5df834308222b6a1a1cbbf05de0d0c4c1898f117611dc29584138e2648121a1cbbf0ef61c747a68bb8852f2fec510898d15c6302445b8159052d0c4659089d1152a256458a8b1f11da06ec0908310838f05cc0e3821d06862b6c570841180fa25421a1c21d009205cc17782f706560d0c1d6c983131e11dc44c86548687012410e82f7060f05641a18b63060e2d4a1a1c1bd0d990cc60de83be865728945098941060f14ac3c442f785de2ffc4c28b59143208be11181bd1de908765fd8a21131a05644ff41c79642274454a895915ea2c7c11181bd021a0cec0f4830b22763632093c1c7160103fe2d2904b01fe1fcc3128765024e18dc40c4127a0262a3207fc7f301fe049c095c7f31ad5049e3f981270c4a1dbc371812b038f18dc3ff412b95de28bc4aa41278fe618943b287630d9e1b14093812b068619540ac8986825719545fb4127a6122c5a07fc0ff1aa627244df89c708aa24d207fca151396283450d8f010c6e11dc35140e18b76023e1ad835d0ea64022043c33b1c6d01260248adb0c3a2b9a024c61f0c422fc2004c22f009200240438a0314ce084c1d64087824e0bd4024800904d208bc0e381630c264b5417b810d276e136c82a8135035216a418290e50f521044192835d05c2199406f8c67135a0e3c043404981fe08bc501804914ce04ac52a4049845e03fc024810d011d01260e3812705ea3b5c02484270af608bc0b1861325aa0874344830701c2280a117c32b0012019e3f988d912ae1f8a004c0ff038e058c001812705ee0bd43088613084e1e34117857b0876104c01582d300120cd403387c5008e0ffa004c135086600248c68dcb27ce425c198432b90ba071c09382f51dae0124213857b02c6184c96a8925043a1a2418380e193ba03840e240ff838e058c10e8817024e03fc195845914060bd413481c702c6000c309885725aa15ec4b8896114cd11660e381630006049c17a84271dae15ec02483050d1219fc22f838301c23e02195c7f3024e03fc4d041c788b20cac47f84d9136e071c2a544d991fe0434429432b88b2049c30992d5084e0b942bd830509b20cac0e28a0289b30c142bd8a5285a70bd41694459824e03fc3d3812701fe0bd42138ed705ca15ec22c89bb060e43941384459843a049c213857b05ca03fc30992d5060e0714492421d860a049a095c72b0e661c5438487d0824f0874095830b008a082c0939123043607f4931892d0887203c52343ad979e431c399870917621244199c4731771049e09583330616011410e87b3024e0434221821b03fa498c3d4897286670ccc095812708b213642a58a03075a071a2a5c9e115ea2d3c31c89b4875b168c2dd885302160eb418544d991fe283c21d8a3d0b76185c35b8c39184630cc2a58add16191166093812b06560c2a1f0c63900350dbe31286270eca18e4302870309222712199c127021a0ccc429435583d222b41c78cf2866704ac09383550da20dbc08688250226041c47f87f30b76168c19982d30456498c8e583ad0a06097c3a985f505720f843138639184226fc1098a3887c31fcc31287650ec61dbc39686c50dc60de445687bf219e229433c81bd115d0dbe08682e50af60dbc3d684cf118627ca1b7c91506150d5609387f504390b9e47f8ae913c6264a10ec12b02eb15ec71b41278256049c001821d09e213640ba92570f5e1fda10ec12b024e0c2c3d98ddd02c6000c10e82e71d561be2173d257105213dc40a421d824e058c095821d0fee07841b790e0843b15ec09581270616011410d81fd0f661d3c0b18003021a137c825854d0b5208746f184a3140508762ff8c5d03c60b9a093c0fd024e042c22c9123043607f410e92630f4d0876095817721ca26ac10e89ba824f04ac3fb904b024e168c47f8354824f116409587f709be011410d81fd00421ecc2bd83e10a9a049c7b143e18af6116409587b3008a00341ec83af07c11166095830a86df21141ad835d23d64d72139c979130108760b98a0305ca2d1415f899d198a358c0be878082570c241b7812b1382000c9c493a5139a09cc22c892721ca0c249c492eb09aa4e441348a0314ce084c10e8dc104922f3a10ecb21152a23b410e8b14924f04ac4e0800308b20c2497587f30c4a1d9439688d9124e1f8e3f1862691b3207c30b48a591b229fc5388a35114a28fa4abc2130bf911662d1895708b2118434445238a462342493c213219e341c863892692af16ec1bd85f484e70f7442e808f8cae280c109895680db0a9c0a6806d1e420fc403580ab08321424047823b04e637ca4e6c36f02560c249c493a525d615ec69e894509460e3a4a2cdf91bb249ec11d8fb51c45148e4a28a2082570c2419d814f021a04ac29189cd1456291431c8a50945728ac1098b0b0c72291e1ca8bca939b291c47f452385ca15ec2518b451616280c5e88639059229441098dc882571fd4095436f86120dbc0019389139a148c52b83dd0ea1295e1b7800306fa0a824b7c2a703fe33024b0d0270cda084c4b789609423282498b8a10939b0dbc0ba830927124bac4e689ef1406299c5d891c109221c1c3988a55a19e2f2a4f7c6e70ffd))) (q (q (ReplayFast.packedGroup 6 0x58629a8cdd1dae097c9508025091504ae17288ff0a6a172437b88db0ade04ac2c183ed0ffe18e40b08af312d2290a0b0cc2f1882175c622412b8ffe04ac31c89ce82571ffc80586390dc626644df89cb0a6224d2066c7ff20161b8c0b0407d801203f4172807d11fe3c4c0bb81c70336203c095880f058641dc066419b950e2c944ca8c1316ce30141248159057e356a095d1b9149d03364b38af516ca06dc5ac40738012033487d85c1267606bc039800306b615cc1af40738256033400490fb035e4e3c1b580bd055201cc28493b7021a0cec97d8355038a319c2b990f680e7043403941278ad215cc0cd4073819a002487d84f102ee06bc1b582a9017a02a49c7933b0b8204ac19d92e70cb6066c039812718ce1ecc6ee86f8824f27444a08a19071e056467240cd825603344078127045e0db4086834f0a46195c4bb83a78a5a084c8c242d3944226f44e88a1307162782093c00909be049c117c0cd025604342c941c785ca26b451389d112824fdc50c81b7849205646ad40cd801203340e3822f001203340e3812b036e280a0e3c5c90d4a14d416941b78b9214d437b88db05ca15bc2c183c907d60f341f8904319ba3b5c0fc810d038d04ae00481b711fe000c0b1812b0b8215cc1ae835b06bf1d4c2fb837b05b221c41e686ca8257002409581b7021a0d3c1d385ab0c86139c1af87730c322b54472846f129d0e9e1af83a71ad618645198ad90492220a1d3ca9312062a421afc61b0ee50d3e2d49054836f002409585350b921a940db82d38006190c1ae82d30a120cce1e6843d193e15ba169c2d30f1d0bde17b86391e8626ca17bc9cb126a11bc45f41b7801206dc117c4f30d3906de00485c90a6a1bdc2b788db02560b942c183c907d60f341f8904319ba3b5c0fc810d036e071e19d8c66836f043419d88a88257137c06688ff024f000c0b18728819b14d42e48dbf09f20334477836b00fa15cc15783b0819b172435284df20da1a44001407d9b7e13e42e493b30a6a23bc37b836b0b0615bc15783c901990026004807d024e06dc0b1822f0b4e0b741a185ab0256203c0e382f700922b14177833305aa2f2a199cbe117e6303c23982230a561d52095c1b7001208bc03e812b0fe6058c16e83430b56169c312876b22d22c1a117c22f158a049c1178b0b00920cca117c07d045e04ac3f98b07151218943b5873b160a3ff4584422f824e01f40e3807d103e20620dbc07d036e23fc56241b7801201f409381b7069e23fc1178b0a869f23fc02488a3237e0bb4562832b961625fc5e5879f177d0bb647f880f144e28944de89d11282286429982ef02b210aa0dbc07d11fe01244078127038e1b9439c874d13e206dc5738ae915d60b2436141b791fe06da0e3c049101e289c51289bd13a2284c505853305de3d82093c07d0012049c1a7887f0b4e412c26d81c702c6043416e83430b560bb456282f706be0b548b4871b100d0bde5908a9505aa2c8a176c32b1441071e004834f10fe136c2d3904b024e012403e880f043a0cac17381c70a5a0bb41d382f715b6462c57043a796422a5458a8b1d08ee1dfa195c32b13a10d3e093857b021a4e949738a03158a244c5e5822325ee34320dbc80f036e1b943ae86c70db61ce439389f112a60d3a0dbc80f036e2c821c0c23522763baa14fc22323722d8a0dbcb23164a1c8c7fe4127801201f447f8163021a06dc09385a7232a0b741a185ab02560a7a16ac52d255e16d214fc2d5151e2a2c4a488e1053e2a3216acb031ce61dac3b191690e1a2c64589920511d50a7e0dd840e824f01f42bd812b274a0b5431e81271512270c582847b053e041c0d487a9060a0b2a16ad055024d06de08680032096137c2d3882706ba15ec08983bd0a9a00a417a8217084e06dc14682530ac2127c9e741b785aa0e0407fc5610a4d01f600485a500fa405c0db8fb10b760d0c07f8b0b158a08be02482ef14062f1c4bf8bcb045e2d121a6d199169d03fe3f98d6b01fd0d0e047800281ff0c5c07f81b715121fcc51e89c5161a088c6138626836f0d0c0db804901fe0ccc56883e115b50cce177863917622f2c19990ec86872c2c0dbc12b1512002407f81b7062f2b1c57f41b78fe618943b5873b0af6271458682230a56153c2d58d51046a37e203ec0ff036e26ac18891bf009205cc03e898f125e254203ec17306861b1c39c831715b62b8403e8ae2862f01240b982ef069a0c5c1d390ed17e10e9e0b9804905de01f41a6431785de28846048bed044614ac2a8831709423b921a6d0ed17fd0d0e0248717100e14ac1d38adb15c23d345714311869a2c420dbc0ff001226ac0db816303c22c2c1888ac4860f0c1c48c431185de01248df817312260c1c5df8bcb217a3512183c04917be2f5c50589890c1a088c3298316836f26ac07f81b70f6e05cc14bcb452372280a0f0c00303c20cd4870835b06ba1a2c2b084f70a4906de0048297036d095e308873d04ae498a14bc5bb0b4a11742fa82d70e7903fe00485a52096104430982ed25aa03fc0018163021a4154070857b060e05cc0248311052e0d0c5df8adb08662b9a183c0090b4a41544d540ff88220bd43a0841105da00242d2904b01fe05cc024821d08760bdc56d8ae115ce254423b8f4d0a563b8a17bc32b00920bdc1d68049060d0cae02489bd0656286221dc04902e6) (ReplayFast.packedGroup 6 0x94995841911fe0cec070877909ea1df49e880a7161603ec2d381d90fe2179c29241d9a722498207dc8ff02ee13cc50182e7131609247008d5d1c0612ec5df406f80de0092070c00926761bec012800908f203842e0931101f5071657a895923322c7a07dc87121f215bc17a83d109390386012800908f2071400180e10356076407d83b710ba07820f1c53303c507865628a030cda299c10981e10a5a2f2c0f1c61f04464adc86741e1872a303a07dc0fb10b2481a0ecc0d5000611e41a186b324f219c410b861510b200ac1cc81d881c303841ee41dd83d20cc46a38d9302b20cfc60190a114f907160048323067600940bb806f11fe19b410e8b0b022e26144a0898f12a2195436481ee83570814930411783d20cc46a3815901a346645ac406f87ba01bc39e4069801e007c08a406388ea0bbc30f86f0809f11d4177861f04461d52018c1e115c500960278003001200948aa804f0012018c0188003004a0f3c0348b0b09d6201420a812301a2045a091c5350b92327c99240d192fe280c5d8825f1225018e027802500620024031806980060f3c091859d00060f3c89984eb066a1f14344806903ba08041fe8383105a011c16d80d10b920c3a031c0310012013c0128003079e018c0d581c509fa46920d5d39108a5018e0278003001200941e781c5090213f499784b721ae06ac03141c58062069e6a981a7151106be8b884b506ba456c09841a78c362bf478384751601048e27a81570f7a12d2018c009009e00940d78002804b013c004816302ae15ec0d381c5274a00c45018b0b004a05dc0e7812312a22b8c56881e195c24f5c47341cf97fe24a45ef898f27ae3022091c2231ab2048c4bf41a7809e002437d8177006211e496a816302ae280c5858ac5021a15ec0d38bff1252263c60481bb02b235b41be8d4e834f15ec1c3412382b22efa018c009009e058c2bd8031038a069c012c12306ba0cf47f18131004a00440e741c582ae000c19a81c503e6141418c88370c86235c1fd87a1080507163e2868900d21014904885e834f1b9c30b415780061de427a82b706ba1584292868d02ad00c637d885d0646058c0f981a70d7e000c08684790f8a044c08393ab0932101401883c72479069e31f85a5021a11e435886bf276a00c2091c48109fa4cbc15b85d3063210fc989404f8246013c004807311fe2f42091c123168a048c004804f00e6203c0d381e3237218ec36a86ef064906be086880c834f1de40d385ab0b9219b4372874d2452280a095c2c3149d048e027800911fe01ce29a85c90dee4c92027c04f001201cc56286ef065502960b98e8a80e7280c027c0090ffe1bbc3734009801201cc02790fb0b8206bc037836b02c60d0a037c5a701520b5c15787f0809f013c037812b00e60024199880f16162ee45d8847303c22b12037c0730012071409580a500de000a052c04f00e600240e2880f014a048c4ca8c0d23322d9a14bc2d311a1048e0048073009e04ac0e2880f052e048c52e41e393a2256458f8b2515ea06f41ba412b809e02940f18311237e2efc4bf8bb902562f1a192c9bd064a25020f1c04f014a078c0868bbf12fe244c0ac8488852f2d948dc8a2683c7013c58540a580e6002415e80a51fbe129c223800308be078a052c00900e60af41a7804f06fe0a5c052897483c30bbc1d140a5940621ec5d88bbf12fe21d40f080a512250e8e5e7852d0de218845dc4297901e0a5c380437f901e2c448578b1c869f013c26f837f16160d3c4558c0515d626545fa86d303010d3e1a7837f88f61f6c4a1434f958a002403982bd101e1d74393877509be0bbc1a780030e52229c44a86210c910d3e177880f069e188450991b916a50d3e407863b0daa1d74393877509be192447c4325a7362862027c04f064a25ac30d85fa809f0024039804f066716942e493d3098a18fa027c85d066601cc00485350b4a17242cd81ff009e15bc1e6931d0c850cce03980090666000c1a78fdf1082078a1afc61b13410d3e039800910ba0af629a85a50b9236fc9e99017032e0af2199c82111fd0c960398009038a23fc001833300df01bc10b88250752410a037d055104a11ec26a87a9060a01bc16d8324866721740e2c5350b4a202c2e4859b1aa207fc027856f0792127203ec7d70f2241e43f6407380e60714199807d069e203c1b68977074e1f3a1a7c80f144e26f44e88a13141614b417790b0866701cc0e2886485ef1864421425f90ea02945df41e3a522078c22341c580fa000c03980090a6a17246df84e706b606a40db84ed038a4bec12f87fd032e4c4430a910919f60fc417b8a0306660dec1bf876912250bde17b833306f60dfc3b4895711a90cce92c8303054d097e9c88262838b000c19a806903ba21120dbc5c90a6a0cca0d4c5c91b7e14d4001906d09e2058401483c920ce15ba03ec073001201f487d85c109e606bc9c7869d06d623fc15481b70b6226dc44981c50ae616dc2fb85690ada4f748c78e8d0c1e206c6ee81a8838b23fc4078609001906de87d81af06d60aa4279869d11fe139c2e084f113a606dc0e2822f8ae645020e2d1bf001a07141178213057e431c90b8733162a2c44384914e845f29bc1d183c0838b470c5a741b794762b020cec2491bf904ae274888880fb01f4004812b036e2c944ca819d16cd06de14b86391615)) (q (ReplayFast.packedGroup 6 0x44fc1468f730805040630188c4811f1cfc38185ab00f204442a481350aa641fc2ac808f016a040448881170247048c98b8bb682472f540908ace822f342c683823d0476313c7da8d188203176c15c82a71ee60a341238a1d243a2eb205ac21704320c0c397408f800601e409a82f7142223142ec90710c060f7c6858d2d084621dc0a0407b811e00c4037807a804b023c0048049006201bc03c813509ba21fc2bd802502c6044469e802d016a4be2016c4dd0c86140c280835b07761a2c344837d01260a647b784cb005902d600184dd10fe4ba405a80e11c460b6c1558fe50f8103866fc823b1c6e0c246ec40b58b561fcc312876b0c9e1d9450885d913f638dc224864106fa39a2047c03100de01240048fdf011e213425388410005023e0248fdf09e2002404781230005023e004804909ba00c443f857b10ce01bc03c8135067605ac47f8fc7050e347c7088b4517a20b241c7406f80120124033c5a5223d00c6024800900ce00c427e8dbf009d00c60338049001200c407e806f00f723fc429406f89ba000c31f816303960d6c2d487530b8215cc9e4881c8063002402484dd00ce410429a85c9276601bc018864300f6139c2b783b71616280c53382130c72404c8c28bb90e1e1292037c0090222354c037407b8b92190c1ad8c9f032e16ca037c31715f9019e033806f16162b145e58a6714aa1cac362865480e7244c97b8d3c80df280c033c009009201bc228804f00cd01be004804909ba18fc2d484c900c715ec251404f98ee13f427f404980120424031800300de013c024816310d501260048063009201bc0708117009e04440b9837f10f60d6c0018a0317622b1443a8879177e2f445e38bcf12260bbc23a852d22ea0e941d0815d177213ac1dd84350fb21c843a6807300f616ac32184e70a2a0dec25e8093011d01ee296807b0b0e281c2ed820f0896113c15d80b480e70f3c1ad854904da0f7c20480730c86139c28a837b0a1e14440608093036a05842d781010bae3fec66341618bb60aec7f88ce080e71904039415d8c42104a047c52d0e321c6c3938743218e4a642c5404f8012018c070806f022e000c08881631406013c2d382dd17962b145e782d50b56023a027ca0306fe05cc5e58ac5177e2f445d88bcf0a5a16b402741178092018c001815d01f6092c08b415d801201bc2d28fd301c205cc5018b0b17962b145df8bb10a560bbc30f8475085101be0708a6700de03845018173074e2f3a039c3cf035d01be1ee806300920384001806f022e03ea037ca0302e6299c1098a4680930384031800300123bcc0248a0300de0d6c83688410cde13e47d0406f80c60024433889f09c2076c2bd835d00e501260708ac50012018c001815d09f213dc27380e11de6228408891bf02e605840d382ef0352190416c822f14ce01241838a550e561ccc36287091a8a01ba0d4c00910ce16a400480e100c6000c77988a10222057427381a705de46fc0b981a9060e244c7708bb8834f0fa44764161941623447708a1282bb3bcc091c8411f41045e0318003079e13ac0918805082903ee6df81b7263903860d38111001101ce831828b05123dcc40d835b046d01be1778655062a246c0908be680c70024084800900de248c03980e10872018c87d85b109d6141c1b580a9055207b407d8c29020a05e207dc5c1022d018e0378009124604443368b0b00c61b943638ac50caa2f2a031ca25137a282c50c8a270a5a018a070c009067601cc037892310ce105c50180e121f6170427c836b271e0aa411790f724b103860378009124601cc088889f078501ce0048025022201bc491833b00e610e404d885301c220043f740e1879e2012039c00900de248c5a2806f0012248c501807311564c6c418407380de0094836800910ce16a4270811112460cec400853700e6160c1e4818109f219bc2e882b30add01ce29b884b0c2a08cc1e4838d047238a2037c79b00de01cc012406f867600240378fb10b4616ec1ee880104ae14ec06ac2cb0b3101be00481110676009429a85c90dee33ec352856f0b060f241e6880102c100c614b87ad06760b9447a84ce804b15ec04340098012009401880d50dde01ba06ad32b02c6035419a80a70fd1034647f834c80df009401880fb00de23fc87d84e70012151c08689d30cda139443f889301c205740e28ac5277603420aecae303ae2c7a08bd3d524d503ee01280090062151c03788ff0cda0874086827301f60b9c08b898512b2263c4a88475083d045e0bb81c5022e2a8c57081bd08ea056448b84e727a2352a08bd0130eea1b1c75e939b0caa2ffa07dc8ff144a26f450c861f08ea0bb2070c8ff140900c60128009265600c424084fd25de43ec070835d16ba057499c40e180121bbc018c009004a4cac01890fb0b82141c99d80e10006035416c857315910386004802500622b3407090fb0a0e0dac157869d11fe19b427384e510fe0714449811703cd00c607d8163004a03ec00480d505c2000c23081dd01c2055c272887f03c2080450181cf0a56299c52a872b177e25fc3368bb1006211d417791ac8403009407d800901aa0b84001846103ba19b430b41e196160d7c54441dd8b4642aa08bc8ff067605dc27989b703ba281207dc06f11fe19b419d802502ee038407d821d09ca2c2c43f89b7022e281207dc06f0012) (ReplayFast.packedGroup 6 0x12d4006885f01a64a0c0718f70809300241a98048809f0a9c501404980120bcc7bf804f00923f1c0b6834b03f6011439786690ca2165c1ce4063944e18d405b40498092018c10580b480c7002475b833b0206042c031804f06ca0bcc7bf80d50b4e0a3c12c8349005619a40a28629052a37d42fa86410596135a06ac00906c6012447f87eb009e3adc19d814f003a0354081810b02a2018c04d8101046e0382080c2f31efe1ba436f88610d4e09641a582091fc2190c83f92d881c315ec4a2407385ca0c82031c04911fe013c0048063041603840398a0281d73a2c5a24073a312429c5b286db00e503861b282f3202e16a41b1845b091901f619d87f680c7013c00482f31efe3adc19d810b0206018c03e90fb0b821ba49e486151fc20d2c0ff812680fb4e94031804911fe00243f58eb7067603540a883651efe038415381a501d601f47c040eb809223fc00487eb1d6e0cec0a78151009e007406a82a7034a038403190e505e617ac2f7863f06c603ac01491cf04ca131c5e38a6703ea374a075c85f059d01f61b1875280df178c07585c480c7012447f80090fd6013c75b833b029e007406a8103021643940a882f31efe0b9404d80630dd20a9c0ff84cd03fe15241ef88ff01aa0b94080855d0245018e17288ff0af6299c03781ff04e10126027800905e6012481785a502de1e5c10c81628093002417981370e9e46840ae85a305ca05ac0ce8063013601f429a85c919f615bc83283cd07e218bc07581b10092280a03ec2e50af62d1403e8a0280c705742d182e5026e4684004874f05e6018c29a85c919f615bc8328583079a0fc4317816901d5018e0ae85a300c501f617c8c3100f9067607e804e82d7013c9db813682bb013c09b8ddd008a058a065c5bb019617d43a9857e809305740244169836205a40ae87fe82d3443c4ea416380120bcc7bf93210456058a09bc04f00120bcc7bf8eb706760544081810b045604dc2d182e502d20d8c0b5857b046e018c40d8a0282d713343fe416980123dfc085810304560bcc130872e826f00247bf8eb70676042c081822b009e0bcc09b8163899a167a09bc0090216040c1798f7f04c219a49b5813682c3289c4a089e1144218d48cc415d985e305411f8c26826b0be45b3812b85f204aa091c96f056a1f3a080c271150a293c31a807c81ab289c31a80d480df23fc17282a700dd013e027800905e63f1c080812311fe0d940848f9b06124be468e4123842e002408782f31efe40bc0b4802b04560b2c6ff41178a6a172467d8eb90add0406004804f05e63f1c7bf87b30222016c7558eb081c315fc93d40d59416006c509408f811e0efa068c8ff130203445ee40b7a30e289a047c2c9027d01be5138a29144a16b44d68a291282278405b8a20809f023c1058009009e01bc11480b591fe01ea047c009009e01bc11488ff05e624e449b81ff048e3dfc75b833b0206042c01586e91f9e15bc2d58883179d02261798f7f0226041c3d1407ba3122f3a03cc74b218d01be027800905e624dc480800905e624dc0ff8f7f1d6e1fac19d810302161ba430a8eab00523f3c33585f2809f00241798f7f009e01bc0858937021a040c49c825d005623fc03d887f0b4e139443080890afe00342b5823900f238fa044c93704aa11740e88087254e149405f814d078a0ff2043c5a70c820fba03dc06f00120bcc49b825d11fe091c41d8bd080f32ee41dc8bca80df013c00482f300de24dc08681ff00f6139431f904100f217cc47f8eb70052053c0a8885f14060a9c78e81a50bda17ac284825101a6323c7c08b9c80f7013c086800905e624dc037807b0be600a40fc8eb7029e054442f80870afe00341ec9282810f117482e852480f700241798937009e042c081806f1efe168c2dd826104560354015407985e6410403d8ecb03f216f2039d1f706e6251c0de8a8080df013c00482f305ca24dc123806f14062d14039820b06120be4615863b0d761abc5418243146d01ce004804f05e624dc0378a0303fe0b9403c406f85e624dc0ff824705ca01bc03c830904161fcc17280870c4a1d943b386b900e62d0a043c7f30c4a1d943b587670d5a021c984897c810f27943ae40799d6e0544190406f8fe601bc2bd82e51402267c03c862680fb0be4745407b85e624da03cc2c5186101ce8fc81ef149901be4ed869913bd013e043800905e60cec49b806f009e097447f8eb704f20a0412a827f10fe09b40fc92e7008a3dfc2bf8751084e12641de847f1f9e07a41aa83650ea61aa42fa8ec50b56022447b83bf0cee1efc16a88e680df002419d92e705e624dc1c08eb7009e097413c857b11fe47a47088d1f1bd60e3c13a829f23c9013e004833b1d6e0bcc4808936804b3ac47ea40098012042401240498f022d12018c2e5144e26b44e893f7033900b62e685cb017d00960248009006201bc027807d10f601f40048049006201bc03c813500e60024024803100de01e403d807d004a00b42e783bb140604d42a9907f016a4be408b407d8012012426e803100de01e403d835b0c7e04d40478021001e028c94281d304623c84309807d24b20a1c185408f806201bc004804909ba01e403d8111004a0d6c09a887f005a173c1dd862b0eca1dac3b6864f0d0a023c69e810101c2048c48840e18b56000c2ed85d90572038422481ff269a)))) (q (q (q (ReplayFast.packedGroup 6 0x352c65b8da91b0e102c6da406d80124ab40cd82f1009a192c0898107007a03ec35e847b0dd21a5c11693db08364f1412381771f8a0c7c0d38f7321ee3c8407180770182034432185ab02ee15240f48199115a23dc4a2806d00f106666a58d8f1b0e36646da8db3033210943ab41a7854e22b40d38a0283370024178804d0c96044c083803d255a03ec35e847b0dd21a5c11693c504a612542388369209641b40d68015032e09f405f84e706ae117c0d440fb810601fc05180af225d0136083800905e2066c07d800905e200f40cd8615009a15ec0898107061a4ab47e281e9035e06ac147863d06d2126c099885b06ce0c74040800719ae45943e141af8b4a08ac041828e81f70c2492d869b213602e49e040819ee63ed4146404d807a15ec089810700120bc41b484df209604cc2d2835906ce066c0d68827032e412434d81ab09ee216c1848f8122ca0a3201ec00905e20134325803d06b206bc307847b01f63c4c040822d278a0c2417e40818102127207dc37101f6160a0d7c04d007a00241ac8113020e0bc430a91d10dbe14d41348080809b00241ac803d0226041c178804d033715ec089800905e211f424b806321ee048a031c0631ec500f601e84df01fa066c1b88bd283370024178803d0336183c238811309be2f4c00480fd05e2192c1ac8369035a13dc20a819709ce0b943fe8c9f0b92448c83281a98a4e06c415381a71282286444489d0834f443c0cec65f0ffd066e26f86150a6a2f4a01ec11309be065c004835906d206b427b8107026603f41788c010af600f41c8847d01c100f6872803c832f153487b40e18802038201ec57b09be00241ac82e50226041c178861520921a6c7c3803d209616a478b853d045609c492a818780e61f4a0b1c27110361f4a040c8250102058a0c1c021004614fa026c04d10a213543ff85b8809b185411585f110561ffc026417f803e008c24541758b8243ec2b4856f0ae61e120b7c20908fd02267b1803b80760222069c57f001a034c9a38a3081a70eac2bf80d3001905ae268852482d336fc0cb87fc82c70b940f480cd1406244c5a2819b0f92299a03aca6717962f3c5018b4500ea2c2a0b0d1990e21057633681578ffe21ea0a8cc170f0d04e60f482a7115a04e46c38d9504de36620a7cdd91c1a388c6fc826f047604e20a4c00d0b0616120a2c9eb001904de068850905c602c4354412794823eca06acf7301a9027e66082a7013d0406038857881ab3b1c14840d1814e47c205bc7c722c9023e9b6924081133754031cf210156038c031407d915a36da031cc0107f5014e91b91370bf2149a01ec03d02a60fd2024c211041a014a014c39f0a8900666a989c2802b19040c0400980320424024800900320bcc7bf810f1e7a0d4c7e3833b0052085c40086ed002900a6004801905e600a41a98fc70696061c19d804923fa4ed4307848300c612e482081f319ba05d2031c00900523dfc024801905e60d2c0c3811a805302dc00c80091efe012408782590dda0bcc02d8fcf020a481a012c4a907f90066024800905e63dfc0148019090213f41a98025069605bc0318963095e3f3c1a3406385e63dfc19d80f91d6e12dc7e786f8804b0024024801909fa120401482f31efe096401284af1f9e1bd2012c2f30c2a3cf4754401980120bcc49b80290032012400482f31efe0964012810b021a1bd437680631d6e0a040c1406382920052012c0090052095412c825d00920bcc7bf8f3d00c60d9499585a70c5202fc1a9809106761bb475b80250366093a012c0150049018e0048f3d0052096412e801900920d4c19d88ff1d6e082c13c8063011205fc8fa406383d215ec7088063011e369a014c04900120354014848112c64ed475b402980120bcc49b80d5009200240ff807d02020d8c093826501a2258c01440d1840e43ec2e092d70add00a6004804902020d941b18127200e03541a988ff23d20064132820508e201f40a88149029e00a43f581ff048e3dfc09b92d701a205143a983fd073e45d48b58c0e828b0024179800d0afe4e2c941413791fe190c25a86ab076e1d4c0b08137191e2a046058ae303c6302209bc5ab0bca316427788830b1d0406004836301aa0d4c00c804900fa07fc0808641024e23fc7648265040e4b5c0b081510ade01ca093c0d5009200241798f7f04c2144c37a41238b020382080c00901aa0d4c00c82e500fa07fc08088ff1d9205840a882a68203002417980490a26098406a8f7f0202183c085869481c3003407092828203002402480d51dfe01f2070cfcd00a1035600482f3016e0d4c1a5833b1d6e011449b93b705a102de004807d06a60cea03ec9011d6d0066024800905e63dfc27a8365003202dc08580fd00fa123c1a584f50ef2097412c80d506323f3c419855f0d2903564af84ae816f006402480091efe055c19182f306761a0475b821704321bb4168811511fa02d68178858803301240048f7f02ae1de417980fd0032151c2dd862280330024024836509ea0bcc00c834b00fb39dc8b784b080330024024836505e60d8c7bf8157064613d41a4807d00324a9c2b088850c5e149476583cb02963ada00cc04900123dfc179832302ae1de476d807d24160d240ff82e509ea02d483685c90c5e077c47f8ecb0a4a280c0718018816b01240048f7f064613d43bc85810d56) (ReplayFast.packedGroup 6 0xf400c8017009a170453b8009002e43ec2e080510c1e4ab456681e906ce0bc4186800d21ee3b3c0378f5322363ae41a8919f000d01be256896c809b005c00482f1009a49c427e8fc51ea63aa2026c06f0c1e005c00c804502ee00f49c8826900124ab403c866d0ebe1cc406681c7009a407c2e3407980124ab400c801705e223f43b88fc480df002401e80f5007e00e400c8017008a19b49c88269255a0b9404f4051a206494a023c7ff0135011629a85c9264900f6004801700320bc487c8539012a23cc24e90a502b900b666087d2804b01fc0b14019804a00649c89254804b006400b800905e243e410192548033005c00482f100320da41b3932b004a0c24194868121f211e40fe803d04d64ed42d3853f03063f3c31491710522190444b4025808a4e44408802d00124ab400c80170f7214fc0078039008e00fc9298051265607a401288810f321012012c3690afe01bc3cc80250c85014600b800900320da41b3932b008a00b43dc800f017e011c01c846300f2142c0284079802e1de400c800906d2011401687b9001e0bc49c888110a7e49c401f8039255a01bc2f281b10cda1e0415389d4800b22b40024045805a006400b8479022606ac02285a7051d01160048017005a4ab437d885d00e900b600492ad002e00641b3836905e2144c7d885a30b764bbc3bc802d01960ae405290c5033900b617890f90a7a127200cc01700120bc404e802d008a0c2410b83290af60d641b3812f0d0243e419180190a7e008c7e7839300da11e436b840107f6038c28a406da1ee16fa00cc019045500b6004806d005a1ee401c939110224ab404e801701ee03bc3e380b704d601e2036c00905e2005c23c802d013a06ac37d90f90a52044c147863d09360e7c33690d0805b0024956809d01f63f1403680170d7e169400483690ef213d444d802d01ea44ac048409d802e002417880e1008a0c2404e832881c3005c070800906b203dc2bd806d1c6d03de27a818b02d503860048359002e0bc428980e1272203dc0368fc481ef0bc4289835906d213d407e81f31dae06b47e284150c7a226c2cf40e18af60b9408381130dfe020c03f80a304e23c840c3404d809a293a069cdd5111d00660518018814b02943dd404d94fa291453780e111bd012e05180af00330ba49a0401780120d8400482f10032005c02283090096045407a8681003e03dc1948f870d36155c260404b861201141b382f1020e496c01e909b03ee0da426a90fb0c963ad428484df0601005e00482f11e4e0134004801906ce0bc4025801721f605d429a8c9b21fe049c00482f106d24f04194817521f64ab41b380d3014602ac06885351022217c96e863d27aa093c87b81450bde04e2069c2e31f0604e200bc04d0096006406985a710fe002495681e906ce13949e48017024e0da431480ca824f169c0ec8013051d034e02693911dae012c00c80531022217c00492ad06ce0bc43dc875100724f2409c8c0105c603a41fe80d280a7049c1ee404b809a204400c800905e20da485993c10652055c42f81590b4e00640268811001242cc178836927820ca40ab885f02b218f4956804b1d5618541b38c9b0b8243ec029814f045e17a487b814482b3170487d863f1d22145c2fa85731f6a05120abc009255a006402682f106d2012c85983670ea23ec42d180cb07ba0b7c05f40e1a53a251a026c00905e23c9c0048019009a0bc401e84d50cda044c083817502ae1ba2026c00905e23c9c026406f8bca01ba026c00900320bc401e8159009a13540bb92ad01c10566089887f0b4e0a3c24a81aa81c319b442e8913178e07a40b081c5149e259c4f083bf16b2084c0ac8d42809f05bc30a404d80120bc400c803d06ce42cc8258c010b4e099c026860f009e053415090f6809f169c872811300124ab4178804f20920e4c1d7845d058d013e2d3857f0bd60a84660804f054e06c4887899a809b137c089800905e2185423e8497032e46f42bf80e0807b044c0838fb10b4608ac3c9401980120bc401e8019009a011418480f5023e1a0419480410aae20446e5840102910136004804d02470c747e241178a6a05a430a404d80124ab401e804d10ca280c407807d968a13ec16480ea809b00240268fc5255a006401e8535057a03d401f9371057200f40f4807d01d618e42f08af480fb18ac3b28703143a404c57e404d80124ab400c803d27220bc417290e51dae0134039c169022d006601e800905e200640228309022a1a0407b869a80db07a42bd894500f9006600480191f8a4ab401e939110220bc4036807324c201e47da80b701df217c2bd8405024501e6146803f0f7101ce0b8875080db00247e292ad10220bc42d2807326e20a4c1528fb522ca01b41744073902200241788f731bea3614036c0ab1802217c2bd840501a5006601e939124aa0062026ccc110ca299a00cc009003203dc78b92ad05ca00f42bd814e80330024956803d022a00e40398019140500f600482f1009a192c01e810700da082c184821724b6127402080a3015a202c099835903ca1da48c487aa80db0024178804d0c9600f41368113020e4ab47e280fb0d7a1ba434b847b092e08b49e2817727b6094c336841b033601b415c827b1f6a02dc17480a701560344099814507be07a40778079115a070c48588b90dfa143481e40799b62)) (q (ReplayFast.packedGroup 6 0x14dc03f80a3246e19d47c1822f0a360512014c3670a6a172408b86150ef24ecc1c28262802b00241b08029007a0052014c00906c20054003800900520d9c82085a31f6216ec26e83690c86032c84582768053001c0878111001215ec17888610052019c00a87b31f0e120401d40298012014c0148359009500a600a8053042e001c0878111020a15ec115802880a70024003801502220bc44308309021e04142bd802502120d643d9912304363dac7c3803b00420ca40f9893d06d20d9c9348fbf095621cc06b875b25e21fe201dc0150012001c08482f101120402014c0150012001c08482f1018a05440808063007612fa012c10905e2138443385a51bba043c184821b1ed6008408d925a802b00241b080070012044400a802500520d9c3828fa910fe169c1e982df09ba49840d5838526561baa014c073000e014c26e857b004a005400482f102220c2c956886100524b740c280751f6a02dc3ad8fcf01dd01d6146820724c100a600482f10c2a49c4243802880e703f4029c025000e044442e865c804b0054003800905e2043c08285a5004a3ea42dd911f0456166430a839b0e8d0096003801500ce001c00482f1020a043c00a92ad01f608ac2bd85a5004a144c062825b0109005600492ad002a01d40038015006304444324017826a4fda00ac007002a410426e83dc802b0054003800905e2043c0828111255a042400b84dd23da08ac30a9271090e15ec1d980298012001c08482f1021e018c080401780124ab41728007021e04242bd8017000e00241788111021e0414115861508e227bc0b980312046282a00bc0ad002d0096004800702120bc4088810f020a0c2c30a8787091604047e7840107f6038c7c14015800e0024178810f02224ab408484e106d2005482080251fbe48dc0c180170c2a1ddc0bf4025800e002400a836706d219cc3008164802b00241b4800710ce043c956810905ca15ec00b80150b51005e04180a3015e02c48808f2100490056270886705e2043c082830b0456005c08d8014802f4ecc39785910f9900561788105021e08ac30a84e102220e1476b8125002a1682003c00906c20024003832d06b20bc401480171e0604b40298acd11e601cc203830b03d601040aa40739e0648b49bb406f8ae649aa029c0070012103400b4031a0461d7c5ef883d14dd005e004802905e2001c196803121f6005c43f810302160c2c105821700a6130c216861521ea14a48c2405380120bc4003836900520d9c0188017021a042c02984e510fd014e2d3887f0b8243ec83680871d22145c4308023014615cc3a48144802f00a401885c1000e002400b87b300a64f24037857307aa0bec379406f8b82016437940538062001c00b87b300120bc46ee810d091647440378f8680630024014836705e2001c1968031021a040c085830b2136085c1948543028e21843ad857f07fa1e642f790d28063005c018803d841617f42214031801200a400b83672112014a016d2830bc64d4a015c07f054e00b2014c009000e0cb41ac82f1005200ac781812d11e600f40188407061607ac02092e0807b1de427a8564805700a4004800706b2005c0158031042e08640868103085a24740418023015e432c417863d01e611c401e406f801e1bd2018c009000e00a400b810d06b20cb4178810b1ed6448c1948073028e0b9443292590061013609f874d0bb604ac9fb402b802e00a4004800705e2013410b8219021a040c015806f008201e43ad83931b9501e626989e880df002419682f10652051c00482f1065a0d9c081810d0432085c1ac88610eb63f3c4f485dd080a1f9c8b28de28057001c004804d021a005c01482170e3e0bc40378041193e155c30a8471005619b4811885d0eea26045888715107d00ae2ad8009065a0d6401586430a320c9c0aa406f800e002408682f1065a040c0148329072e005c105885d00f501b692c87e6809b005c003810d02163e1c75587b3002d00f644390230c4e186443e4037816205fc284808f0c8500ae00482f10aae160c30a817f086100a6003857b00120cb471b40198106009200bc00926ee001e00383610011001e00b800905e20064003835900520c9c18e802b10fe169c1858219006e03d408a8557003e093a01bd0f908f212642b185571ed2034a014c0070012005c00c802b005208641848041006e03d408a811f250100de11682f111e643e41918107093a158c2ab8eb5014611ac16383ff00d900ae003922d005300240918007802e0024178801911e6001c01b8217043200a456690fb0b8221fc53b8dd5001a0c2419484ad025e1a040158499014649149a94029800e0024178802906121a041944029802e006400380370432085c105800905e223cc87c83230a52041c184849d1d6a020c03f80a3015e0d641748f211f1611ac01e91d723be139c05180af05d200a492c87330e4e1f743da872513d900f600482f1001a160c42d8350806f001c00b8129006d001e00c8017007a001c0268acd21f621fc27e84e4809b00240038fc5255a00f49c88019002e0bc4022804d00de0f3c9308081012a01e400b83cf264a292c2e8916507f9025614688611b0a03741fe40798c1e3d4c7b4406f83d243dc2c18db724f622b2026d2ad01f63f149c882f106ce07647a988fd0dda00fc149828d0c7a02848b287ca800f) (ReplayFast.packedGroup 6 0x1ce49b893904c216a2020c10702261ba430a847d092e43dc00180410c2a12542938521086e000c03940418b120f5402893528067000c19d80051dd243dc1848305272220449c5803303d2003403e8f93008222b49f89067054d00ce001833b000a0c1418492eb00f24e2c408939121ee003407e836306ca41b4755867b1bf6107411880bf07aa051486b80dd01ce03a403b82a7006601048938d27190638f47098e49032a314a03cd38b10224e4477490f7000601e40f4800d00fa3e4c2368041115a3dec8488e9f26920a9a03ec1e926a60f9c2ae83d5115a0a9c03dc0bd1ead01e6774938b102243dc001906d028a01ce97e938308d100161848004808336a46d783e318c500160028111008101b64d389a3132e266c1c58998808343dc02040638bce1a4a020c0630006001419d80730082126494d404180c600140398041049a0034821802d00f5018e002800d060a044c9138062808301cc03c800d000a000c020806d09be3e3c941407980060014020800d26a601b6182885a800b0034039800521ee0eac0368079049a00b49418f8f09ba01ee32180d1248901b60398005075643dc0068867060a018c2f4806c80f322449a94041a0b60f6c12687de800b00340398003060a43dc767881127220f6411a807900f607a49418063005a01047c78f8d054e001203dc073001a3b3c40883d921ee0c149418063005a17a4748864280f320441ec90f7060a169c941893f00c501be9d680b900dd01d64dc8121141901ce2be80030c5a0cea037c0e505d101b6423806280cf02a47d740639b064d4a02cc2a7117a23048f388ce80af11b47bd80d11d3d014e16488d280a30d1428e8180809b22b446580b31181012e4d7812113b1011e45a8098808b11147b24041834a17bc4f3403d90920ff201bc4df01fd00c66318db91b1e32dc02b8dae80530c243b44025953e28b486789ae803f098449b4017876e12ca00ac2ff0a7a4e9a009d037000d00461b687be801318e48b5400185e6043c0b680010539001e0048361003e002400381090022004c26e887f0052004c0038105004a005c0048013002a0bc40038011021e041436f8487100210b410b822d128a310c3ff8a02802f0024009801505e2001c008810f020a1b7c24388010212137400b81531ee6063c1b48ed321ee0f7c088887f06b215241f882b50ffe01f4501401780120054003801100260414087842d045a0bc410b86dd27b60d64018880f14060a9c15c80ea8027004400f80150012001c08482f1002623cc00b836706b24cac87d85c10b4e4f3412583691296217c10b926101aa00dc05181ed06121e743b493af1d8629dc006846726a500de2d3932b0a2a18a47d340178022007c00480070212005c014c359010647b431e8964802f004c00a80070dba002400882f111e6016c11693250b56200418493db0cda4f14123810f020a1b7c238811110ba2482009c011003e0054004800702120bc400b90fb279a092c1b480d10a12004c79080b1088210dc435800d1f324d4a00bc01f002a0024003810905e2005c0078023014602c4088817f10be3c8423586150292208c2aa83fc802f004400f80150012001c08482f106b2005c10582170052041436e830910c2016c92d8037048a3f3c0208583193e0ff401e8045014e484a022c133076a1da201ed189121d00ee0499178806f3f3c09e80d280530444003401780120d64008801f002a001c08482f106160444082810f0dba1b7c3c3838509163f3c98a85cf0ba2172433380810eb6160c1fe867d08d603741464011803e0054004800702120bc41ac801109ba04148f68025002e00a408786dd1ed605d2014c2f106160c7436e8174804b001c26e801500120bc40878854802f001c0048109020a0bc400b810f06120d0200bc01f00120d6417880070022044400a8105021213748f682e5021e1b74216822d278a0a1417d80590b060fc41538a0319760dba008c00906b2007c00a80070212004405180b1246e47b431e80170b8201bc2db40178022028c058801f08d6001c08880170212003c79080151056008c42f93c7008d005e00480070212003c0518f2106b2007c91b80ad01060084178817f006e3e1c0154011802a001c00482f1002223cc00b90fb0b821b7402d822d00a1005e0048359002a0bc400888f3000e1b7402d822d008a4c942d58e87278a082c33686e510ba0132008c00906b2007c00a80070212005c1b390fb0b820da406881370a1207b431e844118520bec0bc8011004e026433a401780120bc40038111002a041408786dd0dbe11c41c2848b043600241788fcf002a0c2c98a800906b20b940038111002a1724333866d13de005c811844d1bf9007e004836100120bc401280290432085c3d88025000e219c01484e105160054836800906ce0da408482f10cde418c00f8023014604440a6885f061200ec01e8fd7001a4d944c8403d800e219c0128029002a41b4004836906ce19bc178810909c20a2c831801f004604440a6885f061200ec3bc82870ab601b201dc48b24b618542ab85630eb500a60038025113e0054836800906ce0da495680fb01fa19ba012c0150012001c4338029004a1ecc6ee81110b5243ec56684f109164ed2014c35920da219c27082f1061604440878861005216a487d85c1159a0c740ba85390dba))) (q (q (ReplayFast.packedGroup 6 0x1c2ea8003007a0ce4197806d001e01442bb8571000a00349d2932b003607a401188ad003200946c38d991b1e0a6c01682c1018e32da016c0411f820f9a012c007007a0ce40018051065e15dc002801b0bc60094033878a804b001c01e832f067201442bb80050bc64cbc2f4801b001e0bcc31f805d275600fc272401b8aee13d43bc85e30035008e00380510aee003401e832f0006008c01285ef00b20bcc02e81c926a50096003803d065e01442b893a500da0a9c011c007007a0ce4028857721ed006600380510aee003401e832f0672000c2f78059268a0104179805c801f018c0368007007a0cbc19c8003005a18fc01284e3001e008c05180ad015e02c47bf92371e4206443c580190bc615dc7d68782805b001c31685a30c7a018c003803d065e0ce400185770bd2177c00290f702223f443c186430972007402e904d00860112012c0070c5a00f418280070c7e138c430810f065e3d4c023886700c601b419c857700020174038800d100a446c995802d0f06016c66d859900ce0094104406380da00f400385a71fa61fec182870500c63ed4028857700ba1e0a036c3090079018603080cf0192311a030cc61018632d202fc1b903762cf202ec007007a0cbc19c800526563f3c77483d680b31794154878a807f11e401f405780ba070a01ac02f012e00d200fc2f31efe044400f884e80ab18ec81e86e3089214bc1bc40218042190a028c62d000d013650f905280073b9c001404b8b5a0b240af40498f4a1e5a023c6c127490116614863e808706840f6402b805622e200dc5251dfa004c3168631000a006c25784b5090a3c6a013cdf31c3e08fc645401b80363eb43188027090612c40a5819f063604c2020cdaf18c60f946d9403f807a00ee197803a807b18c4003403b8672001201ac29b0476089a018c3f72511004609d82ad002206ec5ad402b911606ec47d8b5e804b12e4133402189521d8200ec0a9014e0daa00dc5592119000600285770aea0cdc1ef830506124bac0159273003601747da8f831ee60fe41f883f7029a00e405480c1046e00740bd810502ca011c25c8001053a03440928021118a27dc01286830e0641444fa40258286050403a81c10095008601088f1006200948f7890a804b0b2415f88dc8043008401892c1007a41443858687028212846f7823b1b9d00860108e131c3a387c66480351c31007601c814d1ee60174408939105a203d408a834b0a7e03b42ca889d0b2e00ec00e8025115a36a46c78daf1b0e01546dc4025804a241c4828473122223c4248910d0db100ee01d88c5122223c48dc8637121100ee01289f700761a0c34287030dc2414449d8a0913ae06e43ac403b828605040258121037224ca012c03b004a414401e8d671b32384c70e8cc9071205f404540258e0e1c2c39886e30d0e05040908ac30db2009201ec03d05920b0c524403d94da0afc5a6403b8042359c52f8d991c4a38746e38de51c32064c15180488063375c710823b1bed006e182802b24e64bac18480050aee15d419b93a506c60d94029803f0086006c087886100760ff42248031207601641538061133d00c61848047030a063401e8c508037014c01f81e900620a9c45688c71192307c00d403180a600fc0f482a7115a00c201fc561008900f6141863e80630a9c4fb8cf9024226ca015c337006200ac9758309060a001419b803f007a010445f88c707c22322020c5750aee010c9d282a6807748fc01d403d8aea15dc02193a5054e0104021805310c200f41fe80510099014e7e787d480a3037423580bb06d50136030806d008f0a5414690590ff1010691f8c01007500fe0028575060a00ac270803f021e0cdc026804100fe062421780a9008e207c4fb801b13e901064338105008101360028575060a00ac270803f020a0cdc0b38867274a043c184804d0ff20bac153404d90ce04140c480418082011643083fc808701ec6008861016e0ff201fc3eb1f9e46d4019403d817a1f1c120403b90c200f2019c3fd0a3e1104600402b866e00ac018cf8300d64e0a015c0050aea20443ea9391046a4bac1848305066e0f7c015886107fa11247f48031054e0132018c1e910221f549c88235054e22b4018853f24c203d401f828d006500c6153803b1bea00c201dc5cd0cfa0a9c6fa937100670184036402b800a15d440887d500d24e4411a92eb06120c142bb833701fa3aac30a853f10c20ff422480511bea3fa49b88059054e018449889a51336266434789968043014c4588b50800b000c19d862d00060cec0028ee90042044487b8309060a4e2c015800d007615749a9846521ee04449c5935303fe219c7748033022e16a201dc00d02224e2c77490f700760a9c021404182ce1fe40e683451ef500ee87b811127161384020856710ce3ba4001906d056211a42d4803b20b200ca020c9b126a500ce270828d0312024c02f402b80420444001833b000a0c149c58ee921ee01ec9c9800d26024d4a010d0f706120014001833b0066008405782310146020c77482e9005500ce001833b0c5a000c19d80051dd20c14019810702261ba430a878f109e4e7c006804100e6000c774810702261ba43c78057020e044c37490f70c2a125c23e93530aba15641ea80450c850106001833b000a0c14019810702261ba430a878f109e00349cf8ee90082) (ReplayFast.packedGroup 6 0x3a6c1538a010012275498280548013280417a89d509be0b1452e800913524354511400980123fd44d289c9119a285a000c007000218b2006c007007a3fa43164001800e00f419b832f0016004c07e8003000a00040ea84f50ef23de42d58f53272220440348ea9096a4c34078811b0ab20c647d68e950c7a174c1f6859f0a4a19347aa8091054e28044ea801923a9000601e8007065e004c0004005800e00f4197800b00264e9483f8f090ef20012005c007206e001c0058631066e2cf4005800f000e18b400685750006004458189fb0c724c643ca82c9180d0046003862d0c620cdc00685750016000c00b89fb001e005400d86c70db6007448f8c070022439a00ec00b000627ec00782230c3e0c4c30391b91789005e00589fb0016003c003800d0006005431685750036005c1648bc48037000c3968bc51782012c8298bc30416012200bc00b00062f143a6800f000e003400580150c5a15d42ed85ab02b62f040258bc2801f001c0058efd1579002e001800b000e18c419b8b430016000c00781c11221003e0058003000e3bf4561800b00062804003862d001a15d400782231791003e0038efd0c5a00342ba93a50c620cdc0018d8f034201bc97880208017006c0078007118a18c419b89d50382002c4fa9043273227e2005c00f118a001c318833713aa0704006862d0aea27f477e89b30fca1f8400d801504da0f7c00b8225003a36a41d283a1003e0b34011800b0c8a318c3308f73011a32da011c63101da046479d8cf8803f001c318833713aa000c98c8d99138602dc1b18db32252036c2278c631e9e32da00ec0071dfa26cc316800d0aea27f430f87e500360054001826d07be18c419b81a100de4bc40f69215018203641fe83b7003e0e9400e8c791e9e332200ec3a5044a187c4628007003a322c62485d7011a1a84259401f8a5621a481985ab10c5007631883a507424b24005865901da04643318f3b1a6a3f746544017800e18c419b89d5001a0054136801b1dfa18b42ba93a507be000c6c780251bda068497881ed059a0e9463880d900ca1d1465e400f802a001c316800d0aea3bf400e800f0382008a007c01d0592005400d80071dfa18b40068575274a18c419b80030046009400b881321522a241798363004e366405b912907fa318c029823d1b0e003c01440178006001c31883371dfa18b40068575274a0074164801f002a008c0128221043e006c854801710da21bc58282f306c6009c6d48d99074a0e8405b912901b601846d983fd18c6112c029823d023a361c0078cf8804f0d8c1b282f3002a006c0038efd0c5a00342ba93a50c620cdc001806f25e207a491f92150c160a9c08783fd0d6a085c0298fcf12b5005e111861f002d008e164890d11c6012c98c890f11d20124105804c803f00740038efd0c5a00342ba93a50c620cdc00f890d11c62414111811103d222cc60e9198803f0074164801b000e3bf400f8ab70222410c4a68abb0046124a00fc01d0592001c77e862d001a15d49d28631066e000c00f8223004b363c0378de4803f0b245d5811103d225ec60f8f35092500760038efd0c5a00342ba8631066e2cfc54c82230c3e007400bc01b000e3bf4316800d0aea4e9431883370006363c0d0806f25e248546f282a7004e0ff42eb820b002d0076003862d001a15d43188337167e3bf454c8223107223c441a801b274a000c0d8805f037e06d44ae8111166e37b41d283a1003a37cc22583091ea6015c6de8d0b18e2083c08c8fb51e3e0aec6f2401d816e4d640104015800e18c41848015000e18c419b800305ca3bf4316800d0aea4e9415389fb000e3bf4316800d0aea4e9400a8631066e000c17282a7118a280400e8c2f133e2f644ea401d802a001c318833700060b9477e862d001a15d49d282a7140200664cf82c513a900560038631066e3e0c0548efd00d618b4006857501460fc401c80ab003e009400c93a50002201402d80150039007e0038631060a006c316800d0aea3bf40019043020e00ac4048a69003e0a72015c007066e0daa012c0392722200c00040238c6e3cd2010c309054d006e0038efd0c623d4c1828309001a18b41f983eb00620e7c2ba93a507be0cdc00188610222125c24c81e92756185431f85290036008401180250572344c62c802b1d32318c6c785c3006900ae6268cf119de33d401780650c6607c432c8cff0d3e163410a826d0b5100966cc80070c620cdc00182e50b4a150439a872d0dc61d341bb85db167e16b45a04023915a0044153854105720b9439685a50e9a1b0c47b4021800e18c4006830510c2126431f84970c2a14a43168efd02220c24018839f0aea4e9419b8003118a00842a082a70e4e0b942d2888d11ed0086462801b000e18c4006830510c2126431f84970c2a14a43168efd066e04440f4830900620e7c2ba93a5000631642a082e50e56169439b88e3121a3ff4487401b800e18c4006830510c2126431f84970c2a14a431683eb1dfa4eac19b811103d23d4c1848031073e15d49d280030056006c15c82e50b4a008452e892a8043008487e837680432d442108aa0803707a4500802b18b1003e79d80f9016a3772006c00f000e18b40068efd0c62001487b8003060a072400d846526a5006e47984eb0ab2008200cc0070c620cdc77e84b906d5003e00393a10007)) (q (ReplayFast.packedGroup 2 0x2c009803d0c5a001419b800109be044400181a326b2003415387e7000200f4003800b064600ec009862d066e044426f800303460fcc824860f02260c1422b80050302013c27c86468007001c001800b01fa00f419b862d000a00040888323007615d405183bd09be117c05380a9006e037c17a8033073e) (ReplayFast.packedGroup 0 0x1e8309000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29327 : (runProg 6 (evenMask 217) (s29327,get4 s29327 0) p29327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h46 h50 h52 h54 h64 h74 h84 h90 h94 h95 h102 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29327 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4206,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1868 u108 108),Z5832,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2941 57),(R Z7646 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4570,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,Z5296,Z1109,Z1109⟩,⟨(R u121 Z2121 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3432⟩,⟨⟨(R u65 Z431 65),Z4846,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R Z5534 u38 38) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2441 127),Z7202,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3707⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5019,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1649,Z5668,Z1649,Z1649⟩,⟨(R Z2717 u84 84),(R (R Z7394 u44 44) u108 108),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4358,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R Z5176 u84 84),Z922,Z922⟩,⟨(R u7 Z1981 7),(R Z6363 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R (R Z7727 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4666,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5440,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z6906,Z2207,Z2207⟩,Z3491⟩,⟨⟨Z503,Z4885,Z503,Z503⟩,⟨(R u95 Z1378 95),Z5579,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7256 u28 28),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3759⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5063 u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u50 Z1720 50),Z5699,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R Z2771 u125 125),(R Z7448 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4469 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,Z5231,Z982,Z982⟩,⟨(R u71 Z2021 71),(R (R Z6675 u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u95 Z3257 95) 127),(R (R Z7804 u44 44) u108 108),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z334,(R Z4755 u84 84),Z334,Z334⟩,⟨Z1194,(R (R Z5460 u38 38) u102 102),Z1194,Z1194⟩,⟨(R Z2320 u46 46),(R (R Z6978 u44 44) u108 108),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3546⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z4919 u84 84),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5604 u38 38) u102 102),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R Z7292 u52 52),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,Z3805⟩,⟨⟨Z777,(R Z5103 u84 84),Z777,Z777⟩,⟨Z1788,(R (R Z5733 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u127 Z2856 127),(R (R Z7508 u44 44) u108 108),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4074⟩⟩,⟨⟨⟨Z162,Z4506,Z162,Z162⟩,⟨Z1067,(R (R Z5260 u38 38) u102 102),Z1067,Z1067⟩,⟨Z2075,Z6788,Z2075,Z2075⟩,⟨Z3372,(R (R Z7839 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z366 71),Z4799,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,Z5486,Z1228,Z1228⟩,⟨(R u126 Z2390 126),(R (R Z7033 u44 44) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3618⟩,⟨⟨Z621,Z4986,Z621,Z621⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5636,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2652,(R (R Z7339 u44 44) u108 108),Z2652,Z2652⟩,Z3854⟩,⟨⟨Z803,(R Z5125 u84 84),Z803,Z803⟩,⟨Z1819,Z5784,Z1819,Z1819⟩,⟨Z2907,(R Z7576 u52 52),Z2907,Z2907⟩,(R (R (R Z4145 u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4314,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R Z5154 u84 84),Z859,Z859⟩,⟨Z1885,Z5845,Z1885,Z1885⟩,⟨(R u57 Z2945 57),(R (R Z7669 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,Z4590,Z268,Z268⟩,⟨Z1118,(R (R Z5420 u38 38) u102 102),Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R (R Z6870 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3443⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R (R Z4851 u38 38) u102 102),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5539 u38 38) u102 102),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2449,Z7215,Z2449,Z2449⟩,Z3713⟩,⟨⟨(R u74 Z689 74),Z5038,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u1 Z1666 1),Z5673,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2741 u54 54),(R Z7409 u52 52),(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z5190 u84 84),Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z6455 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7746 u28 28) u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4722,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5445,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2226,(R (R Z6913 u44 44) u108 108),Z2226,Z2226⟩,Z3505⟩,⟨⟨Z515,Z4896,Z515,Z515⟩,⟨(R Z1391 u123 123),Z5588,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2507,(R Z7270 u52 52),Z2507,Z2507⟩,Z3764⟩,⟨⟨(R u71 Z746 71),(R Z5068 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,(R (R Z5710 u38 38) u102 102),Z1740,Z1740⟩,⟨(R (R Z2821 u102 102) u114 114),(R (R Z7464 u44 44) u108 108),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4474,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z5237,Z1032,Z1032⟩,⟨Z2030,(R (R Z6727 u44 44) u108 108),Z2030,Z2030⟩,⟨Z3319,(R (R Z7814 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z338 7),(R Z4759 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1200,Z5465,Z1200,Z1200⟩,⟨Z2332,(R (R Z6988 u44 44) u108 108),Z2332,Z2332⟩,Z3575⟩,⟨⟨(R u74 Z575 74),Z4952,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u95 Z1487 95),Z5609,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2613,Z7300,Z2613,Z2613⟩,Z3825⟩,⟨⟨Z784,(R Z5107 u84 84),Z784,Z784⟩,⟨Z1794,(R (R Z5744 u38 38) u102 102),Z1794,Z1794⟩,⟨(R u127 Z2862 127),(R Z7520 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4086⟩⟩,⟨⟨⟨Z185,(R (R Z4526 u38 38) u102 102),Z185,Z185⟩,⟨Z1074,Z5268,Z1074,Z1074⟩,⟨(R Z2079 u102 102),Z6798,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3380,(R (R (R Z7849 u44 44) u52 52) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4815 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1233 u84 84),Z5504,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2402,(R (R Z7184 u44 44) u108 108),Z2402,Z2402⟩,Z3642⟩,⟨⟨Z631,(R (R Z4991 u38 38) u102 102),Z631,Z631⟩,⟨(R u127 (R u95 Z1598 95) 127),(R (R Z5653 u38 38) u102 102),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2661 u123 123),(R Z7351 u52 52),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3861⟩,⟨⟨Z807,(R Z5130 u84 84),Z807,Z807⟩,⟨Z1845,Z5794,Z1845,Z1845⟩,⟨Z2916,(R (R (R Z7593 u28 28) u44 44) u108 108),Z2916,Z2916⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4326 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,(R Z5162 u84 84),Z876,Z876⟩,⟨Z1908,Z5866,Z1908,Z1908⟩,⟨(R u121 Z2962 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z285,Z4610,Z285,Z285⟩,⟨(R Z1126 u94 94),Z5427,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R Z6878 u44 44) u108 108),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,Z3452⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4856 u38 38) u102 102),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5549,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7228 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3719⟩,⟨⟨Z705,Z5051,Z705,Z705⟩,⟨(R u65 Z1694 65),Z5682,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2749,(R Z7421 u52 52),Z2749,Z2749⟩,(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4416,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),Z5212,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6527 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R Z7761 u28 28) u52 52),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4739,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5450,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2238 u108 108) u123 123),Z6927,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3517⟩,⟨⟨Z540,(R Z4904 u84 84),Z540,Z540⟩,⟨Z1427,Z5593,Z1427,Z1427⟩,⟨(R u57 (R u50 Z2516 50) 57),(R (R Z7279 u44 44) u108 108),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,Z3780⟩,⟨⟨Z758,(R Z5090 u84 84),Z758,Z758⟩,⟨(R Z1762 u114 114),(R (R Z5715 u38 38) u102 102),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2838,(R (R Z7475 u44 44) u108 108),Z2838,Z2838⟩,Z4044⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4483,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R Z5247 u38 38) u102 102),Z1049,Z1049⟩,⟨(R Z2052 u38 38),(R Z6762 u52 52),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3337,Z7822,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z342 7),(R Z4766 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1205,Z5471,Z1205,Z1205⟩,⟨(R Z2344 u125 125),(R (R Z7012 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3593⟩,⟨⟨(R u74 Z586 74),Z4964,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u95 Z1582 95),Z5622,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R Z2637 u52 52),Z7306,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3830⟩,⟨⟨Z791,(R Z5113 u84 84),Z791,Z791⟩,⟨Z1805,(R (R Z5750 u38 38) u102 102),Z1805,Z1805⟩,⟨(R u127 Z2869 127),(R (R Z7553 u44 44) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4540 u38 38) u102 102),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1079,Z5278,Z1079,Z1079⟩,⟨Z2083,(R (R Z6814 u44 44) u108 108),Z2083,Z2083⟩,Z3386⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4827 u38 38) u102 102),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5517,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u127 Z2430 127),Z7189,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3649⟩,⟨⟨Z646,Z4995,Z646,Z646⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5658 u38 38) u102 102),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2697,Z7372,Z2697,Z2697⟩,Z3866⟩,⟨⟨(R u1 Z814 1),(R Z5135 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1854,Z5809,Z1854,Z1854⟩,⟨(R Z2925 u128 128),(R (R Z7619 u44 44) u108 108),(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4338,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z907 90),(R Z5170 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1921 u102 102),(R (R Z6219 u44 44) u108 108),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z3021 57),(R (R Z7714 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4644,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1132 7),(R (R Z5432 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u74 Z2180 74),Z6902,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3470⟩,⟨⟨Z496,Z4866,Z496,Z496⟩,⟨(R (R Z1366 u28 28) u31 31),Z5562,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2484,(R (R Z7244 u44 44) u108 108),Z2484,Z2484⟩,Z3737⟩,⟨⟨(R u7 Z720 7),(R Z5059 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5688,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2766 u125 125),(R (R Z7440 u44 44) u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4002⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4427 u38 38) u102 102),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z969,Z5222,Z969,Z969⟩,⟨(R u71 Z2013 71),(R Z6567 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4748,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5455 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2295,(R (R Z6955 u44 44) u108 108),Z2295,Z2295⟩,Z3528⟩,⟨⟨Z545,(R Z4909 u84 84),Z545,Z545⟩,⟨(R u90 Z1436 90),(R (R Z5599 u38 38) u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u121 Z2548 121),Z7286,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3786⟩,⟨⟨Z770,(R Z5095 u84 84),Z770,Z770⟩,⟨Z1773,(R (R Z5723 u38 38) u102 102),Z1773,Z1773⟩,⟨Z2852,(R (R Z7485 u44 44) u108 108),Z2852,Z2852⟩,Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4498,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,Z5251,Z1054,Z1054⟩,⟨Z2062,Z6779,Z2062,Z2062⟩,⟨Z3352,(R (R Z7829 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z362 71),Z4777,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1217,Z5477,Z1217,Z1217⟩,⟨(R u126 Z2377 126),Z7024,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3614⟩,⟨⟨Z609,Z4977,Z609,Z609⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5630,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2645,(R Z7330 u52 52),Z2645,Z2645⟩,Z3837⟩,⟨⟨Z799,(R Z5118 u84 84),Z799,Z799⟩,⟨Z1815,Z5764,Z1815,Z1815⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z7562 u44 44) u52 52) u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4547 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5288,Z1103,Z1103⟩,⟨(R u121 Z2112 121),(R (R Z6835 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3425⟩,⟨⟨(R u65 Z424 65),Z4836,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),Z5525,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u127 Z2437 127),(R (R Z7198 u44 44) u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3670⟩,⟨⟨Z651,Z5000,Z651,Z651⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5663,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2713 u114 114),Z7382,(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3875⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1863,Z5819,Z1863,Z1863⟩,⟨(R Z2930 u128 128),(R (R (R Z7628 u44 44) u52 52) u108 108),(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4218,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u108 108),Z5833,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2942 57),(R Z7649 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4574,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,Z5305,Z1112,Z1112⟩,⟨(R u121 Z2123 121),(R (R Z6859 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3433⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4847,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,⟨(R u90 Z1316 90),(R (R Z5535 u38 38) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u127 Z2443 127),Z7203,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3708⟩,⟨⟨(R u74 Z679 74),Z5027,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5669,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2718 u84 84) u114 114),Z7398,(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4362,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R Z5183 u84 84),Z926,Z926⟩,⟨(R u7 Z1984 7),(R Z6411 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R (R (R Z7728 u44 44) u52 52) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),Z4698,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5441,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2209,(R Z6907 u28 28),Z2209,Z2209⟩,Z3498⟩,⟨⟨Z509,Z4886,Z509,Z509⟩,⟨(R u95 Z1379 95),Z5582,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2504 u128 128),Z7265,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3760⟩,⟨⟨(R u71 Z740 71),(R Z5064 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u50 Z1726 50),Z5700,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u126 Z2800 126),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4470 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5232,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R (R (R Z6695 u44 44) u52 52) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z7808 u44 44) u108 108),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4756 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1195,(R (R Z5461 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2322,(R Z6980 u52 52),Z2322,Z2322⟩,Z3547⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4925,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5605 u38 38) u102 102),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),Z7293,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z779,(R (R (R Z5104 u38 38) u84 84) u102 102),Z779,Z779⟩,⟨Z1790,(R (R Z5734 u38 38) u102 102),Z1790,Z1790⟩,⟨Z2857,(R Z7510 u52 52),Z2857,Z2857⟩,(R (R Z4078 u38 38) u102 102)⟩⟩,⟨⟨⟨Z163,(R (R Z4514 u38 38) u102 102),Z163,Z163⟩,⟨Z1070,(R (R Z5261 u38 38) u102 102),Z1070,Z1070⟩,⟨Z2076,(R (R Z6789 u44 44) u108 108),Z2076,Z2076⟩,⟨Z3373,(R (R Z7843 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4802 u38 38) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1229 u84 84),Z5492,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2393 126),Z7174,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3619⟩,⟨⟨Z625,Z4987,Z625,Z625⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5645,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2655,(R Z7343 u28 28),Z2655,Z2655⟩,Z3858⟩,⟨⟨Z804,(R (R (R Z5127 u38 38) u84 84) u102 102),Z804,Z804⟩,⟨Z1822,Z5786,Z1822,Z1822⟩,⟨Z2910,(R Z7578 u28 28),Z2910,Z2910⟩,(R (R (R Z4146 u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4316,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5155 u84 84),Z864,Z864⟩,⟨(R Z1893 u38 38),Z5848,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2946 57),(R (R Z7678 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z269 u38 38),Z4594,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1121,Z5422,Z1121,Z1121⟩,⟨Z2131,(R (R Z6874 u44 44) u108 108),Z2131,Z2131⟩,Z3445⟩,⟨⟨(R u90 (R u74 Z480 74) 90),(R (R Z4852 u38 38) u102 102),(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5540 u38 38) u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2454,(R (R Z7223 u44 44) u108 108),Z2454,Z2454⟩,Z3715⟩,⟨⟨(R u74 Z691 74),Z5039,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u1 Z1672 1),Z5675,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2744 u54 54),Z7412,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4392,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,Z5208,Z941,Z941⟩,⟨(R u7 Z1992 7),(R Z6495 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R Z7750 u28 28) u44 44) u108 108),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4724,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5446,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2230,(R Z6915 u52 52),Z2230,Z2230⟩,Z3506⟩,⟨⟨Z519,Z4898,Z519,Z519⟩,⟨(R u90 Z1421 90),Z5589,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7273,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3775⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5069 u84 84),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z5712 u38 38) u102 102),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2825,(R Z7466 u52 52),Z2825,Z2825⟩,Z4036⟩⟩,⟨⟨⟨Z88,Z4476,Z88,Z88⟩,⟨Z1038,Z5238,Z1038,Z1038⟩,⟨Z2038,Z6748,Z2038,Z2038⟩,⟨Z3326,Z7818,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),(R Z4761 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1201,Z5466,Z1201,Z1201⟩,⟨Z2334,(R Z6990 u52 52),Z2334,Z2334⟩,Z3579⟩,⟨⟨Z578,Z4954,Z578,Z578⟩,⟨(R (R Z1498 u94 94) u125 125),Z5613,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2632,(R (R Z7303 u44 44) u108 108),Z2632,Z2632⟩,Z3826⟩,⟨⟨Z787,(R Z5108 u84 84),Z787,Z787⟩,⟨Z1796,(R (R Z5745 u38 38) u102 102),Z1796,Z1796⟩,⟨(R u127 Z2865 127),(R (R Z7529 u28 28) u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4090⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4534 u38 38) u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1075,Z5269,Z1075,Z1075⟩,⟨(R Z2080 u102 102),(R (R Z6802 u44 44) u108 108),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3382,(R (R Z7850 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z386,Z4822,Z386,Z386⟩,⟨(R Z1234 u84 84),Z5506,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2403,(R Z7186 u52 52),Z2403,Z2403⟩,Z3644⟩,⟨⟨Z632,Z4992,Z632,Z632⟩,⟨(R u95 Z1600 95),(R (R Z5654 u38 38) u102 102),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R Z2663 u123 123),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3862⟩,⟨⟨Z808,(R Z5131 u84 84),Z808,Z808⟩,⟨Z1847,Z5798,Z1847,Z1847⟩,⟨Z2917,(R (R Z7595 u28 28) u52 52),Z2917,Z2917⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4328 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 Z877 50),(R Z5163 u84 84),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1914,Z5869,Z1914,Z1914⟩,⟨(R u121 Z2963 121),(R (R Z7708 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,Z4614,Z287,Z287⟩,⟨(R Z1127 u94 94),Z5428,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R Z6879 u44 44) u52 52) u108 108),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,Z3454⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4857 u38 38) u102 102),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5555,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7234 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3722⟩,⟨⟨(R u7 Z707 7),Z5052,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z5683,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2757,(R Z7424 u28 28),Z2757,Z2757⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4422,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z5213,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2007 71),(R Z6543 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z7762 u28 28),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4740 u38 38) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5451,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z6936 u28 28),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3519⟩,⟨⟨Z541,(R Z4906 u84 84),Z541,Z541⟩,⟨Z1430,Z5594,Z1430,Z1430⟩,⟨(R u57 Z2518 57),(R Z7281 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3782⟩,⟨⟨Z759,(R (R (R Z5091 u38 38) u84 84) u102 102),Z759,Z759⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5717 u38 38) u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2848,(R (R Z7479 u44 44) u108 108),Z2848,Z2848⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4484,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1050,Z5248,Z1050,Z1050⟩,⟨(R Z2053 u38 38),Z6764,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3339,(R (R Z7823 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z343 7),Z4772,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1207,Z5473,Z1207,Z1207⟩,⟨(R Z2345 u125 125),(R Z7014 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3595⟩,⟨⟨Z589,Z4967,Z589,Z589⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5623,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2640,Z7308,Z2640,Z2640⟩,Z3832⟩,⟨⟨Z796,(R Z5115 u84 84),Z796,Z796⟩,⟨Z1808,Z5757,Z1808,Z1808⟩,⟨Z2874,(R (R Z7557 u44 44) u108 108),Z2874,Z2874⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4542 u38 38) u102 102),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1082,Z5282,Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z6816 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3388⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4828,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5518,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2432,(R Z7192 u28 28),Z2432,Z2432⟩,Z3651⟩,⟨⟨Z647,Z4997,Z647,Z647⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5659 u38 38) u102 102),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2698,(R Z7375 u52 52),Z2698,Z2698⟩,Z3868⟩,⟨⟨(R u1 Z817 1),(R Z5136 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1856,Z5812,Z1856,Z1856⟩,⟨(R Z2926 u128 128),(R (R Z7623 u44 44) u108 108),(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4342,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5173 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1922 u102 102),(R Z6255 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z3022 57),(R Z7716 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4654,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1135 7),Z5433,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6903,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3471⟩,⟨⟨Z497,Z4878,Z497,Z497⟩,⟨Z1370,Z5563,Z1370,Z1370⟩,⟨Z2489,(R Z7246 u52 52),Z2489,Z2489⟩,Z3738⟩,⟨⟨(R u7 Z723 7),(R Z5060 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5689,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2767 u125 125),(R Z7442 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R (R Z4006 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4434,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,Z5223,Z971,Z971⟩,⟨(R u71 Z2016 71),(R (R Z6615 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7798,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4749,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1189,(R (R Z5456 u38 38) u102 102),Z1189,Z1189⟩,⟨Z2310,(R Z6957 u52 52),Z2310,Z2310⟩,Z3531⟩,⟨⟨Z546,(R Z4911 u84 84),Z546,Z546⟩,⟨(R Z1445 u84 84),(R (R Z5600 u38 38) u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u121 Z2550 121),(R (R Z7287 u44 44) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3789⟩,⟨⟨Z771,(R Z5098 u84 84),Z771,Z771⟩,⟨Z1779,(R (R Z5728 u38 38) u102 102),Z1779,Z1779⟩,⟨(R u127 Z2853 127),(R Z7491 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z4062⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4500,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,Z5255,Z1056,Z1056⟩,⟨Z2064,Z6780,Z2064,Z2064⟩,⟨Z3353,(R (R Z7833 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z363 71),Z4780,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z5479,Z1222,Z1222⟩,⟨(R u126 Z2380 126),(R (R Z7027 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3615⟩,⟨⟨Z615,Z4979,Z615,Z615⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5633,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2646,Z7332,Z2646,Z2646⟩,Z3839⟩,⟨⟨Z800,(R Z5119 u84 84),Z800,Z800⟩,⟨Z1816,Z5766,Z1816,Z1816⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7563 u44 44) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4548 u38 38) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5289,Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6836,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427⟩,⟨⟨(R u65 Z427 65),(R (R Z4838 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z5530,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2438,Z7199,Z2438,Z2438⟩,Z3689⟩,⟨⟨Z652,(R (R Z5007 u38 38) u102 102),Z652,Z652⟩,⟨(R u95 Z1637 95),Z5664,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R Z2714 u84 84) u114 114),(R (R Z7384 u44 44) u108 108),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3876⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1865 u108 108),Z5821,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2938 57),(R Z7630 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4246,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z5149 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u108 108),Z5835,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2943 57),(R (R Z7663 u44 44) u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4582,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5308,Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z6861 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3437⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4849 u38 38) u102 102),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5537 u38 38) u102 102),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u127 Z2444 127),Z7204,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3710⟩,⟨⟨(R u74 Z683 74),Z5034,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1659,Z5670,Z1659,Z1659⟩,⟨Z2735,Z7400,Z2735,Z2735⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4364,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R Z5185 u84 84),Z932,Z932⟩,⟨(R u7 Z1986 7),Z6419,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7729 u44 44) u108 108),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4702,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R Z5443 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2210 u44 44),Z6910,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3500⟩,⟨⟨Z512,Z4887,Z512,Z512⟩,⟨Z1381,Z5584,Z1381,Z1381⟩,⟨(R (R Z2505 u108 108) u128 128),Z7267,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3762⟩,⟨⟨(R u71 Z742 71),(R Z5065 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u50 Z1732 50),Z5705,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u126 Z2807 126),(R Z7450 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4022⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4471 u38 38) u102 102),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z994 u28 28) u52 52),Z5233,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),(R (R Z6699 u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R (R Z7812 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4757 u38 38) u84 84) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,(R (R Z5462 u38 38) u102 102),Z1197,Z1197⟩,⟨Z2323,(R Z6982 u28 28),Z2323,Z2323⟩,Z3572⟩,⟨⟨(R u74 Z573 74),Z4930,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u95 Z1484 95),(R (R Z5606 u38 38) u102 102),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7296,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3823⟩,⟨⟨Z782,(R Z5105 u84 84),Z782,Z782⟩,⟨Z1792,(R (R Z5735 u38 38) u102 102),Z1792,Z1792⟩,⟨(R u127 Z2859 127),(R Z7512 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R (R Z4080 u38 38) u102 102)⟩⟩,⟨⟨⟨Z164,(R (R Z4518 u38 38) u102 102),Z164,Z164⟩,⟨Z1072,(R (R Z5264 u38 38) u102 102),Z1072,Z1072⟩,⟨(R Z2077 u102 102),(R Z6791 u52 52),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3375,(R (R (R Z7844 u44 44) u52 52) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z368 71),Z4804,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1230 u84 84),Z5499,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2396 u102 102),(R Z7178 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3620⟩,⟨⟨Z628,Z4988,Z628,Z628⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5648,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2658,Z7348,Z2658,Z2658⟩,Z3859⟩,⟨⟨Z805,(R Z5128 u84 84),Z805,Z805⟩,⟨Z1825,Z5789,Z1825,Z1825⟩,⟨Z2911,(R (R Z7584 u44 44) u108 108),Z2911,Z2911⟩,(R (R (R Z4147 u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4318,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z865,(R Z5158 u84 84),Z865,Z865⟩,⟨(R Z1894 u38 38),Z5850,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R (R Z7683 u44 44) u52 52) u108 108),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z270 u38 38),Z4602,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1123 u94 94),Z5423,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z6875,Z2136,Z2136⟩,Z3446⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R (R Z4854 u38 38) u102 102),(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,⟨Z1341,Z5546,Z1341,Z1341⟩,⟨Z2463,(R Z7225 u52 52),Z2463,Z2463⟩,Z3716⟩,⟨⟨(R u74 Z696 74),Z5040,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1689 65),Z5678,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2746,(R Z7413 u28 28),Z2746,Z2746⟩,Z3958⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4406,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,Z5209,Z958,Z958⟩,⟨(R u7 Z1993 7),Z6503,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R Z7752 u28 28) u52 52),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4733 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5447,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2233,Z6918,Z2233,Z2233⟩,Z3512⟩,⟨⟨Z529,Z4899,Z529,Z529⟩,⟨(R u90 Z1423 90),Z5590,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u57 (R u50 Z2512 50) 57),(R (R Z7274 u44 44) u108 108),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3776⟩,⟨⟨(R u71 Z749 71),(R Z5071 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u102 102),(R (R Z5713 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2826,Z7469,Z2826,Z2826⟩,Z4038⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4478,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z5239,Z1044,Z1044⟩,⟨Z2047,Z6749,Z2047,Z2047⟩,⟨Z3333,(R (R Z7819 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z340 7),(R Z4764 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1202,Z5469,Z1202,Z1202⟩,⟨Z2339,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2339,Z2339⟩,Z3589⟩,⟨⟨(R u74 Z583 74),(R (R Z4955 u38 38) u102 102),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u95 Z1580 95),Z5614,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R Z2634 u52 52),Z7304,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3827⟩,⟨⟨Z788,(R Z5111 u84 84),Z788,Z788⟩,⟨Z1797,(R (R Z5747 u38 38) u102 102),Z1797,Z1797⟩,⟨(R u127 Z2866 127),(R (R Z7542 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4110⟩⟩,⟨⟨⟨Z189,(R (R Z4535 u38 38) u102 102),Z189,Z189⟩,⟨Z1076,Z5274,Z1076,Z1076⟩,⟨Z2081,(R Z6804 u52 52),Z2081,Z2081⟩,Z3384⟩,⟨⟨Z387,Z4824,Z387,Z387⟩,⟨Z1235,Z5509,Z1235,Z1235⟩,⟨Z2405,Z7187,Z2405,Z2405⟩,Z3645⟩,⟨⟨Z635,Z4993,Z635,Z635⟩,⟨Z1606,(R (R Z5655 u38 38) u102 102),Z1606,Z1606⟩,⟨(R Z2664 u123 123),(R (R Z7360 u28 28) u52 52),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3863⟩,⟨⟨Z809,(R Z5133 u84 84),Z809,Z809⟩,⟨Z1850,Z5800,Z1850,Z1850⟩,⟨Z2920,(R (R Z7608 u44 44) u108 108),Z2920,Z2920⟩,(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4330,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z885 u26 26),(R Z5165 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1919 u102 102),(R (R Z6015 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7710 u52 52),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z294,Z4616,Z294,Z294⟩,⟨(R Z1128 u94 94),Z5429,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u74 Z2169 74),(R (R Z6880 u44 44) u108 108),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3456⟩,⟨⟨(R u74 Z488 74),Z4860,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5557,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7236 u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R u7 Z710 7),Z5054,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z5684,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2758,(R (R Z7430 u44 44) u108 108),Z2758,Z2758⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4425 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),Z5215,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2010 71),(R (R (R Z6555 u28 28) u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4746,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5452,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2240 u108 108) u123 123),Z6941,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3522⟩,⟨⟨Z543,(R Z4907 u84 84),Z543,Z543⟩,⟨(R u90 Z1432 90),Z5596,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u121 Z2544 121),(R (R Z7283 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3783⟩,⟨⟨Z765,(R Z5092 u84 84),Z765,Z765⟩,⟨(R (R Z1764 u102 102) u114 114),(R (R Z5721 u38 38) u102 102),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R Z2850 u63 63),(R (R Z7483 u44 44) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4486,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z5249,Z1051,Z1051⟩,⟨Z2055,Z6765,Z2055,Z2055⟩,⟨Z3341,(R (R Z7827 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4773 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,Z5474,Z1210,Z1210⟩,⟨(R Z2346 u125 125),Z7017,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3596⟩,⟨⟨(R Z597 u108 108),Z4971,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u95 Z1584 95),Z5625,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2642,(R (R Z7316 u44 44) u108 108),Z2642,Z2642⟩,Z3833⟩,⟨⟨Z797,(R (R (R Z5116 u38 38) u84 84) u102 102),Z797,Z797⟩,⟨Z1813,Z5758,Z1813,Z1813⟩,⟨Z2878,(R Z7559 u52 52),Z2878,Z2878⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z4545 u38 38) u102 102),Z194,Z194⟩,⟨Z1088,Z5283,Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R (R Z6825 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4834,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5519,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u127 Z2433 127),Z7195,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3663⟩,⟨⟨Z649,Z4998,Z649,Z649⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z5660 u38 38) u102 102),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2700,Z7377,Z2700,Z2700⟩,Z3873⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1857,Z5814,Z1857,Z1857⟩,⟨(R Z2928 u128 128),(R Z7625 u52 52),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4350,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z5174 u84 84),Z917,Z917⟩,⟨Z1923,Z6299,Z1923,Z1923⟩,⟨(R u57 Z3032 57),(R (R Z7719 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4658,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1139 7),Z5436,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,Z6904,Z2189,Z2189⟩,Z3472⟩,⟨⟨Z499,Z4879,Z499,Z499⟩,⟨(R u95 Z1372 95),Z5564,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2495,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2495,Z2495⟩,Z3739⟩,⟨⟨(R u71 Z733 71),(R Z5061 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z5691,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2769 u125 125),(R Z7445 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R Z4008 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4450,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5227,Z973,Z973⟩,⟨(R u71 Z2018 71),(R (R Z6639 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3207 126),(R (R Z7799 u44 44) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4751 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1191,(R (R Z5457 u38 38) u102 102),Z1191,Z1191⟩,⟨(R Z2316 u46 46),(R (R Z6967 u44 44) u108 108),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3534⟩,⟨⟨Z551,(R Z4914 u84 84),Z551,Z551⟩,⟨Z1447,(R (R Z5601 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u121 Z2551 121),(R (R (R Z7288 u44 44) u52 52) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩,⟨⟨Z774,(R Z5100 u84 84),Z774,Z774⟩,⟨Z1782,(R (R Z5729 u38 38) u102 102),Z1782,Z1782⟩,⟨Z2854,(R (R Z7497 u44 44) u108 108),Z2854,Z2854⟩,Z4064⟩⟩,⟨⟨⟨Z141,Z4502,Z141,Z141⟩,⟨Z1058,(R (R Z5258 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2073,Z6782,Z2073,Z2073⟩,⟨Z3355,Z7834,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z364 71),Z4781,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1223,Z5484,Z1223,Z1223⟩,⟨(R u126 Z2384 126),(R (R Z7031 u44 44) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3616⟩,⟨⟨Z618,(R (R Z4980 u38 38) u102 102),Z618,Z618⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5634,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2649,(R Z7333 u28 28),Z2649,Z2649⟩,Z3840⟩,⟨⟨Z801,(R Z5120 u84 84),Z801,Z801⟩,⟨Z1817,Z5772,Z1817,Z1817⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7564 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4556,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,Z5290,Z1106,Z1106⟩,⟨(R u121 Z2117 121),(R Z6837 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428⟩,⟨⟨(R u65 Z428 65),Z4841,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5532 u38 38) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u127 Z2439 127),(R Z7200 u52 52),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3690⟩,⟨⟨Z654,(R (R Z5008 u38 38) u102 102),Z654,Z654⟩,⟨(R u95 Z1638 95),Z5665,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R Z2715 u84 84) u114 114),(R (R Z7388 u44 44) u108 108),(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩,Z3877⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1866 u108 108),Z5829,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2939 57),(R (R Z7639 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4248,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z5153 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z5844,Z1871,Z1871⟩,⟨(R u57 Z2944 57),Z7668,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z247,Z4584,Z247,Z247⟩,⟨Z1115,Z5310,Z1115,Z1115⟩,⟨(R u121 Z2126 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3439⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4850 u38 38) u102 102),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R Z5538 u38 38) u102 102),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u127 Z2446 127),(R (R Z7211 u44 44) u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3712⟩,⟨⟨(R u74 Z685 74),Z5037,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u1 Z1663 1),Z5672,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2740 u54 54),(R (R Z7407 u44 44) u108 108),(R Z2740 u54 54),(R Z2740 u54 54)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4374,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R Z5188 u84 84),Z938,Z938⟩,⟨(R u7 Z1987 7),(R (R Z6435 u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7744 u28 28) u44 44) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4716,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5444,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2212 u44 44),Z6912,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3501⟩,⟨⟨Z514,Z4894,Z514,Z514⟩,⟨(R u95 Z1384 95),(R (R Z5587 u38 38) u102 102),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2506 u108 108) u128 128),(R (R Z7268 u44 44) u108 108),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3763⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5066 u84 84),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1734 u38 38),(R (R Z5708 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u126 Z2813 126),(R (R Z7451 u28 28) u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4030⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4472 u38 38) u102 102),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1023,(R (R Z5236 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2024,Z6716,Z2024,Z2024⟩,⟨Z3318,(R (R (R Z7813 u44 44) u52 52) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),(R Z4758 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,Z5464,Z1198,Z1198⟩,⟨Z2325,Z6985,Z2325,Z2325⟩,Z3574⟩,⟨⟨(R u74 Z574 74),Z4935,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u95 Z1485 95),Z5608,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R Z7297 u28 28),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,Z3824⟩,⟨⟨Z783,(R Z5106 u84 84),Z783,Z783⟩,⟨Z1793,(R (R Z5736 u38 38) u102 102),Z1793,Z1793⟩,⟨(R u127 Z2860 127),(R (R Z7518 u44 44) u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩,Z4082⟩⟩,⟨⟨⟨Z182,(R (R Z4522 u38 38) u102 102),Z182,Z182⟩,⟨Z1073,(R (R Z5266 u38 38) u102 102),Z1073,Z1073⟩,⟨(R Z2078 u102 102),(R Z6796 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3376,(R (R Z7845 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z369 71),Z4811,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1231 u84 84),Z5501,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2401,Z7183,Z2401,Z2401⟩,Z3641⟩,⟨⟨Z629,Z4989,Z629,Z629⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5650,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2660 u123 123),(R (R Z7349 u44 44) u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3860⟩,⟨⟨Z806,(R Z5129 u84 84),Z806,Z806⟩,⟨Z1831,Z5791,Z1831,Z1831⟩,⟨Z2914,(R Z7586 u52 52),Z2914,Z2914⟩,(R (R (R Z4148 u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4322,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u50 Z868 50),(R Z5161 u84 84),(R u50 Z868 50),(R u50 Z868 50)⟩,⟨Z1897,Z5864,Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z271 u38 38),Z4606,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1124 u94 94),Z5424,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6876 u52 52),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3451⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4855 u38 38) u102 102),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1355,Z5547,Z1355,Z1355⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7227,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3718⟩,⟨⟨(R Z702 u94 94),Z5049,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1692 65),Z5680,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2748,(R (R Z7419 u44 44) u108 108),Z2748,Z2748⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4408,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,Z5210,Z961,Z961⟩,⟨(R u7 Z1995 7),(R (R Z6519 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z7759 u28 28) u44 44) u108 108),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4734,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5449,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R (R Z2236 u108 108) u123 123),Z6926,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3515⟩,⟨⟨Z535,Z4901,Z535,Z535⟩,⟨(R u90 Z1424 90),Z5591,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u57 (R u50 Z2515 50) 57),(R Z7276 u52 52),(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,Z3778⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5089 u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5714 u38 38) u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2829,(R (R Z7470 u44 44) u108 108),Z2829,Z2829⟩,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4481,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5245,Z1046,Z1046⟩,⟨Z2050,(R (R Z6760 u44 44) u108 108),Z2050,Z2050⟩,⟨Z3335,Z7820,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z341 7),(R Z4765 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1203,Z5470,Z1203,Z1203⟩,⟨(R Z2342 u125 125),(R (R Z6999 u28 28) u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3591⟩,⟨⟨(R u74 Z584 74),Z4957,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u95 Z1581 95),Z5615,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R Z2635 u52 52),(R Z7305 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3829⟩,⟨⟨Z790,(R Z5112 u84 84),Z790,Z790⟩,⟨Z1799,(R (R Z5748 u38 38) u102 102),Z1799,Z1799⟩,⟨(R u127 Z2868 127),(R (R Z7548 u44 44) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4116⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4536 u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1077,Z5275,Z1077,Z1077⟩,⟨(R Z2082 u102 102),(R Z6808 u28 28),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3385⟩,⟨⟨(R u1 Z398 1),Z4826,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5513,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2428,Z7188,Z2428,Z2428⟩,Z3647⟩,⟨⟨Z644,Z4994,Z644,Z644⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R Z5656 u38 38) u102 102),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨(R Z2665 u123 123),Z7370,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3864⟩,⟨⟨Z810,(R Z5134 u84 84),Z810,Z810⟩,⟨Z1851,Z5807,Z1851,Z1851⟩,⟨Z2923,(R (R Z7614 u44 44) u108 108),Z2923,Z2923⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4334,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z895 90),(R Z5168 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1920 u102 102),(R Z6195 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z3020 57),Z7713,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4642,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,Z5431,Z1129,Z1129⟩,⟨(R u74 Z2171 74),(R Z6881 u52 52),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3458⟩,⟨⟨Z493,Z4864,Z493,Z493⟩,⟨(R Z1365 u28 28),Z5559,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2482,Z7243,Z2482,Z2482⟩,Z3735⟩,⟨⟨(R u7 Z716 7),(R Z5058 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5685,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2764,Z7437,Z2764,Z2764⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4426 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),Z5220,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z6563 u28 28) u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4747,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5454 u38 38) u102 102),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2241 u123 123),(R (R Z6942 u44 44) u108 108),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3525⟩,⟨⟨Z544,(R Z4908 u84 84),Z544,Z544⟩,⟨(R u90 Z1433 90),(R (R Z5598 u38 38) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u121 Z2547 121),(R Z7285 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3784⟩,⟨⟨Z769,(R Z5093 u84 84),Z769,Z769⟩,⟨Z1765,(R (R Z5722 u38 38) u102 102),Z1765,Z1765⟩,⟨(R Z2851 u63 63),(R (R (R Z7484 u44 44) u52 52) u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4054⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4494,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,Z5250,Z1053,Z1053⟩,⟨Z2061,(R (R Z6775 u44 44) u108 108),Z2061,Z2061⟩,⟨Z3351,(R (R (R Z7828 u44 44) u52 52) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z361 71),Z4774,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,Z5476,Z1212,Z1212⟩,⟨(R Z2347 u125 125),(R (R Z7018 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3613⟩,⟨⟨Z599,Z4972,Z599,Z599⟩,⟨(R u95 Z1585 95),Z5628,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2643,(R (R Z7328 u44 44) u108 108),Z2643,Z2643⟩,Z3835⟩,⟨⟨Z798,(R Z5117 u84 84),Z798,Z798⟩,⟨Z1814,Z5759,Z1814,Z1814⟩,⟨Z2888,(R (R Z7561 u44 44) u108 108),Z2888,Z2888⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4546 u38 38) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5285,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z6829 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4835,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5521 u38 38) u102 102),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u127 Z2435 127),Z7197,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3665⟩,⟨⟨Z650,Z4999,Z650,Z650⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5661 u38 38) u102 102),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2709,(R (R Z7379 u44 44) u108 108),Z2709,Z2709⟩,Z3874⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5139 u38 38) u84 84) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1860,Z5818,Z1860,Z1860⟩,⟨(R Z2929 u128 128),(R (R Z7627 u44 44) u108 108),(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4354,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z919,(R Z5175 u84 84),Z919,Z919⟩,⟨Z1977,(R (R Z6335 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R (R Z7723 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4662,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5438,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,Z6905,Z2204,Z2204⟩,Z3489⟩,⟨⟨Z500,Z4884,Z500,Z500⟩,⟨(R u95 Z1373 95),Z5570,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z7255 u28 28) u52 52),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3756⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z5698,Z1712,Z1712⟩,⟨(R Z2770 u125 125),(R Z7446 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4010⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4464,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z976,Z5228,Z976,Z976⟩,⟨(R u71 Z2019 71),(R (R Z6659 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7801 u52 52),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4754 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R (R Z5459 u38 38) u102 102),Z1193,Z1193⟩,⟨(R Z2318 u46 46),Z6976,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3545⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4917 u84 84),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1464,(R (R Z5603 u38 38) u102 102),Z1464,Z1464⟩,⟨(R Z2556 u114 114),(R (R Z7289 u44 44) u108 108),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3803⟩,⟨⟨Z776,(R Z5102 u84 84),Z776,Z776⟩,⟨Z1787,(R (R Z5730 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2855,(R Z7499 u52 52),Z2855,Z2855⟩,Z4068⟩⟩,⟨⟨⟨Z161,Z4503,Z161,Z161⟩,⟨Z1062,(R (R Z5259 u38 38) u102 102),Z1062,Z1062⟩,⟨Z2074,(R Z6783 u28 28),Z2074,Z2074⟩,⟨Z3357,(R (R Z7837 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z365 71),Z4782,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1224,Z5485,Z1224,Z1224⟩,⟨(R u126 Z2386 126),(R (R (R Z7032 u44 44) u52 52) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3617⟩,⟨⟨Z620,Z4982,Z620,Z620⟩,⟨(R u95 Z1591 95),Z5635,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2651,Z7336,Z2651,Z2651⟩,Z3841⟩,⟨⟨Z802,(R Z5122 u84 84),Z802,Z802⟩,⟨Z1818,Z5781,Z1818,Z1818⟩,⟨Z2905,(R (R Z7574 u44 44) u108 108),Z2905,Z2905⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4562,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z5293,Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430⟩,⟨⟨(R u65 Z430 65),Z4842,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R Z5533 u38 38) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2440,Z7201,Z2440,Z2440⟩,Z3691⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R Z5010 u38 38) u102 102),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u95 Z1640 95),Z5667,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R (R Z7393 u44 44) u52 52) u108 108),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3878⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1867,Z5830,Z1867,Z1867⟩,⟨(R u57 Z2940 57),(R Z7641 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29327 ok29327)
