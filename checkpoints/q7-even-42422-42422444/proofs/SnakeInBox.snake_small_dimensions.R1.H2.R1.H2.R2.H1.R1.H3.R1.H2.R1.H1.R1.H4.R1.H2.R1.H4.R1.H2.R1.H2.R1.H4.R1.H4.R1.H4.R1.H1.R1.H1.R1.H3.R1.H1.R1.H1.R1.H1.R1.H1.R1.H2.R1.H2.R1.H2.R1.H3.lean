import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s34323 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 8265096202707324796972) (lf 2617548835) (lf 2617548835)) (node (lf 6912811079) (lf 7010510420318724866056) (lf 6912811079) (lf 6912811079)) (node (lf 1876069) (lf 828750302701420570) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 85770967105564) (lf 1400971) (lf 1400971)) (node (lf 96218878664867) (lf 7822320312737077985344) (lf 96218878664867) (lf 96218878664867)) (node (lf 927853687049044106) (lf 7010429357724455305228) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856897071) (lf 7010510435711887654948) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14027202705) (lf 900825487650652224) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 9150593979034708475980) (lf 16174686381) (lf 16174686381)) (node (lf 123709085524113) (lf 882806691430170636) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577847487) (lf 972881985465417790) (lf 16577847487) (lf 16577847487))) (node (node (lf 8043618172539944263818) (lf 1035953265466703883) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575599) (lf 6493884492663606050824) (lf 12953575599) (lf 12953575599)) (node (lf 123709622493385) (lf 7010483406417541988374) (lf 123709622493385) (lf 123709622493385)) (lf 3211569))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 1315075282931302404) (lf 918844280247222326) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729259987013) (lf 8781415865796572561416) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 909828290133966874) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046280383705464964) (lf 1116978478823964700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351104630041640972) (lf 8412724209487914467392) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13758980293) (lf 7231799293808627335180) (lf 13758980293) (lf 13758980293)) (node (lf 62129454063665) (lf 7969876235535350530084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5704491029) (lf 1026930675532202056) (lf 5704491029) (lf 5704491029)) (node (lf 1466531) (lf 8855446078252865290324) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 828744804740546580) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 999917876880851032) (lf 3514795) (lf 3514795))) (node (node (lf 720662262378037388) (lf 1117024658043895920) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624272032) (lf 8191020976244990836744) (lf 106115624272032) (lf 106115624272032)) (node (lf 12765570287405265141786) (lf 7305658333195195957270) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 1117009263874179126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 1071957875511640072) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720617126) (lf 6494019613846566944800) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433745) (lf 105562176487478) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8265096218100487585864) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 6125039685380314759180) (lf 7449731143) (lf 7449731143)) (node (lf 13651122103079349665842) (lf 7969903258232626429990) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10134634630) (lf 1117004866834595916) (lf 10134634630) (lf 10134634630)) (node (lf 11437512784544503578662) (lf 1117015860944126048) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118761551593620) (lf 6493974571253223391252) (lf 118761551593620) (lf 118761551593620)) (node (lf 3293455) (lf 8191291225207982391364) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 8412616103305648078876) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 8781325793804024987656) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 909828289865531414) (lf 14967070927) (lf 14967070927)) (lf 3457353))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 828759099600830600) (lf 8043681238323460374586) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 936859236700815496) (lf 8191264170624869285896) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 58830516477995) (lf 855771897110446112) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5435957261) (lf 131950724382774) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 8486529204579442917448) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 738667311682322444) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 7969876238833885413418) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1035947770123173978) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 765696606900404250) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288969) (lf 7969876226739257507860) (lf 6510288969) (lf 6510288969)) (node (lf 3522845) (lf 1071971067906293840) (lf 3522845) (lf 3522845))) (node (node (lf 6510092321) (lf 954857684640120876) (lf 6510092321) (lf 6510092321)) (node (lf 117111747322053) (lf 7674566185375712411656) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958062288) (lf 7969885235038023893014) (lf 123709958062288) (lf 123709958062288)) (lf 3359063)))) (node (node (node (node (lf 548875) (lf 3375461) (lf 548875) (lf 548875)) (node (lf 6644097059) (lf 9150593961442522431532) (lf 6644097059) (lf 6644097059)) (node (lf 113812943986883) (lf 7674593206973476683784) (lf 113812943986883) (lf 113812943986883)) (node (lf 13134604255219359170628) (lf 7674566195271317061658) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 24740957888517) (lf 918820095219302428) (lf 24740957888517) (lf 24740957888517)) (node (lf 6862972516324592599178) (lf 8486403099391829803072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 7674512144379207122956) (lf 1679437) (lf 1679437)) (node (lf 13503521126143398363182) (lf 7674611236765148987428) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403094675) (lf 1026926277217255488) (lf 10403094675) (lf 10403094675)) (node (lf 16174817457) (lf 8855473095452583051340) (lf 16174817457) (lf 16174817457)) (node (lf 8265082710607389065360) (lf 101164465848332) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16510730430) (lf 936856486981271620) (lf 16510730430) (lf 16510730430))) (node (node (lf 18143888236565) (lf 1117018061242564708) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299262110) (lf 7674476113383164837896) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1117015867454554312) (lf 7674566193072293806102) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195187))) (node (node (node (lf 1597587) (lf 3539307) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 1026930672914726966) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 7674638242969750470664) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 891797395594592282) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385041) (lf 900814492534374444) (lf 385041) (lf 385041)) (node (lf 11879686315) (lf 9150620994035402981440) (lf 11879686315) (lf 11879686315)) (node (lf 14027432077) (lf 7969669056758351577100) (lf 14027432077) (lf 14027432077)) (node (lf 1657386792259289136) (lf 7010555472807673069606) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10537312389) (lf 1080973870792310856) (lf 10537312389) (lf 10537312389)) (node (lf 12416606373) (lf 1035944469642133588) (lf 12416606373) (lf 12416606373)) (node (lf 1744981) (lf 8191029990041315360788) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 7969876249829001691198) (lf 3211529) (lf 3211529))) (node (node (lf 87971467526284) (lf 85769020948508) (lf 87971467526284) (lf 87971467526284)) (node (lf 1597507) (lf 6124994647185017716744) (lf 1597507) (lf 1597507)) (node (lf 122060489244874) (lf 747680008495218710) (lf 122060489244874) (lf 122060489244874)) (lf 3473729))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 123152416636982) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614661) (lf 7305793433487435923464) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731273498697) (lf 7969786161343779700768) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695883) (lf 116557561364534) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 8855392028460266979400) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 7010483400919983849484) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 972868785957175334) (lf 1859795) (lf 1859795))) (node (node (lf 5972877333) (lf 1008922873824018516) (lf 5972877333) (lf 5972877333)) (node (lf 16711688377) (lf 1080989262411546724) (lf 16711688377) (lf 16711688377)) (node (lf 5973270551) (lf 7674566191972782178324) (lf 5973270551) (lf 5973270551)) (node (lf 3490073) (lf 7969903275824812474438) (lf 3490073) (lf 3490073))) (node (node (lf 10671579287) (lf 9150539909450900865052) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150531) (lf 6272586614173472079880) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018385) (lf 101165136936982) (lf 53332690018385) (lf 53332690018385)) (lf 3457357))) (node (node (node (lf 4899020805) (lf 3506557) (lf 4899020805) (lf 4899020805)) (node (lf 101166882275464) (lf 900822187169611834) (lf 101166882275464) (lf 101166882275464)) (node (lf 1663051) (lf 8191327221019652587528) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 8191237162221244547104) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288604689) (lf 900822189384204346) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446929) (lf 1035937872572366920) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298454544) (lf 828755799320117260) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023655) (lf 972878686393663536) (lf 2023655) (lf 2023655))) (node (node (lf 85232590831888008332066826) (lf 1080983766396960858) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454618) (lf 91267317694502) (lf 104466155454618) (lf 104466155454618)) (node (lf 729161) (lf 891794097059708948) (lf 729161) (lf 729161)) (lf 3211559)) (node (node (lf 123708011454623) (lf 9150422824656682041388) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 6272631650169745866760) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 7969903249436533407766) (lf 1859683) (lf 1859683)) (lf 3539287)))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 9150666019036560490540) (lf 11476983971) (lf 11476983971)) (node (lf 927851487757353094) (lf 8781397851398063046664) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13134604255219358924836) (lf 7010510430214329516058) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 81000833945388945089052676) (lf 1008892087498440732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 7822338327135587500096) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388872717) (lf 8781316788803793485836) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 7231916400593078714404) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 1116998269764829248) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8265123246295321624660) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 7674728317161321299980) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3187075) (lf 936857586492899398) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305635348) (lf 1080990363466727526) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028256) (lf 5534689829625983565832) (lf 175926223028256) (lf 175926223028256)) (node (lf 136354476007624) (lf 6125057705276382412822) (lf 136354476007624) (lf 136354476007624)) (lf 3522871))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 1876133) (lf 1117002666804314166) (lf 1876133) (lf 1876133)) (node (lf 48933703852101) (lf 8781442887394336833544) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941383) (lf 6272640670563140157472) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385031) (lf 1026915282100977708) (lf 385031) (lf 385031)) (node (lf 11879686285) (lf 8043699260418551283784) (lf 11879686285) (lf 11879686285)) (node (lf 5436465227) (lf 6272586616372495335436) (lf 5436465227) (lf 5436465227)) (node (lf 16174948529) (lf 972878685722574886) (lf 16174948529) (lf 16174948529))) (node (node (lf 954848892909928580) (lf 1117002666804314123) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12349489316) (lf 9150666041026793046100) (lf 12349489316) (lf 12349489316)) (node (lf 12544308434414017740820) (lf 6272586620770541846548) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178765) (lf 936853183077679166) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 8412580074508629049372) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 7010438362724686807048) (lf 13356277955) (lf 13356277955)) (node (lf 1826911) (lf 7969759134248457289750) (lf 1826911) (lf 1826911)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 126450951569462) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614601) (lf 882780300735184904) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642341) (lf 882806692772347936) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433759) (lf 123154631229494) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 981894677043822664) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 7674566187574735667212) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 7969786166841337839658) (lf 991349) (lf 991349))) (node (node (lf 2214764553) (lf 1035944469373550603) (lf 2214764553) (lf 2214764553)) (node (lf 34638576115755) (lf 9150666050922397696102) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104422856315781190) (lf 7305658332095684329492) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3244315) (lf 936857581124190278) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 1008892085552283676) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 7305604282303086018568) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 7305793441184017317910) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244369))) (node (node (node (lf 900799099506311300) (lf 9328574471) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32438613270563) (lf 8265096210403906191418) (lf 32438613270563) (lf 32438613270563)) (node (lf 99739700883462732043010058) (lf 5534689831825006821388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876173) (lf 891800694129475616) (lf 1876173) (lf 1876173))) (node (node (lf 10805715085) (lf 1008908580441292858) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333661712) (lf 1117002666804592712) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132505178595529) (lf 7453250294686092181516) (lf 132505178595529) (lf 132505178595529)) (node (lf 1693419988264583272) (lf 7969876242132420296752) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120407194837147) (lf 1026943869671735392) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 118755108388952) (lf 1564735) (lf 1564735)) (node (lf 6510288981) (lf 999880488116797460) (lf 6510288981) (lf 6510288981)) (lf 3162411)) (node (node (lf 123708011454609) (lf 8412616112101741101100) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 7453223270889304653832) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913024067) (lf 8191327228716233981974) (lf 6913024067) (lf 6913024067)) (lf 3473755)))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 954868679756480566) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 7305676339897124077576) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273482279) (lf 765696606027989018) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 112710479126669) (lf 85771235967004) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 8265096213702441074752) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920055308) (lf 6124994649384040972300) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1974385) (lf 792723701350400036) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 954873081494143048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 9150566961834990714964) (lf 3959840803) (lf 3959840803)) (node (lf 745555) (lf 5682272796012252938260) (lf 745555) (lf 745555)) (node (lf 3318163) (lf 972888582535184458) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 1117019160754192486) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 828743704423596040) (lf 106115691389089) (lf 106115691389089)) (node (lf 50033349713947) (lf 7969732112650693017622) (lf 50033349713947) (lf 50033349713947)) (lf 3473723))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 1008922871206674486) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166948361) (lf 936849886690279432) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846534) (lf 7674593220167616217120) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81605370723245044590002182) (lf 1035922481624170540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 918844282260521032) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 7969687071156861091852) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 7969876236634862157862) (lf 974931) (lf 974931))) (node (node (lf 253975) (lf 1035940073541779532) (lf 253975) (lf 253975)) (node (lf 12349374612) (lf 1117012562409242714) (lf 12349374612) (lf 12349374612)) (node (lf 119311307415701) (lf 7969687075554907602964) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 8191246189211708604484) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 9150449837458353291292) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 7674521149379438624776) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195727) (lf 792716004769005590) (lf 123710025195727) (lf 123710025195727)) (lf 3211591))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (node (lf 12416589989) (lf 1117024657037197366) (lf 12416589989) (lf 12416589989)) (node (lf 119310502109321) (lf 8191246156226359771144) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196226605860044900) (lf 101165808025632) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1187857) (lf 9060565046) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 8486511190180933402696) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092566125297862) (lf 7010501415318493364236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 972878685991010346) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056276323024916) (lf 1117009264881107028) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1414164371814629402) (lf 765694407877148694) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510288981) (lf 792714905257377812) (lf 6510288981) (lf 6510288981)) (node (lf 3391773) (lf 1071965570348154950) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 9150620974244193681436) (lf 4362346525) (lf 4362346525)) (node (lf 117111478853827) (lf 828750301493461000) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025179345) (lf 8191237156723686408214) (lf 123710025179345) (lf 123710025179345)) (lf 3424597))) (node (node (node (lf 352267) (lf 126452897726475) (lf 352267) (lf 352267)) (node (lf 58827831861283) (lf 9150620990736868098106) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410416455883) (lf 6124985642184786214924) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 8781587015776552484896) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 1035930178205564986) (lf 11879456905) (lf 11879456905)) (node (lf 16174686383) (lf 954875278302806092) (lf 16174686383) (lf 16174686383)) (node (lf 114912724066449) (lf 7305703363693911605260) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712122552) (lf 972874283515314224) (lf 16712122552) (lf 16712122552))) (node (node (lf 120409073901723) (lf 1080987064931844192) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356211743) (lf 5903588682303826657288) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526963769417) (lf 8781343815899115896854) (lf 66526963769417) (lf 66526963769417)) (lf 3440941)) (node (node (lf 8265006124671624773776) (lf 9150485875051465343020) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670170696942895236) (lf 8781388844198808289288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 6051252716781923729434) (lf 15369789603) (lf 15369789603)) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 954857686116761644) (lf 2885984291) (lf 2885984291)) (node (lf 6912794691) (lf 7231871349203642138632) (lf 6912794691) (lf 6912794691)) (node (lf 57731139264581) (lf 7010483408616565243930) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1663115) (lf 85771235541020) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 8043681241621995257920) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982156300426) (lf 7231790286609372577804) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503521126143666995246) (lf 7010528450110397169700) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1204243) (lf 954868683179196480) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 8486529206778466173004) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178546321) (lf 909828289194442764) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577716415) (lf 104465953521726) (lf 16577716415) (lf 16577716415))) (node (node (lf 8043618171440365453450) (lf 125353386131556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575583) (lf 7010393326728413020168) (lf 12953575583) (lf 12953575583)) (node (lf 136904298930389) (lf 7231844335302459260950) (lf 136904298930389) (lf 136904298930389)) (lf 3244337))) (node (node (node (lf 1335435) (lf 3441003) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 954873077803057206) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 7010555456314998652936) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808365607) (lf 972878684917268506) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7527046286980976582794) (lf 94567328563244) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351106279510409228) (lf 1008911876761583680) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713566560397) (lf 7305586270103599759372) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662138960) (lf 936838889426518052) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5704425477) (lf 1035937874518523976) (lf 5704425477) (lf 5704425477)) (node (lf 1466515) (lf 9150593983432754987092) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 7453160227091591118868) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 118759604682840) (lf 3547567) (lf 3547567))) (node (node (lf 87971467575444) (lf 1117024658312331376) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115624206496) (lf 666607518621007880) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610245066907) (lf 7674593214670058078230) (lf 122610245066907) (lf 122610245066907)) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 119853881704502) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745161) (lf 7305766411889671651336) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870067985174806694) (lf 765699904562872352) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 109960223064118) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 8412670170690432434248) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 6272613637970259607564) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 8191264187117543702566) (lf 2023651) (lf 2023651))) (node (node (lf 10604437638) (lf 1117004867103031372) (lf 10604437638) (lf 10604437638)) (node (lf 11437512784544503578646) (lf 9150666047623862812768) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973368855) (lf 828750302298767380) (lf 5973368855) (lf 5973368855)) (node (lf 3326223) (lf 936856481612562500) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 8855337961075482624028) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 5903651732698609958920) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070879) (lf 936849887629803542) (lf 14967070879) (lf 14967070879)) (lf 3195211))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 101166882275492) (lf 8265042167208377647162) (lf 101166882275492) (lf 101166882275492)) (node (lf 972888033719779464) (lf 7969930263337716285448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1630363545429098570) (lf 7305793446681575456800) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731785) (lf 136348502523958) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446959) (lf 1026930673317609544) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 7010510422517748121612) (lf 62128917192777) (lf 62128917192777)) (node (lf 974903) (lf 7969903260431649685546) (lf 974903) (lf 974903))) (node (node (lf 50031738724379) (lf 1035947767908483083) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 999883787524096026) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 7674737328758622568468) (lf 8120967257) (lf 8120967257)) (node (lf 3277089) (lf 999917871512141912) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919820304) (lf 94565113970732) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840344261) (lf 7969714090555602108424) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958062240) (lf 8191246163922941165590) (lf 123709958062240) (lf 123709958062240)) (lf 3408215)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 7969741112153366380552) (lf 127007083520195) (lf 127007083520195)) (node (lf 13134604255219359170596) (lf 7969714100451206758426) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 42333143932933) (lf 954848891969896476) (lf 42333143932933) (lf 42333143932933)) (node (lf 783720904639398026) (lf 900825485704495168) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 7969660049559096819724) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 7969759141945038684196) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 1035933476472012864) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 9150621000632472748108) (lf 16174686353) (lf 16174686353)) (node (lf 8855378520966094717072) (lf 7231979437793722482700) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16510599358) (lf 972885284000301124) (lf 16510599358) (lf 16510599358))) (node (node (lf 18143888236557) (lf 126452897759334) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 7969624018563054534664) (lf 1581121) (lf 1581121)) (node (lf 123159866671304) (lf 7969714098252183502870) (lf 123159866671304) (lf 123159866671304)) (lf 3359031))) (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 1417381) (lf 1035937872303685686) (lf 1417381) (lf 1417381)) (node (lf 57730333745223) (lf 7969786148149640167432) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526599) (lf 7969903251635556663322) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647185) (lf 954857688331354156) (lf 647185) (lf 647185)) (node (lf 11611234469) (lf 1116998268758081600) (lf 11611234469) (lf 11611234469)) (node (lf 13758931085) (lf 675616916899020812) (lf 13758931085) (lf 13758931085)) (node (lf 16175194321) (lf 855785095410728998) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108525670533) (lf 1080973871060746312) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416606357) (lf 9150621005030519259220) (lf 12416606357) (lf 12416606357)) (node (lf 12544308436063486623812) (lf 675621314945531924) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227913) (lf 891817186803892286) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1116978477548355612) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 6272568599774962565128) (lf 4765294659) (lf 4765294659)) (node (lf 122060489244826) (lf 6494019608349008805910) (lf 122060489244826) (lf 122060489244826)) (lf 3506497))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 1117015860944044086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 7674728314962298044424) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642343) (lf 792721502327144480) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302663) (lf 119855827861558) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 9150539933640156676168) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 7231844329804901122060) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 7010555475006696325162) (lf 1859763) (lf 1859763))) (node (node (lf 2214780937) (lf 1008922874092453972) (lf 2214780937) (lf 2214780937)) (node (lf 2039993) (lf 1117018059967381604) (lf 2039993) (lf 2039993)) (node (lf 6376022087) (lf 7969714097152671875092) (lf 6376022087) (lf 6376022087)) (node (lf 3522841) (lf 909835983359918150) (lf 3522841) (lf 3522841))) (node (node (lf 12819095707) (lf 9150566931048665137180) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 6493947543058389352456) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 7305766419586253045782) (lf 53332690018337) (lf 53332690018337)) (lf 3490125))) (node (node (node (lf 9740205138888510980100) (lf 3539325) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882259080) (lf 8855337977568157040698) (lf 101166882259080) (lf 101166882259080)) (node (lf 58829979623499) (lf 972852293282758664) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974501) (lf 882793494874718240) (lf 1974501) (lf 1974501))) (node (node (lf 5436088337) (lf 918836587893719098) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 8855473093253559795784) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912858317001) (lf 7010528436916257636364) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 101166881767472) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 1117012563415990362) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 855780694075883568) (lf 104466155389082) (lf 104466155389082)) (node (lf 991321) (lf 7674755343157132083220) (lf 991321) (lf 991321)) (lf 3227943)) (node (node (lf 106113677893777) (lf 9150449846254446313516) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571875973) (lf 6493992579054663139336) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913040483) (lf 909809595080851478) (lf 6913040483) (lf 6913040483)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 900822184887795766) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 6494019600652427411464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 7305658335394219212826) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 1026906486276390940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 8043699256020504772672) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104516) (lf 5682272791614206427148) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911055) (lf 7453277329477995986980) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 1116998270033264704) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 8486484175180238897236) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 7969876222341210996748) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 972886383511928902) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635340) (lf 1080990361923141643) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1441187619047604256) (lf 5682263782215928414216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1117015867454554312) (lf 6272631657866327261206) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 112157300195382) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874309) (lf 882806691161735176) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941351) (lf 828753601639006240) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 1026915282369413164) (lf 385055) (lf 385055)) (node (lf 11611185293) (lf 8265060189303468556360) (lf 11611185293) (lf 11611185293)) (node (lf 5436465223) (lf 828747003226963980) (lf 5436465223) (lf 5436465223)) (node (lf 132507124760752) (lf 101166210678822) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3691175955) (lf 1117002668079775816) (lf 3691175955) (lf 3691175955)) (node (lf 12349489300) (lf 9150593986731289870426) (lf 12349489300) (lf 12349489300)) (node (lf 12544308436063486509076) (lf 828747003763834900) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195149) (lf 8191327250706466537534) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 8486367050803601473564) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 7231799291609604079624) (lf 13624713411) (lf 13624713411)) (node (lf 6510338139) (lf 7010555464011580047382) (lf 6510338139) (lf 6510338139)) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589991) (lf 1117019159478976566) (lf 12416589991) (lf 12416589991)) (node (lf 119310502125705) (lf 7453376393276635529224) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454227529) (lf 891813892027105312) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695903) (lf 125353386082358) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 8855419050058031251528) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 7969714092754625363980) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 792726999885283370) (lf 958565) (lf 958565))) (node (node (lf 5972860937) (lf 116557293109332) (lf 5972860937) (lf 5972860937)) (node (lf 34638576050203) (lf 1117024657037197418) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104422856315781142) (lf 8191102047635353419796) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3277083) (lf 8191327255104513048646) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 8855446047466539712540) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 7453178234893030866952) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315872) (lf 7453367393773962166294) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342673))) (node (node (node (lf 1138699) (lf 9060139019) (lf 1138699) (lf 1138699)) (node (lf 58826892337187) (lf 9150539925943575281722) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385855918090) (lf 5682263784414951669772) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1876141) (lf 909815092638990368) (lf 1876141) (lf 1876141))) (node (node (lf 11879456909) (lf 1026922978950807610) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 9150666034429723279432) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353743) (lf 7969759128750899150860) (lf 132506252353743) (lf 132506252353743)) (node (lf 1693419988264583256) (lf 882802290967740464) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 102814874558611) (lf 1035951068658057312) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 5460866824533992112136) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426865737) (lf 6125012669280108625942) (lf 66526426865737) (lf 66526426865737)) (lf 3195179)) (node (node (lf 864779649745649808) (lf 8486403088396713525292) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412670172896167502018) (lf 7969732104954111623176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913024035) (lf 972859989864153110) (lf 6913024035) (lf 6913024035)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 981890277923356726) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 7453250292487068925960) (lf 1646665) (lf 1646665)) (node (lf 65428391796839) (lf 828759098794573850) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 112710479093893) (lf 1080949681536499740) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 954868681233039424) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 6272568601973985820684) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913489) (lf 855785095276511268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 981894679258415176) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 8412724220483030745172) (lf 3959840787) (lf 3959840787)) (node (lf 679955) (lf 5903633724897170210836) (lf 679955) (lf 679955)) (node (lf 3416479) (lf 999910180299456586) (lf 3416479) (lf 3416479))) (node (node (lf 88521223397517) (lf 131950455947370) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 7305577260705321746440) (lf 106115691323553) (lf 106115691323553)) (node (lf 1558297154224275530) (lf 738672809240461334) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 1026937269984591926) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 972878683709308936) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846502) (lf 7969741125347505913888) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187979) (lf 1116987274648551468) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 8855355999663247949896) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 8191048000041778364428) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 7453376409769309945894) (lf 811091) (lf 811091))) (node (node (lf 450583) (lf 1035940071326973963) (lf 450583) (lf 450583)) (node (lf 34638307680295) (lf 9150666044325327929434) (lf 34638307680295) (lf 34638307680295)) (node (lf 118761551708356) (lf 6051252713483388846100) (lf 118761551708356) (lf 118761551708356)) (node (lf 3211535) (lf 891820485338775620) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 7527172387765978988572) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 7969669054559328321544) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 855785094336987158) (lf 15101321435) (lf 15101321435)) (lf 3227975))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 11879620745) (lf 9150449853951027707962) (lf 11879620745) (lf 11879620745)) (node (lf 119311039013001) (lf 891787499989942280) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960349040712) (lf 7674701306558673305632) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1140957193) (lf 9329000502) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1008916274808094792) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 7305649320498383061004) (lf 1712209) (lf 1712209)) (node (lf 991351) (lf 101166479114282) (lf 991351) (lf 991351))) (node (node (lf 1261056275651919880) (lf 1117009265149542484) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1414164371814563866) (lf 792716005641420822) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 5973385289) (lf 855785094202769428) (lf 5973385289) (lf 5973385289)) (node (lf 3440925) (lf 7969930299621600002122) (lf 3440925) (lf 3440925))) (node (node (lf 6509830173) (lf 1116978477548781596) (lf 6509830173) (lf 6509830173)) (node (lf 125907571876035) (lf 7231844327605877866504) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025179297) (lf 882787997316579350) (lf 123710025179297) (lf 123710025179297)) (lf 3473749))) (node (node (node (lf 614411) (lf 136348770959367) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1116994970223198266) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 6272559594774731063308) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929895) (lf 8191327234213792120864) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940553) (lf 102263910383674) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607919) (lf 8855392030659290234956) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353741) (lf 7969786150348663422988) (lf 132506252353741) (lf 132506252353741)) (node (lf 136905708208312) (lf 882809992917844030) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 120409073868947) (lf 1117015861950873696) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 6051162634893771505672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288969) (lf 6125039690877872898070) (lf 6510288969) (lf 6510288969)) (lf 3457325)) (node (node (lf 1008911880453079184) (lf 7822338316140471222316) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 6272640657369000624136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 6125039693076896153626) (lf 15504007363) (lf 15504007363)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 9150539918246993887276) (lf 2886000675) (lf 2886000675)) (node (lf 6912860231) (lf 7305658325498614562824) (lf 6912860231) (lf 6912860231)) (node (lf 55531981545509) (lf 7305631313796454940698) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155085) (lf 837755301926486044) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 8265042170506912530496) (lf 102815948431523) (lf 102815948431523)) (node (lf 981896882577490058) (lf 7305577262904345001996) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 110620845065368920025317422) (lf 7231889378995314442276) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812127763) (lf 981890280943468608) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 8855464088253328293964) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 936849886958714892) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040845503) (lf 891820490707484740) (lf 16040845503) (lf 16040845503))) (node (node (lf 8043618172539877081226) (lf 1080989263955099748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 7305541231908302716936) (lf 12819325103) (lf 12819325103)) (node (lf 136903762026697) (lf 7305631311597431685142) (lf 136903762026697) (lf 136903762026697)) (lf 3260721))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 981894675969933366) (lf 1351843) (lf 1351843)) (node (lf 48933703852103) (lf 7305703361494888349704) (lf 48933703852103) (lf 48933703852103)) (node (lf 56631493189671) (lf 7305766421785276301338) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7527046286980775231620) (lf 837764098019508268) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 9150593972437638709312) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432133) (lf 7453160222693544607756) (lf 14027432133) (lf 14027432133)) (node (lf 1657386792662138928) (lf 7010528451209908797478) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10537312403) (lf 1035937872303685643) (lf 10537312403) (lf 10537312403)) (node (lf 12550824099) (lf 1026937270387376212) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 7674521155976508391444) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 122058139566174) (lf 3383707) (lf 3383707))) (node (node (lf 87971467575436) (lf 9150359765465805717532) (lf 87971467575436) (lf 87971467575436)) (node (lf 869299194036617376) (lf 5903633718300100444168) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 122610245001371) (lf 7969741119849947774998) (lf 122610245001371) (lf 122610245001371)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3473779) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 1080983764853276726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877828) (lf 7453340364479616499720) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243941) (lf 7453277327278972731424) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302667) (lf 112159514787894) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 8486457146985404858440) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 6493974566855176880140) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 8191291208715307974694) (lf 2023635) (lf 2023635))) (node (node (lf 2214780949) (lf 981901276059746388) (lf 2214780949) (lf 2214780949)) (node (lf 11437512780695877238806) (lf 8855473108646722584676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376071239) (lf 7010483405318030360596) (lf 6376071239) (lf 6376071239)) (node (lf 3408153) (lf 972885278631592004) (lf 3408153) (lf 3408153))) (node (node (lf 12819112095) (lf 9150485866255372320796) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 6051225685288554807304) (lf 1613893) (lf 1613893)) (node (lf 1008928926708908190) (lf 972878684648833046) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342667))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 96768164659336) (lf 8412616119798322495546) (lf 96768164659336) (lf 96768164659336)) (node (lf 972891882211819656) (lf 8191291192222633558024) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1630363545429098538) (lf 7674728328156437577760) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473609) (lf 136348770959414) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 8855464086054305038408) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553310987325458780586000) (lf 7305658327697637818380) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 936842187961401386) (lf 2040055) (lf 2040055))) (node (node (lf 50031738740763) (lf 119855827992666) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 972865488294707232) (lf 102816351084699) (lf 102816351084699)) (node (lf 794713) (lf 7969885233938512265236) (lf 794713) (lf 794713)) (lf 3195173)) (node (node (lf 106113677910173) (lf 1116987273641377836) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713432342661) (lf 8191075019440519381000) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709957996704) (lf 891795196571336726) (lf 123709957996704) (lf 123709957996704)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 9150620983040286703660) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 8191102041038283653128) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678058756990325784612) (lf 828752501724708890) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 42334217805837) (lf 954848892238331932) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654346) (lf 8855337980866691924032) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921869) (lf 8191020978444014092300) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192058031) (lf 765702103586127908) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 1035933474257109003) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607889) (lf 1117004865827848268) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609906966672) (lf 7305766414088694906892) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15973728446) (lf 999906881764573252) (lf 15973728446) (lf 15973728446))) (node (node (lf 15944730714125) (lf 126450951569419) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 8190984947447971807240) (lf 35738356162593) (lf 35738356162593)) (node (lf 136354476007636) (lf 8191075027137100775446) (lf 136354476007636) (lf 136354476007636)) (lf 3408183))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 109958276907062) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 8191147077034557440008) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526567) (lf 6125057710773940551712) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385035) (lf 981879285827190828) (lf 385035) (lf 385035)) (node (lf 11611234445) (lf 9150666030031676768320) (lf 11611234445) (lf 11611234445)) (node (lf 936861435992506508) (lf 6051225687487578062860) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194289) (lf 882806693175001126) (lf 16175194289) (lf 16175194289))) (node (node (lf 14295474325) (lf 1117002666804314119) (lf 14295474325) (lf 14295474325)) (node (lf 12013838485) (lf 1080980466318524500) (lf 12013838485) (lf 12013838485)) (node (lf 12544308436063486623764) (lf 6051225691885624573972) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293449) (lf 7969930293024530235454) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 9150422815860589019164) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 6493929528659879837704) (lf 5033730115) (lf 5033730115)) (node (lf 122060489179290) (lf 828755799991205910) (lf 122060489179290) (lf 122060489179290)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 125351439925302) (lf 11879637157) (lf 11879637157)) (node (lf 110514274869385) (lf 7969876220142187741192) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243913) (lf 8781442900588476366880) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1433735) (lf 119856096297014) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 8412697192288196706376) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 7305631306099873546252) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 7231916403891613597738) (lf 1728691) (lf 1728691))) (node (node (lf 5972959255) (lf 1026937272333533268) (lf 5972959255) (lf 5972959255)) (node (lf 16711688377) (lf 9150666049822886068324) (lf 16711688377) (lf 16711688377)) (node (lf 5570617367) (lf 8191075026037589147668) (lf 5570617367) (lf 5570617367)) (node (lf 3162395) (lf 7969930297422576746566) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 8412724189696705167388) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 828747002958528520) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 7969849206241004863510) (lf 53332689952801) (lf 53332689952801)) (lf 3178833))) (node (node (node (lf 13490004101) (lf 3383707) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 9150485882748046737466) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 999873891047030792) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974477) (lf 7674737335355692335136) (lf 1974477) (lf 1974477))) (node (node (lf 5436219409) (lf 981886982677020730) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 9150620998433449492552) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573325) (lf 7231889365801174908940) (lf 123709085573325) (lf 123709085573325)) (node (lf 66528440295513) (lf 7305766433879904206896) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 87421711769747) (lf 1117012563684425818) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816283967642) (lf 96764875833392) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287332425) (lf 936830093333495828) (lf 53332287332425) (lf 53332287332425)) (lf 3309863)) (node (node (lf 123705863938193) (lf 7822320301741961707564) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377247941) (lf 7010501413119470108680) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181475939) (lf 7969930271034297679894) (lf 7181475939) (lf 7181475939)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 102261695397942) (lf 15235080355) (lf 15235080355)) (node (lf 1035937878814244998) (lf 828755799051681800) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 125909249589412) (lf 8191102050933888303130) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 81000834017453136398098442) (lf 1035913685262712860) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 9150503900445091135552) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104460) (lf 5903633720499123699724) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040911023) (lf 7674638258362913259556) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 918844284206678088) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 981901274113589332) (lf 3691405347) (lf 3691405347)) (node (lf 696403) (lf 7969903243938975268876) (lf 696403) (lf 696403)) (node (lf 3227907) (lf 108864000032838) (lf 3227907) (lf 3227907))) (node (node (lf 1279038238836817932) (lf 1117019160485757030) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047604256) (lf 5903624711100845686792) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1794139) (lf 6493992586751244533782) (lf 1794139) (lf 1794139)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 15369281669) (lf 1117004865827602486) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 891813890416492552) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 7305658338692754096160) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 1035922481355735084) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 8412634141893413404744) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 7010456379322219577356) (lf 6376005711) (lf 6376005711)) (node (lf 958563) (lf 7305766428382346068006) (lf 958563) (lf 958563))) (node (node (lf 188435) (lf 954875280248963148) (lf 188435) (lf 188435)) (node (lf 101167016476820) (lf 9150612001129799385178) (lf 101167016476820) (lf 101167016476820)) (node (lf 119311307530389) (lf 7010456383720266088468) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260685) (lf 7674737355146901635140) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 864776897476165660) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 7305586267904576503816) (lf 14161584323) (lf 14161584323)) (node (lf 6510338127) (lf 7674638250666331865110) (lf 6510338127) (lf 6510338127)) (lf 3227973))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 11879637129) (lf 131948912394294) (lf 11879637129) (lf 11879637129)) (node (lf 119311039013061) (lf 7674737322161552801800) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500738633) (lf 972878685319921696) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695919) (lf 126452897726518) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 9150566955237920948296) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 8191075021639542636556) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 909828291207708714) (lf 958549) (lf 958549))) (node (node (lf 5972959241) (lf 116557561544788) (lf 5972959241) (lf 5972959241)) (node (lf 32439015923739) (lf 720652914045222924) (lf 32439015923739) (lf 32439015923739)) (node (lf 12618104419557378146326) (lf 828755799856988180) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3326235) (lf 972886378143219782) (lf 3326235) (lf 3326235))) (node (node (lf 1318945) (lf 9150593952646429409308) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 6125039683181291503624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738332016672) (lf 7674728322658879438870) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375445))) (node (node (node (lf 106507) (lf 116557292929035) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 9150593969139103825978) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 5903624713299868942348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1679533) (lf 7969930276531855818784) (lf 1679533) (lf 1679533))) (node (node (lf 14026940557) (lf 1035930177937129530) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 8043735291414593568844) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556937) (lf 765688909446594572) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988130267224) (lf 891809490222497840) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 120407060603027) (lf 1035951066443415563) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244511) (lf 5534653800828964536328) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973385289) (lf 6272586621870053474326) (lf 5973385289) (lf 5973385289)) (lf 3309867)) (node (node (lf 1008894837821505680) (lf 900814490588217388) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7822338331541218279556) (lf 8191093033839028895752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023779) (lf 999881587628425238) (lf 15504023779) (lf 15504023779)) (lf 3539291)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 105560230330422) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 8191120055436793167880) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616135) (lf 7010555466210603302938) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 6346382602072256233604) (lf 1080949681804935196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510458404) (lf 9150539929242110165056) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027432139) (lf 6493929530858903093260) (lf 14027432139) (lf 14027432139)) (node (lf 62129856913457) (lf 7305766427282834440228) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1946329107) (lf 1008916276754251848) (lf 1946329107) (lf 1946329107)) (node (lf 11289668611578869858322) (lf 8486511196778003169364) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14698586323) (lf 6124994653782087483412) (lf 14698586323) (lf 14698586323)) (node (lf 3449251) (lf 972891881070067792) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 136348502524010) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 7674512142180183867400) (lf 106115288670369) (lf 106115288670369)) (node (lf 1558297154224275482) (lf 828753600967917590) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522875))) (node (node (node (lf 4630814725) (lf 3539313) (lf 4630814725) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 116555346772022) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333810761) (lf 999900281473581064) (lf 57730333810761) (lf 57730333810761)) (node (lf 1071983720075411622) (lf 8191102054232423186464) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 9150503904843137646664) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 693631315408535564) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 7674737338654227218470) (lf 811059) (lf 811059))) (node (node (lf 86871553228934) (lf 112159515033676) (lf 86871553228934) (lf 86871553228934)) (node (lf 30239992635415) (lf 9150612004428334268512) (lf 30239992635415) (lf 30239992635415)) (node (lf 118761551708308) (lf 6125039689778361270292) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244303) (lf 7969903274725300846660) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 7822320292945868685340) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 8191029983444245594120) (lf 15235342531) (lf 15235342531)) (node (lf 15101321423) (lf 882806692101259286) (lf 15101321423) (lf 15101321423)) (lf 3293511))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 12416491657) (lf 7527172404258653405242) (lf 12416491657) (lf 12416491657)) (node (lf 972891882211819716) (lf 8781541966586139164680) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13282196226605860044872) (lf 7969849211738563002400) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 2214731789) (lf 131950455947318) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 8855446071655795523656) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 7453223273088327909388) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 7305766430581369323562) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261056276323024904) (lf 1008926172627337306) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1414162721943142426) (lf 909809595953266710) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120901717) (lf 972878684514615316) (lf 8120901717) (lf 8120901717)) (node (lf 3473693) (lf 8191327257303536304202) (lf 3473693) (lf 3473693))) (node (node (lf 53330676293661) (lf 9150666010240467468316) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 7305631303900850290696) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025113761) (lf 7453376400973216923670) (lf 123710025113761) (lf 123710025113761)) (lf 3490133))) (node (node (node (lf 1155211) (lf 136348502523915) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 9150666026733141884986) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 6493920523659648335884) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856929871) (lf 972865487422292000) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879587985) (lf 1080966174479351866) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 9150539935839179931724) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556881) (lf 792710507210866700) (lf 123709085556881) (lf 123709085556881)) (node (lf 3113076) (lf 891817192172601406) (lf 3113076) (lf 3113076))) (node (node (lf 6862900449933387776138) (lf 1117015862219309152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893667069982) (lf 6124949611188743929864) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8120967257) (lf 6493974572352735019030) (lf 8120967257) (lf 8120967257)) (lf 3522861)) (node (node (lf 1008911880453062800) (lf 9150503889449974857772) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670172896167501956) (lf 6494001586253917896712) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007331) (lf 6272613645666841002010) (lf 15504007331) (lf 15504007331)) (lf 3342687))))) (node (node (node (node (node (lf 286731) (lf 3539297) (lf 286731) (lf 286731)) (node (lf 3422871587) (lf 9150566939844758159404) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 7453232278088559411208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 7453205266386399789082) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 24740957921293) (lf 900805696441352220) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816082649251) (lf 8412616123096857378880) (lf 102816082649251) (lf 102816082649251)) (node (lf 981897982089117834) (lf 7453151215494289850380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503521126143666798638) (lf 7453250307880231714852) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10134659219) (lf 1008911878707740736) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 9150611993433217990732) (lf 12953460881) (lf 12953460881)) (node (lf 8855446076609906966728) (lf 972878683977744396) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16510730462) (lf 909834889216999492) (lf 16510730462) (lf 16510730462))) (node (node (lf 1286173) (lf 1117018060974129252) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 7453115184498247565320) (lf 12819325087) (lf 12819325087)) (node (lf 136904298930377) (lf 7453205264187376533526) (lf 136904298930377) (lf 136904298930377)) (lf 3309873))) (node (node (node (lf 1335443) (lf 3506539) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 1008916274136809526) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874311) (lf 7453277314084833198088) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 7969876230037792391194) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 864785695783780396) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 9150611986836148224064) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 7674521151578461880332) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792661942320) (lf 7453250308979743342630) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14295408787) (lf 109960223342664) (lf 14295408787) (lf 14295408787)) (node (lf 12550824083) (lf 9150611997831264501844) (lf 12550824083) (lf 12550824083)) (node (lf 981901281160872082) (lf 7969669061156398088212) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178761) (lf 130854232637544) (lf 3178761) (lf 3178761))) (node (node (lf 86321998758028) (lf 900805692213346332) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115221553312) (lf 6051207670890045292552) (lf 106115221553312) (lf 106115221553312)) (node (lf 120410684874907) (lf 8191102048734865047574) (lf 120410684874907) (lf 120410684874907)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 1117012562409111606) (lf 15503515811) (lf 15503515811)) (node (lf 99135754527527676485877768) (lf 855758702970912776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500755045) (lf 7674638256163890004000) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433739) (lf 116557292929078) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 954873079279550536) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 828750301761896460) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 8191327237512327004198) (lf 2023603) (lf 2023603))) (node (node (lf 1543675913) (lf 981901276328181844) (lf 1543675913) (lf 1543675913)) (node (lf 1581241) (lf 9150621013826612281444) (lf 1581241) (lf 1581241)) (node (lf 6376071191) (lf 7305631310497920057364) (lf 6376071191) (lf 6376071191)) (node (lf 3424537) (lf 999906876395864132) (lf 3424537) (lf 3424537))) (node (node (lf 14966595743) (lf 9150503880653881835548) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128323) (lf 6125012661583527231496) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843297) (lf 999900282413105174) (lf 1843297) (lf 1843297)) (lf 3391821))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 101166211170440) (lf 8486403096093294919738) (lf 101166211170440) (lf 101166211170440)) (node (lf 972891882211803272) (lf 936823496263729160) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1630363545428901930) (lf 7969876233336327274528) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957257) (lf 900822189115768890) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 9150611991234194735176) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 8191102043237306908684) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130791) (lf 855785096081817648) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 119856096428122) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454634) (lf 87968782811168) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120901705) (lf 8191246162823429537812) (lf 8120901705) (lf 8120901705)) (lf 3162407)) (node (node (lf 123705863954589) (lf 7379535393577343860780) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377215173) (lf 720650714149552136) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709555343520) (lf 7674755344256643710998) (lf 123709555343520) (lf 123709555343520)) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 1116987273641803820) (lf 15235063971) (lf 15235063971)) (node (lf 127007486173379) (lf 747672311913824264) (lf 127007486173379) (lf 127007486173379)) (node (lf 13134604253569890156580) (lf 828753601236353050) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 80999653353768227677749252) (lf 981870490002604060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 9150485886046581620800) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 666609717644263436) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 7010555471708161441828) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403111059) (lf 1080969472745799744) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 9150666036628746534988) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855446076609906933904) (lf 7453340366678639755276) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162371) (lf 107764488405060) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 126453166194790) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 8781280757807751200776) (lf 175926223028272) (lf 175926223028272)) (node (lf 136354006204616) (lf 720658410730946582) (lf 136354006204616) (lf 136354006204616)) (lf 3424567))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 1351813) (lf 1080973869248479286) (lf 1351813) (lf 1351813)) (node (lf 57729259986953) (lf 792708308187611144) (lf 57729259986953) (lf 57729259986953)) (node (lf 127008828350631) (lf 7969732118148251156512) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647179) (lf 981879286095626284) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 7822338331533634011208) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 6125012663782550487052) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 909828290939273254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 1117002667811340360) (lf 14295408773) (lf 14295408773)) (node (lf 12416491669) (lf 1117009263874359380) (lf 12416491669) (lf 12416491669)) (node (lf 102762974708232082422267924) (lf 6125012668180596998164) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326217) (lf 8191291221909447508030) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 7379562406379015110684) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 828744803935240200) (lf 5033746499) (lf 5033746499)) (node (lf 120410617757850) (lf 7453250300183650320406) (lf 120410617757850) (lf 120410617757850)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 1117018059967332406) (lf 12416508069) (lf 12416508069)) (node (lf 119311039013063) (lf 8191237149027105013768) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500755017) (lf 855785095008075808) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695879) (lf 123154362794038) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 8486484168583169130568) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 7453205258689818394636) (lf 14966972619) (lf 14966972619)) (node (lf 135255098540210) (lf 7674638261661448142890) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5972877321) (lf 1035944471588290644) (lf 5972877321) (lf 5972877321)) (node (lf 1531963) (lf 1117019159479009382) (lf 1531963) (lf 1531963)) (node (lf 6375923735) (lf 720657311219318804) (lf 6375923735) (lf 6375923735)) (node (lf 3195163) (lf 8191291226307494019142) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 8486511165991677591580) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 7010456377123196321800) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 855766399552307222) (lf 53332287299617) (lf 53332287299617)) (lf 3211601))) (node (node (node (lf 13490069641) (lf 85770966892555) (lf 13490069641) (lf 13490069641)) (node (lf 32438747504683) (lf 9150503897146556252218) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979607107) (lf 1071931485487693832) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974445) (lf 7969885240535582031904) (lf 1974445) (lf 1974445))) (node (node (lf 9731940489) (lf 1008908580172857402) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333678096) (lf 1080973869248757832) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085573321) (lf 7305676342096147333132) (lf 123709085573321) (lf 123709085573321)) (node (lf 13872496543863466164312) (lf 7453340386469849055280) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102815008792731) (lf 1026943869403299936) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 108859503738950) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769429) (lf 972858890352525332) (lf 66526963769429) (lf 66526963769429)) (lf 3326247)) (node (node (lf 123708011454621) (lf 8043681230626878980140) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289221) (lf 7305649318299359805448) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 936831192845123606) (lf 7181492323) (lf 7181492323)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1116994970222805046) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278150) (lf 7010528434717234380808) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1892455) (lf 828755800259641370) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 1035913683047514123) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 8043735284817523802176) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495237412451287052) (lf 6051207673089068548108) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317645164718) (lf 7969786163542802956324) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161240211) (lf 954873081225707592) (lf 14161240211) (lf 14161240211)) (node (lf 3691405331) (lf 8855419056655101018196) (lf 3691405331) (lf 3691405331)) (node (lf 6107603027) (lf 936825695286984716) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 936859785516154954) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305586188) (lf 1117019159478976523) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 6493920521460625080328) (lf 175926222913568) (lf 175926222913568)) (node (lf 52232909840411) (lf 7453223278585886048278) (lf 52232909840411) (lf 52232909840411)) (lf 3440955))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 981901273039798326) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 909828288926007304) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805189808295) (lf 7453232291282698944544) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 1035922479140667403) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 8486421118188385828936) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 7305604284502109274124) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 7453340380972290916390) (lf 974947) (lf 974947))) (node (node (lf 3691241495) (lf 1026932874287022156) (lf 3691241495) (lf 3691241495)) (node (lf 11946721428) (lf 9150621008329054142554) (lf 11946721428) (lf 11946721428)) (node (lf 117112149942421) (lf 7305604288900155785236) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 7969885260326791331908) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 8855301932278463594524) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 7453160220494521352200) (lf 15235326147) (lf 15235326147)) (node (lf 12913153249393756454942) (lf 7969786155846221561878) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162439))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 136347495776310) (lf 12416508041) (lf 12416508041)) (node (lf 114912455598217) (lf 7969885227341442498568) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 999900283084193824) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842271574581133446) (lf 126453166161974) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 8412724213885960978504) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 720652913172807692) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 936849888971980842) (lf 2023543) (lf 2023543))) (node (node (lf 1261025489326342152) (lf 1080980467862077524) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 1414164371814629418) (lf 720658411603361814) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1777753) (lf 828759098391920660) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 999907975907491910) (lf 3375389) (lf 3375389))) (node (node (lf 4362346527) (lf 9150611967044938924060) (lf 4362346527) (lf 4362346527)) (node (lf 112713432342723) (lf 6493974564656153624584) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401054597152) (lf 7969876227838769135638) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391829))) (node (node (node (lf 221195) (lf 123154362793995) (lf 221195) (lf 221195)) (node (lf 58827831894059) (lf 9150611983537613340730) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813212455107) (lf 6051198665889813790732) (lf 113813212455107) (lf 113813212455107)) (node (lf 131956697825452) (lf 936836690403262496) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 10805715081) (lf 1035930175722176523) (lf 10805715081) (lf 10805715081)) (node (lf 12953460911) (lf 8265096220299510841420) (lf 12953460911) (lf 12953460911)) (node (lf 132505178579145) (lf 7010555458514021908492) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712122584) (lf 936845486496284720) (lf 16712122584) (lf 16712122584))) (node (node (lf 120409073885339) (lf 123154362876000) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356211759) (lf 5682227753418909384712) (lf 35738356211759) (lf 35738356211759)) (node (lf 8120901717) (lf 828747003898052630) (lf 8120901717) (lf 8120901717)) (lf 3375405)) (node (node (lf 1008911880453079196) (lf 8855337969871575646252) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412634141899923931268) (lf 738665112659066888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 1071939182069088278) (lf 15369789635) (lf 15369789635)) (lf 3162463)))) (node (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (node (lf 55528357404677) (lf 1116998268757737526) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933166964805) (lf 765686710423339016) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616103) (lf 855785094605422618) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7526974222789667537028) (lf 1116978478555529244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510458380) (lf 9150566950839874437184) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082829) (lf 828744804203675660) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 7453340379872779288612) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704425491) (lf 1026930675263766600) (lf 5704425491) (lf 5704425491)) (node (lf 1532083) (lf 1008922871877861460) (lf 1532083) (lf 1532083)) (node (lf 14295916739) (lf 6493929535256949604372) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 114361558171728) (lf 3482023) (lf 3482023))) (node (node (lf 88521223348365) (lf 136348770959466) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272048) (lf 7969660047360073564168) (lf 106115624272048) (lf 106115624272048)) (node (lf 1558295504352788506) (lf 7010510428015306260502) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309887))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 1080980466318344246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 101164197412872) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108012517094375590) (lf 747685506053357600) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302673) (lf 102263909990454) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 8043735289215570313288) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 6051252709085342334988) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 8191246172719034187814) (lf 679987) (lf 679987))) (node (node (lf 86871553228934) (lf 1080976069815566412) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307581975) (lf 9150621011627589025888) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112082825364) (lf 6272613642368306118676) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260687) (lf 7969930296323065118788) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 8265042150715703230492) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 675614717875765256) (lf 14161633475) (lf 14161633475)) (node (lf 15101321375) (lf 891813891356016662) (lf 15101321375) (lf 15101321375)) (lf 3342663))) (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (node (lf 12416589961) (lf 7822320309438543102010) (lf 12416589961) (lf 12416589961)) (node (lf 7969930299079227113608) (lf 7674755336560062316552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 61030076604459) (lf 8191210140623480274976) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 131948911968267) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 9150593976835685220424) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418185) (lf 7969732107153134878732) (lf 62127843418185) (lf 62127843418185)) (node (lf 974951) (lf 7453340383171314171946) (lf 974951) (lf 974951))) (node (node (lf 1261056276323008520) (lf 1026940570868416602) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 105015911276715) (lf 972859990736568342) (lf 105015911276715) (lf 105015911276715)) (node (lf 729173) (lf 7305793440084505690132) (lf 729173) (lf 729173)) (node (lf 3490077) (lf 972891875701358672) (lf 3490077) (lf 3490077))) (node (node (lf 4362346513) (lf 900814488306368556) (lf 4362346513) (lf 4362346513)) (node (lf 125908377182403) (lf 7453205256490795139080) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709622460577) (lf 7674737329858134196246) (lf 123709622460577) (lf 123709622460577)) (lf 3539285))) (node (node (node (lf 1269899) (lf 774704907143184412) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 7527172407557188288576) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 828743704692031500) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929839) (lf 1071944679627227168) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14027071633) (lf 1116994971498381370) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 9150566957436944203852) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353737) (lf 855785093665898508) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577847519) (lf 909831590682116158) (lf 16577847519) (lf 16577847519))) (node (node (lf 8043492070650799079562) (lf 1035953267681312868) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575611) (lf 6272523563778688778248) (lf 12953575611) (lf 12953575611)) (node (lf 8120901705) (lf 828750302432985110) (lf 8120901705) (lf 8120901705)) (lf 3178801)) (node (node (lf 1335331) (lf 8043735273822407524396) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 828753600028393480) (lf 1630279) (lf 1630279)) (node (lf 1035953273856082082) (lf 6493974574551758274586) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p34323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x272824c2bd01d20e34175414380c2070c0a14773a0921dca7d6c5dd1f5942c62ef850ea15f071c2ed81f4a053176c0fb441980ca1062757c44f0a1d1e7e3fd879e9b833abc19f8dc08f8b1e843e2474d90b61d327e4d02904ea3f22856c02907f542ae084802c9f37070c06b4f8b81023e2a39fc0451f3516662cc8f8c847f016c11f40b98e7e02e2854c05b067e1eea853c101098e035a852c1012147132406b47318e62024a850c2f701ad427e17c80d6a13b1edc393509b907a1ebc3d68396a13319847c64475875e11d23ddc7bb0171425e1609028a12b040484947c390ba1f0a849c081059a035a241c08309051ce602b80b90e72216c393806b000640b2182c30501ad121e0418486a123018c16780d6a11f1b8c7c65083a106121a846c0e5097241fa844c4b100ae0ebc844508b80ae42262148406a10f039425f862120fd42163e684e6a107007c06b47438e8602e2840c0b90e72216c393806a88eb197c23a507f885e1c5e02b8716a0fb0d547c6507b8e7202e2816d02d047d210643188410d8141e63958782a0ef0e3417750758b9a13a23ddc7bb048540ee00680b920761c4a3bac7fb0ee91ed642587b4a0e7041c09e47bf8f421efa398c73101711cee39d80b8a07b0d4c05c903d02cd3e8605c84e91f421ce2838d00b072d414628c85b30b3909ee03c827a8f2b218c3ca47378eea1fec39b42af80fa03cc1579050a01721443d34fc78de2218637e884f10c62182379c6d10a2e15dc37947218e421f723f6c8630fd91e4e805879290a3214c42847418e8202e23ebc8630fad1dc63b88fc705d541be1c787a38f461e4a836c1ef074541ae42c8f78a0d3191c7c35067874e408e0789022a0cb132c06b471981de1c6209ec061039e04f2831c85b0ee14186102862704891dae425876a8e57212c395505f90da1e4a82ec0ff0bbe07ea82dc77320920bb282cc0411f811cce42e8732a04b40941764f8d8d821bf47c6883ea06b1b0481a8808a0af3ee4305505180920272821c07900b60814828827d0ed2410642e87728f77410c3b5476d83de0e9a3b3c05b20a11cc639c885b0e611c6603e803f01391c463b3876d0e221c6439387bd20811cf639e80b88e2f02e439c873d0e221c5c39387bb20834104035505590961eea829c76d0ff61ef2828c205047d413e0e7904d80c2050a825c0d7004204fa824c85d0f01411e0419045898a035a821c84b0e791e1e38c8786a0830014203502380fa067c8114753905e1d4a7e4cfc905d540de81b8766a07f216c3b3474f90ba1d3a3dbc85b0f6d40f63a7903b90ba1cea0c0c07f030140e6083813ca06f216c393503590da20fa815c08120553ed60418fb4a0671c643b650318bda40be33187258e4a207a410c863104140b63b680b90e321d02815c2d7051940a6102823ca04f0bac812c0b90efe216c39c5023808e027241cc6a50e3f1c7c41c502184622c120c2c07f0309407e26985e08f231a2c384472387c214ea10ac7230f21084e10982150d9d407680685d0a0371b9480cc34d0df11bce29687dd0de61c863908856a02f076c2e950158db2193c377501382c606427c9c84f0e371c6c4308f928e3b214438e87a7071d404636a85150a59403e36f84010aa11c96392885f90be1bf2806cffb0ffd1e8e39287a2a0171c943d18390a0130e441a190078f461e2e436878aa00b1b543ecc7d90e3a219643286fca00707741c8500183ba3ffe1c88ffd8f4a3fee38d88610df93fe636886f29fef04ec1a14ff5869a1bea421c8430d813fce3ad8ff190a61f623f5c7eb10da1d5a7f7c6e50e113fb607f83a68e931c843a4479b8fe620143cd4feb8faa3fa643687ea9fcf167436087ef10a6210a7f2c7d50fc321b43f04fe386d20dac192828a9fc30c3417d80d69fbf009c01485fe9fbb02640f681a49fb7086416c828a9fb31b8c2b2813b0aa53f5e16b828885d30ba40ef83969fab0b5414545118ba2214442988008a0f141c06185109fa7004c01483f49fa30da41b68081041a0b5c1454fcf86fe0da2584c083099a0ee42434b05868e0cc2581cb03160a19143288b0a960b2c3c3238b0896072c1c582864b160539d67e78e6f084e39d27e7c43d085639b27e6cfcd18c6109c62b4fcd9f86319c2158c549f970bb47e4c7671f8f216c3bf4fc58186034c0fa4fc3887a109462d441180ca10427e0c05f01ee01c27dfc31f06613ef606480cf00593eee36986111f731bf4406885310c93ede03284cd08213ed626784869f67017c07f845b00e13ec626b80d69f5f04342934fad89923eae0e385c48fef03dc02f845900e107f642d87f683ef07f405f81f69f531b9437d4fa78bba3e96264850e9f4703f41874fa190b61f327cfc4c700ca11241d884129f3b017c263845108253e6e02f80fb08ae01c27ccc6fd071e218443187a49f2f08d4114802c9f2b1b742be86f29f271b4437e4f9188d6166c7c7c6fd0fd63e36436885e9f170b641464f8988d6199a7c3c6d10de2182c7c2c84f1017218c4054f83853a3e0637e877b1076219a7bfc46b0b3d3df631a8f6c9ef713bc28080d69ef31b4436d856b0de53dde08b817e9eeb1b4436e86f29ee7147c290802c9ee30b943544f6f86260dcc1ab4f6d84220b541254f6b8b663da628c859a9ecf0b9414e46ef8da21bba7b2c4df09c62c02222c4010889) (ReplayFast.packedGroup 6 0x264c35a897500f601d403c914912c616ec89c893b223a16a4362870b0e0e0b7c33c898d0d2e199c2658823104e178442887cb092a137c4928587132f3de44cb511da23a254435a89750b7601ec03c898d229e19e426886670d2e208c16f88510e161b5c372899722a315747fc514f8daa1c1c36b86e5132e45362ae9130a29708c419851398d6a25d42dd913922961c1a89cc6b512ea16ec89c85a908f21a5c16f870b22971b948a68996a2731ad44ba85bb0d8a1c1c33c807b00f2263433388252271447635a89750b76264c28e911d0dae1b944cb914f0de2213c3e3914b229a24ea8a7c6570ca224944c0858107ce14ea8a6c6d1131a1c9489d86711301452e03d8075092a136c26f85e10b02249288ec6b512ea16ec28e85a90e161c1c16f911ca29301dc03d85190b3d1d5e82f8756a28f1d8437e51458db619448a1c8610ddd450603b807906e20d6c1bf88f6a27f1f243f846b58d6a264c89ed1210cd6207c4c086d310bd44b6106828a8d6b44b435a913d127619c44c6913b130144f603d807522551ad603d80790f92263433486b5108944ee03d8079223d44b603d8075104e20943e5912d227319c44c086d3108944de1a38338a26b214441151338dae44c64308ff8a25f0bf41cf512d927644ae2708494a2531c0c1b45127a0a21fbc892c8511ff1448e264850501ad448603d80790cd626044c6911f8bda19a288ec4d10d2d446e28b859ea2331f243ae511780b61ef482a90330e7a001c11f511580fa03c406b51138762112c20851118096027a874c0ff21d1443e1d7842f213b101c84e806aa21b134c0e091030b4607b42e250a3838e03fc851510b806e039421d806a9e370af41c687410f3e0dea78ccf190a8e3c6a667d10b17be036c667510b81c603745c35109807e027a883c2d30d5e44162658696a207168c7bb5101822a0c7c0be50ff821207040cc817ca1fb05f40c081170b51416e14a820320b543ee393806aa087012c82150f98cea142a87bc5950b8918c631586310d9d421e28c90870aa943d6356830ea1c306e487050f385a20c3a1dec3bd07761b3a81ec079058640f277fd037047d37066e08efea1e31a3c38350ef838a0e22876c5dd03f53e6e0308f9aa1d703440f950e98bba07e2873c1d3071143961a981b702cd429616881d321493ec60e98fb0a1c704c40858330a1c312fc43150df876e0fe286ec4d308313ec616f8fb0a1b7134c20b50d3898e434a86cc67107f1435e2638410a1ab417c42f50d387621042868c3b107e9433e01583f69f970aec30f869d1f9608fa842c805210943363ce86c0a187430c1c450cb87621062864c13b0479431e30b8418a18b1cac03548698c4221a43b350c385be1c1a860c621217f0eac20350bd898e106285dc5eb1f0d42ce16f90a789aa035a82dc2b920b609f2846cfb90c1d422e0888332a10f1f9c41f507b9fd2166a83bc2150d8141d607a84a701411dc603c829504061dc21dbc3b7076a1b3a830c0490566410e25580a0a05b06e44024fc981fe14227e1c7cb108d21b620d859090d7011c8594869a0a6101a433c05b1f911dc615c87708e6301d4398486380b640b23ddc05b0f75217603d908c90b70aec843471180ba1c42429c4b520e9212e15e907688eb01ec23a484980ba4182421c065214d20ee259908a90670b048214831887e3f0a035c05700d51836369860c8c1f1b4c307416780ee059a11ec05b0479024e03a809284fb01e413e416980ee05a20b5c07702d5101e02e8406811f01d4047424180b60902122c05b0489090e02d824288e301ec238447380f611ca048c0750121025603a8094905f1384249452f8daa14ba299c6d50a6514c636a85308a5b1b54296427f80f209fa378c6d10de11bd636886f48a571b5429546118da61842304c6d30c11182e369860a9057214c421481790a6205a3f2c8530fc91e3e429878e8e8f214c3a3480d90a620323e3c8630f8d1d664318758801b212c006480590b641ea387c85b0e1d1ebe42d882a8f5b1ebc3d6479d8f5e1e723bec7af0ef91d863d787608e971ebc3a54803900a200a3f9c8050fe51f9e40287e68fbb20143ee47cb900a1f2a3afc8050ebd209641d8824903320ec40c47c990761f223e0c83b0f81203e41d880e8e2b21b438a481f90da207a40ac86d10291e863d08832903b1e8440e47fd8f421ff23e9c7a10fa51fee3fd883090371fec40d47f9905e1fe23b1c82f0ec50c7642e831c8e27217438947b390ba1eca3b2c85d0ec91bf643586fc908f21a437e484590ce1bf2360c8490d8120fe42386c08f1321143604715907e1b0218ec7890639003638a800c8e271c4c006470f8e1e003285cc353036e0b0c1bd509780b6425a7edc0811fb53f560408fd49faf02047eb4fa781fe3e9a23fc08308fd029603e80a4814301f40504f7d80c63df2240c0830901121604184848497018c125429181020a42144c08105110a2e040828a851b0204146428f81020a3a209c065082501c602f8070813f01f404f409d80fa0272051c07d014504fe030813e9eef01fc7bb417f80fe05fa0bec07f02f9060e03f8182882b019420a441780ca105a85bc6e70ded3ede1dc8fb68fef01143fb4f6d80c63db2859c19f21651dc63b8827ca073070c0309038a16b041c0a0c06102811dee41d877aa16703c403e809f0cea)) (q (ReplayFast.packedGroup 6 0x223490b8275062601f4010801101022d84674818d0262355290bd21712a9223690b888ca47f19e4386523d87a218224a5d21b12953b5613a846b1da948ee41f92398fba14aa4a5d1ff129615dc8d188d0a46b1f7441f4ed9a46a485476c52378da244c276cc5c70da2220c90d8ed91192211c3ee880300fa01fc91b81d5034948de2e985b1010601f403f81a70b5a046c8fd88cca46b1b4491392151192217c8fb8fe9119a48ce0b19050a463158c7ba522f8da248b642f8fe920a148ae2e2870ca4531b447fd884f0ac63fe2913c56f244b1b44911cffb109e488636d8ff8a43f0f1430a521d9146487490b88aaa43b228c1a391dd23ee22bc03f921b10fe058c09d8d76a43701f403f9219825a069a90bc6dd229b1b448a6515190a2454290ac6d11f29484e08d85a6a4231a9433c8708a41f160429d520d845a0ad2905c07d00fe069a8ffc07d00fe47fa904c6890ff61d02903c27511b5481669d818b18ed480e14c829519ed3a3e66c82971d1d480613a8b609a7f17b43054cc384ea330a698c08300fe16ec2d64cc3810234c4661818b031a34fa661cd3100fa020463d8189198547fe0f781a48b4f1b442b7884710ca1f742d34f9590c23e528fec46b0b3547ee2b891f98a2e14b28fbc08300fe47ba8fac3130f163fde3718ff69fcb14542af852c9d4f1b8c09d855f0242154c7f2852c9b5f09d42358edf1b5e0cfc75351f38bda09d42358668a3e301f403f81a4a3df14742d751ed856a22f28f5c5b10b39387e0b18e1ea1ab211438f86a296c3020403f835d16c243528f4c27506ba19948f3c8250f3120e641c8844a3cb21144078608a3c7136c2324d3180fa020403f8cb11bfa063c69851df904a1992887c4b9221d1c963928664a3b7211438f86a6996b332465a4d458dba477a664d1db1a8a06346644e038f2a1e3265accb51c05478628b8f8f9f1e1672699c07d00fe3804659818f1a65477e1a18ff9042a216276cc8c90ade2342711c08100fe388c76c83531e01402636e831306e640228eec021018a04fa8a1c7d90a55341e03e807f1c46341c0c58e549a6b1b448a14cb59a6a063c65a51db8312062c64051d9831a334a8ebc04b0141154635b86bb0aa1475613a885f20be0d5a10bc21704321b3a8e9c6cf04320db28e8c7ed0ffe174a8e7c07905721d028e6c1010a191c3e02d82010e1d472e03d84bb1009472616381bf0e79471e06f80e916f1471607e91c3838a035a8e0c0fd038e035a8dfc4d5082d46f616682a5041a0a228ddc1c505a20e6c1c451b9873a0e6477651b7808601c28dac6550ca22baa8d9c64b0c9e191c57251b18ca218448d7cf850de146b62f6860ea3573db413251a9a312035c03f836ca34f469c48a83cf126d469e1e883cb123d4696246848b1905468e36891a190c23dd28cfca07167646761728f98a3371a948ccc71f10a9465e8058f74a32b3fc441151938bd617bc52651919916053c638518f81fe03c4644518d8cbe416a39bc297011e1cdc13d518b8cbe1a1a8c4c08105ae035a8c3c11503094616050867307f5460e3898728976f2f0432f8bb6a3030144016477385720bac3b9827a84fb0ae4101829504f945fe260861d080d45f60e4917b821e04fa8b0c4cd22c145e60e5836305ae0e2288cc3631fad12660468499223206528bbc2b101e602828bac2b3033e0cda8b9c3a7214a179a8b8c5eb0c1545be28a85590a5945b61a58332a2d70d347d4516984560cc28b3c10902f9459628e8722a2c7147429d51618772104a8afc6d522bb1f6429651418c122034411513d8fb214ca1fec34b1f510fce1f9801707f944ee422871f0d51448607a80a0a23b147429e5115863e0db265dc7d71016182435d852a932f14543eb852a9327147429f498d84620ce24c0c4ff0bcd25d64228963904a19a24a8c5570bc124ee2ae86b50a5924367f88796916f07bc1d0489786e20da243cc7ff0ba11fd60bb85aa8d6b1f7442b8ff88ccf0c241d345a790a214b435c8ff88b430f14304412b825614fa1d2c5f90bee00b21adc51d0b510c1636285a8853f44f44c9835b0fe220944c6913b130219cc45b835b0fea1e743b087f10ef61ad44ba807700ea01e414f82e105ca24348a0830503aa07bc0c98896860b0d6c3f78851074a0d344cb42f585ea0c121adc07700f60d6c28985a10b3e258a2d0c6670d6a25d42d0835b0d8a1c1c34786910e1621e4039807700f601d403c85230a4a10642d385ad090213ec2f281c5222a32ec65b854f027e324a2d3c5250d8a1c1c34786910e16169c0e5915b01ae05f428283630bca4454678435b8cce1ad44ba85a110f201cc03b807b2242254449d88972236258c2d5835b02e223de8ad870c86b70dc449d88970d6a25d42d0807700f216ac0bb88f7223a0d6a8adc6910d1e035c8aa91598a0a17928a7c69101ad24ee35a89750b4224ec33351218cce1ad44ba85a1229e44828abc6db1ff2402e8058390a29f199c35a89750b42453c383868f0d2221e403991550d5617928aac1ed03ce035a8a7c6c70cce1ad44ba85a1229e448644b893b80ee01ec03a866d224224ec41488270ec21f2c24a819309b6454e0ea85e4a29f01d403c866f224222dc414877d054208748a4c12d066d44e64288f78a23b199c3cc882522412496172829e8b4301dc03d85b10b76258c28c85a08ccf) (ReplayFast.packedGroup 6 0x52c717520780c6018402f8c0b1b4a052c71d52018aca15a448e4e7b83f6052c73d51f5987605345d750d9a18a43645cc806100be45060a28baea1b30184862805f17b14316862814b02a23482862cd43028e35fa85ecbb9028a2e7284cc1471b85395e0a58e5697cb033c05e850f0cda14225dec06100be2ef484c8be4a15b0d340fd5099828a2e82825c34b0cfd407610e900785c20992730c33f1cc134960a581511a493f9e2008de49f87051c6a34f9382763e0e6bd8d8f0c42361278cc06500c61a2c3204e6d829639b277fc37f07453bae4a481e112053b6e09d88d49ca70194030805f1b7e30d40a58e529db3019403188eb8bea18fa43cc8eb10f13b5e15d88628e231c4411f4ed5a00e0e42711c6c90d9a086a70dc2011c2f0b2411f4e0f89ca383686287d09aef00fc07780709aeb13542094d5581a6030c0fd4d45876611fa2d1c5a3030934ce2cb816a8e6f0ae439b4d2380b206f43a04d1987821b3a122c2c10489342602783f707f614e42324833822604fa173c07b0cbe0814431823f10661dbc17387a10d09341e09083910a5a33b67f887a699d307c427e85e4994f06940d481090309328626883c109012d8e8aa85e496c320943f8496780c2412a4aec84f101618224aac31302c63f9a3f5c7eb03252266046889892971a2c4a3c6e90e0d24f636c86ee9237118c85e846691fb147c1fb48f9879e23ce2f6860891e30f3432a860891db07148c448eb8ada194c1e78cba919b17b48a08662917f0c8c0938336915f3f0c41748ab8cf617bc33148a587b60fac0164899832e3fcc2984893802642b2446c04b0149221640688368df7021c2a1c07d01020bf41a0c22b056908de1158338810f021c80d88ff0df623f41a388bf0dba22944468f930de23fe432b864b0ca223a447c88f30a86020c04088fb0bea0dc436e86d100fa3fec3c6856311e247fc4428343068208dc674808d11d613d41f184ac8a870c448a542378dd2155c0418237067a18ec382854321323c62446c087203623fc37d88fd0da222fc36e888d11f2192c7e3488d8dba1ba438588fb111a48a4478488d8b621b442dd88ed0a323e447fd88eb109e1bc4328867111e521fe77f806a8df7008c06386fb0496224c4468309068e032405d83a70d161ba4383866d10fd224e0438023018e1bec125888d203623fc45f84ff242a23c237dc66b06120d1c1348087203623fc45280c901760e9c37d88f9111a1a2c37486410e0e19b4228887f8bba142237dc8f3061201f404086471db6342414b8eea81131f543f08552810f0d1c8ee8089112647fc04386fb1f5221fc0418021002201fc2c1813111561454090813b1d4e346469185b10b2e16b445746fb868e47fc8ee86fb113209d4040813b1b591bee1a391ff23ba1bec0b18fa900fe01f4659808d0042004404085830b0e04c469985df119a24f4470c275027635d2466c08300fa009400890d909591bee1a386fb119a09d4041807f12ce47dc2d685af12aa16c42898ea691a3160c7d446fb86e21b941d086fb0bb61c2a466c31306ae1e5c7f886e51a621bec2c18947113b04847f2408791260224043889d1a6225b244ec8bd23fe228418981632402267a449c0890626021c80d8893133e22f413a91f712da01f403f8b6102c648644504893810e406c45e80890626256c36a8893113a2114412899f04ea47541b888c913321ba438486790cca17b4338898891931b842f78f8c8f231ba43c848c58dae0dc4384489d810601fc28985170b5e25b2449c087203622f40448893019202ec286899f04ea250c4ad86d506260d1c44e88c505c23e0a462c66b073e26241b883d10bda0d5c307880d0f2d2276043899f010e250c4ad88bd00fa0094008808104ea19ac358898907f60f44766829b19d9224e1a380870112406c45e897d0626224c4d1830912b61b541a3839f1106267a449c943010213844cf82751dad2236184868b0d65222608d852c91070dc48ea4871810601fc2d646bd8d7a329c2458ca08d7b12342478dd48cff1b9437c431b8dce1be218cc4e1203902261a3808300fe02244688319119a47dc464831b0b6216b218dc6d5108e1f7403e807f0ab2145423781d50a5a046c0d08883031234ca18cc07d00fe0c644419219063511be80685d286370c6444188d100fa01fc46486d5034e046c3ec916e8633058c46885950192031403f85c520a216cc3f98b63108d02261a3808923fe220c0b1888d1145021e1a391dd243a3b644a58889110623444498087011334c4466408791921b4403e807f02c6145c37e885f0ec23fa440f911b0b3a021c462808d192606540a28192810f12ec0b1887100fa01cc040807f0cda238446d827508de32c46ba8b61010e02240de86bd06360c6433287130cfe1cea449d1f7119a058c446c08100fe481c70b4889a43a3b648ee83471296223444483130da201f403f889302c61bf45b08cb31aee1e7414b829906b2386c706833f049a383a449d1dd068e487476c888d129622248fb831301920094008895d112622742c085df123610447e0813b1b7e2ebc2148dc2913b22742b58e22913b0dc48fa884d1ef1224e1a383a106e2224c2b58d069127155c447c13b1a8922268fb888f0dba0d1c04180811126222476a889891271b443368671113a224c3288fc6911b487476c83471296))) (q (q (ReplayFast.packedGroup 6 0x19045cd854f1767018402f8bb308422efa6e8cb9b0c820194031805f180a300c2108c0e9737374421d84351736158420d806500c237947a88e632485024e14d80929cc7177c5f24dd1973619040328dd11ae335c479a4dd188362f940328641173615840308dd10bbe398a79cc8550de9358e0a58dda973710bc21182090c8201842a78dda8c83158420d8f3900be190410480610a9e2e442178d2a8c83019402f921924ce358c3208b9aa4cf158420d8f38a4bb09d47b752198836496a6b3c7210a5515862b0841b1ace4864211842f085a497292fcde10886379290ccd670836019492d8d649acf019402f8d6718ae106c635842124b631326b3c41b24b6359a7a0c42b086e31226eac06500be49346ea4d659aca3cdc2218f3a9acb10e46b24b9d884610bc2168f448ac3019402f856110622e747a08c54973b10ac2168c668ac3158490c8f408ac3019402f8fcd18d508265ce85610412497a932c20510c5497e926842d085e108c20d925da4b63d12926c42d243310bc2148f5e8ac308245ce80650a5e15841048b9d249a019403085dd24ba48646f0476785821d9a92ecb9d08861584104924d0bba0194738806100ca052c6f2525b819e02f425292530a1549564d082e5122149360328f5308863d5a7a0c0650a5d2e76104806500be2e747e68c5b00ca017c6eacfcd18d6019402f8fcd084a319a5cec56104122e742ee806500c2017c6ea8f41249a10ac5da814d17b949367a0806500be493462d47818eca1e02926c06100be15245df4f4f98b6107c6284f41817a106c067850b00be019462b841b18d6494c2108c4c9cdb003c33791209bab0824032805f094a37546eccc57189a10846354dd5894a359e032805f1ace312421b8c5a9acf017c20f842b18a12e76032805f18d231642158c6c84131584104841b00ca017c00f800f173a37542ec8c5918da10846b38c4e9bab08245ce8dd51bb2106c736841d00be314479cc539174139b61048b9d1baa3764734c05f18cd39968d38935079a25326ecc41b00be007c00784270842359c6254dd5973a082420d806500be007c0078c551baa10cc6b38c488aa315443144dd5973a017c0328c5a973b15845ce8423087610d40328dd50bb23d5a6eac06500c23d3c6ef85db1cd92e761048b9d0ac135c62208f3a9743007c0078ba0973b106c00f800f173a359e29c8ba187f219c41fa4b9d80ca01845ce84291e7237442ed8e62973b2e747a08dd50bb6052c7324b9d8bb2177c6ec814b1cd1158692e856090db30fc2108c328ac321b42b08b9d085210bc200925f12e52e762b0904b12f6017c5ce89730c9e2e846354b9da09625ec20d80cf017a019402f856718d63c642878fcc90db1584825897b00ca017c4368b9d129215cc92a8c571e6e359621d8f54973b497443680cf019601945d08f5324b614ea436c561209625ec104806510da359c6b284db209625ec032805f129215cc9268b9c9acf1584825897b0836359c4a485730b12106c825897b00ca3d54933864f12e5359e2b08209209625ec43680651acb14e41f6896f0caa3d545d0c5612096159c4bd486d8836033c05e806500be007c007850907ea14e45d0886d0a5e31525d0c41b019e02f4284801f001e0fd429c806500be2e762978c5690db019402f88308a5f14bc21f84411ea914be7a684431ea10826032805f04122e6c2978d630c8311046b4452f8412158402f80651736359c20d80cf017a35a42218d650bb2412c4bd850f0c9e3c644b9420988360824214842f085a35bc6b68d710bb22f92104c05f1742106c104904b240216445cf420980be01845c885490a5e2e7a103c209040e1c52297c5d90a5e2e722b0c5c70ac221b4320841b2096164493252698842312a932c41b00be2f946315251913e07744884d5f8f861da2320c64110da106c6af926924a2497c2b09266a4bf106c06780bd085a49947af5251a4d2106c825925124be108c5f28f42a4d3106c8258443085e1644933c0cf017a01947a692659e32143a6afc64110da106c0328d5f24ca110c21d926717ca3d32933d04b00ca49445f28f34a4cb106c92fc06517ca3d426afc42d209610bc436840124be2652320c86d083619042178be51ad91906436841b2096033c05e80651ac635a42878509088610ec6b28d5f24ca3c64320526588361924327898707da164a320c9950caa25fc1f685a7129d18f632086c30c79498e06580bd03f539466de814b1ca1497e28886f49c0b497c702818d1999497e0c78189196d21b692f8441087e21b420d904b00ca16447aa4e638296398a930c06500c23f0c6c2525f8ac20194436805f18ae497620d9258a4b714742e25259a096164292bc2011dad495620d904b0b1121b6825886ca4a7007c007866d0cd60fda928c5390b2521b602f8427085210944368c6a9e331ba478c524f819e007c925524d883616225e1c3af08e12e4e5e18b9516e6062c5c94bc3a49a2de40c68bc2a49b063c0c48b76a49719b4240524980ca017c61a8427187d14be032805f1746109c5cd40898dc61454044852ea13b002c001909ca48f0d2c37c524580ca018402f8bbf084e2ed2921c14b1ce14906032805f17ce109c5ee50d980c2017c86c52298852109c636521d827637c290cc14b1cdd485e09d8d8aa42b14542955079a0f20bb25f9cd9917e6) (ReplayFast.packedGroup 6 0x2402493c03b124d4ae63cd835ca56f209488f52b5804e0612959cf7514a913e627c80d6a56341c47fc52af89f61782956c3c1090d4aae3ee8810a26b1b6489a88aaa553192c49e52a78ade15cc56e455b8ab62bc2952c0ff0a1d4a8e2d9846ea5070dfc94152a18ca21a9294fd147032d4a762f5864523c94a6e7f48f6a90631b9c31c452f8a5e20c27f5c51722363fac295508581da421294cc1210de5258e2f689630fe124ee28a893a8d6b1ad429952978ade14ca911c563244543362f790cca52b20ac4118668a5271574911493b8db624ea676c39119da45ba948c58f0bc14a3e0e080d6a51b15b42b78ae6a517213c37748878076221a944c03b122d4a1e2718e68a24b1b6c892528584220b5414852838e1a1c2c37491b2a503113c31e527f8dca1c2a93ec1dd155907e60e081f8a4f71b4c93cc5ed12e9499e16c870ca40707747344e0f81ce383a81ec1b72079422e083908a85cf191c173473781be1cda747d2031d1d472602d91c89c171b6c7054fcd89b63f32049c0390125158602d85609acb10bc9334b9d973a3592699c1b91a6546d632391b4a38b0b448e24ea78a2a3a9a429c0eb10a5212e074884a88eb12e423a4849858a21228e3c0e5238d45c63229170a1d3071c8745277868e2632881c31f06cd168e0e685a29f03073488142a19f020a8293ac28b05b20b3435952738906120428e83b30a7d49c6241848100560efc3fa828ea4df097c359526d8e0e1c3436283630b5549ae3138710a4d305dc2d6526382ee16ac366836ca4c3135c16c80d6a4bf17bc4ba525b89a6444a92cc6c706cd493636d8d34a49316042f0524583de1792920c1771c2d40663739018a26b44d47fc52298d9618fa37ac6a923321bd290cc0e50e21480618f8368a3b303d405151b9852a41228d9c4d105b21a5a388d09d0e2109161028244a2130f448d64e0b8aba14542aa4cb99972476470550f78ca6193432b8b469f9b10a45ed452f8a5e3f3287ac36d054a3f42418c52f18ce20c4635452fa49a14ba856cb2b07a22c2a84cc6450ca619445764fd595ce46cc57045a3822e168a7d0c201058e08f27a3c0ef2211385e28e85aa9bab07348b34be58d9e0edc5dcc5fd00592ece2b78d3487ab08447ea413d807a10cc30383d4821f043c09e495d8416092a436c2bd01da1a847d0464180ee04140da903a8857157c2b2856b16450b9e36c85eb12ba1bc2104c6271c2d00ee03082e7041200ec215842d085e37ca215c06100be2eec2158bbe807700ec030820905ce106c4368429085e2f946f7403b84120b9c01d864110da10bc2ef806102a2363a436c64104120b9c20d925b17651906030805f041219049228bb88c830b9c1048061085210bc6f7420985ce08242118429085e19047a1886d0836496410482e7085e108c320886d0bb23752627c19b013d0826436841b24b2190443682e700be08242ec854f189e10846364c658a2e14aa320c64110da0b9c01d8f47028e106c825805f24b62f842c885db0a9e31926b8cd7110ad3d1e0a2803a8c8300ec0a286409cdb1da411f464185ce10a443686411cda3d1c806c34724c53d1e21492409cdb017c92085db0a9e48a2734d00d0bad398e2ec90f68eeb09ec3ba91ce9bab153c7a34dd18a4e1b3a65cc18f031232e2436c86d028e00ea6b8c8030bad21b6436854905cd30963688ffc90db017c32082e70076032c05e814517c63094626841d18c60d1c43681fa984b0b9c20d925b1ba921b62ee854f18d1190601d805f0c8221b40a38149187521b632082e700c2017c5d7842d1b89190601d811b21b2017c173841b00c219045d784291cc64262320c05f0076051c08d90d90836398c9248c3885cf190401d82e7028e0194030925e8c83106c01d82e70c82398c0a3806500c221b25f7c2e5072d2f6e6b8843508763d425cdc1471bc9190601d864102364984173486d9bbe11046f2473180ca01846f2464185ce054401d456180f2081438942e780be01942b08c5505ce20c462b42e780be01942b08c550c8200ec0308bb5186a106c00f800f0276051409c8bdd0bb6316439886750ce60fdc1734731896a018c032805f180a033405e873110da0aec16382c9184a46e487a8c5c90db2e6c031806500be30140668055003a1cf43b5909710d92e6e066806500be007403c886d85163062398c0cd017a019402f800f01c203b45c28c25014219b41ce830e8ac3190402f806500c22ed401d856100be01940308bb50bba177c62c854718ad190602f8065007630d402f806500c22ed420d80cb017a480462b8591028a42b45ee4561828a2f7201dc41b00762f943208b9b05cf019402f820905ce3122104d26718a21074633403b973619042b0806500be00ec1048c4917ba177c173cc550866316a104c05f04122f6c2ef926718a1082602f84210412177c5f3420988421074734403b97361904032805f007621b461a403b9ba22e6c320820900ca017c90c8c4918b6019402f841b0866315401d8e6d170900ee02f8065086631540d9841b01ba00ec066806500be007439886b10cde1aac9278c250516317462982bb1832130c30f82e68e63033c06680bd00ca017c02a801d0a16122433a849d0516314c60c84bb05821cc414b8299184a09645f74e6d819e02f42548e6d0a15499e21392689ccb106c73252198412)) (q (ReplayFast.packedGroup 6 0x22be06a82d924551f1e7c486d1063e08d49bf937d0f8e22bc9098a0312a62be454d938d09c24ed459486790dd218ec31c86cf048e4f1a457c6d126fa2cb42b792b28f8f3e2437586d1063e08d49bf937d148a1f1c909894513fe2bd454b93a3271a13849da86790cf62c4c37482310c760cdc30a8247024a22923e3ca451f121b449be92e50f8e27ec548882f85ca3fec3d293068f8f1b4418f823526fe4df423584e104621f1c45789e10afa07846b892308f8f240c50c938d2462213c3e3921f105d22be9be82e51ff622bc3d283c5072e1854775938c948b3e24368937d25362c5c2b791a114894a6e7c486d126fa4b9494d8afaa5cb3e24909c31f046244ee90983369f134df489d92e51fc60dfc80d816122062d0c5a08b3316024e1c136846b0fe220947c488ab0cf247ec59f52e5a2760c7c9be93bd168628245918aa50daa0b947fd885f0f4a3fa49c3816125ca480289dc31f204244ec9be93c115fe2c6459d93bb153d4f1e1dd8f32a2770c7c89d902126fa4f045a98b2f161a2aac9ddc4e10daa15c4985513b863e408489d51fb8dd21c2289dc31f26fa47ec89d93bd140944ee8fd93bb063e08d49bf937d277a2a7457e895905ca0784235938d046218541e28397227620ba9e2c371272f09b488151fba7764f042b8831f046a4dfc8fd894104624e3490f9322a3f715c436a831f046a4dfc23584e1261624449c68231066e185408d83c523f64e5c41753bb863e4df49dd93bd16614eee18f823526fe4f044d0938d0ae24eec99153c3807624a29e0c31f27794efe2678482a77b0d2c8a553bb878a4ee61188614a76f131424153a396322a5c57a86d1274520e61728838a76b0b948ed53b382c247829d8c5b3275f07842374235825208d419b53ad8b620dc493f53aba7224ea602581a6a74f14642d98fd8a74b162c1fe53a38af62afa9d0c6c70df14e7e23588aaa73b19ec9cdc2e50d494e0628985ae9fc70dfc7f14a99899e1202500cac114022bdc54c8b2109be195c1729380a63f17bc92f871504da4c7a9ccc5b10e15125e24b82990cd14e5e3e487da8a2314447fc539587964c8a9c3cb01270e2ccc7bf8b40a7274e247e8933f002a00ac1fa8614a723068c0d380f101414e3e28b8f7ea71b17e42fb8f32a717195c69a53898d9617e499f53879666145c5914779818a1de29c2c51522854e0e8288b16a6ab009c2939354a6ef4ddc79953818d522c829bfc07f00464cfa6aecdc51876051c6ae537d863e04b49bdc231066d4de62f7867b0cc94dde066828aa6eb4d9c1b49373838a068a9b8c36906d602049b6536f80fe02041b551f1817603140fd91f09e674db40168f2f82e64cfa72fc1d51ffd396e72d8f2f0b9e397a72dc5cb0b92396a796ce5d1e5a1734799536d864a0c9c0164fe386d60da404086c71fc54b7e96f935aa6d70dfc1d05369a4aa22ea9b3c1a3034e03c40fd536585ca0e3a9b1c2cd05153f8e1bf8fe306d64d8616c8708a6bf171426b8708a6bb03542e24fdb86ce3f6c367535b86fe1c2a9acc85f1fd23dfa9abc3b309014d5619285f90d9d4a6e42f846b253515ee26e857b26153d9e31f863b0f4f1354208477981a2074c7f142a385ca1de43d38f67054609b4042836703520dc40ea8392a6a702140d353518f4a0e5a89dc7c70f492ca65018a9b15f22ca417284e10c9644ea9a7c5f50c292f963748be49ffb3ff41cb47ef8fde1f947ec534d8766121298bc7e50fdd2d265a486510cae2b8a5a4cb490caa2bba941d283262d4ace43092b2a69706640bf53498b2214ea9a3c13b19294d16369932ca68717f4367534181e60272411c82310a24b6a99fc36d06d220a616b828a8f97155c91b41959052209c3b087cb03294cf67c286eea677147429d911d0766013c1fb533989fe492289cc6d1227221920cac08d092e06541e2811b0a7d4cde0749256809b1474028804d0a7d46be8d788f2a5f71b6497d53358daa3f1a999c8f3247348e4408533189a2120a997c3d11fd54cb67dc88f2a657155c8a1532987a20f3c55c46038c063e32993c3d122854c960b0826d06d94c8e28b9142a64302340cb531f86220db298ec6c70d9618e298dc54f191949c626d86b2a4db498c93884d124d94c66136911ea62f0dfc92c531590361ef2974d2e910212066200864f0ace2062989c179070e16ac362870a90333fe442a88190c514c462ab83fca0d317ac36c9068a61f213c49e530d86120e7a985c1e11cd14b6636a92d8a2871b548a15309810a0a8a983c1e1072d4c1618580d6a60702140cb530182c2064284fc30b213d4bfe3728706a05f19e481752fd8dc21b4c97dc6471f8d4be637292f78b0e1bda96dc6d925b54bd602480a4a5e70f4436a884710ca49e43e5880d092e0a648844d19877e3462978c5150a614bbe2ae852ca5db144c29642a1811a0a8249ec64712794bae07a809ea5d31f7429952e7878217fa972c371071d4b8e292817b0b554b868a38190a5bf1b1c7e752dd898a120296dc6470de14b6628a915ca5af0f4490a52d58aba4b4e28a83d122854b461dc84cd0901496692c870a8eb31d643d252cf8bda415a966c4c50bc14b2e0388264a59320348d652c783b626c2855c0830a7614f41d990aaa58b164429e52c38ca2194c578412b87de04aa960d0ff0bc54afe1b99196a57b00ec49752bb8076) (q (ReplayFast.packedGroup 6 0x13b406b497186d22c741b886e5233e2a7a4b2c7c726fe05dc2dd8369267e4c4c9348385003a49b47ee929b01ad1fb65b08f7e8f8f0c7c3f68f2f12ca1f1c58f904b12de25c45904b1f9f2a2c7a7ecc16126b13e563689222963f259482587c7063e1fb409683371e5e261c4c48b1e9f0b0c1c06b4f398da611ba4b2c31f12c92ee62fd8bb8984b05dc1b44965984a15ac4b24d679ee633b61ee853e984b28dc4b24b21825a2c7c19b496592ca412c3f6812d066e25ec797937f163d2a4e549860a92cb1fb409683371fa20584590922f1642158c09683371fa205dc797937f209608941178c250dba33b44b28b1e99db04b47fc884f10160cdc7e88177043a4dfc4f091ad0c8e19441e2853f1ee625a478c8960984b232c58f4b21825a0ccc1a386d3025a0cdc117822520963cbc9bf8b1f26fe007c488937703c20d9c1b88ffe963f08bc1128b1b1ee614fc29e83d90b212c6e112822f00592a467e88199066528ee3ee885724411fb63f687c714762a444fd8b1a94772a443e387ed244e1b447ca8a3a95231fb482587c7164e1f1c8258b3d0daa211c3ee87f315222cd418f916f20a2046c0b08fd1066d2a4618f81771fa22a4419b4b118da63e6257bc52d0a56046c303930903512a4e4078f3894931fcc8f54a458da63fec42f92cf106a207c352829523bd28e659d866d15fd22be094822f066d1dd615c87748fdb1fb47f1816f02ee0dfc18f9103115e08345824a198616140c35949e18dde3e1469f47ed94921fb482589e1143219b454d8b41166628248e88b009433278454d8a18946f1b6c36991309437202c3eb8d3f271214b250cc9e10fda1b4c8258a09154a2d0c4238ffb0fba1e945f7904b063e1634979855f1fca05440a2811b1776371412e833693c329243f6831f0da62c7c588851913c22c84336927915ed278682587ed16461944825858d25e628e4215813b1be51fb6524904b0fda19b450c86d313c24a4c3698a1b0ae24ec250dc565140735c457f49e1863e27842b78a4502c2286c501856f1526145491883d11acd286652486d320962864612856319da05848d08a3699db158c18f91331639309658c81e108564a8a50cca9d152e286428c85b324623f643f0884c93c32a7c5559355152920be270930a8fdb1fb452486d3209627844178a9b8da64a4a417c1610da6309454d922d140e20bc59d4a1b9406286a612d22d148d2c5636991a095372a7c2d985170ae228fe37184f893c34bcc825858d063e2c7490093750e060dc408d85a713c2287c52c919d13c927864f081e119d9278654f85b30ae248723f6ca490f8e0c7c369904b147e4804881816107aa2c5451b87ed13c128de9168a368fdb05842c68c250dba05842be923103c22a6c42788570bda1fb43a493830ca23e1c10e8337023606640ac833f1c75309658c842b245528fe52486d320960dc451f8161162a278661289e10afa07848cb4a3f870a0dc418f86d320963f441b6937507aa046c61293c72782278651f8a19233a27829e0d3c100ce09929e3c30f01e603f40d253c18afa48c442b87490276056a612ca05153a46745984af9984a0e42524c177063e3f447df933f003a00541b683d524020e141c3937f278219b452485c115f21c148c4926f061609929e0c7c70cee05dc18f8fd1267e00741b683d524020e1c94d91890132069407b80fd04c947be8f7852d078a1f6c2568825223f11a488f44f9827613e29dec3d1079e2aea9ddc3cb1bad2ace1e88ab289f313e42ce4ab3879e2aca89fd13f092541ee83d8808a76b1f5c7f2527990be11ac7f492789e5f009c79752798b3e4c9493c53a38a2a157c99350838106420a044c13b01114e4e371882a90f315b443c52f3a2fa05040138327267d15662ac92d6a3a311ac9794f6b8aca47447b5538d8b664c5a9c4c11b043a0cda9c3c56526fb138473453558ae23faa98cc36706e2467241ed31910794ca67fd87a517dd4c663d68beea62f159423753078da63fea972c5ed1f19477e2f68664a3a7474c99f509ba1361aa2596c2e51ee21ea41c7487989c621e2592c8450bda477a58acb2d152d2a6e5928b15153616cc36993aea5673fbc26b927ea537170423c85aca45704ec37185190b66414427cd3170aa513ae27584f8a237446c90fcb610cc5429e03290a6a4270e147f782d9220547be29892ab11e545369949142a27705dc8f7512782ee4dd27f5c46b07a231947f591098fb60584412931906d93e260968541066e0144775c3b707ed35c61e893848ba716cc2e94b2d94321fbe28c87ee963b4cfc1b6802716391fbe2d987ef20a12ca61de8418963b00ac2938216962f1b4c9674b138daa3ee48844af587a24cca3e3c6710f8e4f049be8af495f3448485181a495eb16340bb9201070e4df418f866b06da0b5c1ea933f005600747e89389272629242e087030e0a46a431d806f083209948e684649523046c8b74a4982ee49b42d64a45863e3f4489d47a98e3e1ea23e3c6710f8d280e36d91269403034c28447c78cd61f1a457c37f220622bc14549ff8cf216c497f47c7863e40843e38f8926fa27fc58f914d0dba29224ffc7c71f121b4418f823526fe4df44ff894916222bdc590938d08d63fec42f8835103e08c450088ab066e2c7409286150dd222941ed935493ff3e244fdc6d125251f1e18f90210f8d) (ReplayFast.packedGroup 6 0x17c03283fb08c5083e0448557041e1f1c0f785e30ef2179c27684fd09f61f1c8ff81ef06fe209c1d186c70d96424438482d30d2e210c31f49058abe2cc2107c66d041e15ac04448a98aba159c563455b8aba159c55f44f98d9a14ea1dfc55f09f1083e3e3831f12ca2c7489980890aae1b4c10785e70bc612a42d881a502c20efc8cf85191f1d13e62b48aca877f0efc3e386d309f23dfc1b88905126a00ec8ce88a8841f02242ab83fd03aa2c748998089107a083c2ad8b2e963b1f1c27a91330112155c2f381d525f220f4107855f165d20f62af8a04841f44cc0448b1d063e46842af831f153a2cc4172883d0d4a083c33d8f2e963b0c7c1df89650da61b947fe8b1ca343155c1fe855f166219141078f2f8dd22caa1dfc9651e5e4dfc3e386c5077e2c728cfc55f1631454e09d89e4a29b07542f34fb59f6a12b2790cf210a9e3c4a841c5e10bce16f48aa4f898916383a51cc3b1082922be279850523511dee2f6866282df1344841408981120c7c0968333068e05ba151c64916a105be04486d3054622bc3e3866d063e04b419b833326fe08bc12e822514720c7c0968337044a08bc3e38fd102de3cbc9bf85810ef600ec8d088c2915f022415187c70cda0c7c096833706664dfc825822f04ba08944578a398a7a1b147b98f8900ca240627f8464915f0c7c0968337044a08bc3e38fd102de3cbc9bf8581257a1dee58d8f730a7e0edc51c84f30a0a17643bd80d68547454c044831f025a0cdc10e83331e5e4dfc3e38677115e09748a6806505460f842c084f508bd0a8e01d88c311524f0c4808f7510a20a8a8a9c08922670c7c096833706663cbc9bf87c70cee454c29e85412266147c1f084a50b7a104412e834b163614bc4975153863e04b419b8f2f26fe1f1c2c08583115e4af48a6c2251ace2c6a899c541094a1782413c7c703de0dfc1d18fe302de0d9c166828b003a19dc8ff8826a2470d1c333511b82763712882ce0f02b541464a5879120a20e14891505192961a2c3c885bd0d660e149824089946e02227f5cb1b06613f6636991449f0b0f141734a0387a2280a044c31f01112c862f6908e8ef305bc3bc4a3f89ea163a444c5150dc604ec51f855302c21f8c0d187d71111292637392f6915b0f3c32993328b434dfc3e38177267e3f7400e80d708f216e4934420f965e17b454e8959140a2c444b287c71e5e4dfc58e83bf0cda22b43678a4916620dc41c2919f0b7a0b941c7820f255a1e945958b21101619142d04f7f8dca3dfa799d03522e12c461c3816f06d129263bd8b1f0bca17840cc91550b1e0cdc58d83d708ee2c82501c3cf1579241602f8065120a4f0a49ac05f00ca241495d459d8b7a1c3227cc6e511590226044896509f219dc2ce85190dca1ba436b86d30f8e24d45018feb1282211c99187dd079e14b455e811b09fe28e63e3937f06660cdc7e8825902de1acc37f915a94072bf4595846b26b2217c0b0931e8b3b1b9451c8d71163113e6501808909f214642ce8935965e4c9c586459d9406022427c851912ca1f1c9bf86d3126a3fac4a08847163a1fcc33b816102de167249ac51915fa3f6458e44f992ca2c740b7816126fe24d428c87c70cee4bdc8a68953147a292437185b109f124d628c87c70cee4bdc4b28b1d02de05849bf86d3126a211c8a187f3234e16762ce85b1149124d67c785b114924d6449a4a03811225948258a03163129268ad8706904f2c7c92285bd1f091dee1c2926706cd0226044877a841f1f1c0b78b1f0bfa3ccc04d820f0b7a455495681a9009e2c82107c7070bca1a4c8aa40898f8e02240f7837f068e0e82044c66d01121b943748519041e267445d89a112e22652107cb1102de058437486e50f8e19b49bf820f140a283c5088a0d0bda191433d933322360f142348b21070a0d9c13682d923be1c345248826841f2c440b781610f8e4dfc37486e50cda1b4c107836704da41445a988470fe621142ce88250b6248fc8ef50518da641441728ffb10be1e947f483970b3a07542d8870d0bca0b64882420f8dd21b943368371070a1c0c1078b1f22a52c4637486e50f8e19b49bf8fd106d24cfc1b6833706e20e141c38703003a09b408d8b1f0bca07540cf820f140a283c5088a0d0a2e19148f7420f8da63ffc8288aac81131f1c33689651e5e4dfc3698b1d077e3ff445683710112244445d9255162102263e3937f1e5e259458e83bf115a0e1445786cf02de05843368b1f233e3ccc1078337023606642f285b10b7a4ab459091d1078a44cc502808913c947465988a590a2e28fa8cfc3b707822c82899c6cf0da6085c2fe836706e24674828caab12e22aa27fec7c70cda484c7bf801d00be0194145836706e2241401d93c31152467495d49058b0e13d4232477b891225943e38f2f26fe28e458e877b077e0dfc456cfdb0e111dee4b28489147219b4369877b003a0334456890512d20a2c98c4a398dca1ba459c8a39140e2bde59b89718c8a19ec522477b8f8e4dfc79789650da619b44b883bf09123dfc54f8b3914722c64503884705ca211428a87dd1ffa1dec29681d502362bdc19b821d259d3dfe367816f12ca4dfc3e3921322da2c7c09481990bca179c2de8587255a437c59043bf82de1b14293801f076e0efc5908b61870a4d841b34b21963e12b40cd80990bca16f406b4b1f89fa))))) (q (q (q (ReplayFast.packedGroup 6 0x294427d85bb148614642d881e90aae161c2c18a2d147a21843f1900e8f8313ec2dd8a430a3216c406a86e503d2065c7f782db0bce155c2c38583145a28f443087e3201e294431e863b0bf6104232bc1d926a907a632b86e503d21f0427dc6e50e0e0b7c93f41e983d228cc27a8a2d09f6295432b88d911b62c7c2df8819127a287493f837109b62cb447b48198ca6206249ec6570dca07a451984fd09da236c46c931924fe17647fa465783d228cc27a8a2d09f6295427e84ed09b6065c46d88d914ae195c68388550e3e1aa4170893d26320e8a49eca5714aa28b432b8d0710aa1c7c49e8a1c83d307a424488db11b22be428284ff145a293487e868b0b7e294420b8401209628b42b4819714ae278c7aa8f571ce2163c714917d1bca052c0a291df1ad23d2e02080709c533d5c7148e171486120c2cb8f4a95f3293457c867914aa136c516900b2096295a805c6570d4646646834af9a5f22be27b8c5810bc5341e36d86f0949b293457cd13914ad293637292ff0f83176437b44478db63f1a0f4c4db032e16f426584ef09e61314263870725fe251c5168a550d8a1b5c52b8a510ad2195c20081e910aa21343e087e1088e16a452185192486155250ac6e90d2a092431d49e38caa19ac526493d94aa4c147b888f78cea278a478c04f07e921860cb87d70bca16ec5218c6507960f3c51988198ce229320f4c6ef202a195c528894b14a9065e46d88d903d22184383870b038a0b7c0cb864d81fe41920cbc8f114ae21842f08583147a14542ab8819143a07a4383870b05be0dc40ea88db11b2065c8aa8d071351065e4788a5710c217842c18a3d0daa161c516819714aa206450e81e90e161c1c1b884d50d26294432684011ea2467426f89e30cea28ca478c1e910c21c2c40c8371143a075457c481983d2218450a870a8acf0874308419783d2236c46c88f1147a065c2dd85bd0bb6290c2b387090f221a4452891550dbe26a494c88188acf23c451e81970b7a1b540ea88db11b2159a0cbc8f1147a07a40ea88db11b21c1c38590f105be45544d481210cde278c7f287df0ec2065c046866d146523c60f481d511b6236443087070e1643c416f8371038a111406b8a1d01fe17842c18af914ad21860f485db2272206637b8a568acf0dc42228fff143911160f8931885f71b442b5913083d31b9452b86d103d24a4c51e41e983d2287436286d70dd229443728a5710c2295417d81d50ace215442c87c10f5a0e5c17084450bb616043868a2d0cf220643359192888b236446d86c505f6218452a88f10dca295c3748a510a760f142b588f70bc2136c27f8445145923de4308a5503d243a437f86b291e3079c47b812d0bb614f22b3cff925b6155c2b38a4d0a760f9c51648618dca295c0f48a1d0dd2294436b86c503aa192c378884f10b2202c3d68bef13c619cc33a8a4d232628cc17388f1229d0bee38183710dca295c0f48a1d0dd2294436b86c503aa218452a866b05f62934805893c90c3192c378864b109e216440587ad10c2278c3398675149a464c51988f10c12453e51683c507a2483c51e486185ca0e4a17dd3090ace4ce451641e9942a1b9452b856b03d207c43748a5111b623648a785bd0bba1bfc06b886114aa0bec35948618da22184954514f8dca295c2b581e903e21ba452888db11b21c3487e8a552552213c372871b14ad43f6347914e942b07bc4d481e903e2075446d88d906fe0e0498c8a150b7a43f436286d70dd21b945288a570ad6492451e812126aa3f9452187df0b561d84980524991b623649b08a2d1ef649229b0c56b0c9e34d287ec1ef13520dfc50a88d911b607c498c85bd03d20754878870714aa1a4c26884cb14a243f42f085ad0aae290c9aa8a3d0b02160c5168a570dbe4e2a9aac517024214b47f99012a6670e7c98fc2d323814c661c1838101ad4c2e2dd85e4a613157451e53058ce22d226eccb9d1bb14bde17c868d0d654bce36286c7023103be07780a0a59f07bc33352b582a205145d644458c9e11121dfc56b077d4ab68be8e96a54718cc367529b83de06a28cfc3f1233d49e628e8521030949b60e08184a28307140d050c5805a05cc9b84e87835206940928e86853b09d414e4ed18aca282274bd0c517b245045cc4e93852a0e3a745c3df0a3e14fa743c07f0059344e6898ee099bb337474982971d0d3a0e95a82889a273bc414b8d1299f73a3c7658ceb05363a0a2bcc0830af133ce0e9836899bf337c7688cfb05323a5a66fccdf052a0a6c6794cdf99be0a5c7454f2f82ea3cba933c2cd0519280605f8a00a4ab08341474d27863e0cca538c1cb030915e61d9802c8ae715e4531857314e115e62b78578973f48fc6a58b9f0296349a91fcbe3177605446c54be3828a051c5f1522f85ae0a420b6c16d0346070c08c522d8b5216ac24081751f79489e0b885aaa447207c33245798af2297a90ec1130d9d30d621384411869484e092802ca3df0c84191802ca33f0f7c8cf5075809641d28f5c4c90a11477e5df854f18b5474616e824aa3431ae4295519f825a44ca2b6c56d26cd44ce45f8337064200b27fec12d06712c762b58b1c8217042c08686ce8adb071c0d144dd89ba15b27bfd15501ae025c6534f2f8a4a16aa2b6c3cb0ada3cfa548ca9106612c762af8a9c92cb1fd493489358a461202413c00f003e) (ReplayFast.packedGroup 6 0x118424784f712854f2633693c7804a00444a183fb08d647dc4b64f2d804a004427f866d08ca3cb42304c598b5a31644b653c3818a008409f8bb50276235a9a1c6e926854f060148523201f16bc80785a8a67b4cf447945b988f216e42d44d078ca6341a9d9cfb922e14ec607b91b6a74319bc04353958b4a3eaa120c20104814e2e33787c6a71307bc2f15035a06a1822253c4a7222147962f591e4a7070834596537f804a10629bbc37314e54cce7598dc9067e3c0a959c34726193f6e0e381c125bd3e061bf92b324fe4ccc7f7436586ca3e047ed5333a6664daa9bac10b00594a2e1bf839e9bab16bc6ea85a8997732ec94550cf802a433a9b0c4df1e854d5e02380a4a63f135c98f4cf3839a33ca97cc4ab0ce6475a796c3fb0b020fda5f0c0e501d203b45f040ef81ca1a84796403f807e03ba024c049224141ee28b85ed07a21824235907aa3fb013c29d47858a3247f23b1d2f90ec61e12984c109021a16aa982c08105b2193297cc18f0f0932be0c78189195d4b3677e86211d554ad62af8b2aa5330b1c121526b88f60f0a924c2bb2487188472b4e1980f201dc70c5219898249aa8fac0db00d547ae34b84d70e15466616c8290a327131c20b506f9ede0dcc8374e01a6321c2a3f2c3cd0c110d0e3c787e506861afc2aa4d478bc203fc2f146f78b061bda69cc651265934be6978c84996732cc63c4d37991634e40c58d4a9a5f351c0c58d36996734bc0c58d3c8f0b331c0c48cb28ec7063470041e383c61d8c3c25183a30647d2615cc2b02aa052c6db4c2b975a0534615518382aa052c6e2514f87be19da89ec02507ed420624d9080987b165c61e4c5998b2165c6294d6d9ada10a46b45117829634aa224c44921a543ee1d784b9080d43a605f80d30a1542062629356a0f319bc33689f9011a2af2822c17d202b004c7fa435986260d62807c1cd02f92e5e0e8904c92f725ec95a8b96a01b075474b500b80f201dc658477384060a543b9477198fa31dc3b88c7aa00f04ec51a4ff580520fda796c2b905dd273e022873f00e211642f349b3939e07844d94e5b9cb63cb27eed3670386068a7c4c0f703f53c6e8268141017e004c0384f01899a0ee420c4e6d8c3e386c3b7881d0cb5395e88b84070012002c4314e29878216bc2d586151bcb0ecc54c45618ac239b26e3c5bb0b5536962dc92cd0b51366e072907900d528ee51d921489cf12c42734d4d869608c49d08330872b1eb41ca4d2982360cda1e0c6c90b5616bc1e08a989a3f04b488e483d8ad620f2683c4df079a1a8c442c8850c113376983884e977b3dcc29d4b2d80a215e2592c26d0532337257cc6d316492956313861f1e29294615d9218949b070403f80ff2089290e0e0817c812b0ebc25c805d00f606d43a1873b0f8a4104399847104f6058c04a4a3d80ae4202519c48b0279278e04082d501ad265e22d80fb0bb247aa4bdc1510296347a4bcceb1067e3c024bbc06300be099a4b9c0e500d525be0fd81e1129301940308d8b0a9e39ba48ec061177a24746a6814b1a5124760a381511b19241e36386c502ee44a43fa48f78dca2442477c58d173d2366803838e919f371c72b8c3c868b21043c683449123108c7a148778806101481d4731819e033434b470f8276238a306c79506ad146e2ab9224862f236418b433b828e05145f34317862e0cec4b94317a09625ec18b86470c9625bc335897886771ba418b904b12f63b644b786511e3225e218bd04b12f625242ab86db0dde21643d688570e9221343f088f700c2017c2c688cf12ee25cc11c87310806265c28d86bf06760c4c18b855311de16c49ad8907177e00ec43b806100aa183446d803302b20764448812d1a55183607280e30729146e4bb89730e62100c47b8625119e08e482589490b1a25ec2ab86db0dde215c3a4884f101600ec48e86d100c22104289851b143a278c30680e302b2046c29f84551bdd183601d887700c2015438788db006e18344b782311b35278e01d891d10ee019402f805509b6278c38788db006e18344b783e708c11c3e01a870f21f52876030805f177d278e07380eb02b9265e4bb89730e6223dc3138625119e412c4bd89490aae1b6c377884f0da201846fb87010dfe373c6fa833b0a9621024bbd04b129225ec2ab86db0dde215438f884f1042202c032806100be37945df86e9209625ec78c897900c600ec032863d0cf23b6431f896f0bd225dc54986090d461dec01a84b31f112526825897b00ca01844a4856b1bc125264cb803b209625ec36d806100be15ac5dd900d247e362c5cf80e3068e0cbc4838d991ef207640eb8035109a224403587e1025a1c9c4a481fd0a2a1bcc2a989a9897e16da4cbd04b12f624f6030856b1b8923de030805f00c62ea4825897b0ad636942c68d9d11ee05448068d7a91ef018c03080cb017a34741a3812d120e07ec44881d91af5236e8c1806a91b304ec46748678d9e14d419b47cb932e213a049c0df01251f060d88f1a89f709dc43341e98daa44f20cbc19703d213ec52b86db0f96179a27dc4fb11ee26a227dc4fb0f82160c51e81e9032e17942dd8a430b0e28b42ab88db0b7e23642de80d7127a4e54519493d948616c436a93b31fb923de3e08583147a145436a855710c304848ae4819809e3f4c09847c183d2065c2f344fb83d2065c2f387c10d2a)) (q (ReplayFast.packedGroup 6 0x1f404080da84df185c06e808b00fa020447f88e504de18f498e8271010e22f45bb891306e6267c13a80db99d600c406d808301023b7c8878edc84e301f4040822b22d2094c15a426f8116239406e88ff0c2e031c062808300fa020433c826f0526150c115867312260e2415a898906e60c0433a89a3133e194c320827104f22be2320c989010601f46878cd9278e181c685427181b600c48fa87290eca088474e910f1d3d09be8ee88e511fe015c06380bb010601f4040807f010e22f45bb891306e61a2c4d1830f05ca38747658eed19ee3bbc6d9827104de12e41d780db0062190214ec29d04ea488c3bb4b259c4a1884708487b885e2f6a3bacd41198a06346ff4561a40a34b2099ccbf1bf2063469d407380ae020c03e8073010201fc7528e1119c63adc6cf8eb51d02080c06d8031020a10bc1d788da81270634660408b812602ec0638561011604cc335830e8267022c5bf81328ac319cc04942778d96185206fce051a5d022e049808b01ba19cc5bb409597f202545bd82951701025614b829917d5022e049808300fa01cc040807f0eea15845c2887b11ca267c489936f23ba23fc5928373179e305c5c18c4518462ec413b827504f2037c25c83af036a041404a80b9207611ac3a9808b02d12e166a68092964b020403f8c1918862f422b0c0c9018e02ec008856107fa19fc7f7807104ba1164335934f0d2d229e12b863e8eeb01f4040936f241a021a2b0c99f11ca00640128011010201fc09989130ac222f433589a326e20b9447f837304ea3b2a39bc5f50dd218fa2b0c07d01024832099c3470e6d024e06380230126412c4c488e502662664125864513461584453877512262c941b9936f11fd2c9603e8081259a097459248a7934603743378b768ac3412c4c48133133219144d180c70046092c06288e50612097c4898561259a228e06e83888ac30dcc1b7c0dd11fd04ce0628021027e412c472808300fa020403f86171146229c170825b04aa097c4598dc10e6e0dbc48988ff06e641bc77e8dbb19fe3aac74d83af02661582453d04b11461e444d1807d01020d04472807d010222f49b788ff010e244c1b982e51d963b9c12e8e8e91470314063808100fe229c12a88b311462dfe1bf82fd010d229e5bf88b3114e0dfc37d4b7f80fa020412882b501ba2dde06380c5010e0e22592c2b519f622f2459c6c7245120c614a8c7c89ef31dc3038c828127024c27b80c70046092c041808111662c946038831182218744c74b25818a008431088d7027e020c040898f02762edc5d548b39166188482589989167008406280c70046092c459813f175122ce06380230496020c60384b900fa2df403f8bc701022fec02e80c9018a01cc08281b50a9e30343828c0105860d4c2a48c0b116617142ca816b0ea602e406f80e117fa441c60448b38bb2176c6048bd501c2062c81e483197f6197c60847b98a720fe23bad36f27411cde9b7912f010d024e27b80930e6d158616082050072158239bc791209601fc4c4899f24021bec4d186530c2e244c03f920111fe0174041807d00e6020447291dd06e62e0c6228bcf1762305c25c83af020a09d413c8407117a1ee4115871300722fb2049c0930cfe267c0418081182a30dc39b865f18811cde0498083186e01fc5e6867f0e0a21c461e896c81bb020403f9114812713dc04983470dd2031c062807d0042020403f80dd0e6e0e243ba824f04a60ad409f88b30e0a20c436486cb23a522ce459820317ea153c5d348b381022eac2a78c1c81bb0ff43ba8253018a01f406e8b81238e03b482e8b8881bb037c07080dd185241745eb47758dd222ca39bc737075e12e402e80c500fa0084040807f0eea2f245bf8b250e0a18f4610824f17d2094c01c813f18262eac15f8640964b02043ba80c50042307409f854f17551dd639b84b907fa155c3748775116718fc36588a7818e0314040807f11470db41c4477580ba031c062807d00420204127838904a604fc15a877517022fac5d6829917091dd603e8775052e0a545bd4775818a008409f834f0176229c45188b30eea02240eb813703e62e9239bc3fd0aae031c06280bb010601f40408b8718362c945bb824f17e24064129803904060a641c482b5184e0d3c45388b30e6e076404481f317bd2dde0408083183601fc5e9861700e6301c31e82c1040a1c148708c60964b020c03e8b87018a03846678c5f07324172049c61709ee020c03e8073010201fc4c4899f0bda2e3c33c87050d16268c329809317a62e1c60d866318c220840dc84bf106a2c9460382c1040a218c06f80e10d4d2c96041807d0102093c1298b2523d9024e4cf8b8f0e0a21c44b6861700fa12e41d784070f721ef4399903318621d9c2358b770b2e2e34606824f04a62fd40498c2c96ef01f403f8bc716ee093c1298bc501262f2a618c083010201fc5e48c1d0b2e491a5c7c07d010218f41278253056a22f46298b8f0cbe2fe65bf8be90536304a5c7cb8f18620a6c5fc4c53810601f40408b87164a306a27bc4f70dce3164629870518b9310e1a98c4298b301fc5e8808318b1491e2d6896c98bb01fc5e8808118320064012801118864dc41a988fe98a7020460c808318a6317432f899e8dcf1b9c9234b858276228a27bd3c3209601f45c2808318a6262432486451266268c4cf93c91892) (q (ReplayFast.packedGroup 6 0x323c039896709ae035c15b82d905ba31ec4348c78985b265c22d866d1f4930a622990db20321642613c1ab035e06b4638917b18e5308e3108c8e982f06f40dc8bd118e1304e073806a92cf06dc64587f719060eac64882510d3631f412d865a836f01cc07b8c1300be12cc02e8c170012002c1d78c87184613440db862118f20b7406b81ab038e07146468c810b9221b461041b781ee017c25985490a8a31c464681c322fa259c98f8fb118e60b7463e8c81036e31e40768ed6982f305c611cc9104a2308260bc0f7182612cc60b84070c4215242a28c7918e2323416e81c309ae259a60bc07301ee304c02f84b30f7a415481987d11846307463e8c171835308e82a87d1182612cc26b8c8d0b92306c610cc7d183b097c63f4c1b81da1a842744c178b9232340e380d7056e0b6416e8c7b18f20814310823e982b09446474c138852109420e8b7319161fdc6414c0b85b213448d98481005619bc1454c01852a0bb232dc61d190613dc210917f262a196a5fecfb719092fee03c926497eb31ec8bc8c728d0703b416484292431043e0398c8e814f029c30f87670ede1e84341865f190e043c58446838d3a187c15d8682970b1a7430f882900f201dc0038c7b18e63f2c1b182d705260a32414c2bb00b6218c81281ff040a0a4c4148c7a8367187c43f8b84821f06ac08784db17f6463c63a81ad03662fd25fdc4cd00ca187c8c48c7b040a1d9c7e5903f052a1c9c63b92d10936320c8858b7317f3097463f410f991209446428b0917f2043c6404bf9837e06dc5facc8d0b4a31ca087c1ab021e31cc0da8bf1a09a31c2087c5a5191a06f40878c709067322430b82bb10fe1ce425984b7096a32146488c8d17be31d40a58c7103a220ca43fc001000e21fa5efc617038e134c032863518f2323c15d80730d2a428c06b8c8901ee2dcc2208bed17be321a5f6c07b09621ce25efcc8f01ee2dcc31a8c790c2e071c3828c81106631c45ef833f19064a6481b910a97d712c45f4cfb7190d2f7e92d83b3038e133c419919116e611342084833827e20cc0888630905b04fc63842518c3a109c15f869f0966094420387bd0ff61a22128c69f057e18742598251105a1a22128c00b000a1a7c15f80ed17be0bb4149861d084e1cac3b5806b047e2dcc63c825118ee0a541ea8c7a97bf187415f869f09661dfc3d7868897b331f415f80ed0852486463c8bd917b7093c63f4bd998fa323c30e84290d3e12cc0768c77006a01ac396872f10361f4c32e8f9509d12f4e0d5904c97a345f463941e3a0920e340d881e2979f025c0d44bcd979a31342148f3e979b10742118c62979725741354bc99b1217246c64bc79caa2f165ec814f1afd2ede0a7815302aa346a5d8cbb105320a5464e4bb1992e0a5c6ca4763996a2ec43b18d4297630e343b18d56974f39446194b8f971e35ac2478c88971f12442458c86971b039c70684e6971342b45a34b878b7a43c2273c48b09cd2e16164873897070b148c5417982f248025c0c36d03960d9a5bfcd8f1cc238fa0bec11502f92dee07d8f4a96d703e40228070964b10a420e8c5094930774809498f861209aa4bec31306e647524b1c6d108dd23ee27085d691af145497748b984ea228e172906e8f37213c7bc47778a2e0484296471b84ea020c03e808100fe02346788cb108d6058c47d46fb997234da320c58113010dbe2c0853c80e70dbc4278f7900e50dbe38d807281b7451c809407381b601cc1b7896d0c82022c3304019a3ee006403e80250042004401186fa8cc325f48fb895b0ae2031400c80bb00fa009401080110046244c0fd81e10cc21bee74381308cc301f403f81a11a9604844504641a3ee16322ccc0dd010d0dbe039836f1142036c2cc86fb23e116664508019004a004403f937106fe47c21b7c073133e01cc06d897d03b6031405d818703ea1664040807f08d6250c1b78dfd01ba23fc13a867511791666041807f1c0e0dbe0b1836e8a8711ac90f859a84f30c4c7c6407380e6032401286e7083109be1e881e881b701cc064802501b61044524841881b7036c1378279117a03743368943133e23fc13a8d3112da11ac4a585b10cd61e144b1898884f319bc13742718da640c2137c0db00e60314010899f027e09c48ff88a11a6225b413c837126de021c137854284f347fc450851911ca09e41bf88ff010e058c1ac826f0f36167a137c46b04dd150e041807f11fe0d1c0b18e2084f301fc9b788ff068e387a138c99f122623943718019004a004403f86e91a6225b428c82710e1218d413c837326e223fa13cc9a31226031c05d8083010201fc13c88bd061e0b946d98ecb1c3a3bbc7548b6b067a19842cc4279a6de23fc189867313121b4c9724271818e0314451426f8cea250a06dc07301924dfa039c0dd00e6412c47f4073811601cc82589128117037437d407384de031c011824b01ba477404580c500fe0e2c1c480db209623941898373164a09c413c80730c4204ec6e542798116019c06280bb00fa01fc118832f1312191432489a312663cb40fd81a119922282138c8e50dc2031c06280dd07160e241378023049647740458067010601fc1338dc10462262436985eb0b3225b49c08f8c81b7031c06280dd07160e2413780230496022c033899911ae0d2c1b9826701b608ac45c8275131d09be373826e81b7) (ReplayFast.packedGroup 6 0x1c5c63c805b0356152464582c518ea03ac2a78c8d03a607346408c73058e0cfc03b873d20aa1dac0a58b7309ee1e9e20d8459191e430464144f78e2e31e405f91b70f4d0b160e3931a8447088c63e82c5183a2dca111cc8f058a2dcc0768c750e2e31e40d582bb01d2088c20d845b08a2322c64286211cae12fc64681d10a9231c2111c0bf0e2e31e415d8c8f058a2dcc068873f00e246dc27b8015002e00bc63b820110da08fc3b4876504460a4c14a828b18f521b630b86211f3a32123d3cfa118ed0b1664787a701c631d40e18c71038e32342a78c8501ca31f406980bf058a0b2c648844f0bbe1abc28747a792ce1c5c63c81ab0f4e3214310842f1cae0b1c6308c808f4f1c5c63c8967035621b4643807b17e20b1464887f7190232c463887a700520502658c2c7067e1eec30b91be97e3113c16541b3859206ca500c2170521259e3c08c8d097e321425d8c8710db2fc4165478183a2071c3c0477f9e02321a38bc1ab0e2e31d407681c30382071c0e28b73232231cc6468c81058a01dc6488c7f04a6093c6478c7d18ee039415e803510da130e22084c28e2f259c0d5814b058a0b2c0718c71192231fc0e781c903a2093c1298c8118e632346478c7718fa0af403b80350e2e1dfc436cc8910da321421784bf147921b631a844f23251dfe02b8441096a21b238bc14b18e231fc1278c77006a0724639807704a631f40e78c81057a323c0e88c8d058a324407181ab01a602fc2e385cd19121dfc8dc884b18f61a647b68f7d0a1e185c642841b097e1c5a3bfc05703561e0c3bf872b2396442c0358c871906106c24d8a00993b03a40728c9798ea03b45b94c61839e074c98d8c70986f444c6424bd18882039c261c4b514790bbe64582cb16e606ac06980d101da31d40a68c7118fe072412b825f04ba31cc63c8c7d18ee01dc02d82c7040203a461b88630efe185c42586990d2d05560e18c7518fe05545b981c918e601dc0e88c8d0356130c647825704be097463c8c7d18ee187c99b42cb991646440aa81c318e90b1616582c5191d0b2e2618c27191a07448c842c58356034c05f82c518f20b2430f82cb18e246440a58c750382071c0e28c73191a320403b833f04861eec3b780e70f4232242a786890bbe321434c8eae85970b240d581c318ea038c5e881b2858b015c03381ab05960b143fb8c71190207240e18c7318ea01dc071880518fe1dfc1774c27898212dc25e8c851912321c5f8c44f1f6d2f4620d842f087611046428c8321a63222165c2cb038a31d40a58967808a2dca165c04516e60b2c03b8c73038221a60a58c7485972dcc64082cb0356052c63f8c7504a6093c0e38c7d191e31dc64680e50d3a00d42618d23147a1fec217843b08821a246428c831912185c7cf483198fa20761298c7e85df094c63e838d0d3a0bba3fbc1c50fed0b1606980bf01962dcc16282cb18f6320447687f7839e1e0662e8c748cb7322c8898c82814f019403980d723120b6c1688c7b18f231f403c820517a203940538ed68cb30b2425786888c9b135420c442199060eac32d41b784aa305463e40ed8086011612b8c7e8087323c07b8c790086011464587f701da32142298c271f8246dc63d8017005e31dc27b82050cb103b60228c8b10d232343fb8c83008631e4647807301ee017c3108421075612fc20387bd20aa40cc3e8876718f60b640db8c7103863e6c32684d11912321c60e8c7d01da1a8427341b7808a322c434931a808b323c3c08c8500860114644807301ee017c0db80d10a922fc23c0c0451912114440e41b78996428c7cd8830808b01140218c8f00e603dc02f81b7190a13546138c7b0f02035c7cd81c7106331c42a38c8c8f03010c63c8c8f05a631f407686a117f208141608c8318ee13dc01e829518021e04111481d98f2010c6138c7b040a323c02280f7236e01c463b84f7002e00bc32ccd750c2e1d9c3b4876518fe088c12f88308087010c022c7f71916011464780f700e21cfc2268c89036e3212021cc8f18f232446418c970086322c21b8bf918c1010e6488c971906323c63c861f008631dc27b8c611c36106c219876f191220742ef86590dd61642021cc8f01ee010c8db8fb308a632244b38c84992f323c34e8c2098c331dc27b8e6c98bf106c21d84130762320a613c4d501ee017c04082d901ae3e6c0e38c71191a151c64584531f82005c3d34bd180e6188430f8c8521663242319c2d518f601e41678c7d05ba324402c82b701da12dc34f920885db1e8434441ad8d3e421202ec0790c6a321402e8c8f01b2030c05f80c1017606b45b980fb01ee30f46448c7518fa12cc35082b9052a309c81241ad8406087431a8c85191e185c06c80c3006a10bc035910f0e4e1ca43968c87035a1d943c38c7d05720a5411182ed09ee1a841d98c89093612020d6c101191206b425984b7190a18d464841ad81fa31d406c80bf00f206b41628c910c5a18cc5e88c5d829631c25e8c13f022248720d6c0570296201463881ad17a1316681b806a98a7052c4164c458a9e20b2621cc7f049e31da620cbf918ed30f602f80f901ad30de0d882bd100930c605580b5096612c425a84b7190a321c6468c9101063c0498f8bdf18f930b615d82c118fa425463d4c29876e4602434c05f01ee1fdc0e385db19063e246148c2d190a32241d584b3083a)))) (q (q (ReplayFast.packedGroup 6 0x323402c87410f3e1cec3a787c106f6059c63a838b030e40a239cc2ed190a0b2c6388077036a040c00685491916153c64680590e821e7c39d874f21ca0d4c85c81870f820e2c8148c74860705841768c85059631c400d802100861ce416e83030eff12bc2598751815a035a181c2cb05da058439c82dd0606185c1658c71036a01dc1768c85001a31fc12b907f16e51ce6979931d0c721b2408c471790fe1ce232dc2d105ae31f463d8c9d17f501160228c788c5b32048c48c7a88a30b2c638801b0042010c85281011902424419f8c7885db0b2c638813b059631c402c800d00520bb425784d3099a131c26a8c8d190e322464881bd00f603ac3a187d30a8e322c22884150836112c6418c8f0d36139a228c2ed09a632341658c71095e06f42638c8901d600342668c8700f601643a087fb09aa324430b8c8f0d361a22176c02905da10420aac0ed02a90bbe4b9800304790bb61658c710052010c38b8c8105de02d40d781b518ea31cc0768115022e2dcc3168c7908320bb4318918f014f029c64842ed88a231f400680290832185c318824319221dbc34f82ec8c5b0b6c31642ef8e2e320420d82cb18e20034014801b00420bbc20c8b730c2e46440a59113089e31d46418c89191e471401b80eb1862196a38bc41b059631c40068029003606ec20c861705de2dcc8c8814b2226113c63a8c831912323c618803701d6114432dc5b718fa31e43508635147a1acc46f45b790fe1eea177c0ed08a60bbc63a4451859631c402c800d0052196c16782d1059a31e46408c7b037601e42db873d01d63224208844f08a246445b9465b859631c400d802100860ea232cc441191d18b6010801b0086035c1658c71005206f40d781b5191a31d4639910d022a18b231bc81d18f118b611184188b6f1dac863824489ef1d443b58205075f0cfc11e40a7814e323a1d6cc870c2e3c02181c01b0042010c06c80eb01ae132c64442f58c3e323a165c04320990a961b48290844718bc31b86ce81670d3c14840ad9912463c07d805d98ea052c5b9400d801a017464882bf1061017600682b7004e092c349800d056e006c01080270086035c056829118f60ae463e80b300ba310a059c30b0d2d02b601082b7003600340148013004e4db405680b1849618b495140ad8052008400d801326da003415b80270226045c638824b0c6a32141b480a98a9e1c14646400d856e00a4009801b0042009c0218c7905920b1c15d82c11922320463e8c7b0446322400691c5187a31d45b980ad26da0d8c14590f505ea31dc3828697006a323438085cd0152044c62e40a98c2e02dc05486cf0c6232146478429221e383c6438489194102b663c82bb18fa010c01082b7001a0b1c640801b01ae0b0463d80271fae0c0c1c4400d98f20b2464884d1190e135464283af09ae323400d822319120b0463d82bb18fa0b1c64080b7016602c405682b70206009c1458291054a0d3c1b18c7718e608042cb8d330ea21d5400687fd006a16dc5b985cd0595088e1648c910086132c61641cf8c3e0b2411f876f0f421962011c027008620b430b8023048e31e2011c1cf00460074021822300f201ec63d8c87059a13341d4cc3d01ae2dcc162c0fd10d1088e16484b701d607fc43141cf804600740de81af0376323463a8c8109a647120e4c6170c6a20ec642413d857603b463a80e909aa06bc02d84530392185c209916121b60ea41d88c87191a320c8e591a50f6204f464741c9857603a4100823f0ed240cc3d981c9191a12d4691807b17d1072626a8fb724b610446438c83075228cc64740b985a64192021c1cf16e6010c20d80b9039232120e7c0430446322405c8c8501a610fc21a865a8087088c6448043096a32340e7878116e5073e1118c89008612c464380b9190a073c64581d188a63eda0e7c2231912010c25a8c8d03a231c40e38155829a31d2021c1551902073c0e98c71191a010c2a38c8a8087010c5b980b9190a114c0e4c0d3017e0eb20aac223191203ac162804316e602e464280d3017e0724638815508a60eb6208801700e105560aa8c8a83931c5c63c8223191203ac0e481ab058e42a2177c14d1915072605c8c8501a601ec03b8c8718e60ee40e481cd18e232342a3841108a6322a021c04318ea0bbc03b8c7303923172177c223191203ac162871718f206ac27b87388087088c64480eb058a1c5c63c81ab008607040e28b7318e6320403b82c70e7103ae07380eb192d0b2e0768c74858b185c05c8c85044632241628b7301da31d4165844d08a6323c6418c8b0b9e0bbc05c8c851e02088c644871718f2016c0d580d1190e2e3c1d684e50fa21f343da880514660b0415d8c7718f631f410682a505150b2e05c8c8501a6105a162c617017232140d580d30efe0b2c20991610762321c641807b05891dfe38b8c7909ef0b1c3fb8c808597185c16580b9190a06ac2258c83006e28f4177c07b0efd0b1601b8a3c8173088c64482c518e2070c63a80eb09660724639807703561c5c63c805b039e320416388050f9a074464685cd05de2dcc21484e5091202e43fc80d30b6e16542cb8c87147a351401b8c8285df0b146388f1b0446322425982c518e20724639807703561c5c63c805b038631d407581cf19020b1c39e905503a232343d3854519150556177815519210b161118c890966) (ReplayFast.packedGroup 6 0x10c4218c8908821a6c0758c130e5a1cbc40d87d30cba13a437585c70b92164464540fb81f618da0aac04516e600d40068043221e321c2678c45191903ee0108c91008a2dcc02182c9015e424c63d82cd0ece40fc39380fb190a130407640fb808a2dcc62f804516e601ac01b82cb190646441d8844b082502be1648073008a2dcc02180d5095e02bc0768c851086134c2668c89191a321c34d844117da073c0dc81bf040a31cc6408c7b06c646f41008c7681db10bc38840af808a0b32010c073008a2dcc021802105a6322406b80eb095e135426884d7190a321c646908900f61ef482a9033221e00d463b824d18f247243b38c8118f646f41b1835f21e9016e01683b10772320c643843309cd01166108bf9191e0554648807300be016c64480fb008602bc26380d718ee0114647869d056e32740768c750c3e080411f8fcb0ed60a543c18c7b10960b5c6404155991e01cc02f805b191203ec02180af098e035c64e82e101da31d400682dd05b20b7c63c8c7b19020e345fc8c770ee21dcc27d813d867e20b2057c05b191203ec647807301da31d402f8043190a02bc09e8c910996035c16e82d905be31e463d8c810ece1dac3c191b9188104f6642805b1912323c34e8bf90e7e1082057c0fb191e01cc02f80430c42187463c8c9105ba419202dc045001a010c41682bb193a323c0768c75035e016c64284b3084e490a02dc37b01da31d40d782bb00b6323c3508c9d015e0554645845317d61d043c3884b190231fc5c2825d192204f463b40af8576323c03d80af000e321c1dc84cd03a2322c21e8c1b0fa21dac863823e83a301ec0e88c8686f703b463a80430b8e1734646837b00f601dc6438c73099e16942e2437b81da31d40d78bf901da31d42e78c8b0b9a32342e38c9d191e31dc100837b190a496c26984530822162c1bec3bb0a7d0dee25986211dad0c0e259841d217d05ae64884d702d63232108cc7d0d42327426a84cd1922321c125820b042231dc8c68c7a835b110402b807b057e12bc0d68a3d234a00bc1d88fbc841320742698c7d08320ec464180370772321c1048c8b087e2e343508c8e8413496c32c8c831e0200dc6438c8f103a31f43508b8c801740fc3db8209001645fa176c4db193a20ca166cb73048b0b2c0718c75193a31f40758c89008631fc1ce905d232107e60c28c72836f010c03189e318f61c9c3d7807301ae424416e8c7d19221a7425e8b82817306ec5e98c7081672dcc22780b1801a010c02cc13f2321008608080b8801b00a41768c85016631cc00684af097e12e427b8c8c801b02c463c8303191a0bb464282cb18e2010c2a48c8b001a03ac64e83a9191231f406a85d908a20b4c16685c5192231ec31382451abe11d2006c2ed190a0b2c6388549191602c463c8303191a02cc639801b004200340d781bb18ea320407685db0e0a2dcc6488059214632243418c7d23820e6c6aa40598bb6030406a8fab070205d40fc400d86fa02c463c81b719020bb46428c23016231e40598c73059631c402c800d004e2fec4318c7b04020d8c88c917918ee46f4149838b204e31f20dbc2ed190a0b2c63880b118f20cfc0db873919220dec611800d01621eec63c4739816231e41768c85001a189c3dd837d860632340598c73005201ec64384cf06f906de1818c8d016631cc01480d5036e01ec27bcc8706fb169424341b7816231e41658c7100b2003439e876b036e324416c909718f506de1768c85001a189c12140b181620b5463d8079001a0b3c63e8c9d059631c402c82db190206ec3a0879f036e31d41c681bb02760df223ac0b318e60bb464285950b4a11d464341b781620b5463d8079001a0b3c63e8c9d059631c402c82db190206ec3a187c505ba324406a8303191a02cc63982ed190a152464585db0cb63eac643859508e902c60598c73022e045401380b109ee06dc5b982ed190a20745ec40b1816232420dbc2ed036e321232dc4cf272913de1818c8d059631c400d80210086322426487508753006c010804301b203ac06b84c919110dee0598c730052009c03c807b18f6321c268829102f6121a059c0b306f632441658c710036008402182d307520dec64882cb18e20bb464284d726350c0e1768c8502d70b2c2a78c7081670bb464282cb18e20dec64880b3060631e419f80a9190102ce63e80b319020dec64882cb18e20bb40b3c0a9190902ce0b58c9d004e13dc39c8167016631ea27bc2ed190a0b2c638801b0042010c3bf416b993a0dec648830318f20b2c63881b505da321400681030052035416f82d9190231ec19f835309ee1ce40b584b90b2a121c643437b860631e41658c71036a0bb4642800d0c4e13041bd874f18fa32743c0833f0cb632023a7c37b01aa0bb4642830318f20b2c63881b50206010c16682d118f632041a9833f0a9e15244248781191a322c3b480eb0e9e3224731816a86f70dec1658c7102761e061768c8509820b2c63881b5001a01dc1818c790c4e1eea1bdc2ed190a0b2c638801b0042010c06c80eb01ae3224264931a8607009c181837b193a31f439dc2cf04950dee181837b059631c40da807705da3214006873b192231fc12b8c8f16e6187483f473b8606009c8e8437b85da321401384c123a23242181c303191d059e1768c85059631c403b81b5020600342a48c8b0a9e)) (q (ReplayFast.packedGroup 6 0x341258617005a15e41d88c87190a21746474007859631c464081bb008a2dcc02b800b01b200044028727001a010c6298c7500b6463a000cc81059631c400580bd001a01e403d800718f6321c0008c77041a2cb464180090e4e40fc1d78bdb18f10026005804516e6003402180b3231e0082000c2e1008a0874132800b014e31d48c7804516e601e463d8009000203647b68617191e1a84220806b0e4e1edc3d781c90d123242053c04516e60b2c62e405b808a2dcc00580d90cb201aa02cc2cb18e202b4005c0a9190a002c02c84d3182e323202cc0a9190a01145b9800b059631c40dd8c81016a010c0da8c7300fe01940de8c8d1f62029a005c059191202d40548c850016016c63c82bb008a2dcc64e80b1190600dc21a8a3d10fe01ec1d640b1817231ec04080b501523214032800b00b631e415d804516e6327402b8043076202c439e807b190e133406b82d9192203bc30b887f08363eda077c05b18f20bd414f40b18152321405884110162016464480b501523214005805b18f2327426a84cd1922321c34f807b082a185c0878829190102e602c8c89016a02a4642800b00b631e415d804516e6327402b807917f6473c39e86170ff61cac0598c83076202c48b08d75190e324432f869f0d0d02c60228b7300b2322439580b3190602a4642844b016102ce01b84351825016605a80a9190a0194005805b18f20aec0228b73193a015c02184c700b2323c03980d705b231ec03c80b30e7a2fec395861722163e7c64140b380b202a46428065098e010c647807301ae0b7c05c8c8080b302cc0548c85026e01646438c9101523214263804300ca02cc09e80ef231231ec32f805b18f2081405a800b057600343b387690ede41043e187a104fe1a141a786990a161224239859502ca07e209ec059190e01ec0548c85098e02d4032800b00b631e415d8c9d008604f45fd810f0c5904f60548c85016604de30b9192821f02d4005805b18f20aec64e800d008604f43dd40ef990206fc0d88c8d18ea436c3c88fa6816702a46428045016501660548c851e02016c021804516e60034077928100b103be0548bfc816b01145b982cb23220b2c63884af01523214032804516e6010c6138c91016a323425a84bb1912321c227904722c2052c34690b118e902d66138c91059631c405a80a9190a002c64e804524b6320c0778c89089e01745ef91be81df01145b980b501523214005805b18f212c421a8c8705da3c02054c00d008603bc05a813f015103ee0068043026e20b2077c04516e6002c64e805b18f20aec61180ed191d03ae0068043027220b2054c00b00b631e415d804516e6327463880eb0c2e323c076885d097e321c646805d015232242ee85490cb6322c0d390ae81d731c4005805b18f20aec64e80eb1922189c260829f02761eea075cc7101523224005805b18f20aec0228b730086323c2658621053e217442d8c87191a01742ee80eb18f61d9c81f872722164644641845509361422075d3052366007c3368a988153002c02d8c79057601145b98c9d085212cc611871080b7002c170804516e602a416e8c9101f6322402d8bd91909016e02d80a905ba324400580fb19120b6c64082d518f60adc64e804516e6323c22080eb049231dc8b080ee80b702a416e8c91001603ec644869f096e0b5463d807905b6320415b80c700c632740228b73001a010c20d80eb18ee082c60a8c85191e016c64682090c2e04fc63881bb0c65016e0228b7300ae00340df84c3100a00bc3e6805a81d701e402b8035052a080c03587270e5a418c3c3827d04f603ac17583750cfa201207dc0a905aa31ec16e8c91001632740228b73191e1a745ed8c7720b603ac32f8783190e1cac840910b190503be105800b008a2dcc05482d518f60b7464880d5018e018c0068c870cbe06dc8858c8300a200b41d88c85085e18741248ae88153018c02180a91912411c64380fb01de321207dc0a91912018c02184c701f503be0548c8900c6010c0778c8d099203ee08780d681df02a46448063191e002c0228b73008601cc06b84cb1922187415f8c1710b902a6031800b05c2010c647807301ae02a41088c8504a205aa054c04516e6323c0058c9d001a010c0778c850c6a134c2668c91191a321c123813f015206b2077c617095e01145b9844100161a8464e804304a2324426b84d1191a321c84487bd20aa1e1c3e88c1b10a6171c63a81fb071603bc1788c7b05260f52075c2b9180102a60de8c708017002c63e40238852304a005c00b191d00866298c74801718dc00580730086187c3108c91190a0b4c853400b808a2dcc010806100c60194638824518f23214217802311aa0cfc6408c7f04b231dc01a806b0e4e002c0548c90815f090401a8c5880470084011806500c618f46428061015231c2011c04516e6018c63c8065190a0184122800d00863204163919101da12cc6298c7f191231d41ce905c804300846488073008a2dcc02180fb004631e431e82c9015e424c06b8c7b059a0b4403c876719021dac07582cb18e246440dd833f184e16da075c04516e610ec2218c831916496c61391c91919008e07d8021192201cc0228b73008642440118c85049a31dc1228154804712bc1678073001a010c42184d3081e10346448c8d01d600bc0118fbc81d701145b982cf00e6) (q (ReplayFast.packedGroup 6 0x1dce2f287718186034c0f9476b8c9217ac3f247658b623e423abc9ad06e626aa357c6af13711d561e785c88ea7058c3a1475182c61a7a3a7c51702c6010c8ae85cb01b51d0e1b987930d3d1d062b791f88023004489e473d9cbe178a39cc1c503fd1cd6263901e8e633d1c15a472d80ca119495d472b80123c8a388cd4703e6178a377c9d70ca62772360c11917711abe0f089d48d3f0dcc1ac469d9a9e0cec6c7468d8d1a391c34e8e788d1b1a8434d8e4c8d13072c0ff46879ab6393c0a28dba8d0b405429f46839eda0ad201cc20100720eba2a8c551154607644e8467d968649f44ee465f935e07844df465d994216a232dc6c70d9a280208ac1150305008e07f8022835b08c40d643af858e0eba32cc4271649195623d93c08c9f071c876420f8c02083a044c601011118de25c8bc28417017c105400b8202002a319c03123e918b69278730837f067c0df461f88b62dea0e4c199039101d603a900a894f03d425345dd8abe22222e4c6d5247516de18f8a908b4b05245f145978b864c4a1bec3b106f9128e5e5826881e303c4888442d81e2313a20fc04b0766128c1fb40eb81d62f342168425083e312a075c0eb0b2e10e42188c548b2f3cd421f8c4881d703ac79b45678b0617821d6c5eb0c8e15741d64563929609343c8455183b607844da450987a215bc65d44fb8c8e2ba227bccdd0ddd139e17186810d49135e1b9847489ab04846a544d18aca405a266c13b1bd9130e18381eb074d130636c9236897b170487843ad875a485225dc503096f119c86584648427084c13244b18242358223ac3131fed11ce2c1853c820f041c089853c88e345cc45b445382c63e3a228d19b0de1112e8b1908106b5108628a84138daa2182207c1210fb23f92011c4cb00450eee98387a4877315540ae874b0fd10eb695586088753048449d439d87a214540908898873319242008f3a81d703ac7a643939a8e142c2f0422185da3db41b3403984020a6c01c87690eca08821c5c6d30daa2b0a1bdc58d09fe163a1bac5650abe15a45604363809e1ee213dc27b1762326a1a9c0fd03f50bd60bb933e85e304ec6e642ef9c6636740a58bfe85db0b6c12542eb82c607641b990130eae0d6216ac13b16ad0b3e23587ed0cc50b360b1835884ff09fc38542cb8dba0b163688fc685870c4c42042bf8ac6488215ed3bd15920f3457d42b9860e0e9a15bc14b029a2e2a151c5eb0dbe1b0214ec6e90b7a1a4c38342998dbe1f8440a855084ff0e841cf931f0e1109f635e8dd284f702145d88d93053636aa13bc3bd0821094600a80270261093616d90e6848b03048754241825204945dc423f809e437a074ccdb19f232dc6868ccd01d233ba11ec0f1014508468d08ff8841703dc47642098dd21c2a0ffd0c30e1507e616182c71c6103a6074838d06a61dca0e8c10902fd073e02392ea839304240e0817e837f03c404fc047013d06ee1b98f6f0f460e4a004c00921ee06dc32a864f168906de87b81b7169906e626f909a836f180487b82a2836300ac14741af874a18520d6c277204105ae30a86cb066d059e1f7853e82cb07647ff41558d7245720a9c2ff04c904f6132821d152504de5088a0909c227f2087c5b31ed503ee07d829705323a442488e9481f703ec14d8ecd09223b3a07dce8509223a22010c02119fa338414a8cf481df35740778d2102a62eba077c14f02922e62075cbcd086a315a05ccb55253d02d6235913f0f0902ce1608bfa816304047d240ada3062f1a054c3e10a81029e983879a8137157496b40918d8e1b14096853f066e0f142b340798a7a115429f404d825e01340034069846604bc19b405d83b20b947228e4d0cbe3902001c09b1ace000a02dc6750f8d016607a809c808b07047418d2702124d2a021c6d523c100be33d85ef0539008e16f91c2800b12d4070848d0b2e05a43aa87530f8a1cd42388005012100860108ed305323a62010c29b052e3a32006c1cb2281002e16986af061d00267ea91b521322bca001c07d01364312000c2cb18e201145b988690002002c07e8c7d057a320415f8c91059631c40b38001057231ec15f8c9105763df463c4001801602f400080031862463a001c2cb18e2011402e4001800631e400082cb18e2002c060804516e6010c0a58c7f18ea093c1cc8389000f0c7c19b4003859631c40018c7704020024393903f047a31fc000800b01b201145b98057029603ec63a88050732001a004c00318ee01145b98035059631c400580c32322052c63a918f0166008c61b8c8280070b2c638800b017a01145b9800d029631d48c780090e4e02cc64180030ed6008403c807b18f64e0c6434021808a2dcc00580d900ae03ac39e400380160b2c638804516e6052c63a918f00121c9c0598c8300a243240228b730166320c00580bd017600340ff8003005a008c1d88c84801300040228b73059631c463f814b18ea0e6400580d900ae40fc003880501f606d411e909718e607fc63d82ab2231001e03c807717e900061658c71001601145b98001058a31f2000c00b01b201145b98057059631c464081bb00021cf43b588050e4e030c0048c83000e31e419f87bb05de016430b80690046432c6424007859631c464081bb008a2dcc02b800b01b2000440287270012320c003802f006a31dc105800b018202f405d804516e6) (ReplayFast.packedGroup 6 0x192c031805f04ca224449348d780ca017c23183c508ca253441384f511ad2246170889085f71b6417d48ed9c7639bc3108e7c91af15dc06580bd00c2017c18b81fb247e4a5a3e5c03b00ca017c494898508c60f141f389570aee1f2c7fc48cf86e63a4c7b748c1825a1502448c6d90cf6114243ac64b12fd216e328864513291e9e36486c500ca018c31f433f80c6018471d833f1b151c8636d82c48c27019402f89008c03180c8a143638462099a19ec651235d0aae06682ab22590bbe032805f003e003c232846309ea184c1fd42a7854e0c3a0d9c9791b89038e19e867f045a0d8c30087a70e42231c030805f015a155c7ba88550e3e224472984bf0b6221d4030806300be0bbc056841b0b1a17942a784db09fe2ebc6bf89571b92038c0eb885b03661a9a448c06100be02b42ab8f75109a1f8436e88cf0b1a16ec09d89450a32154a436c31f18491e9e33f836312b21c8630090d902361c3e8028fe48c0319fc1b1860112b21c8408d870f0abe07540ac93b50e891806390811b03aa18042b586dd1ff2215c3a4813b02b11806390811b06c619fc36d88c70f3e18047fc4721819602f40fd806100be03bc69383330bb61b1c0ff4363867a032c05e806100be0d8c0fd81f30b0204b40774363867a19fc116806100be02b486c8581025a0c5c0f08d7f0e1e018418b81e11afe017c05685571ca6018c17787210db63fe442b88031102153c80b433d8cfe08b4031806100be00ec95e833d078a0d8c35a854d110e07641778d7f178a230c390c33f232d1ad6030805f0b1e02b2300c72111ad0d8e19e83c50cfe4af411680cb017a07cc1b1854d825a0fb629f86cd06650d8e0ea803b251215dc1b188c2872b0874834891e86c700ec7ba9197109e0dcc3eb88e71a4e046c46b433d8076018402f833d123e0d8c056867f257a00ec461822d019602f4030805f03aa07cc077812d00c21b7403192890aee0fb47fc8dc51d62216419f839487db018c02f82e1046209821b1c67f0b1e0d8c06580bd03f6176c82e81f303aa00ec19e891f118619fc95e822d019e018c030801f027636f48048dc30a720fb497c88e70f4e245464f9241091a11fc6e0436380c2017c86c8363251214e45d34363a1b2046c33f92bd0076230c36e85570d690cf601d88c30cfe4af4116806100be007c300833d0a9a155c1b1900d0076349c95f88e68f4f03340658d270711153601d88c3027619fc49e92bc867b19fc95e803b11861b740318ead00c236f419f8efb0f4e155c7fc884d067a019478286d10a9e1534786871505ce1c1438185e90c86248a3d3c0611b7a019478285491e151cb68d38e65122d08b695d872d045a19fc488422d8f4e243c448890b0c961cb406680bd00ca018c02f886d04d20874170830f045a24248b8880f1016215441a92a90d52155c8f148918f4e243c39680cd017a0194031805f0c7a19e413482e1061e19cc484867f1222230432886dd08a11e9e3d38f19121521b639689768f4f2244396886d00ca018c3d3486d927621b2444c37111112246460886d0e5a018c02f88910c8e099c118890891231cb4032806111221c140c648918e5a22260318061266521b6488872d11ee1be2396c72d062e21b495d8889121e3c6448580cb017a0194030805f0696118c48881fb11820f142be923f2462213c17387d712124a5c1f389028e5b21b495d8889121e017c27f872c90db22244878f191216224495d806500be23b448485eb10da3e14230486d91da2424444890f0db621b4031805f1f0e0874358826491db2224335890e90db222448792bb1e32242c436831711da16144b3486d9112243c78c890b10da259e488893b8c8e19ac48448ed9122171c375858c91d719ec35148df80ca01847b18f570a9237d2444c88911230d2c48848899112242c374889100ca018c02f863d11d618fc33c89090bd21b6c7c3901d08a1224603280630ca223ac48448898db2192c162487f8bd61914304486da57613fc02f85870e5921a602793a890c31b4c94e485d95be194c5a14853a63209fa32cc65918ce22447a8484b95c647544f8484985ae196a421c469078519667e6865918b51ed608b93908ac319ec3da86a2831b3c9478a854f1b91062e0e98946826704cc2b04189831206340c58d48831300040c48cd090772d245a592c316a520ce03f928e826704cc0c78189195920c6235932e905b1b4c36a8b26905316042a0481d9ee614fa40dc40b2639173e6c78dcf071a36e22e5c5cb0b9e396c1c68d8c8b9b146454b45cb8b6217342e58bc88b9b17346f645cf9b6a35f42e78db68b9b17346c548158d9e2016292852300591b0652c8aad06e629f235ec6c90d8109f635e827d194a12446f347fd81fa0e6c18747fb9cfe39c43138e3e8ff3179c0e385e08fef14dc7d745438bde19ec2a147ed89fe1172011c70b0bc6008c2f047e98b224cea3e6ca8d1386077456e47c5a3be31b23e0d06103511ef60bd87bb8a4a04623dcc08124c10d8603b902c82fb072c1b0817c8f6b122c33147b186fe0d9a3d7c05f00824dd23d3cf2714aa3aca3d1c56b22891e860468caa8f3f157c2b58a40852f3b9468b82971ded1e6e080850e8f2715ac2b28ade888b0e7c22283a68f0f0d1c96747838d9a147c2908b1b22911e061e892e924791dfe36386cb0c750b3e28c8163059d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41746f7423b90fa0194031806100be01540a8814503be075c5da8ba9047208ec43b433f8696038a19ec34b13290c06071834b12b202bc28a855722bd0aae071830105560d2c44f42ab8602039444a82ab019602f40f9806500c601847bc884d067e0cf47c98880867f0c047bc884f0fae0aac7f2888a867b08b40eb81df1116145436f86d510de0194031806100be0154091811f02a205145da8ba9110210142018207047640ea180c2ab019602f40f9822d01ca0194031806103b20bec4a78f830276231a17dc6d5081d0aae06580bd03e6052407280af0aae00ec116806500c6018402f85850b020c5c15588d5132a1b7409d81e11af62e946c292b112c616d452842ab815e05242c083170b0a032c05e81f300ca018c03082ab11c649447c942ab815e08062ab84c082930394057855701c600ec116806300be248c1a588c3125e1b840a4888703b2465c958837106e60b844739103055609920a4c0e300760d2c49780e5124602bc10082fb0602052436486cd0cd60e544334301807624bc336866b123e1cb417342fb815e00ec072892301c600ec461834b125e155c7ba8929109e202c2c782fb123e08c444842fb825a45c4173821d078a0bc68a482ef8d9a14fa100c0e300760d2c497855711863dd4427880b0d8e0804494858f229208741189171123d080636281498b1e04b4929853e827b02840d040e581c6039409e834b257904f607180e5027a0d2c4ce413d81c60d2c072813d00c6019439b8986827b038c98387a5027a0d2c18b806301ca08b402f81e1072e0b8478c826504564da209ed30701ca02bc2ab85870b0225643d38515027a104c44f413d92b2018c03288b3019a017c00e813d051608ac1548264827b14543f180cb11c61b8c09d85530dd216c40ff836d01121fd40b0867512d620c44a040ed84564522072c0af0aae00ec032806300be488442a871f0c7a19e40728f190dd224a476c863f123e17a4950865105c204f2072c06300ca02bc78c86e91db218fc2f480e506e2155c116922110b21eb406680cb00c6017c1c488d9045a08ac076898526ca22c2076c22b043a08b454980890ca2226c46e81d9232d03963748ed91e32155c0728581062e4e6411681e112c503962ab9221109a1f8442787d70db61bac032805f0b1a1c2c2d885d90b7611841e280e5129a254c19e895681cb145463285530276232a057c2fb029200ec032806300c2017c180863d0cf21ba476c820101da11944948927123e15ac36d865113c237cc7648c6b08a204ec07280ae81db0804032806306020bec374863f0bd21b2476c863d0cf203b417782f109b600ec032805f1ef2213c42a87d710421c7c3518651123e260c46b84630cc60f84225893708d6257a178c03b019602f400f800f003a24a44cd82f11ef215ac4a4884f03f607cc41084f5245a198c49f846b12d10bbe076820100ca0184031830102920bec374863f0bd218f433c803b00be0bbc494899b08c63de42b59081109e37c47638f531eba208409d90fb0cca414c84b42ef860205243748ed900ca018c31f820101da136c2f4863d0cf200ec02f88df1ef215ac328884f10aa31a47638f531306208438f866305de1a9a178c1d5045a07842f1831681db136c100806500c60c0417d86e91db218f433c803b017a017c3278705067e0bc41bc892908c60f1484080ec85e31b6c178899a867f3b641bb856b1cfa3974328833f11a50dde03088dd0ad6485a076c06500c20c040a482fb0dd2080436d822d00be0de43e588dd235e077c2b5813b240e37346f48bbb1bc20ddc25c80ec86f3019403186db1db218f433c82f1845a01842b58ff910aa1c7c35186a70ca20e3417888d284030194030806306020524374863f0d923b641fe863d01c600ec11680bd00be24bc43e899d08c611941e29081077615141f1864f0e0a2e7c90388e3065e04ec6cc8dcd1bd237846c5820106f20ddc25c81df10c50f8e06580bd00c2017c6f883e31cf631a22a2c22d019602f42d883e312de0c5a1f1c3fd130e1b4c116870b06e21cf21ddc4db00ca01842b2831709ea25041dd85a912d602d423585450a8e37721ddc5b10b7602d44b5430185f605241fe89950ad6017c1fe8301132a08b403083bb03aa07645cf923f112a178c2dd86db12c21bcc096894e87770ff401d892300be01944ca8463078a08b44c88f790db621643d68bef116a19cc4bf8651267a262a180c99500be019401d892308ca118c4c8822d019e032c05e831703f614340f0857d07c639f442d897e85f7052401d822d00ca017c78c83fd12462654232861309b60c5c0f0857d0bae449440042ef897229420a4c3fd05de0bec01d822d019a02f4030805f125e261c180814903c20c5c309830f26d230aa180c05f00ca00ec497846509b6118c1e285eb0c2e018c180822b04c90c0617083011342216c44286a88293261c2f5805f045a018c0a4826505c20eec1cb4149930e22ec02f806501c600ec497846509b6118c1e2822d019602f410e832f0c1e204440988030f5a2fbc4d08613062e07ec2eb806100be2edc5d2814917290bbe47b88ed00be018c05e80cd00ca119423183e3019e1434339830f04ca0f9c17748ed91ee019402f846307ce0bec07186130696032c05e81fb062e08b4032806312b207842b888ec91ef0bec1fe92bc9123) (ReplayFast.packedGroup 6 0x21d40adc6470ca226420a5c005061208c44c24149800a018c02f834704d104e61a38004826b0bbc19b4123825a0bc208fc12d011e4522072d36b0309038e0478336816f16c47b440b3863e1ec2057c55f2429023e366853c80ab04b429f4035812a337c0a7827a800b023c0578149006a160409d88c7047202bc2ab9221109e1f5c0478005028a3f92002c0af029200d42c0808f0276231c0478135027608e436d80af0aae0394910884f0fae213400286d100aa14547f2814702463b6c0718207075e1da405b88730e26100c059834f019a019402f801d06a20a4460c40b7875e1da418e806500c2017c42086230c32189405b40e3815e08b42ab9157047102de8ef8298816717c4420407b8d2e1c1a01ac0b3045a0c5c0f080cb017a07ec04782390dd60aac0a480af019e163401a8079016e147403d40b3845a0c5c0f080cb017a07ec04782390dd60aac0578557006a0afc42b8803016e153c05985d4816f019402f8fc317b902ce11c8317045a078405782ab0dd600d415f88590f5a023c09c80cb017a07ec002803b00be12cc1cb8be124920cec6a7407b8b8a153c48e4005811e08e437582ab015e08b406580bd00c6017c002831703f607845ea81471a7a00d6096858c800b023c05780cb00ca018c002905d0bb200d40a58e35023e38f201ac06500c6017c602854f1819001602f8063011e00140a580af029216040a28c09045a077c05985c70472033c00f8035180e01ec244848080f7018c02f80e5180e18b46088065180a171c01d84e50fa2415403d893906061284601407b80c6019402f8c050c3a303a01ac06300ca017c602803b006a13943e887cf20aa1f0c87d86370db204ec37988c6806b02f4031805f003e003c244848b091a300c8c28b7c800b02bc04780b30556171c11c80e3007608b40318005023e056c0a380b71c7234f4073832f1c5a00d47078c1309121c9c39787b70fa613a40b48e37027201ea0b4c0cf003e120203dc07b21f628f436c864b05c61a0422840b78b8e061c0678063003e176c7628d530332067c70a8ce7036a041401886331c1e1c9c244848d0e9a02dc761415b80c6017c5ea85db1819047e2a7808e800b171c0c380cf00ca018c02f801f1d7a301471a81470bb6354475f8199033e06f47098ce5020a00c431980051c1e1c9c75d84890e9a02de23f859502d102ce032806300be02cc05b84b3096a301475f814b0bb638d205bc06500c6017c6048ebd029612fc71c85db1d8902ce065806500c641742ec80b3029638d425f8e3c81670194031805f181a12fc602408f815e08b4032806300c202cc6d0808f03c20c5c05b84bf0966369c2ec8da2816f018c030805f01662ea4071803b045a023c0ef80af0292078418b81511a3a0cbc6c8803500d61cbc3e982390aae02dc36c8ff9109e1f5c08f8da309d2192c6d4411f8b02018c03084ff1b52192c7f28956811f08e40578557045a02dc36c8ff910b21eb442b874910aa1c7c031806100be02cc5d480651b420aac0c3803b019602f402a800f1af605640fd905d0bb600cc2e38da31b4e304c07384b30e4e1ca43978e0f0e661f4c24484e90c962fbc04784e719320d842168d72816f018c030805f01662ea40328da10292039405785570076032c05e8055053e02dc1538d7b109e215c0fd905d0bb61f5c3a485811b46369c0ac894f01ce12cc2a58033023e427446d83ab0a5502de072806300c2017c0598ba900ca36841168239029202bc2ab80e3007607840ef81d702a20c5c68e8581065e253c6c892210db6145401a884d0de601ac3f087270aa607f44d440b3845a08e40a480e5015e155c100815b0166078418b8581129e488436d8515109a1f8470584bf0aa502ce0ad80ab016e02cc0728201045a08e4057855700760a9c42788570e92056408d803300d61c9c81f8243201223d40038231260e25fa153c239015e155c910415b8166080411c80af0aae00ec06580bd00ca01840ad82a703f63614528922120e208b2153c2010166056c072822d047205240578557007616044a792210db621343f08e0b14a24ac211dc22b000d056e1168239015e155c01d81df03ae1c5c16382bb0e3a4882059c201045a08e40a480e5015e155c032806100be2ed411d81e1062e16044a792210db6145442c884d0e961f840ad8553023612fc059423b847202bc2ab815d0e96216491040b380c2017c0328bb504020aac01d822d019a02f40ea81df03ae395c05982bb05922eac5d68bc10d5a0a9c0d44201815e080411cc14901ca02bc071822d019602f4032806300c20cf419f82390b020c5c0fd81e11f26238a11cc0e301ca0cf419f822d019602f4032806300be0c044ac8123023e238c11d823903f60c540a38bdd17aa188419d431580ca018c0308f82847308b405780e301ca0cf419f830112b2048c08f88e304761b8436a887d0076032c032806300c2017c02a8515027608e46d08d7b1752100c82e8da301ce236c2f98315068908e607180af01ca0cf419f89590602238c09d85150b8e08b4091811f04761b8443e85570076032c032806100aa08e41bb8d850772155482e85db0fc6377c6f187d701ce12d470788db078e48521bbc0e3015e039419e833f12b20c044718239027608b4091811f047621f401d80cb00c2015420186210e261ca450e8c131b1e)) (q (ReplayFast.packedGroup 6 0xa9c11c838b03ae01cc00482ab14da00143748347034209fc4fc837114620c4c8ea8af08557002403982070556194400286e9068e068413f89f706e228bc18991d515dd0aae00286e9068e28a413f831306e2212c0d0c34705fa08ac0d0420794ca194453541d7810a081c15581d715aa2bcc28b838b14620c4c33a89f9059307f457842c786260d5c15dd3930f2d07f62f68a4523aa3e3433c88c483af0e2c0428239040e0aac0fe8ad30a2e28bc18982bb0cea2bbc4fb85ed04ea075c3cb835d06ae058c1b889c3068e22da15dc6dd17662b720fec2bb144a1b740fe42bf8b7a491215dc8650a2e0aec36e81d71a6a17b445442bb8cea3fec42789df145a2c5c96d8a45043a28ac33c86e90e122c141b8831123a90aae53686db266908e611c82a795922b0c14fcacb053319443904239816e02141c581bd053220ec0a589fb04710a661c58085016e1c845478af1047328c4189837323aa08b633a89f8837b2b9c7fd884f037a4882103cae7037a493205bc38b016e29920fec55b1a69056e51786511461052e5468651151d05262159144816f29ac5368061228902160a5901b029602141c580b71562297455785171572056c52e86e51442052455b868b0ac605a63bf863d09a609da0adc51712962adc51081498626232205bc14b0716052455f8ac3016e2b1a0a4c14b010a0e2c0b483d102b605245418ad103fa2b3c85b87910aae19bc1b889ef040e14ac35f91d4840f09d43ea905f1ede28920fec15b029214541e88a250bd60c4c37093110b91056e530815b14d105a6566851702d2252c2d88f9115c505a6566851715c22b8c2f781690eca4bfa0b4c46b205d052e1c58169155e2ac428b8ab514ba2af455c85ed02963e341898a2083af0c4c36e882a83670c4c5184169871605a456681b3157d05a60b480850716075c0fe8ac708d617b44ba82750cde27b20fec38b040e252c2d8851707a208b423581fd0b361fc4412866f23e627e2116caf111524c8a103c38b0a2e081c1168af104722bb2121c5ed08d6145c1e8883125ae17243ed8355256d08e62f6846b12ea09c49ac83550c363e32116c1fd09f5081e28b83d1040e11ac2f6907b11e608042d88809101e19e43838fe9103e1b5c9c7866906aa1e22103d1e515d1080623588cc83af05a4042838b15862b9c28b8ae308d64d647c885b112962b8436c85ef20fa497a0dec57715cd05a65328a6d14c2297c1e88061264502168258084816f11ac42f82711fd219e405b92fe82b711ac1e8851707fa155c63287db0faa20947f4877b13fe166a042c15b0716021455f8ac715862b2c2358169158a1ba442f82711fd219e405b870682d32b2441188aa810b0e2c0de81d7010a05a45698aef15e607f62f6846b0a2e0f448a1932d26b249ec376907c82d30e2c0de81d7010a0f440b48ad51a722b420b4c38b037a075c04283d102d220ec23581df908a09c43e481de82d30f449968af1108a203c0b441a1834208da0efc69b09250216571808515cd06861359059074d02165728acd08d6145c9ac884510ca211c7c8816102c61f247f888030b6227040ef8ad70ade1d0447d912b0236075404281a083bf001449086e9128e0a7438582df16c64554874850b01ea329a0ebca6914ca29845358a6d0a2e19440308af4837b06f41e881d715e60eb457541d787a221845748d3915d906f65668ae315ce2b94570846b0aee44d20d9d2d515a905a691e86b70589056e55e8abb155e2ad4328933502971b74510414987a24c449914139800a214c183844481cb0eb453340cf87a22182066cacb14062b9a065c0050b7634c401180bd8b761c1a055c0051fd501ae5f787a9273501969ad86c506fe082438692590b524a0c3368c0a80c716ec2f140618aba297a02fcb9722fa385a01dc00524c61fd41428804806f49b40d4401f8b762a1200ec1c1033207ca00dc3dd0a75003e002812924250016002800f069a19fc007c03700ca052c00e800f019e007c03183fb000a006c1a380cb017a418425281a500764c2c072403b806e0014067834700c2017c2c680ac806f052c0678063000a00ec0f7803680cb00141a3897680c700141a3806300be0d8a01bc58d02b5007600283470076106c0a4800505fa0334032806300c2017c00e81391b7e36745d78dc91b7a0eac3108037051636b43b3876f207e1efc3938407015601aa09cc0650076017c231855708c2136c00281ad02760524002830905c2238c46988dd0ca21bd2067c14b019e04e42a640cf807600140a482fd06120f9c1f08676807700140a580bd019e00ec0f78139025a15343e08338807700141a3803b029200140a580cf02d20e6c09690d882d30c5c95e857d1186164403180610365033e95e8149000a0c24067806500c2017c09c8169062e1e6c2c980ef02362e8407585a7122d05a60a58139000a07bc35a414b82920014184806500c601841a3816924ee0ccc459814b1342238c4c390d90276216c1cd88891b9d052e0a48005068e05a419c806300ca0ccc459821d24ee1b6c0a590d907363c0c44488d3217623520b4c01b001e04c42948005068e02f40a482fd013a0194030805f007644e445d889f11c64af409d8dbf175e327c0188633011a1ca44a087b307c236f41d583d282b7019402f846508c61294413414b84620014184815b0296) (q (ReplayFast.packedGroup 6 0x112a0bcc251066d02de18683050772167204dc37f26be4d6a030c0b70606018404d804586fe0d1c022928b26d605e418381f48607018404d837f10da01120dec9c5228a270a05bc061013602ce02280658b760192022c37f240202cc18f834725164dac8b482f70089026e0de855707fa026c5408ac3016e01841c58acb06062b047fd87a5109e4b6c562879106e219bc80187c713790c0e565891906060eb64a585bf0759130623793ad200106f682581bc81e703cc05144bf811a334a0dec09b159606f4427838b1ff506f67ba8a228137026c9d281bc800b001440e44b5800a1ee2259c0051065128600288528913001440a447f800a2012238c0050d79008e002802288a300143c1444b800a3e02222c00508e109fe002827e885b001484f41af800a06ba209c00516c5103e0028bb8848300141204003800a000a203c005185110160028b2c874b00141d243e3800a42821e9c00517790f1e00293188777001452643b9800a43f21d7c0050af10eb60029050875700148f743a9800a467a1cac005163d0de600288ae86ef00148994363800a3dfa1b0c00509d50d660028b1a86af00145f24355800a42aa1a8c00511490d3e00291c0868b00148d4433f800a471219ec00522a90c76002915a862f00148524305800a3f82178c0051f2d035e00280d6857700147bd402d800a00b2153c0051ee506f60de866d016d06f60de809b08560e2c28a932725262af20dec0e50137412c05b81bd150e2a3c3368a7f07a2026c1d687d515123fa4374868b129602f42d88a830f0a2a2a108c78515a902263378088837b02dc030866d037a0a9c0de838b108e21943af87dd10a2084406689c50242076429881910a26145c0b08dc715a908462bb8211246e0f4435c82bb13750a9e33783bf011102de82580b7054d08b618f838719e649fa05bd04b016d077e0ee8bef045905260b289c0816f077c0a4842b0a2a02dc18e429183ba4df20a4c1df0292016c0304149829206f20efc38b0522077c33a88651ff61e941788af3151e27144fc81d917dd0bc636d915083bf06f41c58515252603340ef932b0595077e1c58ad515e62af40668af108d6077c9964291837a018415e829085cf001484142bd8cea083a148c0050a2a01840de838b063e0374588867705221ba414e8b6122aa035c5e7811b077e4572148c515071600241488abd15722adc2ae8a1b261d0a461df92d2837b0e2c0de40b78aba1b6c1c59130810b16ec6e389350b59018682580610cda02da030c0b700c202141488ac3057a0b9c00289190b760c1215ecacb15022b1c15e82e795823e5456542bd8b76252c3378ac5144627b4189837325b609d4178429185220b9c05b8061071610ac33782bd15ce0ea44e043158faa0c4c38a4291800a0a4405b80850b7634c4182c3170a0a13cc98c8e010e1a1b143488dc70b5229342c785e285e3183442742e7810a02dc14882c900c20e2c21582e7067e0af615e8af105e228c428a82c78bda1f7418986e3107d0af643282bd1fe20b1c323833d060a0c5418988830f210cfe33780b685cf489457342c9800a16ec69892450d621414279931920d9026e04d8a7e85230e2c173829108560b2443291431fe21ae491b82f0862b2adc2ac8ad8860b28842ac8a2685232b9c148922485cf02dc0308085071616ec4a5866f060a16ec4a582e6860b16ec5718ae113e217bc13a872512ea19e4234830501790b9e18a886510be3fc482f82e714fe026c54742e7867a09d47b782e714610cf655c809b15e10c564fc89f325fa277a164c0cd1f2a2aca163c9f513be17b428a831327250a7e2f586df1e6502de05b867f069602da0fec78b08ea28ba0d9c00501a643a45b140f588ea28a205bc061010a0e2c05b829f062a2b2c57982c701ea16c42dd8adf085614547fd87ff0ba22bc433a89f904ea2be434d81b303f903d657980f514620c4c565867513f210ac28a86e30c020b2207ac00514620c4c4998ce901ea2bb418b85eb09da4c6470090f90e1a1b144fc86791b8e05848f48af0863b104c4e242c795962a3c51883730cea27e457885150bda09d41634315862a02dc54d8ac8862f16ec9484315853202da180c46904e10af64328d35101a0af2165c5bb05950af635b86dd247a288214fc0b7057a0a7c56442cb81960e4c3628da4857b02dc165814982922bcc15e92a7147505261c588651fe20524178cabd0ab22b7a0a4c38b02910b2e05b838b05962aec96a8af2859702dc1c582cb010a0e2c55e80cd10c221945768ff10dd2032c2ab92d68597194416588651fe20b9e04d8a2081eb0014374829d1c01039656b8f9515cd02de1788ac280c3412c05b866d000a021453280b700c229b452f88e907e629741e880e514c615cc173864714ce1ba43458791061212f433783810d664c642c489e7051a03d468940e594be0f4453685bb12960392030ca6d142601842b98b1480c329b40308a5d0b760c02173c3d10a121adc35c92390c11018652f83d114261b741738a670dd21a2c4a5879100c202f42d885c30712298c28882d124e10b8e1718a6c86074bec5624291a51a2b5a0d0c29123320b5c3844085834219b404243018b1e4aba178c9fb15cd0b8e8d18a12857715dc20942ab82c61ddc48683588473461c0d141a1a09606820ebc3130bda09d415d835c8343) (ReplayFast.packedGroup 6 0xd6c1808a8a80b72a341038a8e801b0184006805b0292160c2ab815b05ae07643698fff06e23fbc33c8adb272e2be20adc0610292160c001836b00b505260a4805b0aae06f40ad86d3228a3fec56f87a503b24df40ef8abc837b155c0ad814900b6155c3699145108e3fec42f87f30f4a20d440f81d917de0e444fc83710cea2af457885ed037a08240048aed0ac24cb20dec5b10b7608420a4c5570379016e006800300c227040a4805b00c2160c56b81d90aae1304116904d05aa28a20eec1dd0da241ac90187ad0d420e5a0a4c51b15cd0036006867f02910b5e0ee82d686d7155c4df865f05af1b4c79c93ad1ffd081e2ab8fd8837b000c0de89c08293155c0a4841e82b74894579414980060524369836b0006052416b820702b60dcc0ec8472883f000c0a4838b8da627143d189c282930524532436b951a451454741bd8da606f20ddc51d1b8d0036825800d0006155c33a841f040e0e2c41d815b02960c4c1b9836b0ca227144fc81d904ea0b940dd441f8006155c20f41198232059c016436b911e2bca006c34b0019074e0e9935d071107ae5478adf138a07ac800400d801a000c2ab836b040e0524369815b02960dcc27391970ca21f321b5c3e30da61392006c00d0ced0b5e001841e801b0184001855709d20034115836b025e0cac25a86d70dd20b5c004848f07c61c342dd84f685ff0bcc17f80d689ef046c27b85448a8f0a0415a454594da2a3c51889c505d62b52247c6e90dfe17942659107091e1a5a16bc2d70e06144687485e4896b04bc29a822b117e219c106840f0b7a16fc16b870923d60b4c25a44e980e6493449944b5891e280434b82b500fa103a247c0c105ba4b2a16bc38901820b5c168809f05690dae0308583001a155c0018337026a1b1c106836b0b761c2433c841f040e20ec0a485ed146e2af44e282cf15a905265738a8714521b441b98148883f0f8c369841f151e27140f58164883f1b6c27b43e3a49a2b9a1b5c1d3049a0e2406082d1139e0992106c5e521d207fa0f5ca6d151e0dcc51841a7a1de1c3204dc2090565016e2c181f6801b000c0fb82450bb60034104870d0ee21a5a006c1c5000607cc0608388800700340d380610006026c77f837f26de07ac106805b2712179c3bc85bd09fa0f8a106c061001a069c00181eb0ced026e0f7809b00b608320f5c675041a123c04dc37f03de07ac0f2809b03324b7c7e7836b0d8e0c0e25a8708813714f4362809a800700340d3837f26de0c0c00681a706fe4dbc030841f00b607bc001441f8cee069c006841f091f0bf477f441f801a07bc2c841a7801a406c0d341c18b4607021c7c38f083e12342458d00883f3c1c2488d02871f341478b848f1e1107060e0870a83672ddc1e341a780c200340d9812d034d0b7e2dd930b093a0d6a159c6970e1907f653881850b7e1c2a0d3c1fd258a07f428e8521006e12ac1c74037806e069a0fec1ef2536068c25584a90a7e168c92241b3836619da025c591223a14f42a085210a3e0fdc274804b006d07061ad8a70836701840fe812d038206cc36292c48383164468f41b380c204b415981a7035207049369187036622fa159c061001a04b4159913683fb07f433b42bd830a0692113c1ef253614fc83a91d7248a4c2c06080bf0186089a0fec06103fa0032158cae70a2248920fed1ff03de04b494d81a3179e0acc15888bf02460e8c20f83c714e216f41ad400d801a07f402d82df0ced083699d913a83fb07f418c800d05be083454382bd0ced083600682df04190e3e2c88540841b018433b82bd12422b9c4f8851105ca1b6c7bc92b110b207543d6838f06e2000e18f812d220645240d4820d000514a6096811f0a8214f402888fc8a2315ac57344fb825a349a18cd13915e50b7e0068061063e03b20fec6e50dee0182095cc2b1c9100360068061025a0b7c27d86d303fa16c42b685a3025604b429e85570a222a3453f831915091446096853d0aae05849d785108257486c096812b19da0eac8b6451194c6289c284c3730d3e380c23a41fd8dca49fc0fe81fe89f729945438ad7145213b61b981e108e73b5423a42df825a160c239811f0a82147c02883f7094a12ac2b385a3034d003600691f105bd13ae7ca8adc89d321a41fb438b94ca0e2c57144e795e621744178abc89cb49345478af3157a20bc56f444b848e388a1c5cae5150e28a445c89f081f3099c07c8262869b18d4132430d84ce2dac13140f981f201c216fc061001a04b422892c4847345f47ee4207840e29b2113d20b044e0cf493c81a2846735dc158826483fb072c9b9400d81ea0184096921b001a07f42dd85bf08a2089e29e853f0bb606a40d184ab00963fd40c241fd80c20824385870d00121b1c36b867901224524407880b10aa20d411586f1151e2bcc9cd89f8801b01841b88227001a29ac5798f7903fa2132113c5bb0b7e486c09683890182089c228853d0a7e176c82181a8844f486c0968451045614f419b85db047106ce90d812d0cea08cc1138eeb00090036030921b025a03d4228800d0366251c1868676801b04b429f83c5243633b425583ef0352069c006837703aa05840ff821d0dae46c45368a8f0e8628c20d9c70105be06cc0ff430d84560cdc363870703fe0b7c182c0d30d2d03d65438a6515ce3de4426878b01ea0dcc5144303869a)))) (q (q (ReplayFast.packedGroup 6 0xd1c36685210a3e02aa2d6c58109ea0f848b2845d08ce2c2438c84ac8b4f0fa41ec8217054e0dba2bed3b708b9042e367810b0f6906b60d6857c8acf091c2b345a3881622ca2cfd2ed0d9d16762fd840b07ae148c935459b853a0212201c30f0945048e0968123080614fa2cac5810291164e1a3811c88270a744a386950825161e1a3876d05fa19da1edc6cb06420c8c1a893b8835b49dc81081ad02520f6a2c2c3e707c515f693b9021035a094419183508af30d1c09c4577881e0b5a083c107028115ce2c0916322ca14746d284e707b212022b7c029090104e6374829d02710f6e1ed83aa8adb16ec1ad4567850a086a2b1c6e90195132e26484cb0e0d1576232846708160fea2adcf4704c913c6278868f0d6515662e1835a8aab25449124093996632bc0498dfa829717bc235814a89b3170423e840909b1154e1a38544864f0c9c3de42db861209ac134895d05b60e7a2a5d16706651516096854d0a530ccc292c3e907b20eaa284c509045e0894281451b862614361e885c88a130cc419c81290755140e00783ab066513de28a923489d70c7c7df912d06cd05e61908178869b0d34230414b8626052a274d3c50e4911d60468474888f1b0c22342f1825a3a2c08f82f10a79139e180911c89cb16ec0be870a89830f7c1908216896b21ec6b28c490866315224acc35187210bc788448f9aee09aa23ac121000111ce0fe81710b7607fa07ac31301e9114e207863a888f1b242dd865d017911167c4803f0351107e085813087c708c41f143fd8b02483c1fe84038a3e0bc629082f087fb1854364853a87c701cc30a816b0bee17e410b43a3a39a3fb4286438b83b226ca1b5c88d007e028c05284611432005c326435da1ba11821aace17099e0c0218cc993208a385a180c51d1ba90b8e15386ce85af147436742c989e2140c06b42c59a121182158c5230a4a120452185ac847b08f41aa4217825e085a04cc09901ad0a668ac80d684e7049c207423da3fa14f211dc6b30e7e0992116c40d01ad05560908154844f04240c14217824e00b2108c2e7040f178c2df82ba82eb05d43dd415380de054a0f8d30106d107be207848883bf07c415c41d7821204c20e9c2a7003506ee18f834722d1065618486b30cda3f220aed21b08a10526096921b08a214f208ec1ef23fe11149c440f584ea03d2073c217051d02e68be9200816f023405c4065a02a0012001d04b000501864a581d30f21012e2e281fe8007012c00f811d00060194030404b800619b402540a78a322552025c1bb009627140538adf14da01840ae8a3115aa058c3f7404b814e000c0258060814f06ec5368ae7000601843378a3113f20c4c05389c5029219b455e8af104ea03d41ae8ad50f3216ec41280e6814f000c00f80a700c10196032938b00890196336837f26de01947f18195016e41b47bb817f03a21a120cac37f0b7e3f6c38686ad0745064e04485570a51057628e8591223a4cec093900e829709d494a411d8cde000a07ac46b0a32058c95c859e814f19bc33682c903de04b411381a30d8a14840fe401f8296061c00f81f701ea029c5738a8f15be076436987930b224c1c7ff846f1cd21e941b885b109b60e5c90082e1146245f409d85ca81cb11ac08740a7814e007c07240f5803e03d456f8a8f14da13b451840f5814e03d2073d11f06b5007e15880610296061c001866f003e19b40538931125a2a3c4fc8abd20f22bc40ec85ed03ae14746e385bb03d601340b0917d12960d6c2ab80a503262bb451884691f6e1d6c3ae813b032a1d1c3e48ca30cd205740ac8495080609cc01980e7023a236a0ebcaf1157a061c56a851908d607740b081d7027628c20eec7eb0b3d075e18f9201267e413c0158485194a08f46c3401f856206ec030814b14da05244fc801f146106ee05382b082b7164472a414b8296000c030804b138a056c8d189a6809704b433787c70cda012a0a5c1bb03ba000c030866f025a486c22882b10cda14fc29e93ab0aae058404482e30562077c00fc5090da60c4c2e38a8b0bda075c13a91e90a320d7433c8a830f2e007c3c7814b0e1906ee518856b0375077e91289f883bb271405389c083774894518414b86e211d204ac27b029e0252006c1632455000e006901b000505260b0816303762b52001c2b10006029c57940038292000c536800d14620ac4369885f0f1611d41b88347001a24cc518827f07421b1c37483332072002409d8dc882930a641584003801a000c02240b3a3d61c22022c0b30089003600683fd029600341fe83190006052415881df03b907ae2cb85bb0e21077e36982991ff61e940ec839117de0dc44fc92010476058408d92e083bb44e44e24149801a0ff40a4814b950e1b4c547814b088d052600683fd029106f6153853c8293000c00681bd02921b4c0f58149001a06f414c84ea8293003400181bd15ca2b9c56b857d029106f6001806100b607744958a6b15e61b6c4e181bd15a50776030805b000607741c586d310be417c14c8a6d15aa058c34f8a308047008c38341dd80c2016c0018a65124227045738acd0db606f628c86d108a60b142d88009128e1ba4011415b938a15f44df414993820f8c57381dd15ad016e28e911d1b8e16ec960400d800601842ab800d150e26bc02d8583150a076c369846f0b6216cc97f8a830cf2) (ReplayFast.packedGroup 6 0x8a60e481d121d2179a0fac13b04f506ee7a28dd90e5e31aa0c6c5df0969026e366851f042e0cda043c09b010e1c8418380f7074d04e637c8fa90d8e14e41994087813606ec0c6833106721664190812f09c6021c1ee84c1131e19da043c18d04ce026c0c68331067204bc36581bb010e09ac184861503e9021e04d8087031a0cc4366853b03760c842cc85df02720e820c6c087037606342cc830904d24acc112813982720bb20c6c1bb013606340288599045206ec2cc809b031a014413983a90ced09ce29c83330b320eac38e914e831b026c0dd818d0a7616642d9418d8376026c1f6812f031a08c411282730cb207d60fa872884e7026c1f6808b065a09ca0facfb70365063604d848f010e0fb42c1832d0bb208c40fa9193001206320fac08b04e6026a0e2c2af20cd021e0dd809b038a0cc47df83390642021c09784e309f219b40fa853907621304001852f0d621db41d344f9813607141988321067204bc0dd8fbf010e138c0fa8539076213041ee876700050c6e50389e513d2282400689a483eb07143ae809b09f20cc20e2c09b0a1e0c6c2c8866d046208bc112912325663f140e28fc903ea02ec27187410136143c89192b3038a07d405d85b326920c6e18d850e8edb3f147e4475b8eb61ca2287c09b0eba08c411782250a1e1db404584e30e830ec43a0476d81361d7404585b30a751da62b48792845308a41ef84e2837706ec04d47678a0e14ba3b2c1bf05691d7680d85908eb73edc25a47559f8a0e9a271c3ab09c51d3612a88b28e8f096c9d883a68e73376400144919bde376c2488caa89bb3d945878b3109ba2d0a05cd04f017106ce25a80028137026c0d9873922460d1c39ed05906711ce60d9809b068e263a220cf451e7e11046264667809e107a279c04f07f106ce04d81b304ba4ec433341b3868e1ce4115873d01364acc184823104d206cc35984f30e8314bc00144f38c6a46fa0d9c1c501fe07d427981b28e7b026c2c7834906370c6c16d4739a246026e89c809a87eb0fd428383b10a5d1cde014801702611cce87183388e5f10d486b8f5e8b3f046c195859e8e5b19c4283403381ba0c7c2444031806600c4000465984d20bb41cf44b5896a1962395cb9d1e9d1ca633b934109591c9e2148f608e4710a45cd8d688d771aec3918441086630ca391cc3f086a3c3a390d1b700e204bc19c471d8a721b5e1ee86d68a1f141c1d480bb0192143a1d4c5b30a7614f41ee812701570ea405544e3842e0cca04dc09b0aae45ac1df409ba036026c27147178276293a389c13b1481026e1a3809a8847413c5cb870a8137026c80d8423011615e2211c58f0e5608c493b90e3002e013c020841508463c2a1bac3cf25d223e204dc347013502c64e48b2303b62d94943409b86ea162c389871701620e847e280fd03ea03440e3809a8163162c1ba87131f520e0c8268dc50162138e4e28421159502c638e84e31e3a1bcc05884c71e411c7609d8a4a8e2f0e9c7748fc50de63c743508f228e273ea4247911b14b11bde13a8a04814f1af44e48b2714e6290458c85ed0dc6029a37ac5ed0ea91bce3cd92a5074d1bc61698696884730ec2118f128cb7436c1e14495892a196a35dcf1f187210ec78446098daa211440783cf0c121aec8a146ed82364b62375c6450dcb17ac3c043fd87ce0ff20e0c52103811b7688e863313250276811809d09fa179a16ec2dd0e111b6e27286e9053a2d842cb80d68a9744042a5435f8d8e46641af87088b9b14542e644bb818612ea192c325050a1b661b68b8103a11b5e1d483328da302a48b2872307c213d428f85e10bce21ac7da45f383b217ca152c3df0755070e3fc81f282230504826917d209e044401380d1054904f6826917d216a02fc0e1813c86d747641b546bf84621ad61ed833080ab057402a41238462048a2f9c9b703c2274a2a9c6b503b24b1c55043a98d9a17ca1bfd21b0aa506ce1bf81b2807721c401d41238752048a272c6c709c9048e90d81228a8b486c2a242f1a4360bc21dac3b50fed0b4616887fc8c9f03fc32746bd8da220b21afc35f10911ae628f8cec80af015c46d43438dc60d0a151c6d3054515ae2b592b48d6f42d411c46b5936207844e6465b9e1e3c5420e8f1e8b0f04b493b921b068e11443c38586891f42d40a08323066506ee1a38237025e06ec17e865b250a123a1d4d21b07511aa612482f304c1078e7948ef103c6399a31fc3c30d8a18fa353c2470435186e366832b0c35196e8b4822b04c235dc03883410182196a351c3010902034c8b383548d1f062c38444e58d9a13946e34681876e199602783fa8cbf0cf40d1431981a60c62171c6e905c5123e115848f068119761f483d9117e14941bb83578a6e0d5a328c6930941192e36783b70a6e23c2323c6cd0a42147c1ac833488a3114467685088c6f169c907463387c21642171c40f05c506f6112822f065e06f2316c1471be51896117804f0671188e37485630b76163c18f80dd009a0b5c971840e8c3b1b3430dcced0be5186690d850907ba1532309c51d0b76371c344870a8c1b085c1ac83388c030c7c86f823f045e001a2f9c321042e059c1d545f18aae179c21543658dd2440c900820906ca1c222eac38719e608222e8c5bb2616172e39c870a8b6b229c23042738dd216cc1a38b0506661b3c11782728b67)) (q (ReplayFast.packedGroup 6 0x45f48398368805f01441a3808b0132077c01788b707020e0c1e382bb057d00be04c8051068e022c2bc81df0612038427785bd04fe17842ab85e503aa01140d68231045e05f41ac8225074e0eac199810d0212371c115908b20960b6c15c843d005e191459589d9166e4d5453c402f83be0c2407084ef0b7a17842ab85e501aa2574069811b043a0bdc40887dd033e05bc0e282fd05c20e6c9998197142e00bc4f2416f90221f740b79011038d0bde69f9171169d071e5958b2f0cf6071a16dc09900a20d1c045857903be0c2407084ef0b7a155213fc099068e022c0ef8051061213840d64269939229cc5028afd16321c4c04681631925071e4e48a7316321c4c0b18d78835b05f41a3808b013215e419c8b050d8e1b2c190827f0f5e0e041d4417d868e0144045809903be0c240158029002e0e9c09881ad046e0ccc36686c70d96139413f84a107020e0c2de84090e0e05bc1e183d70ced03861e3839f05ee071a04cc08b00a2412c1a380e1044a08bc13486e9091e026427185030b1a12bc16d865905ee0c1c0e38fc5015902661a382690dd2038411582310116014482583610a8a130c2c6830902fa13e41c0838301310c26184930d09e20f1a1b0c34704d21b1c19986e901c208ac11282310116014425782db0cee196417b8307038e034c23b843e838f0f1c06b86f10742071c3864269868e0384112822f0462022c028904b04fe0e041c1845d005a138c28183ab0b1a12bc199841f021a3f7c1d1836108ca103411183c7060e09a21d1c8930aba118c16484c7074511761a3808b04fe0384115822500a2412c01484c90a8a130c2c684a10812132c22e83d7080e475c19681a9073613c427cc0e109c308ac267c2310ced13261a380e1045e00a42648131091e0144825858d011612bc07744c9868e014404580e1095e09fc1c183810b660f6426483330d72264c36584e1099e1d542e2870705b61a5a267c3070942102426744e18816133e23084cda76e0f0a264c05100520d1c045827f07060e0411782310456089419682e31a320b6c21f8676895f01bc12d8755078e0e7a0bec4c307420e7c17b825b02f9003600685651685110e8d6877b078a210a1ead36307aa09a2220cb53162e2d3221fc3d703890b3e4e48b1914e60b3c57e439d941e276c5a58b2f073a2c3221ecb3113ba2cec9aa8a7c887715ac0cf44359662296475389dc8867035c15d840d08c90e9e02885a70b66483a04cc3d706c211747808409013212b21bfc37f16850b061608b0c86ff2c8c5808b3d0dd62cfa17ec45904d107161b081c5095909565878b4d16a21b9459841e587a22cc20bec1e501ae10240be8676833f2cdc8fc8b2a82fb0f5c1b0846081c30d1c02883390662022c36386cb064210cc3d780e106124acc13182ed0d16206a070c34706720cc436386cb0642022c21987af00a201bc1ed86cd1f7e038413f838109420e9c2048755033e0fdc33b83d708ee0f0a070c34706720cc436386cb0642022c21987af00a201bc37c83db06461b3408d8fbf04aa0bdc17e8289086a05f41bf827f094241cc2c6842b1e460384218c47d0b8216a2070d139081212bc20d8a7106aa0f0c1eb845723ae2c0c070843108732cc452c8b4d14fa2cec5a88b53086f1b841214431858211ac5038af716690b065978b4f0dd62d2a070cec11dc638ac68a8f491bd23d6c16081b501c2490a1aac3b308ee10da0bec3471f7e0cc419082f706721b1c365808b08661ebc028806d00de1b34871852504fe0e0c250817d08120d541e1816f086110de780857c801b277452c8a7d1686003459d443588161d32219c347086609aa087cb43021e2cea219c30705ee0d1c19886c7011601441d484a10ca2103498e4431899e1c1a1fcd1b700e2010419c43f794020ad21fac6d301b50ec67ac872718dd0cee25a833b0a5d0ea619882670642092a0d9c3f3036504062f385e302021ac4264850a869335bc3168c6a867714e440c41958d3a054488b411f8a5e434408f8195088610dc21e8c4a85e337645ce8f410e550ae64eb8b3514ee4d5459342af8aea15fc4e4418f974a2e440c78b74852b2fdc6178295183d08fe751829b1ded047e0ca811f087210c4633411f98a210fc7a1411d9cd6358c6284087a7621cf2028c087068e01443a38338810f0d1c02880870252416415c807080a3406c157916b05e219c41a3848f01de047c196833b010e0bc41a38349023a1da411f80511e461ba40044349a43604b436b411f85e219c419d83470c4a021c08f82f107f2000c1d884a50a5d0bc619d808706920bc47e983bf00a205041a3811d0c4a0fd491281398a0e04e21a4c14907e50ade65482b719a50cee19d808711820efc0288347023a123c338872d032a489409c400f8c2a05ac2fc85f7001d04e6518813909990cee0438593010e23041df833b010e23041df8051068e1bcc26387388677000c0cac441032a10cc21a8c6a832b318c21d8f5e82732bcc55e84e115bd01460ca808700a20abc19d8349027101460ca80870cd60ea4096811f00a214f21d4c66b032a19b41f94195832a021c15783490a9a0cee3c3858a855f021c2c785870b2106561578087068e047433580030d761ac426386ab032a0e9a157c087068e45ac2a683bf0cd61ce2043c347010d09ce19d8bbe80a3147c028866d07ed) (q (ReplayFast.packedGroup 6 0x1e7c2b586e10bd61d5413ccb3914f6146413c476d81022c4414182bb05cd1d9e5938b4b0abe1d9a3b5c6c51b8d1d9e5938b35168e47e48ca9378840f155c10385f08ebb0b043aac28d15f219ec5c447538cf64352237c59308dd03965558a950a9a2a940728a9e8af7164c7fd850f0e8a071c0ac450f8b263fec7ff874506e205641b4900702c24df497089d4873706fc0e785e6851b21841cd415183ee16442b4850f02a227f42bd8a08806b1dc49ab811b21fe00d404286f2806b09140d3828d0bb600d23a6c1d50392225c7ff47478da61bf4422879d101e0e7c3f2876b0bda2d3a075c737103210540754743877e163c5878af31662071c9dd450b8a162ab209bc593026e1d0c58781c713ba023464a4137826e39a4504450b954e142c55447438b264ca23a0ca0f268a282a39ec9eb1372287c5558a95153e023409d846b194907360e6817e8e7704ec50f41518b221da40fb809a82870fcc2c783bf1ac231340a881471cce050c6eb431986320d6a0fac9ab03ea269236fcf8b20561c22245c9d703b20f7221bcb07166a29dc5278b4b1b5e282a1eecb3513ae29dc3a98a4e86e711cc39c8673034607542e585b10d7a0f74482879f163a15ac2a183730abe2bf21b9c5eb1ff6217c7ff91e5106a207c1b9856114f50f7621c854307ba0c2450f8a5b15522a5454f8437153910e621c8b0e87bb150c18486bd1ffe0dc4384867921aa09c49a2848b17121b7c1ee4543964e2c1c59a8b4b168e14542a146af861217b435e8ffb10be4d1441a881f171215844e38afd02aa0f722c3cd551f56172a064c1410d5d017606380c91142244c45e899f13461a5c02e45118b0e2a9a165c58f059507360e685108e5b1cb453e46f78e9e2a92237c6fd08de085432dca7509ae292a181c389060607fa144c6f713d5066e0b0842b0b1a2e7c0ea819b03f603041448cdf0cb60e9a39cc4731b8d1cd64fe8a0d140a1bac50544cba33a132c7ff4731943e2a7c9d38aa485ab07dc369855305aa293a397ca7d155a1cb652c84ed16851cae2c9871c8daf277453e86d715590a6e360890505351ca637e877d0f3a24944f48f6f13c9095648282548e4f1af438e8721954e2c745548a950dd62a7238ec6fd1ffe1eb45f7871193d20dcc4f246f9914223fc472891305d625b237bc9b9152a153405b46f393d627a44f289a505d6281a2c3c58716791b96506886114151b5e52c82eb16751aee0fb86af885623ba0e5c18103960734385469d811a076464a465b93d21d0c4f246598b86489a328c97b1a822f5c0a38d7c8c7f072c386462d876e37421c9c39301a61c420e9c12f03a6085a312c46106f6118a30ac2f100051826093812f005a0edc1e942d78a3a0b5c30492e71ba918268fb82d713263f7c20343c38a7210241e140cb8b76018c0658d47048a1dc436284b31b8d17f628e812d1ba917e60f5805a8bef486c02a812d07b214941ac83368b6744744c9865d0b21169e8b390ff21d24c2a2d1c1490b0616422ccc1d90321164e0f081d913a9162e27689e88b0f293c2768a768b070f8402a44d383b61aba232c4ff0d6649bc23285e10ff2134c216457f9ada2e8a2bed1f90a660f4457f4579811a2d522bac4ff0b02070a2b3c25d24de2dec00342198db208642aa455da2c2436c1ad4555a67e147c0e8454d83b626e228fc0d105162e02287c09b13d5142e555897113d5140e0e791cd068113e612f873089e717f42b342fb964e0bec4eb44e1965e28145398a4124ba2a7226ec4f50ced133633e8ffe899707644d244c982422812263c5a30755045e2058631022e0d62261c3d9042d0fc629c83f0892312449b081c6894b129433b42b7969a467455341ad8b1e06b214dca7d13ba296459882ab167509ce5938b3514ee275c32b8aa68257176424e85a881370adc5f9829b0255006e04d801b042d023e19b8591011d06560ca8273174512be2a98fff154d128e26e83071e7d12862c88148891f116474b4477a19e099a22ec267087f01bc22c873f03850bf622c826680a300bc8ee904d0a4a191c0688051066a14f44ae82fc887b04bc0ef43d3825e0f4a20fc735082d102686d91930ee6105a1f8c73709e50a961f882a485df0bbc19a43f98c8e14fa086d3b721d204348b385d91c2d06e658389d7169a282c55381d905ca06e21eec6fd1a6a08545378a9509ae28d21ebca7704ea282a058c65303ee10ac30480b086334d346f2831924e50e7e1cf8a6e87970ef47de8b28878f21c423f85aa830b061401b43a99e4639640a68dc8874f287c0fa89ea830b028405f81848133099c07c809907f10e8e96c8b30874301bc18584a2873f2a5451a89fd24ba2c321cdd345169d0e3e59786f714e50e0e36286c307850e062fd863e85a70b4c18743618a26457a1a3cc471e6210a4795430785b60c1c593426b90ca4b24184426784d61cec1334309965e35c4586430787960f3c58342db879a0f3c57e427f863e09fc7df41c38386179a15fc9b908422a7215ccb310842277213fc22f1a4e075c1158fd083b7076c0ec8aa483bf0a9c31b41c7827629620e2c0d100a2128a0d6d0d705e1067e1c7817d8212271a055c3dd015505be0b785e5277e196a0b7d1930999043699d8300821329bc51a8aff05d62a52070c6cd098214ea04cc0c10495022e369905680a3034405f830e808b) (ReplayFast.packedGroup 6 0xd601a905901ee15d201ac7710476000c20b833b0d621aac01a4027860a025400a802f0696009c06e831f000e02e4112822f04ba096428f809301a20c9c23f810303ee0322081c5bb03d616a42c792d1080a1892068cfd102fe3ddc0148fdf11261b3c35d80d102062e7c48d83be82070dec2c780df86ba1792068cfd1048a1dc4259912d0a0a0d9c38086b281270c7c0038fd1044a147c12e822f0172037404980b901ba0d2c4c9911d0eee0f641d9856d0b21024e0b0834b227200bc0bf8029090a1cf403281f70b26024c0688147011a26ac4ea87ef139503465808a350fde2bfa049c9e5140e1fbc5044065854e18dc0324027a2720d2c1828095002a00bc013803100f210ac2c681f7011f06bc0c483930b26334c6a5808d099101e603a806306f64c2a03ac5bb0ee20ac404285a90ade290a018c00113b600c44e44001835e0764000839d1632281457e8a730a3211ac0b1808d03b900c600089ab13b2271c4eb89ad13961b842af82428003048400086f3011a0422013d13906960c1404a8699002a00bc09a81f70a221b4c047917d02222e5c827904d0282044c8ee8e1700ea034406981ab004e00a408180f5049610642c981890726024c06f8cb503f201e410e825d04b22e4c3ba8031238e21944068133079a0f246cd8057040a0a82099c611235a18845a740798026009c70b802f227214440fb8133000a14f480a855708b201e418d8b93011a087c66b8cd117a23352047c02f22720d2c18281350a2207dc04a8015011e0894117825d04b20ca40ca8073054e060c88e82d70b2213c403c92730d661bfc1ad418383ee03d42c981890726060c2ab818c83072e7c5db8b950b4a063a047c34b0306264c8fb808f07d20f641bb4183a2720d2c01780f5072606242c981f7030614fc2a086c50aae072c18d8133011a335c3038cca830744e41a5802f01ea0e4c0c4859303ee4d34047818303ea01cc29e85250d8a1b7c0e04393935626b427689d483830fa40fa853d0d8a1b2415381c104361bec12b8bb7172507d62ab8459031b0c6c046814780022de40a38c9483132c0453784ed1469060e0ca8cd71b1e39cc22b9007091a39da09ac305012a04d45cb814102264ce43424135805e44e41a58305012a0c6407a8015026a0894117825d0476000c0c6819500e600142049015030606220c6c305005e025418c9139069603d409a825d0476000c92a8329049e0964112877124e6105c0c68011202a07d40de84070bbe1acc3808393086d06360c68540847715d42c084ba83eb09740018011037a177c2ed857f0f8a051c3918dee81eb27ac4dc8a1f152a296c54f80f5155504d61828095002a0d2c89c802f066e038c09a86cd0d8e04542c0840901ce000c1f181f503130f7c0ec80df084e10bc5c9873f031238220fac19504be095c39f802103ea08ec2f289e503b21c145bf43e38bb6172a1efc9d90c92275a1c9c64914f22d3c59b8a53161636bc50643058cd6025215cc1d90efd025604a867681371c845564095812a026c00a8229a2720d2c85a832b023600bc1148305085616340fb82890b262d942bd872b057108a6128855504510c161a582cb088e16ec98493b907d604c2114c11b044e1c3c134409b813619da09cc9a513b627644b889d681370d2c89c8095002a00bc1188007035e026c215872d0b2616340fb8b650e39026e09c809b00e6025400a816a835f27ac4dc8a9508ea2a720b5c23102d60f1489c834b000e0cdc272811507b609a41df9384813702541a59139005e026c215858d03ee05362698e7c8137025400a834b013604e65cb904f209a1c340688304813744e404d81c713ba2cc40908d2a813708c40039139005e0cdc36384e5022a1dcc13486d50719025633b913906961dbc0978127216a0cac197811b002a00bc04a80dd074a06bc29b853907ce1b3c51c809b03ee1da42838289027205342c98e74829b2dc4287409b87fa08a204ad13906961dbc0978127216a0cac197811b002a00bc0a6807307c616141d2853907be192c35186f30efa4d3439e809503ee1da4395859316c9025600a83930dfe173c08085e716f6099404d8f6d0129173e2de8245069e416401a414d829a2c3c0e38a110f4227720a6c11b029a07dc144872b0b262d9a0a6c3fd044e05343b943fda3ee17e429c81ae829b046c37986f905ca0e940d783fd0a72192c1c985bd0e061dec08085cf1df20534725477b848a1dec1a78b6c8a1f164c28781c71b1d143e2c98ffb0a1e1e945f78ed08f131cac396428983ee0a22114c393045244a23c3c11b044e1b5c3c382eb0c8a1e0c55442eb93ae2a9c5278b3505d629da3c3c77309161e0e369871d260e07643c6877f9356135c4d6476f8ede19da18cc9930b7615cc18c477d96a62c3c52c8a1113ba2cec07a8a7c8ef7075438e47798aa61cba3bbc007064e0d622a9c5110c8a29e45548b3f09da294a1eecaa70aa60f72079c1f70da6154c5b34015a5ea03cc38c80a3014a0994060801504951dce4f589b9152a2a7c52d8163011a32f21c6c4cb1ff61c741b88835071a48423b7c23102d6001c9bd86c7054a1d9e0638b7701651d4e35e87550eba1e7c2b585f10dc217ac26d875304f11d7635e82c10bda3fec432885f051a20d47f8881f171215f42b08afc8eab1c3c593425584aa1d9c12a86bd0eba))))) (q (q (q (ReplayFast.packedGroup 6 0x12406f40179236177c2ed84610832193406a81a6802b0034905802f066e1b1c19181fd006e4e440d193ab007e005c2e583e3001e015448d84151f5a06ca006c34b227200bc00a822b0cde003408d90b5007201c40fb807b0ce6015c05987370856163404d86650b26399c7178e7d0c0e0bea059c673005e07dc00c832b0456165c06884f906ce0e1407582170442054c132834508fa02ca075c02b01d64b4496e82c481d714741ad80b30e06084a068c51d04563db4141828502a6035c218821681670d6c2ac85c105fd01ee89c80150cde0d2c0178071001a42d408d867305aa01ec89c834b002a19bc00690b500e219cc02b8039045600bc18086a325a20ecc015847d22c6155c05984f908c2073c8e682b481670b540fb8f6d236648bc38685b108de2ab450f854d0aa62dfa03dc42b01360dfc396818905220e4a038c039001a0cac00a866f04560d2c01785bb1a624c24038859700f605e41658131044201040a9826503e60bcc15d930a80f707ac2cb86731a6216ec1ad8e170b024b44001817f2616187c96e84c500560bfc110826480e319cc337822b005e01d4985807102f21cdc03d92dd0d8a3752038c3010ae6043201cc00d216a0cac08d80150cde08ac1a59139005e01c433982d5007203942c981830dfa3ffc3b0837103e1015e00485910ed202cc0e38df2807342d416a811b0dae089c28885530166106c432828d101a0bdc01c84f91c3200f47fd87a50f1a07dc0be80e505d21dfc1e4859325c2363c7218be7020a080c02b40399eda054c04f8ffb0f4a1e340fb80e50efe164c0b283971b1e335c01c8e3e80e30034195811b002a19bc115834b227200bc068807102f21cdc00e86651f5e17fc36780eb01ba1b64110828300f20aa4132804103ae0da41c3870305761792075c6bd0dae219417d8ff10876191412a875d04da155c27c891a80e3034400690b506560054337822b069644e40178069024e03ac06e83250db2088421e82a900f2099400181cd00e22dec1b480c30bca1c142418417055209945bd85e70a72002415680f702022a544e38b0b03b21fea080c3cd0e2e09f207bc2a901ee401c6ed40eb801a046c00a866f04560d2c89c802f0df203ac0808581087a3dc41cd85e70b7e16f415d82ff0a8d04060178015045619bc00691390696046c37c80eb01a242d4004800302fa0bac08983cd04be040429c811c8227034400180150cde0d2c004802f0456003489c811b0df203ac85a817d05d60f3407b84f90682047429c839a81ef3db4156826516f6179c29c849081d709143b881bf0d2e069c2df834f01ae0ad407b91aa81a319cc00a40b38006141c2c887691eca3d7a00ec58f0039003600a866f04560d2c0178007066e0c841918141001a139404a86bb132644748fb85250b2100361a580150456001c89c83370646050433983210d8e00bc03d81f7001a154c0ca809586be13e203dc1a109f200d413282f301660e2406985bf00f500d612582ed05b9009e2ad83f6803b002400183f3077e0c1c7a24015869600bc04a8305004e0cbc195803501ba044c00a81790e6e0884332851f267e075c020826505f20c2c9b1842d003a1704068858d1236000c0d680ea81a30d9c1bc85e4802b044c01a80dd004e0cac197834b060a025400a802f031a03442cb851d0fd2053c015847d04424cfc11e842d04ca01bc30f81c0829f4b4424092dd09e2097c16240d1805e44e41a590b5026a0b542cb851d01ba0cac197835b0b5e16c42e08161085a034400185910356054430486ff0acd04d60fb89eb1372287c09a8a9481a342d416a81f70236063c2cc8761100e03442688b0081a3164c85a80d1029d063e2c9931713a9034608d85990ec2201c0e4808d031e03420e4c4d11411034608d849901a2136c03781c1877249ba0d5c591219e458a0c6c51d0b76371c99c835b0812000c0bf930b16f61ac496e8265005608820bfc2450776416419d4113806a009c195832f022605e42aa4113805e009c197832b006a037436c8f6d00f242d489c834b060a025400a8555005612140bf864105aa1cf42c9818d0306044c580938d15fd044e089814e8307164c4ea938d1395044e04681830225063e65f860719ad0636503938d1411060e29c83c5011a03446698c95089a1524666417f805612140018415219e1cf40bf8b07138e2c2c80381d90c92363a0bfc14f079a05fc1cc89d882ff07646658d83011a454a0a7c9d714161c5c34e40798db21dc40e48369067e082c1324035804e42d4197913906960c1404a8015005e00d40bf873700f219940a7417f8a3a0c0435183b30212053e2888133028f062454a413383ee04cc4f589b9143e04d62a6808d268d04ce1c9859302220234089ccd71996181c65f411193ca162c50441098b7601d46e385e522ce1aac31f4035804e42d408d8305002a0d2c89c802f044e03d417586f302fa00d413480fb8a2a0f4429887d50f161dfc0ec8898806b00bc89c834b002a0c14013811b012a03d437980e9065e00d2074c17d03ee0e4c05bc593016d00d608d817d0de60bac07a8227216a005401a864100060f34081825f16f6179c93785e50a7210247c5870501f603a401084271a21040e36983cd01a226ac4ed89d9135a272c37085ed0c920c4c28c903481a307640468c9516f2332c0a7853919a5) (ReplayFast.packedGroup 6 0x11ac322867b1bd64cc46fb400f801a00dc007813d0b76241c4b28b870ced04f6007800d006e037400a812d0656046c1a59139027a05140448557077e13fc232869105cd05165938b0716962d1c59a846b1fca17bc3ed87d5104a3fa43349325271d04f633b800f806e0034335800f0b76241c9319269236602f2007c00d002a0cbc01b80dd001e0f14096866b024a42d4195811b069644e4017934d00f604f448283bf107a2c741a8919d0e9a0dc41038287220504f603d80eb161e2d440e38a1116762cc45a9853308d617bc3ed8d970f92209424b40eba5b2217c58c8b2f15fa2cac40f939e806f003400a812d02360d2c89c802f006e19cc075866f01ed03ae00a832f001a00dc339812d069644e4017866f003a03ac69881132616018c277861f010a05c40ce82ff0d060992075d139069600dc0068015023604b433987550696003400a812d2272046c01b86730cde019c3cf856b0dc224142ab801d0d7a0cac32285eb0ea6095413c917504da19ec1a082e104be1a9441a88371016205c43f8629078a0ffc231406788721d543ae864525b22caa01bc00d002a04b4197811b069644e4017803708561634075866100ce1af4288811f143e2aa454e8a5b01fe0c4c37085eb09ed047e0c4826f023b290453984ed164503de35e842b0e5e026c1bf882f0311019e2159139005e003c33583c50e5e07a40338a9d03c22c8a075c34b001a00540968037085644e408d802f01ee00bc01b834b2272003400a812d0856046c082866b01d61cb201bc00d002a04b4197834b005e00dc08681132616018c1bd8676822716ec0cc876b0b95043669885bb025a00bc335800f05960434985845500c504360cc85cb0d8a38a201bc00d002a0494094812d065e046c1a59139005e00dc33580f70aae0efc41e810d09fe079c81181ed0bc216f425b825f24de3e2c1dc8073004103de08292d901ab290458c8b2b164e29cc06a851906261e741514037a2720d2c0068015025a0494094811b005e00dc04d80f7161e29645a88a7d169a2cc448286e10bd6145428d40f78d7a1c9c0ea810d0e6a4b648ce9377148100de89c834b001a0054096802f024a04a408d8037020a04340758b0f14b22d445088a7d16762cc45a986e10a2a03da086c5570be2178c89085bf057904164f58a1f15522a5454e8a5b0b9a2a7c55586e101ef1b540a540eba5b22904502838f114629ca06aca41165e281492e8a7280cf03540ac87130daa1c7439d4037805e44e41a58015001a04b408d81d501aa00dc0e3890502b100de01791390696005408d800d025a075406a803700ce057c0ab8b1d01ee1c4a01bc1d5005e44e41a58015001a04b485a80eb006e0efc58e871d00f6120c1aa848481ab1d143a487950fae1eac07f80d514b2284453e925d16a503fe7f28a9c81ab1c745f786d5140900de0ea913906960054006812d216a046c075803714b22d440e38a7d16622d4c3708b5f02b214542f782c30e8900de075800d03da005481181d5005e44e41a5832f025a42d407f8fa3006e031c06a93bf1f5a003c865807b096e14bc38e8a8e81ff09947b68cdf074e281407bc6d50e3903ae00681ed002a408c0ea802f22720d2c197812d216a0f8c2ed86c327724d3401b82651eda0e9c03d871d038e09ec508407b8daa2c64597871315fa11ac5ae403785a60b443864015801a0d2c89c802f002a08ac3398007066e1b341918141006e005c215858d0cde1cbc03d85530cb237cc6b783491f12051473e407ba2720d2c01b800d002a08ac19b8323002e10ac01780070ce616340a086c70e5e154c6f98d6f028a161c73e4037801a0054115833706460c8436386cd000e19cc1a59139005e19bc03881fd006a00dc0d182330b9616542d8837300f60286482856b0c8a150a03dc6bd0872150c3228ffb14f22aa4529878d09ad0056006802f002a01ec050831f224d02860068015005e01ec11c920b069644e4050821d044a08c4117825d065211fc0ba8659002e03dc064858d1aaa07ec07f84bb082e06ca050c00d002a00bc03d8239069644e419b86cd06420c8c32c801726ce11142c6842b173e0d4c0cd407b802a0034017807b000e01c419b407b801a00542dd8f2f24160d2c1128231045e097412c83c708fe19dc0b885a9063a1014359899300f501c62dd8f2f0d9a1b1c39c4015801a00543e3800d00e208bc09e9139069608c412e821d002a00bc28880eb0856163407b8101078a0b6c00184bb12360284014803682031b4c13540f78b1a10ac28880d106922c0c2a981e481d700bc89c834b0a221b4c0068055078a3ee406fc60f235a17ac5a740d18a221de47dd4071869644e400a800d005e001c19b86c706420c8c0a08017085616342c3828f00e102ce37085eb0a2a1432038cb9f04be00fc1d38cdf0221005e1a585f709410056006834b2416005418f800716220894118825d04b2005c038807b24ea1acc1b38705063901ee27f837b00060fcc8c982f080e30054267800680cb06540248a591676177459840498ca21a3435080399a4a42f200bc00d24160054003822f272205cc1ac823101720d2c89c85f700aa0df400183b30cee064c5838b4b168e2cd438b840108d6377200ac00d24160d2c0178015044a08c4117825d27220614014806507f6005c001858f035a047a00bc0170352)) (q (ReplayFast.packedGroup 6 0x4a419080350cee03e43b383da807f069401f917704c1015e2a284a0803f06445f789dc8003007c006827f0001007e825800d0002349c18f91691f7e08bc022822501ba138c07792f5227200bc00f81350a3e015c08184c322c603ec1c283a105920ee426c80d681f73efc112831f22d2440c07d9275132e0f52081c59303ee1da40ad4057803e00340008d27063e3efc022822501ba03bc118913900ae130c8b18557005e3efc18f916922724bd46938045046204d416a81f7026d007e0068001063e45a47df82311a4e08bc11280dd09c603bc23f802f03d6111c0ef85bb0786165c20485390cee007c23e80fb070a0a641bc8fc1092903ee27586910e1903be000800d1f7e089418f91690aaa349a075c371099503a66ea84811532034c8b385aa81b729e44ec80db166d033618380cc81c31b4c84640cf85ee1102061c00d0cfd02de53c89d9166e1d4452940a596962d345a3808726f1023e135885f20be0e7c1e884e0811b2a9c5a58a77149e25f4505408787ae2d2a03ac3d101bd018e5278b4b14ee4974505405192b626644a18989019e268a00cc3f3000610ac2c485070945004e3518d19060100068258013227200bc028800108561634031866f0031018e2c6842b227200bc39780190ce614442a986ae803307dc08d9357051204441c981890b2612fa000c013000200bc02881f7227242d408d851d0d46049c097830100560ebc29d8591003219bc1b58135016e044200cd139001a004c000802f00a207dc00c851d0d4600ac093812f06020ebc29d85910d7e11f4007822b22d21b1c01a826305fe1bc42e18706801f003c28540518026000400685bb1a624c24028873706b204c2028c02f0b7614742b98e170212169a009d04b005e003411b8001227201440fb8063085616340478719014a004c0644063801a47dc4c9911d0a521642028c00d000200bc27280751a620cd4031930b044a08c4117831908fe163c6e3845b255900de4cf88a111fe22f44a1871b12d900060008051011a412c08d9139005e10ac0438511023e00da043c11b227200bc3398086811b0144000800d0cfe42d408d802f03ee003489c808d0a220b54061866f0e5e05f4072885f1ff621142a98593103e20d440783a9051a0bdc2ab860526fa2cfc2b08b408187046c043408d805e44e408d86f9001a1afc2c880e122d2021e072935701d21bca028c00100a2412c017800d046e44e407a842b0726108408e4051801a000433f800d046e00bc0fb913901ea04441c985930312023401892f5198d00c619a86cd064214f417782fd0b21003e28887830e590006006867f22720144061800d005e000408d8251001e08ac0a58732801f034407a86f302fa03ec06a4001805e44e4061805101a2003411b80f501aa000414d80310b1e0efc1f98003140612c4007403186d600c2000c0f501aa1af409c884700020764090875f26050146075811b018600bc02880ef000644e400688d10cde03d437982eb02fa0f34043821d01be2024408878b0ebe1dfc0ec9320810f00bc89c80510cde003446880eb02361bcc37c80f526ae04bc06180ef0006045436686c70d960eac0818b87010e2dec24183c30bcd045600683308207046c0be82eb216a03bc0818771090611dc29d85df033d03ae017805101d603be11d806f0ae903ae017913900a219bc00688d101ea03ac97a80ef0d9a1b1c08a853d08460f8c74b825b236e030405f83890d0e1d8c3ab40ef801a0cca075c00d066a0bbc363832101d5014600688d1018644e40178051045645a411b86cd0642046c097810f0c6e0262028c0c3001a234489c802f00a223449ab878680a3030c89c800d005e055c414858100a210fc0774157800600243a381b882a300bc19a82ef0d8e0c8422e80eb806a0c32061c6730cd6030c006898d0e6e121408d802f22723534118800d0efa42d437c807b01d61ad41df40c38ce619ac6a6800d227200bc061811b024e04bc37c83a50d7e452c36686c7098203841d583e302dd030e1188d4d001a44e401783351d160bbc36686c7090a0a94073853d07c60052025c0bf0186012a04cc3210131053e1f1820c826309442dd93090262052e0208266816f0e4c05b8188827b1534200838a821f228447f8913131225b40ec83f481a309cc2af8b26813700bc89c851101a2022c1e285eb13320fe202ec03d0da60f7201ecffb0b264d4201dc2510aa900de5538a1f15522a5454e8a5b153e2a941e885eb0dc20c4c28b85710b9100767ff871d0d81005605d80c7061e0172007c9ab13b226b44e489cb13b6275c15786e10626145c37a400d869644e4017800d002a046c19590b5025a04a401b80dd001e007401d810f0cde10ac04d837f03c200f2087c90702ee0db41e08285091100f6215837f028a00f45878b3b16a611ac087403d858204f42be87df0fae1d2c3ff815911f6401a01dc00f001a1f1c01b401d8ce61f1a007c03701ba003400a8129025a42d4195811b069644e42e3800f0ce619bc00e841b029600f42dd803a8297155c3b6836d06ce06641c28206807b051401e8b0f16762cc45a9846b1fca4424418403d858217b409e857d0fb61f7c40787c9104a1c7c3a5803d166e2c2c5c4846b0f02124c34d8662807b1bac322887f22e222ac57f900711d600f42369104827b2c643898afd1656) (q (ReplayFast.packedGroup 6 0x19c401c806b0daa142c048886503c21e3c32d4039805e44e4000800b0cda482c02c867101320cdc112822f04ba096401c847f0b7616a4797847b06b100e635e808b012207540d481a3095205848be85e5007225ec0ca85b10d42010c59d409980b2000400586710d7a44e4336802f0d8e0c8c23981a303aa024600e850a80d7047454e4059a2720004005866d0246486c096815d02ce1ae41bb822b005e18741ac816d08a209742c18003036e14f402a84150b22413405484ab094a05d47ef81a900b21b3c0ea85db00d60dc41c887a510161e54048806280d71c341a3867900d61c42045c0d5153901c635e8aa714ee2d1c5938a4f00c62d2c28a86e106264332005c00b0cda0002005c0010cea002a029c8650dfa014c423405b94f229dc8b88a7c80a73fc43f9879d00a6023c02d808b0dee01c2047c9c922de2752045c05b00e21d3c0b1869f149501c68b78b3280b72c649198b2280a729cc8b78a74807f277453e86c114b20b3459d403190ca1bf47f8879d25e21382007c3e11472002404c400ba2720144017800b007e1cbc2888553001e1634215808f0062198402d8053043a1b4c7dc82f680b7046c12890b5051e4b641c787131b61014e0008655066a1b3419183ab201e01b41f280531e02127c22f4031805e44e4028805b001f00fc028800b0002003c10e8225006219548fb82170db900c601791390a221b4c39785530116026c2f5811b15520e2c06d400f800200bc89c803f00a21cbc2a9800b006201c42fe8f010132003c8b2409983ee000c2c88769013204f47aa4071801600fc018802f2272014428886d30e5e154c06293070fc61cc489c86fd0f3a211c3af811b107202dc33d813914f62ce45248b40807f44e4028802f000200fc038407f801a03fa01fc00b000200bc01f8225019602ac05d86550b76147410b835b0b7214fc24d807f261502ae01f8225000201440059139005e000c0048059017e02ec063811b024e085c0e986d70de602ac0d8840905ca03bc25a871904b63bd4779841d052d03be2ec849d070607fa063c6470c3a03ba05dc0bb018e46dc20140bf817e46dc0e240ef8d7241340c08118807f002c000803f01971604368403f82a204bc01f40c5822227aa061c11b0142003204cc5910ed239f2005c00b011319d400040839556276c53d8b390cae2cba005c0010cda002c1188001227200bc04480830131022689c800b04620cbc000802f0112144439786dd002b1b4c3c48014811300040058231227200bc04480b30b0202c402c8002816708c4197802f037a150405d84a5038502c624586d3004102a65a886c1010210048278f2a80bb0b8402e400b80a2002c01780012272020c3368098814310ac2c6811d0b2613541c9409988561af43c482be811f02c400140838cda01c602d85bb0196163c27a930b0ee201fa02dc6bd01a2008450f8aa914b62a7428a800d01fe1b842f583148043007442f878b0571006e00e872b0be5002e000866d00a200bc00091390016003c0549165023642d436b86d105aa1cac00ac0150aca2a92007c581001d00567fd872b0ffe153455285d3153d002e0289139005e002400a800b00b607dc3b4814c801701440048003227200bc02c800b0e5e03cc395400b805e44e4028800300b20054004800100e21b5c37c86f30c360b94041812f0036027401584150042094c00592670d86086a010c2e500423be477a8cfd094a109411f4083800200bc29e8d59083e1b140054071802a041c017913900a2000c02c80090002046c29e8541083e1b141e28081001601c202cc56900b102060e38fe716a101c637282e500e1002e12f852f09fa002c879870880e32db41c64015800244e40178591011201c4363861b07c602040418014811316ec28e85b905be01fe1228697034d01c601780010b2210242ab80510012000c89c80591a521b5c37982e500fe0fc4097802104be01c43ad402185ca008477a8ef316f6107477b407f9ab2097c2bf807189fa176400590f30e1901665538a1f1552296c54f86d30dc217ac09d84010626421a010c2651eda0b9414a80211dea10a402c8ef680cf26e450f8a5b153a0aac54f40518ce2000201ac07f00fa02ec06288a103e632e2006c9b902422a72000c0c32272003401a831f22d23efc1188d270236089400084fb0b6e1f1c17a81450cee02242ab8981077d00d68258001001a00d411b811b22d20c8c190822b1ffa19bc89c802f0ce603dc08d86c70d9a1ce41af806700a2155c48280230b6216fc2de80a105fe1d943a94035818601c4118821d006a44e40178001001a144436980990a8a10ac04740998da6000489c87690b220524066826a80e300d489c800d00023ff419883110672046c017842b00e2144408f8a1f15522a540598a9c80e30004006807506620f6c0384075805e47c2038c001001a0ce4094803f81320cc201ac001001a44e40178035044a08c41178677007e04b4092832d0236495410e807109fe03bc03a85570bc216f425b825b0d661bfc34083cb0fd903be089930a80eb041406a85150a5a1f6c3ea880f20be018c03a839e80e30fcc1df80cd0b1e3b841c7808725d2037a01fc33327221b1c191807103f900d60068001005e0ce41988129024a1b1c190803508e600fc07782630d5a46ec38440ef801a000419886c70672) (ReplayFast.packedGroup 6 0x129c224834104a622ca02dc1f301fa03c415a40598b96178a029c3c509ca0a7436583110dd2155c1f1911308aa020c31c85ed0cf20b3c28a85c90bca14ac2d887d51fd21b8c51a8785148d014606681428023002c1908329005e44e40008035001a00ec272835f053a0c8c0a0832b0d9a1ba4071836f0a7e0f8c0a78003078a00442d885bf05fe0ad488880c1071247ec33c804500a2194c377805915590146029805113ba016636081c703b23602029ca95153e080455540518da643549a284df161901165838b4d16962cd426f80b4801b000400584e506460504194832b227219cc9a78037111a0a940b5400b80021ba489c802f001a07dc005894b0f221a2c0c5824d0c7618f41c481690d9217ec20680c125ee19bc3368a990b8a028c22784e701d202840d7400b801a44e4017800b045608c419785110da6003c02280138dba006a007c0150a21002e0179139001a0004007800b0caa004c215806b0dda0cda00dc86500363fc403f40138a3a1b748fb9343042d002e007802f2272003400580010dd2011419b80130b1a00640bc86810342000427c846308ce103428140458e5e1444369801b152a2a942a69386801f00bc89c800d001614440078675002b0054397400f801a44e4017800b0a221b4c00086e9001e0cdc08d810f0096008c02985ed00d222fc171840f048e086c136828106061c9433c868e804729ec5558a5709da2d02006c0010dd244e40178035004608ac118803b008a44e4000802f006a008c118822b00761ba40e5800d065e093c12e8001045e08ac01780350dd2108c2d680b30d720f8c7b3819500e611c201ac6e912961e4434585bf049a0e240b484ff25ed008e00086e9005e008c01a80458ac6184c51f85d0806b44e40118675005e002c01a800d8d7a00e406885150042287c52d800d15560b1c07f40438bda48d201ac0010dd2072c01186750dbe002c2119139005e16b40018043006a01142a0853b07a61b24353404580020fbc022812706ad011629e84710d4e0a9a01ac569006a1be2021c0010dd244e401783370236049c09786f9081e219a011c001053a1ba4017801f005e44e4000800b00761ba419b802304a2068427c87370d02046c211829d05363ebc0878043008a118c23386310446251c384831704c9011606880cd00060efc2088dd71e6e194c04183750a9e029a021c0010dd2008c0179139001600ec19b87371f5e046c0878251034213e434086bd053a163c02184610c62088c4a382650b7e0bfa021c02f22720a6c00084db039e17641a0894705c219e48ed4023800200bc89c800b00760cdc08d829d0dd2184c45f8069021e103c17188670056091c3538023050216fc06b81531ecd00ee14e86e9001e007e2dd80850d120822007c0b101e9002e00086e90ce619ac33885f5269e1b3c44683b7066e08a435183b480130f8c23981a28003412c000866d000219d4005831f001e2c44826805122720004017820f154e2d1c5a68a0b16961c5c2f782e50cf6002435e84e91f310026005831f000213ec2c1914904b200246dc400f8112003c89c803b005e014428586bd0016163421580990236020400f403b8002003c017913900a2002c18f80dd0086046c022873704a200ec28f933f03d616ec0bd816103ae163c1ac804f008e13d4256930b08f2075412281f301fa1a5c145870d074e0dc402c813907221d640c8404380a2003c35e802f2272002c003821d00862a9c55493b31559010e18f80071fa2058402c80eb008501664ee8b31024216647f9889c80870c7c7e88161220609b489682d90e1a16c42dd805b108e010c3ee889d1395003e017913900a20164285800b063e00040078091008a0b54038808186e201e626584cc80e300bc02c91390002002c028800f0122046c18f804505aa007e005910304da48040b0802f2272211c37e885f0ebe1eb440f80710322007c4d2405980160c7c06e800100b2089403c82170aaa11ec2b6407980a20164117800b01ba08940ef800900060c7c7e8917d054e08840009139005e349c35c853f04ba17fc20a83c5094a1b3c04080a506ce1c041d880790da62da45b78627168d01e689c802f00f102968968245032901e62858ffb051a1d0441a8b47273a2d2a02cc00b0002014401780070196000c03c81eb0a3a157416f85390256016203cc00700020c7c06e802f04321b642aa8f6d050e01e40528387072a179c2f2870310cd029618f920103a2034c67982b2813710ac42392d90fce290459193a71631026601781f71a4e001c12e80b9173d024606e80070d7214fc290835880b72cac59785ef00b5022e36a871316bd01c633e838b26f2154202dcb2b16622cbc33d872480b3416425a400b800219d489c80010cda0164017800b00a2046c02d406389ae1454189907680b7018c35e850b0072016c48283a280b7016c53c89e912e229ea02dc51510ca217c37e915f101a417c3d6883d0f3e15ac4679170807329cc5208a9d140a2cc41c788a2801744e4000800b0cda00bc02c920b0ce200e435e8333067214243668311043a01c423d85af02c2018c045886510be203482f805b22e2294c34f850a811729f450886c123aa2d4a031caa700c6479c05240718d7a022c28a807110ca024440680cf01be1b8c301409194a60a7c52c4039805e44e402c80010cda)))) (q (q (ReplayFast.packedGroup 6 0xbc89c800900020184397800b001e00448f88509004617ec03585150daa10ac04d8865108a046c406882506720ccc10e82310d9a144445680030816206c33c8442802300bc89c8009001e01ac36a81f70186026a007c00900160004017806100ae00bc89c80090016004428886d310be3fa4007801d1372005452d401d8cea44e4004802f00ba002c8b486cd046e08ac00086e9001200bc00e824907ee012c04f401d8456098a00acaa524662a7a008d1390ce619c401b800c8013002c000802f006a00443388675002a186401c80110ce2002c00a86190d7a44e40178009154e287c52d8aab0b9a0c4c590400980020044338800b002a186435e91390cea00bc01a86e90dfa211c04682150fba00c400e85150bda002400f89e511ca09d42848fe50052046c52c872903fa4d4a00fc313211d002600086e9084600540059139005e23fc50b85090abe04ec7f280291b8a046c00440158022000433a9139005e00d433880150d7a211c3ee802100fd005600086e90846004433886750b5a000c0178613039644e436f80350016005436986fd0f3a00fc329801f078a0fb408d86f3004226e450f8a5b153e2aac0b188e0802f000420786e905c61b3c112844a802b021c38b8b59011900460178001001644e400a822b22d208dc33983110236009400b8ffd0d7a1d5400886fd10be085400e85ed0062145496c87150dc61e7a018ca7309ae2902012c001002a19cc01286bd2272002c8b484e5005e08dc08d86cd04560a74374873301a2043c02380410d520fdc17082ff0b7e08241b88f990021009689c800b002a45a4272802f000200d4339823702360c8417586d7021e10f4001865302fa0f3400fc6d30dfa4d1410a8aab003b29ec26b8196802b00bc0008035053a1ba40059139002e120c00a867704624d3c091833908460f1408d807b0061005e14e86e9003d005689c802f000200dc374800b002a08c42fa934f001a199c4c64015806a00ea006c0010462452c152934e8017003433a800a8027292c53a8aa50dc6018a005c02f2272002c006866d0002004c01185a300d610ac2c6872f0ce2144436991f10d6e009428a88ad2286000c1e2801504ba095c03684c7066d00564238803173e119c0ea84db003a175c55240138016003433680010ce21ba4017829d0cea004c01c8017002a1b2c191920b03fa285432f40398dd2158c2e884dd0b1d005e005802f2272003433686750026005419b825904ba00e400086710d7a1ba421188470fba02340578337241619b4000867122720f141e7800309ea104c23384610b62176c0d1811700c900560179139001a19c4005866d002619d401c811b0d7a1bf496c87ad0aae0efc41e8b1d120a2fbc27a914c80270004374802f025a01540a484ab07c606a2006c02f001644e4000800d00260ca41918017085601ac0a3851522864c9c1e2934f0a21004e006800b00021ba489c802f002608ac0768337085601ac08d8129024a01d420783610d9d004e006800b00021ba401780130d6e47c400a833702ea089411781ee802b44e4005800d0026005401786b70b1a10ac045806b23e2000437482410fb2167a00ac02f0d6e04b40ba8016802700bc89c800d001600043748013085601ac00a8511004a0cdc10e810100220f440c44025805e44e4035842b0dd9005600082310bea4d3c11a810b0c59004e0069139005e002c00086e902ba048c02a91490d9e14441e2821d0bd20382006c00b00021ba4017829d001a1b2c191832b08e6482c0d1865f0b961a540344011943e2a5452d8a9f15562c7454e86e3048500360179139000200d4005800d0ce608ac0768337023604943aa80110482250c9d1895a80230a743748473010a1b3c2898527004a0ef4008894723f6093432140118ce61d5414e86e90cf21a541b1833d0b7e0834103830922be09c457e846b163100360178001006a002c374867704624d3c0068323065611cc9d5400d801600bc00080350cee048c118934f0bea1ba419b823502160434316400b800244e4017800b0d960c8c1958141001a009c00886710a220b5433a801300290046017800100161b2c013800d03ee0c8c194832b0642004404a803d019247dc2d9403d805e44e4006800100161b2c01380110ce6144419480230bda0c8c0a082d50e5e07dc19586cd01ca0e4c01e816505c20dc40509139031200043748709000219cc37486790d2a341c1fb800300fa197429f40278dd2252c3c8868b00b5004633b802f2272003406281f700160c8c0a08329000219ac9a7872f111a04d41c9872b0312164c2bc400d80160c440009139005e139401a800d0ce219d400886bd0072034428a80211372287c55586e300862272008c67506520cac00086e9227200bc30d80e3114222f447f899f07c6330a006c02f000200d400584e506460504194832b06421b2c18886cd2272003401d809500221af4068805100a6016423384630a02009c2df80690c9e1a540388432804f1ba4104894706e21a5431a802705c23e6458e806680b30a74374855707c6020c02c85bf0bb216d403486950c6a009c17f807180e60652034c6e923f6016e126863a80b317b44a38679059e14549938f8d02aa271a029d13900160cac006800109ca00bc01a803b06420ca404a801101a201441af86e900a601642df805b0bce) (ReplayFast.packedGroup 5 0x23c0ed81908027058428986fd22be1d8454e85991391004600086e9000e094439b8009063e037405e85bb0c462d842ea92e30db60aec016835900de4c2c02780fd0699001e004831f01ba000402681270aed000e002811b00021ba4004831f2272001c39b8faf0d9e000c2fa86bd0135003e12b862f08c500360a9822d0c79002e004831f00021ba433a86808007002418f80050db2001c12880010dd21cdc7d786cf0aaa0a0c8b4822b0bea42d406e861722720eb414e86750baa1a0417f81d101ae036400182bb02a601bc31784608007121c2c783bf000609dc06687431e6e3a846eb8e271e7a3bc425c81b500ee153c92b80451d72194c12b81ba800f001400086e900120c7c06e8127025e0b8c12380070d16114a003d1390002002406e831f000a04bc09382e30056089427986d9050e4d0c29a8537269e001c01790b505aa091c13686e908a619e4005837100f212bc57c8aaa80170004004831f000a04bc06e812705c608942798364800f0eb414e84870baa19dc1ca809d0959001600086e900120c7c06e8d27000e02e4112822b049e3f44005800502e60d6420383bd1a320e02005c009000e08bc11280dd000200cc2fd8776800b00bc00480071a4e097405c80050d7644e40028009000e08c435e80010dd20c7c1158d271fa2089428f8f770d9e17a4017825904ba087405c80dd075a0a745b0836506e2002c00682bb001e0f1423384610c56251c2d885db086a3ee4024860a801f1af4846400d8012349c003825d04620004374831f0c02163c13b8614800b0024003822b063e3f44112851f1eee001400680910c6614f2006c009000e08c41158d2725ea024a002c00900021ba418f80070456349c7e882250a3e3ddc36785e9005e44e41188259045e087405c80dd075a0d940028371078a0384005cb4d14162a9c38b82b705ca2d6a004c0010dce44e40178009001a10ac03586ed005e44e4005800100220024011800f23e2142401485230cb204fc006842b0b1a022c2fd80270e5e01ac4c683390a2208742f68b13028e11ec2ce85a9000616c443c801280230034004800b005e004411582370b1a07dc87190b5008202b2008c0010dd2003c005802f0022252c01384bd0b861b242fd924b0a9616ba008c02f22720024006806b0daa006a006c0090016015c01791390016003c8fb800d001214440008011045645a411b88bf064217f43068469004619543f482710cf2206a008c00b001e0024008800f0a3a000437480e7005e44e400591f7001a00242888127025e42d42fe801706420cb41d583af0caa051c9ab8132802300bc0fb911d1326164402f848e801f)) (q (ReplayFast.packedGroup 3 0xeb45b0800b0462001a005c009063e00043748b6101ba0eb4588934f000f4cfc33b819d072a12b2001c0150cde001400180010dd2001c008858d002a002c00485970ce60c7c8b4822b01ba44e40098017001e054c00d91030506003406b401b82a60e141a2800d8d260032009c001002a19cc89c8009005e001400180110dd2001c2c6800b216a0c7c215808b04a21cdc08d80dd0d9e1ebc00b846307fe004a005c0010ce61ba4003800a8027144c21588650026457c1b48a410e260dc41a140178cea006200ac02f2272000437480050006001c008858d216a10ac04582510236002418f933f02c21bf442387610fba) (q (ReplayFast.packedGroup 2 0xc7c00280dd000609043678125025a44e4017862d0a4e0ef4003822b22d219cc33a800b0b1a00343378018801b229c231400b8ce60a4c58881870dd2171c14e82ff16c2035c19e80d9012e069415a91790e16002c10883bf019a078a005c58f0bb216d2003c0090f8e002418f80010dd234640158b1101ba) (ReplayFast.packedGroup 1 0x209600043748009063e03740028003048204a45888007184a05dc2448385044a13cc3e385a10b35001e00480010dd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34323 : (runProg 6 (evenMask 217) (s34323,get4 s34323 0) p34323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h90 h91 h94 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s34323 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z5270,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u43 Z1773 43),Z6809,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2560,(R Z7297 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4062 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1050,Z5588,Z1050,Z1050⟩,⟨(R Z1920 u117 117),Z6892,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2832,Z7492,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z370 71),Z4422,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1221 84),Z5736,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2074,(R Z6993 u28 28),Z2074,Z2074⟩,⟨(R u127 Z3255 127),(R Z7737 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z649,Z4675,Z649,Z649⟩,⟨(R u127 Z1588 127),Z6720,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2279,Z7193,Z2279,Z2279⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5443 u91 91),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1821,Z6828,Z1821,Z1821⟩,⟨Z2623,(R Z7356 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z296,Z4116,Z296,Z296⟩,⟨(R (R Z1101 u30 30) u54 54),Z5632,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u118 Z1956 118),Z6909,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2897,Z7542,Z2897,Z2897⟩⟩,⟨⟨(R u12 Z453 12),Z4492,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5771,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2119 121),(R Z7043 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,(R Z7763 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z700 u110 110),Z4722,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6745,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2321 u61 61),Z7220,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z941 u20 20),(R Z5471 u91 91),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1837,(R Z6847 u28 28),Z1837,Z1837⟩,⟨(R Z2664 u116 116),Z7423,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4318 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5665,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z6933,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7619,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4546,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1363 u28 28),(R Z5848 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7071,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3388,Z7809,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),Z4996,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z6763,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2441 127),(R Z7251 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1017 84),Z5524,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1867 u116 116),Z6871,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2738,(R Z7459 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z338 7),(R Z4360 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z5693,Z1182,Z1182⟩,⟨Z2044,(R Z6957 u116 116),Z2044,Z2044⟩,⟨(R u57 Z3033 57),Z7663,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,Z4630,Z599,Z599⟩,⟨Z1485,Z6245,Z1485,Z1485⟩,⟨(R u43 Z2247 43),Z7148,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3458,(R Z7848 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z777 12),(R Z5212 u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1749,Z6788,Z1749,Z1749⟩,⟨(R (R Z2501 u110 110) u128 128),Z7274,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),Z5296,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1792,Z6813,Z1792,Z1792⟩,⟨(R Z2581 u54 54),Z7302,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z264,Z4080,Z264,Z264⟩,⟨Z1070,Z5593,Z1070,Z1070⟩,⟨Z1924,Z6896,Z1924,Z1924⟩,⟨(R Z2850 u63 63),Z7507,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4446,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1226 84),Z5744,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2078,(R (R Z6999 u28 28) u116 116),Z2078,Z2078⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7743 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z653,Z4688,Z653,Z653⟩,⟨(R Z1600 u91 91),Z6726,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2289 u107 107),Z7197,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z899 90),(R Z5448 u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1825,Z6834,Z1825,Z1825⟩,⟨Z2634,(R Z7381 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z305 7),Z4206,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u118 Z1106 118),Z5645,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u118 Z1966 118),Z6913,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7579,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),Z4502,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1316 90),(R Z5779 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2136,Z7050,Z2136,Z2136⟩,⟨Z3352,Z7772,Z3352,Z3352⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4962 u91 91) u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1659,Z6751,Z1659,Z1659⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7225 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R (R Z5490 u91 91) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1845,Z6856,Z1845,Z1845⟩,⟨Z2669,Z7440,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z326 71),(R Z4332 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z5669,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),Z6937,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z7628 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z550 12),Z4562,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u90 Z1433 90),(R Z5857 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u43 Z2198 43),Z7077,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3437,Z7819,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z742 71),Z5019,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1718,Z6767,Z1718,Z1718⟩,⟨Z2459,(R (R Z7255 u28 28) u116 116),Z2459,Z2459⟩,Z3675⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3878,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5528 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1871,Z6878,Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),Z7465,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4376,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1202,(R Z5698 u117 117),Z1202,Z1202⟩,⟨Z2055,(R Z6972 u28 28),Z2055,Z2055⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7693 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z621,Z4638,Z621,Z621⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6441 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7156 u116 116),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3500⟩,⟨⟨Z794,Z5233,Z794,Z794⟩,⟨Z1753,Z6794,Z1753,Z1753⟩,⟨Z2507,Z7279,Z2507,Z2507⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z5310,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u107 107),Z6817,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2586 u54 54),Z7323,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z269,Z4094,Z269,Z269⟩,⟨(R Z1075 u117 117),Z5598,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1937,Z6900,Z1937,Z1937⟩,⟨(R u127 Z2860 127),Z7514,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4462,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5761,Z1235,Z1235⟩,⟨Z2082,Z7011,Z2082,Z2082⟩,⟨Z3318,(R Z7749 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4698,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6731,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7202,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z5452 u91 91),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1829,Z6838,Z1829,Z1829⟩,⟨Z2656,Z7411,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z312 7),Z4230,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u118 Z1118 118),Z5655,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u7 Z1981 7),Z6920,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u118 Z2920 118),(R Z7593 u28 28),(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨(R Z488 u76 76),Z4507,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5786,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2161 u46 46),Z7056,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3372,(R Z7789 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z4985,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z6755,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2401,Z7234,Z2401,Z2401⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),(R (R Z5499 u91 91) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1851,(R Z6861 u116 116),Z1851,Z1851⟩,⟨Z2677,(R Z7445 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z330 71),(R Z4344 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5683 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z6941,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7639,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z557 12),Z4571,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1458,Z5866,Z1458,Z1458⟩,⟨(R u43 Z2210 43),Z7100,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3445,(R Z7825 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),(R Z5038 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,Z6772,Z1729,Z1729⟩,⟨(R (R Z2475 u46 46) u64 64),Z7265,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3691⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3914 u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1028,Z5544,Z1028,Z1028⟩,⟨Z1893,Z6884,Z1893,Z1893⟩,⟨(R u126 (R u118 Z2815 118) 126),(R Z7472 u116 116),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4396,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1208 u20 20),(R Z5703 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2062,Z6976,Z2062,Z2062⟩,⟨(R (R Z3093 u28 28) u64 64),Z7708,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z629,Z4652,Z629,Z629⟩,⟨Z1553,(R Z6693 u116 116),Z1553,Z1553⟩,⟨(R u12 Z2255 12),(R Z7170 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3517⟩,⟨⟨Z804,Z5252,Z804,Z804⟩,⟨Z1758,Z6800,Z1758,Z1758⟩,⟨(R u57 Z2521 57),Z7287,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z5433 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),Z6822,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2617,(R Z7341 u116 116),Z2617,Z2617⟩⟩,⟨⟨Z288,(R Z4108 u117 117),Z288,Z288⟩,⟨Z1082,Z5610,Z1082,Z1082⟩,⟨(R (R Z1950 u46 46) u54 54),Z6904,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2878,(R Z7520 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z436,Z4476,Z436,Z436⟩,⟨(R u57 Z1253 57),Z5766,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7037,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3326,(R Z7755 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z679,Z4704,Z679,Z679⟩,⟨Z1638,(R Z6738 u28 28),Z1638,Z1638⟩,⟨Z2313,Z7211,Z2313,Z2313⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R Z5466 u91 91),Z932,Z932⟩,⟨Z1833,(R Z6843 u28 28),Z1833,Z1833⟩,⟨(R Z2660 u116 116),Z7418,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4236,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5659 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z6928,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z7608,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z4534,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5833 u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2177,Z7064,Z2177,Z2177⟩,⟨Z3382,Z7800,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),Z4989,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z6759,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2429,(R Z7246 u116 116),Z2429,Z2429⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5506 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1859,Z6866,Z1859,Z1859⟩,⟨(R Z2688 u20 20),(R (R Z7451 u28 28) u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z334,(R (R Z4354 u91 91) u117 117),Z334,Z334⟩,⟨(R u71 Z1171 71),Z5688,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2024,Z6950,Z2024,Z2024⟩,⟨(R u57 Z3020 57),(R Z7648 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4582,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6185,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u43 Z2243 43),(R Z7126 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3452,(R Z7832 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z770 12),Z5049,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1740,(R Z6783 u28 28),Z1740,Z1740⟩,⟨Z2485,Z7269,Z2485,Z2485⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3955,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1041,Z5579,Z1041,Z1041⟩,⟨Z1899,Z6888,Z1899,Z1899⟩,⟨Z2825,Z7482,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4404,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),(R Z5713 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2069,Z6985,Z2069,Z2069⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7728 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z641,Z4662,Z641,Z641⟩,⟨Z1559,Z6716,Z1559,Z1559⟩,⟨Z2259,Z7187,Z2259,Z2259⟩,Z3530⟩,⟨⟨Z808,Z5256,Z808,Z808⟩,⟨Z1762,Z6805,Z1762,Z1762⟩,⟨(R u121 Z2542 121),Z7293,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5273 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u43 Z1779 43),Z6810,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2563,Z7298,Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4064 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,Z5590,Z1051,Z1051⟩,⟨(R Z1921 u117 117),Z6893,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2847 u63 63),Z7503,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z387,Z4430,Z387,Z387⟩,⟨Z1222,Z5738,Z1222,Z1222⟩,⟨Z2075,(R Z6995 u28 28),Z2075,Z2075⟩,⟨(R u127 Z3256 127),(R (R Z7739 u28 28) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z650,(R Z4678 u117 117),Z650,Z650⟩,⟨(R u127 Z1589 127),Z6722,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2280,Z7194,Z2280,Z2280⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R Z5444 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,Z6830,Z1822,Z1822⟩,⟨Z2626,(R Z7358 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z297,(R Z4196 u91 91),Z297,Z297⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5634 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1957,Z6910,Z1957,Z1957⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7559 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z455 12),Z4494,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5772,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2126 121),Z7047,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,(R (R Z7764 u28 28) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4724,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6746 u116 116),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2334,Z7222,Z2334,Z2334⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),(R (R Z5484 u91 91) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1838,Z6849,Z1838,Z1838⟩,⟨Z2665,(R Z7432 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),(R Z4322 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),Z5666,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z6934,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z7620,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4548,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1364 u28 28),Z5850,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u43 Z2193 43),(R Z7072 u28 28),(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3390,(R Z7810 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),Z4999,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z6764,Z1706,Z1706⟩,⟨(R u127 Z2443 127),(R Z7252 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5525,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1868 u116 116),Z6874,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7461,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4362 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1191,(R Z5694 u117 117),Z1191,Z1191⟩,⟨Z2047,Z6962,Z2047,Z2047⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7674,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z609,Z4631,Z609,Z609⟩,⟨Z1487,Z6281,Z1487,Z1487⟩,⟨(R u43 Z2248 43),Z7153,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3472,(R Z7849 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z782,(R (R Z5218 u91 91) u117 117),Z782,Z782⟩,⟨Z1750,Z6789,Z1750,Z1750⟩,⟨(R (R Z2503 u110 110) u128 128),Z7275,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,Z6814,Z1794,Z1794⟩,⟨(R Z2582 u54 54),Z7303,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z265,Z4082,Z265,Z265⟩,⟨(R Z1072 u117 117),(R Z5594 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1925,Z6897,Z1925,Z1925⟩,⟨(R u127 Z2856 127),Z7508,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4450,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1227 84),Z5745,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2079,Z7001,Z2079,Z2079⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7744 u28 28),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z654,(R Z4694 u117 117),Z654,Z654⟩,⟨Z1606,Z6727,Z1606,Z1606⟩,⟨(R (R Z2290 u76 76) u107 107),Z7198,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 (R u84 Z901 84) 90),(R Z5449 u91 91),(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨Z1826,Z6835,Z1826,Z1826⟩,⟨Z2651,Z7384,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z306 7),Z4216,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u118 Z1109 118),(R Z5648 u117 117),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u118 Z1969 118),(R Z6915 u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2907 118),(R Z7588 u28 28),(R u118 Z2907 118),(R u118 Z2907 118)⟩⟩,⟨⟨Z484,Z4504,Z484,Z484⟩,⟨(R u90 Z1317 90),Z5781,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2157 u46 46),(R Z7051 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3353,(R Z7780 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z705,(R Z4964 u91 91),Z705,Z705⟩,⟨(R u1 Z1663 1),Z6752,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7227,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u91 91),(R Z5492 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1846,Z6858,Z1846,Z1846⟩,⟨Z2671,(R Z7442 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z327 71),(R Z4338 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z5670,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),Z6938,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z7634,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4564,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5858 u117 117),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u43 Z2200 43),Z7078,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3439,(R Z7821 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z745 71),Z5034,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,Z6768,Z1723,Z1723⟩,⟨Z2461,Z7258,Z2461,Z2461⟩,Z3677⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3879,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5529,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1879,(R Z6879 u116 116),Z1879,Z1879⟩,⟨(R u126 (R u118 Z2809 118) 126),(R Z7466 u116 116),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4380,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u20 20),Z5699,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2057,Z6973,Z2057,Z2057⟩,⟨Z3071,(R (R Z7695 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z625,Z4642,Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),Z6497,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7158,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3501⟩,⟨⟨Z798,Z5245,Z798,Z798⟩,⟨Z1754,Z6795,Z1754,Z1754⟩,⟨(R u57 Z2509 57),(R Z7281 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5419 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z6818,Z1814,Z1814⟩,⟨(R u118 Z2605 118),Z7325,(R u118 Z2605 118),(R u118 Z2605 118)⟩⟩,⟨⟨Z270,Z4100,Z270,Z270⟩,⟨Z1076,Z5600,Z1076,Z1076⟩,⟨(R (R Z1945 u46 46) u54 54),Z6901,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2868 127),Z7516,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4464,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5763,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z7012,Z2083,Z2083⟩,⟨Z3319,(R Z7750 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4699,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6732,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2294 u76 76),Z7203,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z907 90),(R (R Z5460 u91 91) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1830,(R Z6840 u28 28),Z1830,Z1830⟩,⟨Z2657,(R Z7413 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),Z4232,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u118 Z1121 118),Z5656,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u7 Z1984 7),(R Z6922 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z7595 u28 28) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z496 12),Z4508,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5821,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2162 u46 46),(R Z7058 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3373,Z7791,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4986,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z6756,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u43 Z2402 43),Z7239,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3633⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨(R u84 Z1001 84),(R Z5501 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1853,Z6863,Z1853,Z1853⟩,⟨Z2678,(R Z7446 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z331 71),(R Z4346 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z5684,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z6942,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7641 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4574 u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1461,(R Z5869 u117 117),Z1461,Z1461⟩,⟨(R u43 Z2212 43),Z7104,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3446,Z7827,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),Z5039,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,Z6773,Z1734,Z1734⟩,⟨(R (R Z2477 u46 46) u64 64),Z7266,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3696⟩⟩,⟨⟨⟨Z194,(R Z3915 u91 91),Z194,Z194⟩,⟨Z1030,Z5549,Z1030,Z1030⟩,⟨Z1895,Z6885,Z1895,Z1895⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z7477 u116 116),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4400,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),Z5705,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2064,Z6978,Z2064,Z2064⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7710 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z631,Z4654,Z631,Z631⟩,⟨Z1554,Z6713,Z1554,Z1554⟩,⟨Z2256,Z7175,Z2256,Z2256⟩,Z3519⟩,⟨⟨(R Z805 u76 76),Z5253,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1759,Z6802,Z1759,Z1759⟩,⟨(R u57 Z2522 57),(R Z7288 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z5435 u91 91),Z859,Z859⟩,⟨Z1818,Z6823,Z1818,Z1818⟩,⟨Z2618,(R Z7343 u28 28),Z2618,Z2618⟩⟩,⟨⟨Z291,Z4110,Z291,Z291⟩,⟨Z1088,(R Z5613 u117 117),Z1088,Z1088⟩,⟨Z1951,Z6905,Z1951,Z1951⟩,⟨Z2884,(R Z7522 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z440,Z4484,Z440,Z440⟩,⟨(R u57 Z1254 57),Z5768,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z7038,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3331,(R Z7756 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z680,(R Z4710 u117 117),Z680,Z680⟩,⟨Z1640,Z6741,Z1640,Z1640⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7213 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R Z5467 u91 91),Z935,Z935⟩,⟨Z1834,(R Z6844 u28 28),Z1834,Z1834⟩,⟨(R Z2661 u116 116),Z7419,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4246,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5660,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z6929,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z7612,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z4535,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1352,Z5835,Z1352,Z1352⟩,⟨(R (R Z2183 u110 110) u122 122),Z7068,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3384,(R Z7801 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),Z4991,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z6760,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2430 127),(R Z7248 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),Z5519,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1862,(R Z6867 u116 116),Z1862,Z1862⟩,⟨(R Z2689 u20 20),Z7456,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4356 u91 91) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5689 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z6952,Z2030,Z2030⟩,⟨(R u57 (R u43 Z3021 43) 57),(R (R Z7650 u28 28) u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4584,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6189,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u43 Z2244 43),(R Z7128 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3454,Z7833,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z771 12),(R Z5052 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1741,Z6785,Z1741,Z1741⟩,⟨Z2487,(R Z7270 u116 116),Z2487,Z2487⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3966,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5582 u117 117),Z1044,Z1044⟩,⟨Z1902,Z6889,Z1902,Z1902⟩,⟨Z2826,Z7483,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z367 71),(R Z4408 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1217,Z5714,Z1217,Z1217⟩,⟨Z2070,Z6988,Z2070,Z2070⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7733 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z644,Z4666,Z644,Z644⟩,⟨Z1574,Z6717,Z1574,Z1574⟩,⟨(R u12 Z2260 12),Z7189,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3531⟩,⟨⟨(R Z809 u76 76),Z5258,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1763,Z6806,Z1763,Z1763⟩,⟨(R u121 Z2547 121),Z7294,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5275,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u43 Z1782 43),Z6811,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2570,Z7300,Z2570,Z2570⟩⟩,⟨⟨Z247,Z4068,Z247,Z247⟩,⟨Z1054,Z5591,Z1054,Z1054⟩,⟨(R Z1922 u117 117),Z6894,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2848,Z7504,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z398 1),Z4438,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z5740,Z1224,Z1224⟩,⟨Z2076,(R Z6996 u28 28),Z2076,Z2076⟩,⟨(R u127 Z3257 127),(R Z7741 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z651,Z4682,Z651,Z651⟩,⟨(R u127 Z1594 127),Z6724,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2282,Z7195,Z2282,Z2282⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u84 Z892 84) 90),(R Z5446 u91 91),(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨Z1823,Z6832,Z1823,Z1823⟩,⟨Z2629,Z7363,Z2629,Z2629⟩⟩,⟨⟨Z298,Z4200,Z298,Z298⟩,⟨Z1103,Z5636,Z1103,Z1103⟩,⟨(R u118 Z1962 118),Z6911,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7569,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),Z4495,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u121 Z1279 121),(R Z5775 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z7048,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,(R (R Z7766 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4935,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1657 u128 128),Z6749,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2336,Z7223,Z2336,Z2336⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R Z5485 u91 91),Z943,Z943⟩,⟨Z1839,Z6850,Z1839,Z1839⟩,⟨Z2667,Z7438,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z324 71),(R Z4328 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z5667,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),Z6935,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z7624,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4558,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1365 u28 28),Z5854,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u43 Z2194 43),Z7073,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3433,(R Z7813 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z739 71),Z5000,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z6765,Z1712,Z1712⟩,⟨(R Z2449 u107 107),(R Z7253 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5526,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1869 u116 116),Z6875,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7463,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4364 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,Z5695,Z1197,Z1197⟩,⟨Z2052,Z6964,Z2052,Z2052⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7680 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z615,(R Z4634 u117 117),Z615,Z615⟩,⟨Z1490,Z6333,Z1490,Z1490⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7154,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3489⟩,⟨⟨Z787,(R Z5220 u91 91),Z787,Z787⟩,⟨Z1751,Z6790,Z1751,Z1751⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7276 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z5305,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,Z6815,Z1797,Z1797⟩,⟨Z2584,(R Z7310 u28 28),Z2584,Z2584⟩⟩,⟨⟨Z267,Z4084,Z267,Z267⟩,⟨(R Z1073 u117 117),Z5595,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1928,Z6898,Z1928,Z1928⟩,⟨Z2858,(R Z7510 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z422 65),Z4451,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1228,(R Z5748 u117 117),Z1228,Z1228⟩,⟨Z2080,Z7002,Z2080,Z2080⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7745 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z657,(R Z4695 u117 117),Z657,Z657⟩,⟨Z1614,Z6728,Z1614,Z1614⟩,⟨(R (R Z2291 u76 76) u107 107),Z7199,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),(R (R Z5450 u91 91) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,Z6836,Z1827,Z1827⟩,⟨Z2652,Z7398,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z309 7),Z4222,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u118 Z1112 118),Z5650,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z1972 u110 110),Z6918,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u118 Z2908 118),(R Z7589 u28 28),(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨(R u90 Z485 90),Z4505,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1322 90),(R Z5783 u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2159 u46 46),Z7054,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3357,Z7787,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),Z4977,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z6753,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7228 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),(R (R Z5495 u91 91) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1848,Z6859,Z1848,Z1848⟩,⟨Z2672,Z7443,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z328 71),(R Z4340 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z5681,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z6939,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z7635,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4566,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u84 Z1438 84),Z5860,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u43 Z2204 43),Z7079,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3441,Z7823,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),Z5036,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R Z6769 u28 28),Z1724,Z1724⟩,⟨Z2463,Z7261,Z2463,Z2463⟩,Z3689⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3881,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1023,Z5530,Z1023,Z1023⟩,⟨Z1885,(R Z6881 u116 116),Z1885,Z1885⟩,⟨(R u126 (R u118 Z2812 118) 126),Z7469,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4392,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),Z5700,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2058,Z6974,Z2058,Z2058⟩,⟨Z3079,Z7698,Z3079,Z3079⟩⟩,⟨⟨Z626,Z4644,Z626,Z626⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6525 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2253,(R Z7165 u116 116),Z2253,Z2253⟩,Z3505⟩,⟨⟨Z799,Z5248,Z799,Z799⟩,⟨Z1755,Z6797,Z1755,Z1755⟩,⟨(R u57 Z2512 57),Z7283,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R (R Z5427 u91 91) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),(R Z6819 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7329,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z271,Z4102,Z271,Z271⟩,⟨Z1077,Z5606,Z1077,Z1077⟩,⟨(R (R Z1948 u46 46) u54 54),Z6902,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2869 127),Z7517,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4470,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z5764 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7023,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3321,(R (R Z7752 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4702,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6733,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2295,Z7204,Z2295,Z2295⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z910 90),(R Z5462 u91 91),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1831,(R Z6841 u28 28),Z1831,Z1831⟩,⟨Z2658,Z7416,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z4234,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),Z5657,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z6923,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2935 57),Z7598,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u43 (R u12 Z497 12) 43),Z4514,(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5826,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2166,Z7059,Z2166,Z2166⟩,⟨Z3376,Z7798,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),(R Z4987 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z6757,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u43 Z2406 43),Z7243,(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3635⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨(R u84 Z1002 84),(R (R Z5503 u91 91) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1855,Z6864,Z1855,Z1855⟩,⟨Z2680,(R Z7449 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z332 71),(R Z4350 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z5685,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z6943,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7646 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4576 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1464,Z6041,Z1464,Z1464⟩,⟨(R u43 Z2213 43),(R Z7108 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3449,(R Z7828 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z758,Z5040,Z758,Z758⟩,⟨Z1735,Z6780,Z1735,Z1735⟩,⟨(R Z2479 u64 64),Z7267,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3935,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5570,Z1032,Z1032⟩,⟨Z1897,Z6886,Z1897,Z1897⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7479,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4402,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1212,Z5709,Z1212,Z1212⟩,⟨Z2067,(R Z6980 u116 116),Z2067,Z2067⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7716 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z632,Z4655,Z632,Z632⟩,⟨Z1556,Z6714,Z1556,Z1556⟩,⟨(R u12 Z2257 12),Z7176,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3524⟩,⟨⟨(R Z806 u76 76),(R Z5254 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1760,Z6803,Z1760,Z1760⟩,⟨(R u121 Z2535 121),(R Z7290 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5439 u91 91) u117 117),Z864,Z864⟩,⟨Z1819,Z6826,Z1819,Z1819⟩,⟨Z2619,Z7344,Z2619,Z2619⟩⟩,⟨⟨Z294,Z4112,Z294,Z294⟩,⟨(R (R Z1098 u30 30) u54 54),Z5615,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u118 Z1953 118),Z6906,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2885,Z7532,Z2885,Z2885⟩⟩,⟨⟨(R u12 Z441 12),Z4486,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R Z1256 u26 26),Z5769,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u121 Z2115 121),Z7040,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3333,(R Z7759 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z683,(R Z4714 u117 117),Z683,Z683⟩,⟨Z1649,Z6743,Z1649,Z1649⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7217 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R (R Z5469 u91 91) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1835,(R Z6845 u28 28),Z1835,Z1835⟩,⟨(R Z2662 u116 116),Z7420,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5661,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R Z6930 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z7613,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4540 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1355,Z5841,Z1355,Z1355⟩,⟨(R (R Z2185 u110 110) u122 122),Z7069,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3385,Z7804,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4992,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z6761,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2435 127),(R Z7249 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),Z5521,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1865 u116 116),Z6868,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2691 u20 20),Z7457,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4358 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5690,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z6953,Z2041,Z2041⟩,⟨(R u57 Z3022 57),Z7653,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4624,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6209,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u43 Z2245 43),(R Z7133 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3455,Z7837,Z3455,Z3455⟩⟩,⟨⟨Z774,Z5054,Z774,Z774⟩,⟨Z1743,Z6786,Z1743,Z1743⟩,⟨Z2489,Z7272,Z2489,Z2489⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3967,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,Z5584,Z1046,Z1046⟩,⟨Z1908,Z6890,Z1908,Z1908⟩,⟨Z2828,(R Z7484 u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z368 71),Z4412,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),Z5715,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2071,(R Z6990 u116 116),Z2071,Z2071⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7734 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z646,Z4668,Z646,Z646⟩,⟨(R Z1578 u63 63),Z6718,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u12 Z2261 12),Z7191,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3534⟩,⟨⟨(R Z810 u76 76),Z5266,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1764,Z6807,Z1764,Z1764⟩,⟨(R u121 Z2548 121),Z7295,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3764,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),Z5290,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,Z6812,Z1788,Z1788⟩,⟨Z2576,Z7301,Z2576,Z2576⟩⟩,⟨⟨Z261,Z4074,Z261,Z261⟩,⟨Z1060,Z5592,Z1060,Z1060⟩,⟨(R Z1923 u117 117),Z6895,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2849 u63 63),Z7506,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4442,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1225 84),Z5741,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2077,(R Z6997 u28 28),Z2077,Z2077⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7742 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z652,Z4686,Z652,Z652⟩,⟨(R u127 Z1595 127),Z6725,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2285,Z7196,Z2285,Z2285⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z895 90),(R Z5447 u91 91),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1824,Z6833,Z1824,Z1824⟩,⟨Z2632,Z7373,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z4204,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,Z5641,Z1105,Z1105⟩,⟨Z1963,Z6912,Z1963,Z1963⟩,⟨(R (R Z2902 u54 54) u64 64),Z7572,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4498 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u121 Z1280 121),Z5777,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u107 107),Z7049,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3351,(R (R Z7768 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4954 u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6750,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2339,Z7224,Z2339,Z2339⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R Z5486 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1843,(R Z6854 u116 116),Z1843,Z1843⟩,⟨Z2668,Z7439,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z325 71),(R Z4330 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5668 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),(R Z6936 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),Z7627,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4560,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5855,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u43 Z2196 43),Z7075,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3434,(R Z7815 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z740 71),Z5010,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1717,Z6766,Z1717,Z1717⟩,⟨Z2454,(R Z7254 u28 28),Z2454,Z2454⟩,Z3672⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨(R (R u84 Z1020 84) u116 116),Z5527,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1870 u116 116),(R Z6876 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7464,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4374,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,Z5696,Z1198,Z1198⟩,⟨Z2053,Z6968,Z2053,Z2053⟩,⟨(R u121 Z3046 121),(R Z7688 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,(R Z4636 u117 117),Z620,Z620⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6341 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u43 Z2250 43),Z7155,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3498⟩,⟨⟨Z788,Z5223,Z788,Z788⟩,⟨Z1752,(R Z6791 u116 116),Z1752,Z1752⟩,⟨(R (R Z2506 u110 110) u128 128),Z7278,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z5308 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1803,(R Z6816 u116 116),Z1803,Z1803⟩,⟨(R Z2585 u54 54),(R Z7322 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z268,Z4092,Z268,Z268⟩,⟨(R Z1074 u117 117),Z5596,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1931,(R Z6899 u116 116),Z1931,Z1931⟩,⟨(R u127 Z2859 127),Z7513,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4458,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,Z5750,Z1232,Z1232⟩,⟨Z2081,Z7003,Z2081,Z2081⟩,⟨Z3317,(R (R Z7746 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z663,(R Z4696 u117 117),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6730,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7200 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3575⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z5451 u91 91),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1828,(R Z6837 u116 116),Z1828,Z1828⟩,⟨Z2655,Z7407,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z310 7),Z4224,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,Z5653,Z1114,Z1114⟩,⟨Z1977,Z6919,Z1977,Z1977⟩,⟨Z2914,(R Z7591 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u90 Z486 90),Z4506,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1328 90),(R Z5784 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2160,Z7055,Z2160,Z2160⟩,⟨Z3359,Z7788,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),Z4979,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z6754 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7232,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),(R Z5497 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1849,Z6860,Z1849,Z1849⟩,⟨Z2674,(R Z7444 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z329 71),(R Z4342 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z5682,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z6940,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7638,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z555 12),Z4570,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1447,(R Z5864 u117 117),Z1447,Z1447⟩,⟨(R u43 Z2207 43),(R Z7080 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3443,Z7824,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),Z5037,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,Z6770,Z1726,Z1726⟩,⟨Z2472,(R Z7263 u116 116),Z2472,Z2472⟩,Z3690⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3899,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1025,Z5540,Z1025,Z1025⟩,⟨Z1888,(R Z6883 u116 116),Z1888,Z1888⟩,⟨(R u126 (R u118 Z2813 118) 126),Z7470,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4394,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1207 u20 20),(R Z5702 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2061,Z6975,Z2061,Z2061⟩,⟨(R Z3092 u64 64),Z7699,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z628,Z4650,Z628,Z628⟩,⟨(R Z1499 u125 125),(R Z6645 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2254,(R Z7168 u116 116),Z2254,Z2254⟩,Z3506⟩,⟨⟨Z800,Z5250,Z800,Z800⟩,⟨Z1756,Z6799,Z1756,Z1756⟩,⟨(R u57 Z2518 57),(R Z7285 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5429 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),Z6820,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2613,(R Z7333 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z287,Z4103,Z287,Z287⟩,⟨Z1079,Z5609,Z1079,Z1079⟩,⟨(R (R Z1949 u46 46) u54 54),Z6903,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2874 u117 117),Z7518,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4474,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),Z5765,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2089 57),(R Z7029 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,(R Z7754 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4703,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6737,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2310,Z7209,Z2310,Z2310⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z5465 u91 91),Z917,Z917⟩,⟨Z1832,(R Z6842 u28 28),Z1832,Z1832⟩,⟨Z2659,Z7417,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z4235,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z5658,Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z6925,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z7599,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4530,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5830,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2171,Z7061,Z2171,Z2171⟩,⟨Z3378,Z7799,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),Z4988,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z6758,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2425 u63 63),Z7244,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5504 u91 91) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1857,Z6865,Z1857,Z1857⟩,⟨Z2683,(R Z7450 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z333 71),(R Z4352 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z5687,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),(R Z6944 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7647 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4578,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6173,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2242,(R Z7118 u28 28),Z2242,Z2242⟩,⟨Z3451,(R Z7830 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u12 Z764 12),Z5045,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1739,Z6782,Z1739,Z1739⟩,⟨(R (R Z2480 u46 46) u64 64),Z7268,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3947,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z5575,Z1038,Z1038⟩,⟨Z1898,Z6887,Z1898,Z1898⟩,⟨(R u118 (R Z2821 u117 117) 118),(R Z7481 u116 116),(R u118 (R Z2821 u117 117) 118),(R u118 (R Z2821 u117 117) 118)⟩⟩,⟨⟨(R u71 Z365 71),Z4403,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1213 84),Z5710,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2068,Z6983,Z2068,Z2068⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7725 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z635,(R Z4658 u117 117),Z635,Z635⟩,⟨Z1558,Z6715,Z1558,Z1558⟩,⟨(R u12 Z2258 12),(R Z7178 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3527⟩,⟨⟨(R Z807 u76 76),Z5255,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1761,(R Z6804 u116 116),Z1761,Z1761⟩,⟨(R u121 Z2541 121),(R Z7292 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R Z5441 u91 91),Z883,Z883⟩,⟨Z1820,(R Z6827 u116 116),Z1820,Z1820⟩,⟨Z2620,(R Z7353 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z295,Z4114,Z295,Z295⟩,⟨(R (R Z1100 u30 30) u54 54),Z5630,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1954,(R Z6907 u28 28),Z1954,Z1954⟩,⟨Z2888,Z7533,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z444 12),Z4490,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5770 u117 117),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2117 121),Z7042,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,(R (R Z7761 u28 28) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z689,(R Z4716 u117 117),Z689,Z689⟩,⟨(R (R Z1654 u94 94) u128 128),Z6744,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7218,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R Z5470 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1836,(R (R Z6846 u28 28) u116 116),Z1836,Z1836⟩,⟨(R Z2663 u116 116),(R Z7421 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4316 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5664,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z6932,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z7615,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4542,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1358,Z5845,Z1358,Z1358⟩,⟨(R (R Z2187 u110 110) u122 122),Z7070,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3386,Z7808,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4995,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z6762 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2437 127),(R Z7250 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),Z5522,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1866,Z6869,Z1866,Z1866⟩,⟨Z2735,Z7458,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),(R Z4359 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5691,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2042,Z6955,Z2042,Z2042⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7654,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4626,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1484,Z6217,Z1484,Z1484⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7145,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3456,(R Z7844 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z775 12),(R Z5210 u91 91),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1746,Z6787,Z1746,Z1746⟩,⟨Z2498,Z7273,Z2498,Z2498⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4056,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,Z5587,Z1049,Z1049⟩,⟨Z1919,(R Z6891 u28 28),Z1919,Z1919⟩,⟨Z2829,(R Z7488 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z369 71),Z4416,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1220 84),Z5730,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2073,(R Z6992 u28 28),Z2073,Z2073⟩,⟨(R u127 Z3254 127),(R Z7735 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z647,Z4674,Z647,Z647⟩,⟨(R u127 Z1583 127),Z6719,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u12 Z2262 12),(R Z7192 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3545⟩,⟨⟨Z811,Z5269,Z811,Z811⟩,⟨Z1765,(R Z6808 u28 28),Z1765,Z1765⟩,⟨(R Z2556 u117 117),Z7296,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34323 ok34323)
