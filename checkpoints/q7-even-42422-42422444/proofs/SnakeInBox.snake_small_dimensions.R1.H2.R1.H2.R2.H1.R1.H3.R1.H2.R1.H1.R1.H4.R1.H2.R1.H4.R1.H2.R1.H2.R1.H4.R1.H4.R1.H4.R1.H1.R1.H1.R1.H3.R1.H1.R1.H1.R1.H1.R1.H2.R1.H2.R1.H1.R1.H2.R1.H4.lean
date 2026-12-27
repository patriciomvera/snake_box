import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s30153 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94563771711512) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 1026926275271098432) (lf 11611185285) (lf 11611185285)) (node (lf 14295801989) (lf 134701315325990) (lf 14295801989) (lf 14295801989)) (lf 1974385)) (node (node (lf 42333143932933) (lf 7822194192156302082076) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915728511117) (lf 1080983764853276758) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 1103500669249847366) (lf 7449862223) (lf 7449862223)) (lf 7449862207)) (node (node (lf 46731190542357) (lf 9150449846254446313516) (lf 46731190542357) (lf 46731190542357)) (node (lf 1532083) (lf 1130507969201946632) (lf 1532083) (lf 1532083)) (node (lf 53332287348761) (lf 666609717644263436) (lf 53332287348761) (lf 53332287348761)) (lf 3227973)) (node (node (lf 846764701413179532) (lf 8265123228703135580212) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362592315) (lf 1130500273559961622) (lf 4362592315) (lf 4362592315)) (node (lf 57731139264581) (lf 8781388857392947822624) (lf 57731139264581) (lf 57731139264581)) (lf 105562176667712))) (node (node (node (lf 1204359) (lf 1080966172666970136) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 1026932871938097228) (lf 15503581351) (lf 15503581351)) (node (lf 1630405) (lf 1103512761998884906) (lf 1630405) (lf 1630405)) (lf 2023669)) (node (node (lf 253963) (lf 8043645193033766928412) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 1117024657037197398) (lf 4228243495) (lf 4228243495)) (node (lf 1843405) (lf 134705073422430) (lf 1843405) (lf 1843405)) (lf 3260681)) (node (node (lf 954862087519248530) (lf 1008900880974135340) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857884217955877012) (lf 1130494775330652172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909905995) (lf 7969714097152671875092) (lf 52232909905995) (lf 52232909905995)) (lf 3211625)) (node (node (lf 14966579351) (lf 1116991671688314932) (lf 14966579351) (lf 14966579351)) (node (lf 4362469408) (lf 1130494776672829472) (lf 4362469408) (lf 4362469408)) (node (lf 57731273252903) (lf 7969885240535582031904) (lf 57731273252903) (lf 57731273252903)) (lf 1035944471588290644))) (node (node (node (lf 4630683653) (lf 1035944469373550616) (lf 4630683653) (lf 4630683653)) (node (lf 101166211170440) (lf 9150666036628746534988) (lf 101166211170440) (lf 101166211170440)) (node (lf 99739700883462732043010058) (lf 134701986414640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2040053)) (node (node (lf 1187857) (lf 1008892084881113116) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 1035951066711900256) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 828750301493461000) (lf 14295916739) (lf 14295916739)) (lf 3162391)) (node (node (lf 48929945346057) (lf 1116987273641803820) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974287171734) (lf 1103464382010146836) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123710025195727) (lf 828750302432985110) (lf 123710025195727) (lf 123710025195727)) (lf 126452897726488)) (node (node (lf 106113677893777) (lf 1116994970223034426) (lf 106113677893777) (lf 106113677893777)) (node (lf 4765294659) (lf 137999447556128) (lf 4765294659) (lf 4765294659)) (node (lf 1621361843598311524) (lf 882806693175001126) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 1035947767908483083))) (node (node (node (lf 1122439) (lf 1026943867054456856) (lf 1122439) (lf 1122439)) (node (lf 102266125508770) (lf 8855446078252865290324) (lf 102266125508770) (lf 102266125508770)) (node (lf 15906480331) (lf 1130512370872401982) (lf 15906480331) (lf 15906480331)) (lf 66528373178456)) (node (node (lf 1450129) (lf 1035913683316555804) (lf 1450129) (lf 1450129)) (node (lf 132504104607917) (lf 1130480481410842632) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070629994644) (lf 8191246156226359771144) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3326247)) (node (node (lf 119859250970780) (lf 8855355988668131672116) (lf 119859250970780) (lf 119859250970780)) (node (lf 3959832618) (lf 1103492969312894996) (lf 3959832618) (lf 3959832618)) (node (lf 15101321377) (lf 891813891356016662) (lf 15101321377) (lf 15101321377)) (lf 981883683873701940)) (node (node (lf 11476967587) (lf 9150503900445091135552) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 134701181108260) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 999917876880851032) (lf 1957999) (lf 1957999)) (lf 1080990361923141643)))) (node (node (node (node (lf 286727) (lf 1116987273641295896) (lf 286727) (lf 286727)) (node (lf 15369281669) (lf 9150620994035402981440) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 1103478677137915946) (lf 125907840311429) (lf 125907840311429)) (lf 7584202800)) (node (node (lf 81000834017446539126980612) (lf 7527082315773431414812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 123152416637014) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1958095) (lf 138001997692998) (lf 1958095) (lf 1958095)) (lf 7382745150)) (node (node (lf 46732801187861) (lf 8486421102795223040044) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 1130514566271811592) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 7969669056758351577100) (lf 66526426865689) (lf 66526426865689)) (lf 3227975)) (node (node (lf 6375612447) (lf 9150566944242804670516) (lf 6375612447) (lf 6375612447)) (node (lf 12953575611) (lf 1103489670912180246) (lf 12953575611) (lf 12953575611)) (node (lf 57181383442468) (lf 747685506053357600) (lf 57181383442468) (lf 57181383442468)) (lf 1080969472745799744))) (node (node (node (lf 1597587) (lf 1026926274868150296) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 8412724216084984234060) (lf 12416508069) (lf 12416508069)) (node (lf 1630345) (lf 1103486374122078256) (lf 1630345) (lf 1630345)) (lf 2007219)) (node (node (lf 81605370723245044590002182) (lf 9150449837458353291292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8855446081551400173658) (lf 11879702695) (lf 11879702695)) (node (lf 15101173905) (lf 5460866824533992112136) (lf 15101173905) (lf 15101173905)) (lf 3195149)) (node (node (lf 1237015) (lf 981879283881033772) (lf 1237015) (lf 1237015)) (node (lf 12819308711) (lf 1130500272888872972) (lf 12819308711) (lf 12819308711)) (node (lf 6107578442) (lf 828753600833699860) (lf 6107578442) (lf 6107578442)) (lf 3285391)) (node (node (lf 35736342732825) (lf 864793390150582330) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691389089) (lf 134702523744288) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143297191) (lf 7969903254934091546656) (lf 131407143297191) (lf 131407143297191)) (lf 1117009264881107028))) (node (node (node (lf 11074084997) (lf 119852807929880) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 1035944469373567060) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982156300482) (lf 138001461477438) (lf 981897982156300482) (lf 981897982156300482)) (lf 2023543)) (node (node (lf 2214731785) (lf 1116978477548617756) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 1117015860944126048) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 828753600028393480) (lf 1744981) (lf 1744981)) (lf 3293463)) (node (node (lf 48930482233353) (lf 9150422829054728552500) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622837) (lf 1103472078591655956) (lf 16711622837) (lf 16711622837)) (node (lf 123160269373598) (lf 7305649325995941199894) (lf 123160269373598) (lf 123160269373598)) (lf 136347495104523)) (node (node (lf 864779649745649808) (lf 1008908578226700346) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624713411) (lf 1130496975964553252) (lf 13624713411) (lf 13624713411)) (node (lf 58830516477995) (lf 999900283486847014) (lf 58830516477995) (lf 58830516477995)) (lf 1035951066443415563))) (node (node (node (lf 1122313) (lf 1035953265466703896) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 8855464092651374805076) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 1130525565012131902) (lf 130305886871693) (lf 130305886871693)) (lf 136905708437688)) (node (node (lf 10134659219) (lf 9150666010240467468316) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 1130485978969063432) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106488855) (lf 5903624713299868942348) (lf 48934106488855) (lf 48934106488855)) (lf 3309867)) (node (node (lf 18143888187405) (lf 8265096207105371308084) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 1130525562193559572) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6913040483) (lf 8781532967083465801750) (lf 6913040483) (lf 6913040483)) (lf 1035926877187244043)) (node (node (lf 12013887651) (lf 981890277923536960) (lf 12013887651) (lf 12013887651)) (node (lf 11953940561512599404548) (lf 1130496976098770982) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211023) (lf 1071978769453793374) (lf 7584211023) (lf 7584211023)) (lf 136347495776267)))) (node (node (node (node (lf 286739) (lf 1026919677798285336) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 954875276960628812) (lf 1368103) (lf 1368103)) (node (lf 12027664488512300269574) (lf 1130507971483648042) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132507124990128)) (node (node (lf 774704907479523460) (lf 810733701947621404) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 125351439925334) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 1130525565817438282) (lf 14966972615) (lf 14966972615)) (lf 3227907)) (node (node (lf 117108525670547) (lf 8043735273822407524396) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557179412) (lf 134699302060040) (lf 3557179412) (lf 3557179412)) (node (lf 12691900407449987498008) (lf 101164465848332) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3162443)) (node (node (lf 1319071) (lf 8486529193584326639668) (lf 1319071) (lf 1319071)) (node (lf 12953575583) (lf 1130514567211335702) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260036) (lf 891813892027105312) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1008918475777507404))) (node (node (node (lf 872488965) (lf 1008918473160097816) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 8486529206778466173004) (lf 12416508041) (lf 12416508041)) (node (lf 14564237449) (lf 1103490772168654896) (lf 14564237449) (lf 14564237449)) (lf 2023603)) (node (node (lf 1695889) (lf 9150503880653881835548) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 9150612001129799385178) (lf 12819226795) (lf 12819226795)) (node (lf 1974417) (lf 7969660047360073564168) (lf 1974417) (lf 1974417)) (lf 3211535)) (node (node (lf 10256777031044749778950) (lf 9150593961442522431532) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819259559) (lf 1103490769752735756) (lf 12819259559) (lf 12819259559)) (node (lf 1126021967331868874) (lf 891813891221798932) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3187075)) (node (node (lf 53330676293657) (lf 954865382698156090) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557105825) (lf 1103489671583268896) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108012517094375590) (lf 1071944679627227168) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 125353386082390))) (node (node (node (lf 11074183301) (lf 7114244120) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 8265123246295321624660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119860593516738) (lf 138002266783818) (lf 119860593516738) (lf 119860593516738)) (lf 974951)) (node (node (lf 10805715085) (lf 9150566931048665137180) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 9150621013826612281444) (lf 11879702701) (lf 11879702701)) (node (lf 46734747664404) (lf 7969786148149640167432) (lf 46734747664404) (lf 46734747664404)) (lf 3244321)) (node (node (lf 14698127507) (lf 864790091615698996) (lf 14698127507) (lf 14698127507)) (node (lf 12953526453) (lf 1103478675661520916) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 7969741119849947774998) (lf 1843297) (lf 1843297)) (lf 85770967531548)) (node (node (lf 1008911880453079184) (lf 9150611983537613340730) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161600707) (lf 1103486373316771876) (lf 14161600707) (lf 14161600707)) (node (lf 58830449360938) (lf 101166479114282) (lf 58830449360938) (lf 58830449360938)) (lf 1035953267681312868))) (node (node (node (lf 1188963496369373188) (lf 126450951569432) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26391299309580) (lf 9150621005030519259220) (lf 26391299309580) (lf 26391299309580)) (node (lf 130305886822541) (lf 1130534361105285182) (lf 130305886822541) (lf 130305886822541)) (lf 2056379)) (node (node (lf 1237139) (lf 810742498040643628) (lf 1237139) (lf 1237139)) (node (lf 3557187619) (lf 1103473177297993736) (lf 3557187619) (lf 3557187619)) (node (lf 4353854988144777773126) (lf 6493920523659648335884) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3260721)) (node (node (lf 17594132365324) (lf 8855392017465150701620) (lf 17594132365324) (lf 17594132365324)) (node (lf 12685107357) (lf 1130534358286712852) (lf 12685107357) (lf 12685107357)) (node (lf 7181459491) (lf 8781541974282720559126) (lf 7181459491) (lf 7181459491)) (lf 1116991672695062580)) (node (node (lf 55528894341157) (lf 1080969471202082880) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295802051) (lf 138001058676774) (lf 14295802051) (lf 14295802051)) (node (lf 110620845065368920025317422) (lf 8781650089261079969866) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85767678558232)))) (node (node (node (node (lf 1106053) (lf 1116991671687872536) (lf 1106053) (lf 1106053)) (node (lf 1324114368627269638) (lf 954875278302806092) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13893165251) (lf 1130514568553513002) (lf 13893165251) (lf 13893165251)) (lf 811091)) (node (node (lf 918828892453707908) (lf 8412553052910864777244) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449485359) (lf 1080990361923141718) (lf 7449485359) (lf 7449485359)) (node (lf 15101190349) (lf 1130534361910591562) (lf 15101190349) (lf 15101190349)) (lf 3318163)) (node (node (lf 117110136348821) (lf 954857686116761644) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 1130484879725854732) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885013) (lf 7453160227091591118868) (lf 16711885013) (lf 16711885013)) (lf 3227993)) (node (node (lf 1302679) (lf 1035926877456089140) (lf 1302679) (lf 1302679)) (node (lf 1581121) (lf 137998776467478) (lf 1581121) (lf 1581121)) (node (lf 1099008066820014244) (lf 1071957877122252832) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 116557292945492))) (node (node (node (lf 1409392645) (lf 116554004594712) (lf 1409392645) (lf 1409392645)) (node (lf 12416589961) (lf 8855473095452583051340) (lf 12416589961) (lf 12416589961)) (node (lf 50033081294923) (lf 1103500667773452336) (lf 50033081294923) (lf 50033081294923)) (lf 1859795)) (node (node (lf 1433759) (lf 954848890023739420) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 1117012562409242714) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 828744803935240200) (lf 5839167571) (lf 5839167571)) (lf 3326223)) (node (node (lf 13745439023113) (lf 1035922479409578028) (lf 13745439023113) (lf 13745439023113)) (node (lf 855785096216887446) (lf 134699570495500) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510338135) (lf 1071957876316946452) (lf 6510338135) (lf 6510338135)) (lf 116557292929048)) (node (node (lf 87046201075363972919787536) (lf 1008908577555529786) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 869299194305052832) (lf 1103500666699710496) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 66527500755045) (lf 828755801064947750) (lf 66527500755045) (lf 66527500755045)) (lf 136348502523990))) (node (node (node (lf 73735) (lf 1026940568519524376) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 9150566961834990714964) (lf 102816082649251) (lf 102816082649251)) (node (lf 5167988748) (lf 16845832296) (lf 5167988748) (lf 5167988748)) (lf 2040055)) (node (node (lf 11879456905) (lf 9150593952646429409308) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 1117019159479009382) (lf 12953460909) (lf 12953460909)) (node (lf 1098997070630109380) (lf 999900281473581064) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3211559)) (node (node (lf 14698373279) (lf 8265060178308352278580) (lf 14698373279) (lf 14698373279)) (node (lf 34638576115755) (lf 1130507970007253012) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510329888) (lf 7969759134248457289750) (lf 6510329888) (lf 6510329888)) (lf 1116987274648551468)) (node (node (lf 2885984291) (lf 1080966172667363386) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 1103492970386636836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676941) (lf 972881985465417790) (lf 15906676941) (lf 15906676941)) (lf 1117018059967332363))) (node (node (node (lf 106507) (lf 136347495776280) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 1008926169741606998) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 1130525565414785092) (lf 6375989323) (lf 6375989323)) (lf 2007229)) (node (node (lf 1728659) (lf 9150422824656682041388) (lf 1728659) (lf 1728659)) (node (lf 1482931) (lf 1130500272620437512) (lf 1482931) (lf 1482931)) (node (lf 53332287348821) (lf 7305577262904345001996) (lf 53332287348821) (lf 53332287348821)) (lf 3309887)) (node (node (lf 12684861589) (lf 1026919677798563892) (lf 12684861589) (lf 12684861589)) (node (lf 12685058221) (lf 1103473178237517846) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 8781623039076013375510) (lf 15504007363) (lf 15504007363)) (lf 1116994970222804999)) (node (node (lf 15369281699) (lf 9150566950839874437184) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 1130512369261789222) (lf 125908377182403) (lf 125908377182403)) (lf 1080995317645164718) (lf 1080949679992307736))))) (node (node (node (node (node (lf 155653) (lf 1008900880973791256) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 9150611986836148224064) (lf 15369347237) (lf 15369347237)) (node (lf 15369543813) (lf 137999850209318) (lf 15369543813) (lf 15369543813)) (lf 62129856913457)) (node (node (lf 42334217805837) (lf 8412490002516081475612) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 1117012562409111638) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695947) (lf 1103503967784779846) (lf 1695947) (lf 1695947)) (lf 7919747166)) (node (node (lf 29138736029701) (lf 918828887755554860) (lf 29138736029701) (lf 29138736029701)) (node (lf 1466531) (lf 1103489669972656136) (lf 1466531) (lf 1466531)) (node (lf 66526426882073) (lf 8781316788803793485836) (lf 66526426882073) (lf 66526426882073)) (lf 3342661)) (node (node (lf 1302559) (lf 8412697181293080428596) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 134702523662358) (lf 4362592303) (lf 4362592303)) (node (lf 57731139264549) (lf 828753601639006240) (lf 57731139264549) (lf 57731139264549)) (lf 1026926277217255488))) (node (node (node (lf 1335431) (lf 1116994970222805016) (lf 1335431) (lf 1335431)) (node (lf 1892519) (lf 112157300277324) (lf 1892519) (lf 1892519)) (node (lf 14564253893) (lf 1130534359763107882) (lf 14564253893) (lf 14564253893)) (lf 2056437)) (node (node (lf 385055) (lf 8412580074508629049372) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 8412724223781565628506) (lf 7449468967) (lf 7449468967)) (node (lf 1974477) (lf 138003608305758) (lf 1974477) (lf 1974477)) (lf 3293449)) (node (node (lf 954862087049461892) (lf 1035922479141011500) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424645268) (lf 1103475376589717516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51683154083914) (lf 8191075026037589147668) (lf 51683154083914) (lf 51683154083914)) (lf 3228009)) (node (node (lf 14966841503) (lf 9150666023434607001652) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421873) (lf 1130496975696117792) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 8191246169420499304480) (lf 61029808136231) (lf 61029808136231)) (lf 1035944469373550603))) (node (node (node (lf 4630814725) (lf 116555346771992) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275464) (lf 981901273039814740) (lf 101166882275464) (lf 101166882275464)) (node (lf 99740291233317385788735498) (lf 138000521297968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007269)) (node (node (lf 1140957193) (lf 1026906483659030556) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 8855473106447699329120) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 7969714090555602108424) (lf 14295916691) (lf 14295916691)) (lf 3211543)) (node (node (lf 18143619751945) (lf 9150666019036560490540) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989973884518550) (lf 1130485979774369812) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123710025195679) (lf 7969714098252183502870) (lf 123710025195679) (lf 123710025195679)) (lf 126450682494987)) (node (node (lf 123705863938193) (lf 981886980462428218) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 1130534359092019232) (lf 5033730115) (lf 5033730115)) (node (lf 1621361844068098150) (lf 891813892429758502) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1117012562409111559))) (node (node (node (lf 1237127) (lf 1035951066443415576) (lf 1237127) (lf 1237127)) (node (lf 102266259726498) (lf 9150593983432754987092) (lf 102266259726498) (lf 102266259726498)) (node (lf 13758980237) (lf 1130514569895690302) (lf 13758980237) (lf 13758980237)) (lf 8121139304)) (node (node (lf 1204243) (lf 9150620974244193681436) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 1103463281693196296) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721031) (lf 8781541966586139164680) (lf 52232775721031) (lf 52232775721031)) (lf 3162411)) (node (node (lf 119859250954386) (lf 9150503893848021368884) (lf 119859250954386) (lf 119859250954386)) (node (lf 12819325107) (lf 1130514567077117972) (lf 12819325107) (lf 12819325107)) (node (lf 15101272225) (lf 972878684648833046) (lf 15101272225) (lf 15101272225)) (lf 1008905281637974068)) (node (node (lf 12013838499) (lf 8043735284817523802176) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150469) (lf 137999715991588) (lf 55530505150469) (lf 55530505150469)) (node (lf 62129856929895) (lf 118759604682840) (lf 62129856929895) (lf 62129856929895)) (lf 1117019160485757030)))) (node (node (node (node (lf 155659) (lf 954862082686615576) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 1080969471202246720) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 1130500274902138922) (lf 125908377182341) (lf 125908377182341)) (lf 7584153648)) (node (node (lf 95118293049477) (lf 7822230220953321111580) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 1080987063388209238) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 1103512763877933126) (lf 13893198023) (lf 13893198023)) (lf 3187075)) (node (node (lf 83417800140907063963435012) (lf 918828889097732140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 1103500665089097736) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 7010483400919983849484) (lf 66526963769369) (lf 66526963769369)) (lf 3260743)) (node (node (lf 4228112407) (lf 8412724202890844700724) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 1103490770423824406) (lf 106115691405487) (lf 106115691405487)) (node (lf 55531914428452) (lf 8781397864592202580000) (lf 55531914428452) (lf 55531914428452)) (lf 1116998269764829248))) (node (node (node (lf 1597603) (lf 105560230330392) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 1008918473831350348) (lf 11208532105) (lf 11208532105)) (node (lf 14564253833) (lf 1130507971886301232) (lf 14564253833) (lf 14564253833)) (lf 2056439)) (node (node (lf 1187975) (lf 8412634117704157593628) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 9150593986731289870426) (lf 12819243183) (lf 12819243183)) (node (lf 16174915729) (lf 5534689829625983565832) (lf 16174915729) (lf 16174915729)) (lf 3244301)) (node (node (lf 10256524826167014998022) (lf 9150566939844758159404) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308695) (lf 134702523580428) (lf 12819308695) (lf 12819308695)) (node (lf 14967070931) (lf 7453250299084138692628) (lf 14967070931) (lf 14967070931)) (lf 3309935)) (node (node (lf 53328528777241) (lf 9150449853951027707962) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691323553) (lf 138001058627616) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846534) (lf 8191327234213792120864) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1117009263874179083))) (node (node (node (lf 10000375941) (lf 123151745466392) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 116555346788436) (lf 58827026571307) (lf 58827026571307)) (node (lf 113263389532354) (lf 134703329247300) (lf 113263389532354) (lf 113263389532354)) (lf 991351)) (node (node (lf 3288473609) (lf 8265123215508996046876) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 9150666047623862812768) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 7305658325498614562824) (lf 48933972254741) (lf 48933972254741)) (lf 3326231)) (node (node (lf 12550660253) (lf 7822284277342989189172) (lf 12550660253) (lf 12550660253)) (node (lf 1581241) (lf 1103473178103300116) (lf 1581241) (lf 1581241)) (node (lf 1008928926708908190) (lf 7969732112650693017622) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 85770967367708)) (node (node (lf 1008894837821505680) (lf 9150593969139103825978) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161584323) (lf 1103478676735262756) (lf 14161584323) (lf 14161584323)) (node (lf 60480320979018) (lf 101166210678822) (lf 60480320979018) (lf 60480320979018)) (lf 123154362876000))) (node (node (node (lf 9739988966106397196292) (lf 125351439925272) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 9150611997831264501844) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480325) (lf 134702925938750) (lf 15906480325) (lf 15906480325)) (lf 1121531563521802424)) (node (node (lf 1220755) (lf 7527082324569524437036) (lf 1220755) (lf 1220755)) (node (lf 8855301943827497320592) (lf 1103469878763061256) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641470487) (lf 6051198665889813790732) (lf 52232641470487) (lf 52232641470487)) (lf 3178801)) (node (node (lf 2147721236) (lf 8412670159695316156468) (lf 2147721236) (lf 2147721236)) (node (lf 12953559227) (lf 134700107366420) (lf 12953559227) (lf 12953559227)) (node (lf 7181475939) (lf 7453376400973216923670) (lf 7181475939) (lf 7181475939)) (lf 98965107064884)) (node (node (lf 15235113123) (lf 1008911876090413120) (lf 15235113123) (lf 15235113123)) (node (lf 11953940565910645915652) (lf 1103478676869480486) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960551) (lf 130854232637544) (lf 7449960551) (lf 7449960551)) (lf 1117024658043895920)))) (node (node (node (node (lf 548883) (lf 1035926877187244056) (lf 548883) (lf 548883)) (node (lf 1324083581831888902) (lf 8265096220299510841420) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 12027736546106338197510) (lf 1103489672254357546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 974947)) (node (node (lf 918820095555379332) (lf 8855247889082935050268) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288719403) (lf 1080989262411497558) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 134703731245130) (lf 16040714439) (lf 16040714439)) (lf 3252619)) (node (node (lf 117110136283283) (lf 8265096202707324796972) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140413874196) (lf 1103512759717183496) (lf 29140413874196) (lf 29140413874196)) (node (lf 12691900407449987481624) (lf 1071957875780075532) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3195211)) (node (node (lf 10805829783) (lf 1026919678201331764) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 1103500666028621846) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260004) (lf 972878685319921696) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1035940071326973963))) (node (node (node (lf 1409359877) (lf 112157300195352) (lf 1409359877) (lf 1409359877)) (node (lf 12416589989) (lf 1026932872340865100) (lf 12416589989) (lf 12416589989)) (node (lf 1777801) (lf 1130512369932877872) (lf 1777801) (lf 1777801)) (lf 2056419)) (node (node (lf 1302663) (lf 954848888681562140) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1035947768177016922) (lf 16040452267) (lf 16040452267)) (node (lf 16175079569) (lf 8191020976244990836744) (lf 16175079569) (lf 16175079569)) (lf 3244303)) (node (node (lf 10256777031044682629126) (lf 8486529189186280128556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819161239) (lf 1103492968776024076) (lf 12819161239) (lf 12819161239)) (node (lf 1826911) (lf 972878684514615316) (lf 1826911) (lf 1826911)) (lf 3219847)) (node (node (lf 87045020344130017658339344) (lf 8855392020763685584954) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288670369) (lf 1103490771094913056) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720617126) (lf 828753601907441700) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 126452897726550))) (node (node (node (lf 13221666949) (lf 131948912230424) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 8412697198885266473044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 134704671424600) (lf 1679437) (lf 1679437)) (lf 974935)) (node (node (lf 11879456909) (lf 8412724189696705167388) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 1117018059967381604) (lf 12953460911) (lf 12953460911)) (node (lf 48384216432660) (lf 882806691161735176) (lf 48384216432660) (lf 48384216432660)) (lf 3277089)) (node (node (lf 14698373277) (lf 8855301945472603127860) (lf 14698373277) (lf 14698373277)) (node (lf 16711622837) (lf 134702523645972) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018337) (lf 8191102048734865047574) (lf 53332690018337) (lf 53332690018337)) (lf 1116978478555529244)) (node (node (lf 1008911880453062800) (lf 1035930175990972474) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235342531) (lf 1130507971080994852) (lf 15235342531) (lf 15235342531)) (node (lf 16175177957) (lf 1071957877793341482) (lf 16175177957) (lf 16175177957)) (lf 1035953265466703883))) (node (node (node (lf 1188963496839159814) (lf 1080990361923141656) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 24741830492172) (lf 1080980466318524500) (lf 24741830492172) (lf 24741830492172)) (node (lf 1062962225558880396) (lf 1130514570298343492) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2056429)) (node (node (lf 12013723795) (lf 9150395803058917769260) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 1130494775062216712) (lf 3557187603) (lf 3557187603)) (node (lf 4353854988144777773078) (lf 828743704692031500) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3309873)) (node (node (lf 10805813397) (lf 9150539922645040398388) (lf 10805813397) (lf 10805813397)) (node (lf 12953559221) (lf 1103469879702585366) (lf 12953559221) (lf 12953559221)) (node (lf 15504023779) (lf 7969903249436533407766) (lf 15504023779) (lf 15504023779)) (lf 1116991671687872523)) (node (node (lf 10773132750418740527108) (lf 1116998268757917760) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369543875) (lf 1130507971215212582) (lf 15369543875) (lf 15369543875)) (node (lf 132507192058031) (lf 1071975465952804952) (lf 132507192058031) (lf 132507192058031)) (lf 1026906483658555416)))) (node (node (node (node (lf 1204357) (lf 102260353220632) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 8855392030659290234956) (lf 1368227) (lf 1368227)) (node (lf 15503777987) (lf 1130525563669954602) (lf 15503777987) (lf 15503777987)) (lf 811059)) (node (node (lf 253969) (lf 837755299711893532) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1117019159478976598) (lf 3154468903) (lf 3154468903)) (node (lf 1843407) (lf 1103503968992739416) (lf 1843407) (lf 1843407)) (lf 3178761)) (node (node (lf 117110136283269) (lf 8855392013067104190508) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 1103464381473275916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950553) (lf 7969669061156398088212) (lf 16711950553) (lf 16711950553)) (lf 3277145)) (node (node (lf 1564831) (lf 8855473082258443518004) (lf 1564831) (lf 1564831)) (node (lf 35738356162593) (lf 1103512760656707606) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 7305766425083811184672) (lf 1892455) (lf 1892455)) (lf 981901276059746388))) (node (node (node (lf 2483134469) (lf 981901273039798296) (lf 2483134469) (lf 2483134469)) (node (lf 828759099600830600) (lf 9150621000632472748108) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829174317131) (lf 1130522265537675312) (lf 58829174317131) (lf 58829174317131)) (lf 1859763)) (node (node (lf 1695903) (lf 8855392004271011168284) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 9150666044325327929434) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7453160220494521352200) (lf 6107603027) (lf 6107603027)) (lf 3178773)) (node (node (lf 48929945346069) (lf 8855473077860397006892) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974287270054) (lf 137998105378828) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510338127) (lf 8191246162823429537812) (lf 6510338127) (lf 6510338127)) (lf 9060401176)) (node (node (lf 106113677910173) (lf 1026922976333447226) (lf 106113677910173) (lf 106113677910173)) (node (lf 869299194036617376) (lf 1103503965234642976) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66528037642343) (lf 828759099599880230) (lf 66528037642343) (lf 66528037642343)) (lf 136347495612427))) (node (node (node (lf 188423) (lf 119853881704472) (lf 188423) (lf 188423)) (node (lf 837765199746654370) (lf 8412724220483030745172) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 42336164282380) (lf 134706147819630) (lf 42336164282380) (lf 42336164282380)) (lf 2023655)) (node (node (lf 1187977) (lf 8486529180390187106332) (lf 1187977) (lf 1187977)) (node (lf 11879686289) (lf 9150666050922397696102) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070630109332) (lf 101164197412872) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3227943)) (node (node (lf 14698373267) (lf 8412634130898297126964) (lf 14698373267) (lf 14698373267)) (node (lf 34088820293674) (lf 1103489670777962516) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510280736) (lf 7305703369191469744150) (lf 6510280736) (lf 6510280736)) (lf 1116987273641295883)) (node (node (lf 2886000675) (lf 1116994970223198266) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1130514568150859812) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 999907981276201030) (lf 15906676909) (lf 15906676909)) (lf 126452897759334))) (node (node (node (lf 352267) (lf 1117024657037197336) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 1026940568519524438) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 134703328591940) (lf 7449731147) (lf 7449731147)) (lf 1941693)) (node (node (lf 1220629) (lf 7527136367765052981292) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 134702523547656) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 7453151215494289850380) (lf 66526426882133) (lf 66526426882133)) (lf 3350935)) (node (node (lf 88521223348365) (lf 98963160743988) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058205) (lf 1130494776001740822) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 828752502127362080) (lf 15504007331) (lf 15504007331)) (lf 1116994971229945914)) (node (node (lf 125905692565667) (lf 8412724209487914467392) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295867589) (lf 1130514568285077542) (lf 14295867589) (lf 14295867589)) (lf 131957436039342) (lf 1116978477548142616))))) (node (node (node (node (node (lf 286725) (lf 94565113888792) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 1035933474525855808) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 1103512761730449446) (lf 125908377247941) (lf 125908377247941)) (lf 7584202856)) (node (node (lf 80999653353768227677749252) (lf 774704904928591900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 1026943867054456918) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695943) (lf 1130525565549002822) (lf 1695943) (lf 1695943)) (lf 7919747134)) (node (node (lf 46732801155093) (lf 8265060173910305767468) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 1103490769484300296) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 828744804203675660) (lf 66526963769429) (lf 66526963769429)) (lf 3162439)) (node (node (lf 2214846487) (lf 981883681927544884) (lf 2214846487) (lf 2214846487)) (node (lf 4362592287) (lf 138001058545686) (lf 4362592287) (lf 4362592287)) (node (lf 57731139018789) (lf 7969741125347505913888) (lf 57731139018789) (lf 57731139018789)) (lf 1035933476472012864))) (node (node (node (lf 1597575) (lf 105558888153112) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 1117004865827684428) (lf 15503515811) (lf 15503515811)) (node (lf 13356277897) (lf 134702523875376) (lf 13356277897) (lf 13356277897)) (lf 2007267)) (node (node (lf 647199) (lf 8486367050803601473564) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 8486511200076538052698) (lf 7449600047) (lf 7449600047)) (node (lf 1679505) (lf 1130534363252768862) (lf 1679505) (lf 1679505)) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 94565114232876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819308723) (lf 1130496974353940492) (lf 12819308723) (lf 12819308723)) (node (lf 6308978770) (lf 828752501322055700) (lf 6308978770) (lf 6308978770)) (lf 3309929)) (node (node (lf 1318945) (lf 864793388808405050) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 1103478676466827296) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526599) (lf 891800694129475616) (lf 131407143526599) (lf 131407143526599)) (lf 116557293109332))) (node (node (node (lf 9463472261) (lf 1080980466318344216) (lf 9463472261) (lf 9463472261)) (node (lf 101166882259080) (lf 1008922871206690900) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410416455883) (lf 1103512762401538096) (lf 120410416455883) (lf 120410416455883)) (lf 2007253)) (node (node (lf 2214731789) (lf 85769021210652) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 9150621011627589025888) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 8191075019440519381000) (lf 14698569923) (lf 14698569923)) (lf 3227927)) (node (node (lf 48930482233365) (lf 8412553066105004310580) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526453) (lf 1103469879568367636) (lf 12953526453) (lf 12953526453)) (node (lf 123160269373646) (lf 8191075027137100775446) (lf 123160269373646) (lf 123160269373646)) (lf 131950455947288)) (node (node (lf 123708011454621) (lf 9150566947541339553850) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033746499) (lf 1130494776941264932) (lf 5033746499) (lf 5033746499)) (node (lf 1621361844068098148) (lf 909828290939273254) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 1117012563415990362))) (node (node (node (lf 1368199) (lf 1080987063388209176) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 8486529211176512684116) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1103500668712976446) (lf 130305886871749) (lf 130305886871749)) (lf 8121139288)) (node (node (lf 1543675923) (lf 1080949679992946716) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 1130484879457419272) (lf 16174817457) (lf 16174817457)) (node (lf 65427317923927) (lf 8191327221019652587528) (lf 65427317923927) (lf 65427317923927)) (lf 3195179)) (node (node (lf 119859250970770) (lf 954862082821095476) (lf 119859250970770) (lf 119859250970770)) (node (lf 12819325099) (lf 1103500665894404116) (lf 12819325099) (lf 12819325099)) (node (lf 123709958062240) (lf 999900282413105174) (lf 123709958062240) (lf 123709958062240)) (lf 1026919680147488820)) (node (node (lf 15235063971) (lf 954868681233039424) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021381) (lf 1103512761596231716) (lf 55531042021381) (lf 55531042021381)) (node (lf 7584211051) (lf 1071975470918910040) (lf 7584211051) (lf 7584211051)) (lf 1117019159478976523)))) (node (node (node (node (lf 286731) (lf 98961818288152) (lf 286731) (lf 286731)) (node (lf 125906229436549) (lf 1116998268758081600) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 134702523826218) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175194289)) (node (node (lf 112710479093893) (lf 8043591149838238384156) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 1117015860944044118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 1130534361642156102) (lf 14966972619) (lf 14966972619)) (lf 3195139)) (node (node (lf 83418980732527781374738436) (lf 9150503889449974857772) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 29140480991253) (lf 1103503963624030216) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210438565912) (lf 8191075021639542636556) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3293511)) (node (node (lf 6375596055) (lf 1008905279691817012) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405471) (lf 1130512368188047382) (lf 106115691405471) (lf 106115691405471)) (node (lf 57181383196708) (lf 7010528447911373914144) (lf 57181383196708) (lf 57181383196708)) (lf 1116998268757737483))) (node (node (node (lf 873787397950718084) (lf 1080969471201902616) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416589991) (lf 8855446073854818779212) (lf 12416589991) (lf 12416589991)) (node (lf 1777861) (lf 1103489672657010736) (lf 1777861) (lf 1777861)) (lf 2023651)) (node (node (lf 1302673) (lf 8486421093999130017820) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 1026940568922259546) (lf 16040468655) (lf 16040468655)) (node (lf 1974497) (lf 5903624711100845686792) (lf 1974497) (lf 1974497)) (lf 3260685)) (node (node (lf 84023517438318590189256710) (lf 8412724198492798189612) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416508055) (lf 138001058463756) (lf 12416508055) (lf 12416508055)) (node (lf 14967070923) (lf 7453277320681902964756) (lf 14967070923) (lf 14967070923)) (lf 3342703)) (node (node (lf 35736342732817) (lf 9150503897146556252218) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115557171377) (lf 1103486373048336416) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365720846502) (lf 972865487422292000) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 119855827861590))) (node (node (node (lf 11074117765) (lf 125351037157400) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 1080980466318360660) (lf 58827831877675) (lf 58827831877675)) (node (lf 119860593524939) (lf 134703463465030) (lf 119860593524939) (lf 119860593524939)) (lf 8121147495)) (node (node (lf 3288604689) (lf 981870487788011548) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491191824) (lf 1035953265735155812) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48384216547396) (lf 7969741112153366380552) (lf 48384216547396) (lf 48384216547396)) (lf 3178785)) (node (node (lf 14698143901) (lf 8043645206227906461748) (lf 14698143901) (lf 14698143901)) (node (lf 16711688377) (lf 1130494775867523092) (lf 16711688377) (lf 16711688377)) (node (lf 123160269275294) (lf 828753600967917590) (lf 123160269275294) (lf 123160269275294)) (lf 1026906486007955484)) (node (node (lf 1008911880453079196) (lf 1026922976736215098) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235326147) (lf 1130500274499485732) (lf 15235326147) (lf 15235326147)) (node (lf 60480320978986) (lf 1071957877524906022) (lf 60480320978986) (lf 60480320978986)) (lf 1117015861950873696))) (node (node (node (lf 9739988966106397196292) (lf 1080989262411497496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 1035944469642133588) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 138001460822078) (lf 13758931085) (lf 13758931085)) (lf 136905573990584)) (node (node (lf 12013707411) (lf 7822230229749414133804) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1130491476527284232) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (lf 3211569)) (node (node (lf 2147721228) (lf 8486457135990288580660) (lf 2147721228) (lf 2147721228)) (node (lf 12685107381) (lf 137998642249748) (lf 12685107381) (lf 12685107381)) (node (lf 7181492323) (lf 7969885235038023893014) (lf 7181492323) (lf 7181492323)) (lf 1080962874132037639)) (node (node (lf 8338730055520019054755) (lf 1026926274868330560) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940565911115702276) (lf 1130500274633703462) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 61030076833839) (lf 8191327255104513048646) (lf 61030076833839) (lf 61030076833839)) (lf 1117024657037197323)))) (node (node (node (node (lf 548899) (lf 98963160465432) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 8412670172889455689804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 1130511270018580522) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 974931)) (node (node (lf 918828891648401540) (lf 9150395794262824747036) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719399) (lf 1117018059967332438) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 138002266128458) (lf 16040845519) (lf 16040845519)) (lf 3260675)) (node (node (lf 99516339626117) (lf 8412670155297269645356) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557064724) (lf 1130534357481406472) (lf 3557064724) (lf 3557064724)) (node (lf 15101272277) (lf 5903633724897170210836) (lf 15101272277) (lf 15101272277)) (lf 3342667)) (node (node (lf 12819112095) (lf 8855464075059188760628) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 1130525562327777302) (lf 12819325087) (lf 12819325087)) (node (lf 1099004218327990436) (lf 999900283084193824) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1117004866834595916))) (node (node (node (lf 2483101701) (lf 1080976068271767576) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 8855464088253328293964) (lf 11879620745) (lf 11879620745)) (node (lf 118760544960648) (lf 1103492971191943216) (lf 118760544960648) (lf 118760544960648)) (lf 2056403)) (node (node (lf 1433735) (lf 8412670146501176623132) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 9150621008329054142554) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069697327248) (lf 5903633718300100444168) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3260687)) (node (node (lf 86871553228934) (lf 1026915280154820652) (lf 86871553228934) (lf 86871553228934)) (node (lf 16577454247) (lf 1103500665357533196) (lf 16577454247) (lf 16577454247)) (node (lf 53332690034775) (lf 999900282278887444) (lf 53332690034775) (lf 53332690034775)) (lf 98965106622488)) (node (node (lf 87046200935750735069642768) (lf 9150539925943575281722) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 869299194305118384) (lf 1103492970118201376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870067985174806694) (lf 972878685588357156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 126450683002891))) (node (node (node (lf 13221798021) (lf 136347495612440) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 981901274113589332) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 138003608961118) (lf 42336231399437) (lf 42336231399437)) (lf 7986798679)) (node (node (lf 1187981) (lf 8486511165991677591580) (lf 1187981) (lf 1187981)) (node (lf 16174686383) (lf 9150666049822886068324) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530389) (lf 891813890416492552) (lf 119311307530389) (lf 119311307530389)) (lf 3227941)) (node (node (lf 12550660243) (lf 9150449850652492824628) (lf 12550660243) (lf 12550660243)) (node (lf 16711688377) (lf 138001058529300) (lf 16711688377) (lf 16711688377)) (node (lf 6510329944) (lf 828755799991205910) (lf 6510329944) (lf 6510329944)) (lf 1116978477548142603)) (node (node (lf 1335331) (lf 8855473085556978401338) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 1103489671851704356) (lf 14161633475) (lf 14161633475)) (node (lf 16175177933) (lf 972878686393663536) (lf 16175177933) (lf 16175177933)) (lf 1080989263955099748))) (node (node (node (lf 1122437) (lf 1117019159478976536) (lf 1122437) (lf 1122437)) (node (lf 26391299260428) (lf 1117009263874359380) (lf 26391299260428) (lf 26391299260428)) (node (lf 1695823) (lf 1103500669115629636) (lf 1695823) (lf 1695823)) (lf 2056381)) (node (node (lf 14161207443) (lf 7084387488397454164012) (lf 14161207443) (lf 14161207443)) (node (lf 3959840787) (lf 1130496974085505032) (lf 3959840787) (lf 3959840787)) (node (lf 4353854987594686316566) (lf 7010429357724455305228) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3277107)) (node (node (lf 10805813389) (lf 981883680853770292) (lf 10805813389) (lf 10805813389)) (node (lf 12953559213) (lf 1130491477466808342) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 8191264178321450680342) (lf 15369789635) (lf 15369789635)) (lf 102263641784378)) (node (node (lf 11611185315) (lf 981890278997311552) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 1103489671985922086) (lf 117111747289283) (lf 117111747289283)) (node (lf 131957436235982) (lf 1071978764487688286) (lf 131957436235982) (lf 131957436235982)) (lf 1035913683047514136)))) (node (node (node (node (lf 1335429) (lf 1008908577555300376) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 9150539935839179931724) (lf 15503515811) (lf 15503515811)) (node (lf 15503843527) (lf 134701583761450) (lf 15503843527) (lf 15503843527)) (lf 679987)) (node (node (lf 385041) (lf 8855274910680699322396) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 131948912394326) (lf 4228243499) (lf 4228243499)) (node (lf 1974479) (lf 134704670769240) (lf 1974479) (lf 1974479)) (lf 3211529)) (node (node (lf 810733704834072708) (lf 9150539918246993887276) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759956) (lf 1130491476795719692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354476007636) (lf 8191029990041315360788) (lf 136354476007636) (lf 136354476007636)) (lf 3277151)) (node (node (lf 1826975) (lf 9150620987438333214772) (lf 1826975) (lf 1826975)) (node (lf 4362584112) (lf 1130534358420930582) (lf 4362584112) (lf 4362584112)) (node (lf 61029942616135) (lf 8781505950983259668512) (lf 61029942616135) (lf 61029942616135)) (lf 1008922873824018516))) (node (node (node (lf 4630618117) (lf 1008922871206674456) (lf 4630618117) (lf 4630618117)) (node (lf 101166882275492) (lf 1080976068272013388) (lf 101166882275492) (lf 101166882275492)) (node (lf 50032947060803) (lf 1103503966308384816) (lf 50032947060803) (lf 50032947060803)) (lf 1728691)) (node (node (lf 1695919) (lf 9150539909450900865052) (lf 1695919) (lf 1695919)) (node (lf 62125695688749) (lf 1026943867457142880) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 7969669054559328321544) (lf 6107619411) (lf 6107619411)) (lf 3195157)) (node (node (lf 18143619768329) (lf 9150620983040286703660) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974287270038) (lf 1103512759985618956) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6376087639) (lf 7969903248337021779988) (lf 6376087639) (lf 6376087639)) (lf 123154362794008)) (node (node (lf 123705863954589) (lf 102261695627322) (lf 123705863954589) (lf 123705863954589)) (node (lf 869298094524989600) (lf 1130525562998865952) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 66528037642341) (lf 8781442903887011250214) (lf 66528037642341) (lf 66528037642341)) (lf 1008926169741606919))) (node (node (node (lf 319495) (lf 1080983764853276696) (lf 319495) (lf 319495)) (node (lf 95669055742114) (lf 8486511196778003169364) (lf 95669055742114) (lf 95669055742114)) (node (lf 5167939596) (lf 138004682702958) (lf 5167939596) (lf 5167939596)) (lf 2039929)) (node (node (lf 11879587985) (lf 1026906484061798428) (lf 11879587985) (lf 11879587985)) (node (lf 16174686381) (lf 1117024657037197418) (lf 16174686381) (lf 16174686381)) (node (lf 9002984002601856041108) (lf 1071957875511640072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260711)) (node (node (lf 102265185861778) (lf 8486421107193269551156) (lf 102265185861778) (lf 102265185861778)) (node (lf 4161232946) (lf 1103490770289606676) (lf 4161232946) (lf 4161232946)) (node (lf 15101321433) (lf 7969786155846221561878) (lf 15101321433) (lf 15101321433)) (lf 918833289090400308)) (node (node (lf 3422904355) (lf 9150666026733141884986) (lf 3422904355) (lf 3422904355)) (node (lf 46734412128323) (lf 1103500666968145956) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906480301) (lf 108864000032838) (lf 15906480301) (lf 15906480301)) (lf 126450951569419))) (node (node (node (lf 614411) (lf 6641602571436743295004) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 1035947767908483158) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1103492972668338246) (lf 6375989319) (lf 6375989319)) (lf 137455329968316)) (node (node (lf 29139004465171) (lf 8043645201829859950636) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 138001058430984) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603545) (lf 7969660049559096819724) (lf 48934106603545) (lf 48934106603545)) (lf 3178821)) (node (node (lf 103914654638229) (lf 1080962874132316212) (lf 103914654638229) (lf 103914654638229)) (node (lf 12684992669) (lf 1130496975025029142) (lf 12684992669) (lf 12684992669)) (node (lf 1035953273856082082) (lf 7010501426313609642016) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1116994970222805003)) (node (node (lf 125906229436579) (lf 1008911876761583680) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369609413) (lf 1103500667102363686) (lf 15369609413) (lf 15369609413)) (lf 1080995317645164718) (lf 918828887084204056))))) (node (node (node (node (node (lf 548869) (lf 1080958476085461016) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 8855473088855513284672) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 1130534359494672422) (lf 117111747289221) (lf 117111747289221)) (lf 62129789796400)) (node (node (lf 81000833945388945089052676) (lf 9150359765465805717532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 1035951066443415638) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827023) (lf 134703462809670) (lf 1827023) (lf 1827023)) (lf 7919616062)) (node (node (lf 29139004465157) (lf 8412634126500250615852) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824099) (lf 1103492968507588616) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 7305586270103599759372) (lf 53332287332377) (lf 53332287332377)) (lf 3211591)) (node (node (lf 4228128799) (lf 8855419039062914973748) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893935505438) (lf 1130507970141470742) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 57181383442500) (lf 8191102054232423186464) (lf 57181383442500) (lf 57181383442500)) (lf 1035933474257109003))) (node (node (node (lf 1335443) (lf 1008911876090232856) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 9150566957436944203852) (lf 11879637157) (lf 11879637157)) (node (lf 1777863) (lf 138001058758704) (lf 1777863) (lf 1777863)) (lf 2007251)) (node (node (lf 647215) (lf 864776897476165660) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 1008926170412744794) (lf 11879702699) (lf 11879702699)) (node (lf 16175079629) (lf 134706147213416) (lf 16175079629) (lf 16175079629)) (lf 3178765)) (node (node (lf 954862087519248516) (lf 1116987273641639980) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416606375) (lf 1103478675124649996) (lf 12416606375) (lf 12416606375)) (node (lf 6308978762) (lf 7453223277486374420500) (lf 6308978762) (lf 6308978762)) (lf 3342697)) (node (node (lf 35736342749213) (lf 8043645209526441345082) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691389105) (lf 1130500274231050272) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941383) (lf 8781541979780278698016) (lf 135805726941383) (lf 135805726941383)) (lf 1080980467862077524))) (node (node (node (lf 10000343173) (lf 1117009263874179096) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1026937269984608340) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 1130534360165761072) (lf 120410282221763) (lf 120410282221763)) (lf 2007221)) (node (node (lf 3288473613) (lf 1080949679992782876) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446929) (lf 1080987063388291168) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 828752500516749320) (lf 14698569875) (lf 14698569875)) (lf 3277079)) (node (node (lf 48929945329673) (lf 837768493851426868) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515701) (lf 1130491477332590612) (lf 1515701) (lf 1515701)) (node (lf 1008928926708908190) (lf 828752501456273430) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 136348502523928)) (node (node (lf 123708011454609) (lf 8412724206189379584058) (lf 123708011454609) (lf 123708011454609)) (node (lf 13356277955) (lf 1103475378200330276) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 972878685722574886) (lf 61030076604459) (lf 61030076604459)) (lf 1117012562409111563))) (node (node (node (lf 1630343) (lf 1117015860944044056) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 1026937270387376212) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1103503967247908926) (lf 112713566560397) (lf 112713566560397)) (lf 136905708437720)) (node (node (lf 3422724115) (lf 1116978477548781596) (lf 3422724115) (lf 3422724115)) (node (lf 16174686353) (lf 1103464381204840456) (lf 16174686353) (lf 16174686353)) (node (lf 52232775720983) (lf 5534689831825006821388) (lf 52232775720983) (lf 52232775720983)) (lf 3244331)) (node (node (lf 1286173) (lf 8043735278220454035508) (lf 1286173) (lf 1286173)) (node (lf 12550824107) (lf 1103503964429336596) (lf 12550824107) (lf 12550824107)) (node (lf 1859683) (lf 101165136936982) (lf 1859683) (lf 1859683)) (lf 1035926879402246196)) (node (node (lf 11476983971) (lf 9150539929242110165056) (lf 11476983971) (lf 11476983971)) (node (lf 11953868503918561476612) (lf 1130534359360454692) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7584211047) (lf 122058139566174) (lf 7584211047) (lf 7584211047)) (lf 131950455947370)))) (node (node (node (node (lf 548875) (lf 1008905279020367896) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 9150666030031676768320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 138001058709546) (lf 1630279) (lf 1630279)) (lf 16175177905)) (node (node (lf 112711552966797) (lf 8412526031313100505116) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 1035953265466703958) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 1103500669518282826) (lf 16040714443) (lf 16040714443)) (lf 3219847)) (node (node (lf 99516339626131) (lf 954857684774584364) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557179428) (lf 1130525561388253192) (lf 3557179428) (lf 3557179428)) (node (lf 12691900403601495457816) (lf 828753600296828940) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3342663)) (node (node (lf 6375858207) (lf 9150593965840568942644) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 1103492969447112726) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 7969786161343779700768) (lf 125909316706469) (lf 125909316706469)) (lf 954875280248963148))) (node (node (node (lf 1089541) (lf 1116998268757737496) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 9150593979034708475980) (lf 11879637129) (lf 11879637129)) (node (lf 1613961) (lf 1130511270421233712) (lf 1613961) (lf 1613961)) (lf 2023635)) (node (node (lf 1433745) (lf 918820093004709916) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 8855464095949909688410) (lf 11745452199) (lf 11745452199)) (node (lf 1843345) (lf 828743704423596040) (lf 1843345) (lf 1843345)) (lf 3162383)) (node (node (lf 10256777027746147745798) (lf 1008900881645305900) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577405095) (lf 1130507969470382092) (lf 16577405095) (lf 16577405095)) (node (lf 14698569931) (lf 855785094202769428) (lf 14698569931) (lf 14698569931)) (lf 3252619)) (node (node (lf 53330676293661) (lf 8412670162993851039802) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171361) (lf 1130507970812559392) (lf 106115557171361) (lf 106115557171361)) (node (lf 1071983720075411622) (lf 8781650066171335786528) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 123154362794070))) (node (node (node (lf 13221601413) (lf 126450683002904) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 1117009263874195540) (lf 58827831894059) (lf 58827831894059)) (node (lf 119860459299010) (lf 134703731900490) (lf 119860459299010) (lf 119860459299010)) (lf 8121147479)) (node (node (lf 9731940489) (lf 8855419025868775440412) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333678096) (lf 8855473108646722584676) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48384216547348) (lf 8781397851398063046664) (lf 48384216547348) (lf 48384216547348)) (lf 3211553)) (node (node (lf 12550643859) (lf 8412580087702768582708) (lf 12550643859) (lf 12550643859)) (node (lf 2039993) (lf 1130496974890811412) (lf 2039993) (lf 2039993)) (node (lf 122610177917086) (lf 7453232285785140805654) (lf 122610177917086) (lf 122610177917086)) (lf 1035913683047514123)) (node (node (lf 8265006124671624773776) (lf 8855464078357723643962) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624729795) (lf 134702523777060) (lf 13624729795) (lf 13624729795)) (node (lf 60480320782378) (lf 8781623047872106397734) (lf 60480320782378) (lf 60480320782378)) (lf 1117015860944044043))) (node (node (node (lf 1188959098322862084) (lf 1117018059967332376) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26391299309604) (lf 8855473099850629562452) (lf 26391299309604) (lf 26391299309604)) (node (lf 15906480269) (lf 1103512763341062206) (lf 15906480269) (lf 15906480269)) (lf 2056411)) (node (node (lf 14161191059) (lf 8412526040109193527340) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 1103472077786349576) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907479) (lf 6272559594774731063308) (lf 65427317907479) (lf 65427317907479)) (lf 3244337)) (node (node (lf 1946320908) (lf 954862084163272756) (lf 1946320908) (lf 1946320908)) (node (lf 12685107373) (lf 1103512760522489876) (lf 12685107373) (lf 12685107373)) (node (lf 7181459523) (lf 8191246163922941165590) (lf 7181459523) (lf 7181459523)) (lf 1080962874132037643)) (node (node (lf 1351717) (lf 105560230510656) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 134702523793446) (lf 13758931139) (lf 13758931139)) (node (lf 7449960527) (lf 8781623065464292442182) (lf 7449960527) (lf 7449960527)) (lf 918820090991050776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080962874132037656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114368157466630) (lf 8486457149184428113996) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 98531217821735768159698950) (lf 1130512369530224682) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974899)) (node (node (lf 918828892453732493) (lf 8043618171436002656284) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228259887) (lf 126450951569494) (lf 4228259887) (lf 4228259887)) (node (lf 1695949) (lf 1103512764146368586) (lf 1695949) (lf 1695949)) (lf 3293443)) (node (node (lf 117108525670533) (lf 8486457131592242069548) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 1103463281961631756) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930389) (lf 828744804740546580) (lf 136904298930389) (lf 136904298930389)) (lf 3178841)) (node (node (lf 14966595743) (lf 9150611980239078457396) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299262110) (lf 134700241584150) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074083391570215076) (lf 101165808025632) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1117004865827602443))) (node (node (node (lf 4630585349) (lf 1117004865827602456) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 9150611993433217990732) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 1130514568956166192) (lf 1663051) (lf 1663051)) (lf 2056371)) (node (node (lf 1695879) (lf 8486457122796149047324) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1080983764853407834) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 6493929528659879837704) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 18143619768341) (lf 9150611975841031946284) (lf 18143619768341) (lf 18143619768341)) (node (lf 16577257623) (lf 1130525561656688652) (lf 16577257623) (lf 16577257623)) (node (lf 6510338139) (lf 101165002719252) (lf 6510338139) (lf 6510338139)) (lf 102263641554968)) (node (node (lf 87046201075363972919820304) (lf 981886979388653626) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 869299194305118368) (lf 1130514567882424352) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 62129454243941) (lf 101166076461092) (lf 62129454243941) (lf 62129454243941)) (lf 136347495612423))) (node (node (node (lf 7231862348606289805445) (lf 1008926169741606936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 8855419056655101018196) (lf 102815948431523) (lf 102815948431523)) (node (lf 5167988804) (lf 16443179112) (lf 5167988804) (lf 5167988804)) (lf 16712130791)) (node (node (lf 10805715081) (lf 1008892085552283676) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607919) (lf 1080990361923174502) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307415701) (lf 972878683709308936) (lf 119311307415701) (lf 119311307415701)) (lf 3162407)) (node (node (lf 14698143891) (lf 7822338320538517733428) (lf 14698143891) (lf 14698143891)) (node (lf 1531963) (lf 1103486372243030036) (lf 1531963) (lf 1531963)) (node (lf 53332622901280) (lf 7305676347593705472022) (lf 53332622901280) (lf 53332622901280)) (lf 1116987273641295879)) (node (node (lf 2617548835) (lf 9150620990736868098106) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1103490771363348516) (lf 15235375299) (lf 15235375299)) (node (lf 16175177901) (lf 1071957878195994672) (lf 16175177901) (lf 16175177901)) (lf 1117018060974129252))) (node (node (node (lf 1187977) (lf 131948912394264) (lf 1187977) (lf 1187977)) (node (lf 97318390292621) (lf 9150666041026793046100) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1103503967650562116) (lf 5302214727) (lf 5302214727)) (lf 2007277)) (node (node (lf 1466515) (lf 837764095804915756) (lf 1466515) (lf 1466515)) (node (lf 11289668610479358230546) (lf 1103478674856214536) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (lf 3244351)) (node (node (lf 10537312397) (lf 1008905279020646452) (lf 10537312397) (lf 10537312397)) (node (lf 12953559197) (lf 1103472078725873686) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 8191327228716233981974) (lf 15369789603) (lf 15369789603)) (lf 1035930175722176523)) (node (node (lf 12148056227) (lf 8855419045659984740416) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 1103490771497566246) (lf 125907840311491) (lf 125907840311491)) (lf 131957436235950) (lf 85769020735512)))) (node (node (node (node (lf 1597573) (lf 1026922976333217816) (lf 1597573) (lf 1597573)) (node (lf 1433767) (lf 1008918473160179788) (lf 1433767) (lf 1433767)) (node (lf 1035941177349128326) (lf 138000118644778) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 64877763379250)) (node (node (lf 647185) (lf 9150422815860589019164) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 136347495776342) (lf 7449468971) (lf 7449468971)) (node (lf 16175079631) (lf 1103512765085892696) (lf 16175079631) (lf 16175079631)) (lf 3227913)) (node (node (lf 954848892909928580) (lf 981879282807259180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002839869819446395028) (lf 1103472078054785036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 828750302298767380) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 12819095703) (lf 1080962874132480052) (lf 12819095703) (lf 12819095703)) (node (lf 4362584096) (lf 1103473178908606496) (lf 4362584096) (lf 4362584096)) (node (lf 61029942616103) (lf 8781532972581023940640) (lf 61029942616103) (lf 61029942616103)) (lf 1026937272333533268))) (node (node (node (lf 2483200005) (lf 1026937269984591896) (lf 2483200005) (lf 2483200005)) (node (lf 96768164659336) (lf 1117004865827848268) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979623499) (lf 1130525564072607792) (lf 58829979623499) (lf 58829979623499)) (lf 9224480056518695862450)) (node (node (lf 927837191354318982) (lf 981870486714236956) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62126769446959) (lf 9150612004428334268512) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698586323) (lf 8191029983444245594120) (lf 14698586323) (lf 14698586323)) (lf 3227925)) (node (node (lf 48930482233367) (lf 1080958476085968940) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107986675349635222) (lf 1130534357749841932) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 105784551419033653416149022) (lf 8191327227616722354196) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 125353386082328)) (node (node (lf 123708011454623) (lf 1080966172667199546) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 134700912672800) (lf 1597507) (lf 1597507)) (node (lf 1621357445551800420) (lf 855785095410728998) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 1008926172358901850))) (node (node (node (lf 581639) (lf 1117012562409111576) (lf 581639) (lf 581639)) (node (lf 102266259734699) (lf 1008922871877861460) (lf 102266259734699) (lf 102266259734699)) (node (lf 13758980293) (lf 1103489673596534846) (lf 13758980293) (lf 13758980293)) (lf 66528440295513)) (node (node (lf 1319057) (lf 9150611967044938924060) (lf 1319057) (lf 1319057)) (node (lf 106114751766673) (lf 1103458883646619656) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098995421161226388) (lf 8781532959386884407304) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309863)) (node (node (lf 119857371906194) (lf 918833287144243252) (lf 119857371906194) (lf 119857371906194)) (node (lf 4161232938) (lf 1130512368053829652) (lf 4161232938) (lf 4161232938)) (node (lf 123710025179297) (lf 882806692101259286) (lf 123710025179297) (lf 123710025179297)) (lf 98965106901044)) (node (node (lf 11208532131) (lf 918839884214009920) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 1103503965503078436) (lf 55531042021443) (lf 55531042021443)) (node (lf 1080994217999302828) (lf 1071965575314260038) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1080990363466727526))) (node (node (node (lf 1155085) (lf 7527046286976412385308) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 119853881704534) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1130514570432561222) (lf 7449731143) (lf 7449731143)) (lf 7986733119)) (node (node (lf 29139004497941) (lf 864785693569187884) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 1103486371437723656) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 8191020978444014092300) (lf 66526963769431) (lf 66526963769431)) (lf 3195205)) (node (node (lf 103914386137229) (lf 1116991671688151092) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 1103478675795738646) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 8191093047033168429088) (lf 1876069) (lf 1876069)) (lf 954868683179196480)) (node (node (lf 12148121765) (lf 9150593972437638709312) (lf 12148121765) (lf 12148121765)) (node (lf 15369674949) (lf 1130525563401519142) (lf 15369674949) (lf 15369674949)) (lf 131407076245678) (lf 954857684640038936))))))
set_option maxRecDepth 524288 in
private def p30153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x120c0b38085000a00e412985c716c5316649d85eb127d00260508be71ce23aa473d82b500ca19c462c8195167e0e5c1998c27165a0e64004847501be02fa62cc2b50cea19c419483bd072e0ccc0d18c27053e01ec5968269018e31545c2848100b602a4357868b0dd60b2c3018c58801301ec13480c700112f9e7388ea91cf62f9a75ec6c502553aee035800302550b3616680a898a3171c6284eb9810a0b243548eb78e661bb275ac483017d3ace75580a89d1b3a340544eaf8e5e1b12503ca0b0bd6281a755c6c50e5e1aca746c6b51c4604aa166c6b7059a1bce34c86f29ceb001c2094009853219bc1648e6d0dd6002402d805f0d162df45c686e31c66094c2e38b909ce30ad433a867103360e5c1948e95077939a60bd8c989cbb1cc43604c4780d6301e0548e690d352f9e1948c0e85bf180c60f40a38ce2079c13140a19cba39d45f38c0703ae017405082650cea19cc33882df0136028c0c18e7117863a84623828705620e5c1cc8eb2962b38b416442df9cea2f9c60381d700ba3a3416f80a10ce23aac62382ab04ee308c03d829b162a3abc1cb83a704261b6c3978e970d6602fc23a80a89d5f0284746827718460a6c03d805d0346329464680a90d661a4c36d8e78962b02847558c471d422f0c0648b151d5e067c31b862b04720cfa757c2ab0ce20b641cb4eab9cea028433a86730ce20aec1438e8f85623aaa742c29500ba3a140544e759d1a028413e827f1846311c03d82931cea060c0d1819f032a32945ce8bc3191a016c06680a90d661a4c36d8e5d1cf2301a743ce870dad39d674680a104fe311c75a8b150196016473a8bc304fa308c14982df0ce23a3c1cb81c9056a05ec6038b711cf200cc36b868b0d3601ac62e813906562e72747ce751d1d3a560ba8e9c9ceb39d475a8b149ceb3abc15a8c071d1a028413f8c4704fa308c0ed82931d2a39d275ac23718b93ace1648e2d04253ac639886d69d5f069474680a104fe19d433883971d5b0d2c1de4e8d8336028475482ab0ce23a341cb4eab84c6009c74d4ea98cea19cc338828b051e0ac475442df814219d43398671015a02bc1cb82df01aa0a2c1478ea983c2098a753c1950ce219bc2a78545017a07141cb4ea58e621c12751c7330d613a860ca867105560eac1cb40a181423172742ce850d6d3a7e3388397017e0e6423a81b3015239a43664e9d8ce219bc0b04e978c6e18ac0318065067d028673d8c231d2e2cfc5e180a1188e0cac1948b9d180e016c0ed829b046608e41098be7162a1b5c01a80c9027a3a66345869b00d52cfe338819507520e5a050ce7b184602841338be704d22cfc0268e970ce219bc5e18237162a3a640b38091015a058274cc19b0ce20e5c195832907322e74603813d1d313a6e0cd8e629d330334738805d03661b44349869f00e53a5e0578e7b184602841558c4704ce2f9c1348b3f009a024415a8c0703b60a441958b9d046e2c5474a817517853a5602e82130dae1a2c34d80cb1ce23a5409e800300d53a5602e813d0256084c749c6c70e521b72748c12b00d63a263608e878e621a6a72dc6cf0e661af2050ce5b03363a240508e7b18460dfc5ce8e870ca61a12747cbc307523172746c3a718b93a2e231844c9d0f3a1c0718e629d130d2c62e4e8780b619c41cb8291056a04cc60386c903b63a161098e838d321b7a740c56b0b9539fe36f80a90d321ada73ec6710cde39ba73dc6711ce70ac412f40a19ce22f0c0c180a1013619c4337816102e6059c0ba8b71167e00e404286a90d1e1bb47388bc30306028c04d86711ce60e5c1cc83ab0592311a738c1830ce219bc0c28e709cf3076c1094e73830619bc05e8e731cef153c6524e759cb62e72739c6710cde0634738cb9d1cdf03c40b24e6d859239ae05486eb1cd31cc43574c9980960242646c66f08fa11e46468e331931399e29b85549ccb19443424e31840e38c2731c6710cde0592730c64b0cc5397e32586849cbb0ca462e4e5b8656317272cc671057217fc05d83969caf19cc1c782e51cab1844729c4890bfd394632283fb09b1393e0d585569c9b192c3434e498c8e3922725c6590cd319041a686689c930be418e4e4783460e5c05e854c8ccf19643334e458c8219a2721c1b10aad39060f1802c9c7f06c41cf4e3d897a1492335c1af073d199e32083550cd50ba6320866685af0ba416b80be9c77009c014857c9c7318cc3128e0c9c6f0abc12e4e358972133270bc3cf1c2d38ce24583cf08a138c6323835106e60c6a51aca35147328e42db85bd147528e652085b9147128d651b8a350b7628c2717c2cb1c5b1b5c715c7310dd538a61ba867c9c4f02c405d81ca9c4b1c2c711c7290d8d38861b682fb0635079605b802c83c7078c0f2863e9a7f125405f4d3b9a7e34742748d3a9c3f065c2a34e1d81ae386e0c981ca83a703a408f41cd83a602b40e6466d8c8219b270cc2ad0bf9385e24584489c27191c10385988a930f2470945458a9202ec2a24e15832e1584243854a9c27117c24184489c2308340fe802c9c1f0df433e4e0d86ee19f2705c43f0a4538260f3825a9c0f18d431385dd0cf9381631e862f0332066c19e4e03887e14a2257c49b095e02fa700c64f0a0619926ffc0f902bd37f66fe8a6109f62a2a6fec4ff0a0a29326fdc4c1098600b26fcc535097a148a6fbc2c304dd) (ReplayFast.packedGroup 6 0x1a2c5fd8b7b1db638cc2da8bf91d4e281c5f4868f17422cec59f469389da153c5ff468f80f611fc02d82990ce606143088c030c0616744ea8e6a8d1730bc00486370c560cfc02e868f058a30bc05089230532002433986330c561a2c11b86110b5a1a4c5c88b09192a180c2cf8873027a2edc59f82b1183227547664693846e19bc7198ed90d2624ec5968ea88d2719bc7198ed9140e1a4c14c87050c063b241268c1e8e0b01743f0887313aa17bc57a8c1716fa3bb409c8ba3169e1c140ca8b3f07522c940578c428d171a3c1628c2f1246002405086750ce618cc31586110b5a1a2c5ed8be3140e180c2cf82871792275449d468b8c66188c3398593047e19d4505868b140e0a1c56786030bc6307c133893a959f3164133826d182e2c9460f85a3019e011456780950b0a119c60a4a078ce219bc15882630056114405d86eb86960e5a345c1d700ba0a6433a86731dbe325450382151276180c36b82870d160ac43758ee1059603345db4a0b8cde38cc64a86030b3e2b3c2c2842518e5281e13282671cf63062376c0df0ac60742349c0cb018e2cb4570468f985e028449180090d1e2e645bd468f8012248c162862b014219bc3198af31c6616d434786730c221a4a347c0090c5618cc33780a112460b143768c2f1416016c5798e330b6a01ec14c81db1cf21b6434786e504a619cc3088a071dce0b0c64485a315ad2bce33986330c562fec30885ad1dce3252505c67115e6282c60c8e8585622f060cd83969417028433786330c5638cc2da8a0b167702f422880291d35282e3378e330ce20e5c05d81a308a200ac1318a0b17d12bce338866f17222df41588263072e00ac05d84508ddb30bc00486ec9417305c60d85a309da2a5a376c34b1d4d1a4e3378bfb180638cc3018bf90b3a2b5a16fc0cd01962bb2162c923001202845798ee505be171c34980cd058a0ea437642c58d262bcc16f81db0142171c02e807d12460a643398e790db21a3c372825305820b143088a0a8d27028416f85c71d1e3b94579847b00fa248c14c80090d26060c0c28bc104d21bb41d486730c6618ac30885ad140e0b0c56b859f1d2a2cea503ca050bce281a5e0c1db00ba094c372868f0db239e2376c6730c6618ac30885ad1dce2f02349c1db1d090b7e7478ee515e60174050847b00fa248c14c8ee31cf61bb416f8ba3030a02a435986930db63bb457a8237183e2f242cf81d704293bb602e818501521acc34986db0d5e1a2c34d813d00d6001460f859f04290b7e050892300fa11ec5798ee51d1e3b8c37682df1cf6002433986330c56065459f83a9015e072474a8173164a2d3c1368bc9046e18442d68c1f15ea180c2cf813910e51bb673d80c1019a032c0638ba315ea2c940ca83a9008a025425081d085bf39ec16f81850dda2e8a16fc05d05320b7c73546ed9cf6066c73180eb169e3a740b3805d05323a545928039010a1a9c354868b0d1e1b5c37682190bce0b2a771ce8f1dca2bcc02e80a108f601f449182990cea19cc1328ea91dc60a1c11b8c1f15ea180c0658e6b0306061474a8ba29d1f2bcc0508c2f124600243388eed1d1e2df2776c5c717313bae3728ee99d6e0b2a5ccc6730c6618ac30885ad17323b9e301859f15ad3b960048c2f1d4d2bce0048af317e12f16019806a95e70284004892306fe2bcc5d083a90ce618cc31586110b5a300c301839f140d2bce0508009124630bc7718be90b8e2dec02d847b00fa0a6433980cd030a184460186031cd6099c5e2823715e604f443b4ee38ce23a3a770c6370c562cfc19f4edf97f6168c63f4edd8e661aa2735ce6b05953b6e0638b2d16413b662d1859f19113b5e05486b30d261b6c10c4ed580f601740ed8ebf04a61b64769c7330dc93b460e283bc9d9f017475f49d58ce2275456b4ecd97f62c2475f80cb1c5d3b2e02280909d9319c42f289d28e0b00c434c806f042a1a6c00a868b0e0a104a49dc9390bca24ea596c48316591a6636b86df0d161a6434d870d1ce93b1e35980a89d8b02a435786b30d161a4c34d87091ceb39d40374ec38e5e1c22760c6df0e3e1c3275fc1db042930be0cf8e7c965b19bc7454923965a248c0cd8c2f15f203246194c4382f60722617c0090142248c0cd8ebf165a0304613804517da302c33a86730c6618ac31182370b5a310c5e68593050e167c617809493ab09344ea4c2f88da118c6178c370b0a171c5664ea78c6e18ac19f4be7878a13b420b4b2d8336248c0048bed01423a9c5968be69d7f19c4158825f04fa0e5c1a5823c9d4f19c403d8c0b1cc60ac4738c02704c52f9e5f382a300ba02a435986930db6017433882131cf207546058c3b8562098a596cb2d18673a545d34b2d830a39f45c0492380122fb47548e7b1816076c59480a117ce0a8c02e86330c56084c36d86930d662cb42d68922965b01e40c18195015203145d3492397da3aa473d8c0b03b60a8c02e82130db61a4c3598b2900f22f9c33786370c562cb405480c1018a030c5d38af91c2a39f461f833f17020d2c11b81d1179a310c2b1826b0b3e30ec273892297cf19bc23d847f186e38cc6194b2d9cfa060c5c08185031a3a745d38ea7187d00260508671056a39c45f3800903060e5c1a58c270cea0ef41cc818301360a7c03d8065165a09a416486eb0dda1a2c34786e30d52037c05f8e9d02e6)) (q (ReplayFast.packedGroup 6 0x31e614e82931855092e0cd8183017602e402c824b1786306c054829d053e28146384c1b80b239a258ecb1d18062d1a5e1c03f032202ec05c80c9163a2cb45e18bb68497059c01f818300b2030c621824b188d2cde5e98211032206740cd818300b231a45de8c1b019201ec14e8b3701521abc35987310e5e1b343628e57073631541168c3e966f2f4c0ce8c1b00f608440c88bbd027a02ec05c866f0ce23a9c6488e3308a2321401483c908fe058c63c8ca502ce00dc59685fb166e18346218269187d3a9e05d80b908ee11ec6428ca51d4716a42ff4b21806200cc5908c0316993a6602c803700d91a4e33786929ceb0a946114e59845a2e9a5e1c5c7140a2f0a5c3c39b059d084636b819d172a39640cd8b8704222dec5e98b7d053a06445ba80c90306016403d80a90d661cbc38486af0e621a6c73a8681173939d605d80b900b217fc2d4859b1cea2e32747c0c905be2e9a73ec0591cf61c7c36f8213002200147484e7b80b21a8c3648eba9cd7120464642118dae066c31b862b04220d0a72bc18300b219bc338813d025606cc0718e569cd33a643574e598cde11e423e8b911c662e3272bc16702c5395600b80a91d461a32374c71f0dd138ae0cf833a992b03a4644c063034204d2380c72f0e011c3e37d870e98e71ac40544c6d87e638425e6c13917991f863f081b298b30ca41dc4c4380b2030c6214c4982722d52621c08500da30be34f86aa984f12f429a8524983f19c40cd8c1785560e5a128c07b04a12fe61c0839c97a719c45c24ba180b203240c281b302563abc3684b438cea19bc33881611cc603ac0c0807f0dae2e845a18bcd82862dd25c2c1e7055e098a597cb2f01fe041445c4b2f908604243fb4a058c1a17ea500c4bb0a12133a35bc6b701511b8e36b8b868d7b3a8475446bb8dae2e12051c2ef062100fe3378671007e1af435d86d7140230ac5c3805b0dc62ebc0668185179a02e405d819d18d22cbc6088263014600ac5f98451052a318c03e84791cd618042fd8a0518e12cbe066807b05262cbc63885fb0bfe18042cd8e6b1daa11f45f985a918c12cbe2408b2e979b1b5c5008b870dc62ebc0c2805b185619d4337867102ca05840138021005203ac0c08bd318222f345fc8c71165e11d423d845118c52cbe149807b019a2cba5fcc48901aa02fa5e6cc2b18220a4c03d80cd0cde02f42288c63179a0adc5f98ed503b6166c12985f50dca18047744bcd98563044149807b019a2f346384bd38dae2e1c0c280cd00b619bc338810b04c6023c05e8291056611346388c6300fa2f3623d8b2f9cd628163018c6c8dc7280436b8b8700b630ac3378671032205940b08e95004e00a40758167165e2d6403c80c70072021435486a70e661cc435886e3140a098c05e8291056611446388c6308f602a470a818d18d12816597807918563044149825303b607645f98bd304523122500c6d70cea18dc315867306860cf410f80a304520d2c14388f693a71b8c71582c8939b0bbc1b048f78ce223dc1c088fe92730d2c1da49238c6e18ac1a146bb8d761af601f86370c5619c436089990dae066c3758397067e0b641728223127e17dc5fc8938807f18dc3158671007e1af449189990dae066c3758397067e0b9411189d913a617dc5fc49238d821af2363c22706751b0631b862b0dae0cf436b86370c5608b41a146bd807e188c31b86330c5619cc33886bb0dae092435e8343068e08a44a38bcd0b2607c44e646bd849219c435e834b13511af636b86370c5619cc33882c313b20d0c111821f1ca91aee4cc819b16761bac61342f58ca614e4343410b8ce2098412f80270172398a01fc03f0dae0dfc31b862b0702042c12482290685092636b86370c560cf2085c6d70c6e18ac19e86d70c4618dc319862b0ce60d0c1a5834f044628342c98a050c9628042dc8662807f0d741af82f505de092435e892304ca2c0436b8b87182e2cbc0678ecb180605d45ac8baf026e1b5c5c380cf1d9605d45d7818518062d6402d812b0d821b1c39887290d761b740858e79007e2fcc1158bd2982f09ac1348bd3046a30aa35ec66f0ce2248c36b8b87182e2ebc0c881651d2a03ac5978b59018604e435e4c178dae2e1c064813d0d791b5e0cc8e7c8d7b305402c826500d61a6c34e87310e661b5c35e8e7917e6042c597826b04d22f4c1138c2a821719bc3388c0316b2042c0b3816102c602b400d8090980719bc3388c02982b19bc338803100662cbc5ac8c0381d605dc0b14923933219d4337867103362e640b08b3b0dd60e5c491807f03023a84613499985720aac1624923833639f45cc86750c4618dc315892305ca0b4c1d3831d067e088c4cf85f713322fe62f380a09247066c33a892316520ae474a86eb07792f8e0688e68974304f409c8b471d2a2c6259dcb3b17420aec16282b917c610a41214be389122f6e319862b0b6217fa5e4c489017d2f16149829517d12e8615d82c505722e841118e570bed2e861118e588d2711f423c8692973303ac74d4b3b95e60ae40cd86eb8ce21baa579c2bb05892b5e5db818517212b3e177830e9417060c5d181851cfa2df2503c7310dc5275639786da9277032c0638ae08fc31b4434fc72f0d3d1c1602e8bc48d272fec7198bf88d1f016c0548eab02651a2e3378692858b0024050866f0c6618ac4918c2f058a) (ReplayFast.packedGroup 6 0x3a8474e81650e0a3bb40b380e3091e2e8c14f80a08d771a2c1088e750db51ace345803f042219bc33886e317a60ad41cb839906661acc5db8e9d02ca1b6c0b380e31d4228145d185c701411ace34586e3042219c415a833306520e5c5e986750d663a7435d8009077a070459f46bb8cde19c4108816501c63a740b3868b072e0e647508ba3053e281405046b38d161b8c1088671056a0ca41cb806500b219d43378e9d02ca2e640718705077a070405f84750d6602a403d807d1ce11ace345832900b21acc39786c50d76312409546bb8d160ca435d47058cde19c4108816501c63a740b3868b17320ad4199839707322f4c03280591d423bb45a18ba3016211d403d8e9f01522d1c0198c1a8dc71a2c31b862b0d5e1b5c36d8c1f074e0cfa357c68b042219bc31b862b0ce21abc148839707321b5c74e81651dc20cfc0b3802701c60e9c1318bed17451abe349868b058a1abc23a866f0ce208440b280211d3a1a2c5cc82b917191abe34589990cde19c4108816501c6009c74e81670dae1a2c02c83971dc2098c1cc8b43174601ec05486af0d661cc439786cd0d8a06cc0958b748d271a2c10886370c5619c41558397074e1b5c19f468b842219bc338868b02ca00a4631868b0dc619bc338821102ca03ac5ac81390d821b6c60a803f00fa1a4c5f98bd31822302c2e38c710e0a32140c68185175e31a2382c47508ee3a8c63046938d161b8c349818d030a3b2463446938d821a2c61586e30cde19c4108816501d62d6409c86db0e0a1a6c39886af052a01f402c80a908ea11e4773468b8d1619bc108867102ca00a474844ab80ca123c15b84aa8d1700fc345892317a61b5c77a868b12462f4c33786710422059407586c10db61b5c65280590d262e445b18c19006604e403d8c1b015211d4735854f19211a4e345892317a619bc338821102ca03ac36086db0dae329402c807d0d2602a423a847908f639da349c03f17a61a4c02c86af0e621a6c59085c71dde2d3a590c6af0e621a6c02c8eef16e11b7e1cd81b28d273bcc5ce468b842219bc33884890d16019415b8e9d02ca02fc0758bda8d1712245948489042219bc2a786c109121b5c1088e9d0db619bc3388165004203ac5fd82b31d6601643458be916422dec5a68bff00f604e43498c468d171b04244868b0dae084474e86db0cde19c40b2802101d62fec15980291d662df45af841f1866076c03d80590b3639a475f84790dbe2e545b4871f027239ea5fdc211171b2f6c05f4b5f971a308c5af4bdb8cea2f6a5becb4f18462df2290c5210c3d1a2e24482110cea19bc3388e9d02ca0084075868b056e02fc5edc0df01aa0602345c4890dae2ca436086db0cde19c4108816501d63acc5ed82b30d162fec619cb9116c6308e09c8e7c96530844337854f1d2d1b6e10880c9019630cc594468b88ee01f4759866f0ce208440b280eb01c61b5c02c80a90d5e1acc398872f0d361b1436d8c231d1e2dec5a6868b1cb1308e33786710422059407586d7169e2df477c8be897b7103c5ed4c0b98f2308c6054ef982721c12631ce9118c53bb633a866f0ce23bb277bc07b0d1d2e8e5be8ba11745248e36b89229deb062c5ce8b911de7171c5be4ef18a7229f2776ce9d02ca00840758eed017d3bbe019813900d53bb606980dd03013ba6752869a940b12245024e71842219bc3388c191ce2059274bc18b031e1b5c5ca4b3f8572122459f8e969c5b01647164ee78a9e31a2772c4890bf52fb65e2829b17d93b8e1e28e569dbf0a6c73c4edb81c23b62502c2ad14091c1e38387138e661c4a76cc2a7017d3b5602c80a90d5e1cc434d806f000a2f0a766c0dd03953b2e1d981c89d5702a4755812c8e1302a435786b30e621cbc34d870900da001c2084ec98cde2eba75dc0a90d5e1acc398872f0d361c2475d8410975f38545d74e75855639d2762c66f08a13a5e74b80be9d7b019415480be9d470adc7514e6980b239a275dc00700dd3ace14b82a117d93a9e24a854e9ceb19bc24180e11cea1142638c0a118e13a462418450986f00c40444bb78192032c61b8bb69d1f016473c44ab895617ea646c0cb08ee3232716c2cf1c5a39e2594c0cb01862ca273fc0cb08fa16846464c379d4230da255c66f0956113273ac025017d12ae25580be9cd3166c5e146b98d7202a272cc1390259395e2e38442994b0a7473a4c8d80b23b125d0c13d174131fe35780a8984731e414b8c10979b02a435787310d3601ba5e1ce7f04292eae1bf8342963b016458e4ba7854239f259bc69f0ddd2c9609e80c900e701640394b1d806a01aa125c13d01920a5473e42118c6e18ac36b819b068602ec05c866f17a62cdc125821108f2120423e8c8d0bfe17ec2d48c7f09461132125c07b00f201f45928b2d183108465e982110322066c0c18059049630445d180c9027a2e9c05486b3163a1cbc0018ebc974f2f4c05d80b9054a0a5c6118a0518152c76108819117a62e8c09e80c91835092e108819103361b5c0c180590cde19c45d3824b179a04f45d58baf163a2d1c14e803101d602a40b186af02ce1cc4353808504d23962125cba70422066c0c180590496000c60a812b053a3aca125cba70422060c02c866f0ce2092c0b180e31d212e9e0c8806901920b7c0618bc3174d092e0c8806904963a3c0cd824b18f2060c642c059188d))) (q (q (ReplayFast.packedGroup 6 0x1da23eec2b30fa7078412e47939c5e1e4c2ec87dd1c4a1f4a717c07d00f21162716c35115e9389603e807b1ad5388632486649c2b0b641da4dff88b21e4a6bac1af02d935ae2b585d09a7f12ec2944d3d80ba1c347618e831d8e003410a4d1980fa11ec3924ca5809e024a648c3c5191b104c642cee900dd31fe0cb80df09551cae02d84ed0e5638940994c7982d202121c3c29707360e1a638c03718d3032c0374c63806e104c630cee900d93146022809298930ab430684890bf1311e0cc80f102b92f8e2ee84728a5714ac6ff4baf810a2ebc0da4bbd831604aa5a3c0eb032205cc0ae428384ce07645a3428197c605ec0258283050209fc5de8c438c8a19f261fc19f026930de2438c3383461532615c03500dd308e6b98d7508fa109c6b545a7890e15322d2c5a50b4e18fa60fcc1f0272051c6b94c1f9a32050469e43d385560baa1e8c3d307a218fa60dc46b076130661bd831a982b3a1c10a43b1876219f25a7c283169d2fce06e8bf298230be418d4c0b80c6067c05f4c038ac207425ffc3ad0cf92fee617808697e7064c76546db80c61b6a5f6c60d05d52fa614f8ec68c1f183c33e4be78baa19f25edc19503910e361c680be97870aac0d18520972b068c5ca4bbd823e049c076831a976f0f042084923833e018c4914baf9dba1b3a5b1c49516c52e8e248841e973b0a542cf86030be12e5615c8d3e9723067c59f4b8d85de0d6a5c3c6410cf92e0614a859f0c0638bc10a4b7d89da04ca5bdc027041d2dd608781f700592dc6265810c96d3059c08e4b63857217f20f1c1e3041d2d7e0378e8713312d66242841e969f11bc04a4b4d85720a2624980be850b0a2433d8284968f0a4c77582529687009c079831d041d23f61fe85d91c72164236ac0d508da02521e6c07b04ce076447e43cb879a0f2c31f41f383e61b543734b15818e00ec1368b14967f03a409a4b3b869607421a0ce830d4601ba19cc3390c620d02594c2191d82104a124c05d049123f614988fc962b01e475c4b0f80ba2f0a311c0470c452c2603e8c8c96030a5473f4733852a38b234cc05f0d311cc614b8b868e5f01f472b472d80fa3b8a395c47917cd1ca603c8c428d27019c349424b830a092a393c079186d01be02c806e80e30164038406d80b201b2109c05d0425022603c808884a701ec129441580be1052209c05f0825021603c80848823017c208441780be105a10bc05d042d086602e82188267016c099412d80b604b2097c05b025d04c602d81308257016c095444180fa1102043c079010d110e03e84428d231cbc34847238e5e1c8a38cc72f0e311b5639786d48d7f1cbc35f47258e6231fa388c7310e211bee37d872c8e3f1bec39347038df61c0a38ec71f0e551c6e38f872485ef1ca417b46ff8e521c7237ac7290e351b4e39486d28d1b1ccc34646978e661bfa17bc6f505ed005e34b80168d2b1a5400b46918d22005a346c68d002d01ae064805900d5266602e8ede8dd7266437545938c86164a18fc647063d0c86323832089b7191426d45318cde14c209ac0630269164632185908b33190c2cc45958c8616522cbc6430b2d138632284e089bb191426e44d98c8a136226fc64509bd0c76323831c8647191c191431b8c8e0c6a1b4c67106d12be632b82e895eb191c7104aed80122c3a574c00916112b960048af895c3002457a49d380122bb249dc00915d1248e15c8bc891fb274c12948f78bb219f23f0c149036901ae3f0806a91eb17741434715852e03341cd82c88dcb3adc37246f98b4235aa360c1970abe072a20fc067083d1ad62af86b1832e1532354c71f0df1172637d8714849339e41268b14815302a412442d580f2031c136803b010902a636080a900122c24118892281531b5c31b862b0152042e118834281531b5c00486750c6e18ac5808af901520a5c1dc82d517a60d0a054c07d03223a740b981671d2a1b5c004866f15f22ba449d8ae115ca0a5c02d818b0072042c04286a90e661ac405484791c2a2c3a085c00904ca09a40858af485ab01f436b800915f20b7c5748aed00b6062c1cd82d515ca039409b85c9033a2c3c23c8e8c8b93002436b8ae900b601f43378e9d02ce06cc36987290d6a02a423a84790a9e2c3a16ac00915ea2be433a866f0ce619c460180eb15c20a2c731826911ee23f40ce88f50b920b545874b218052103257ec19d0a412b5e0048afc9417314462e46238c4618d4217812308661362382c0eb00591b8e02d805d16f51b6e0c980be8d8b0acc2ff421580ba085235dc1a106851ace35a80a88d5f017476b469381c21a2e24280be8cff12f4705452181c212ae24380be85ab19fc1ac852084230b4c05f40a185aa02fa004c67104221a2c34982b5072e0e6400480a11d421acc2468eec81430024349868b042212aa004c68b16761a4c34580a10012084415a80651d3a19c41cb867506520ef40e080bf092a0ccc3578b81031a30fa050c68b0d26084433882b506660e5c1cc8bd31d423bb436286b3092a0282349c6930d161aec16246c58d5e00fc50585c715ad1aee34582110dae19bc33882b9072e3b841cc8ea70d6719bc338821102ca038c74e81670dae1abc3598ba1031a2ef2359cb7503122e52357c68b04221acc35d86af0d8a12ae25580088d8b1a2c35986bb0d5e084433882b506660e5c1cc8bd30cde) (ReplayFast.packedGroup 6 0x7c7ff500580f62732801c495056602fa800c56d0ba13ffe241844a9ffb0c0419d4ffb820a3d227fcc6530d0519a632b86689fef146426c862f05d131861b683688e131c24000800f18c12e9e09e8ba69feb032c34c4ff38c7a0cfa7f8c3c108293fbe1338714991b123c15985f88d33323434c4acd8b7a16ec5664fed87c23c7a7f5c53d0cfd3fa653883e114751ca601887289fcf075c150821298a3033c6284fe5808e074a440c87f11060f84440492d925a0f844894fcb833a049a71bc57b0059079e0f38e368a971234296854a9e230df47e545f780663c422fac5f5017a17da7f1c4fd0a02140c5314fe18c9a198a7cac5a31f293f7e0ba80929fbb12ec2664f338a5a057a755c185019a3aaa128c2510dd23cca7edcfa50e8d3f660c684ed02593f5e16183a08d1b01ec0ed868c9fab18e426f4fd38f82137a731c0b30042398a044c26d01113f462e98f6a9f9f06bc2ad4ecf85363b3a7e6c7eb05861e2a7e5c5d70cf93f2601080190c8e1914091473781461cda7e3c61706213f162ae854c8db315cc2c945b38e261b622d7c5b30c5a16ba7e1c0b301560742307c60f04853f0632586829f7f0e047264fb9816e00947dc4fbd878a11027ddc0b3015607447d54fb98baa112a646c015000a32327dbc5d30b213ed61f48fb38d2e1a727d5c06300c23eaa672c5db0cf9318e1e08c62966f2cdc1654ccd80ca018c0308ccd1aa204f46c24ce180ce018c0308ce5197e13a46704fb18ca2179c3414faf99ae04fc65c4fab9a3e3eac657806300c23eb609b8cb89f57018c68f80611981347e68f813d0286345a68fcd1f027235027d4c2151d2604ca6cac13d1b2933160e88377039532ce0318061197e331409b8cb29f4f18341214fa5869e1da2777c37d1ddd3e8e15d823e9f430dac1dc4d9180ce018c0308d6119aa04f46c84f9f80ca018c17c833e9f3b019c0328f9b8ae616c21c3c187070d1a6634c82149f33066409a4f9783ae3e5615182149f2713640914f91817602c40e84f8f86e219f27c6c3d70c7d3e2e05583c900a600b270bc52d1c2d3e2624783d708953e1e1a583b69f0b04d41a14ef586d63bd27c1cf831f0a1fcc08288b49f0b03fc084883e9f072044447810112d53e0603180be9eff020c0b84f7d8ce20dac33e4f7b8b7a39825accb5908693de628c8e509eef15ac2c34f758b123dce30986629ee306547894f6f9ece18642e54f6d857217da330c64b0cc13dae2b985909ed315a42c34f678a6e148a7b2c5e31ec715b42e54f6186fa1774047828a9ebf0fcc201802c9643006c5904f5d809e02627adc2bb0c0d3d666dc8dc50b8e373260acc1500dd3d5e0808f489eab174c33e4f5383e22b3a7a8c5e10d0910f628a84d8887310e421e8e549e9f15ac2c44f4d8a0a18527a5c43f0b953d2625c84fd099d3d1e2b5824d1e8b10fc2e84f43820a133a7a0c031192311dc6484ea38c8e3a8a79fc2ef06b93cf629b85248e4f00c40368c2f0e4d1f261ba87c89e7712ec2674e899d1204aa79cc04f01293cde2f58e649e6b09341ad41e983d207ac31f4f3380f60a4c35b4f318f460df40494f2f8a9a02b425a4f2d88ee0f1420b870708853cae07084b49e5311ec1e285a3082d3c9e03e84790e493c96150818f1d8d09de069827701293c8e0cd836502b93c860ca80be88cb119433e425b83c2096a2c6c5bd0b193c7e2b5858a9e3b0b0c1ce4c6198c2104278dccfd0282339a78cc26704a13c5e02881229e2b30bc0424b7180822dc2789c2b1017d3c46065806c9e1f132c286446f88de02542eb84b49d57016c7554f0d83b209ac1284f0b8af23c2632d863e8dcb0a4c16486e504a13c1e14981d904ce094a782c47f0b3a104a781c2f906f60c72780c08308b93bfe2e68efd86fe3bee12383689df3034c04a4ef587123bce18083689ddf023c0c04eed97860ef26ffc5690b111f9625c84f9099d1f2616c83bc8f2707fc18d47698cb23912093c0eb02b90486093801b02411d3e2f286848e8701f403c87430f9212846ff47438ed21d3c03c874302d91da63b487e50f263bae32c82e89c5f13643e0c6390b211e4e3c987c100fa38bc29387c89c5f1da43f287930f8201f428b8e2e9dcf12fc728435586aa0ed4722837f0c921a12712c4bf09b11e4e3c9807b06f60dc471247938cde1da43f286410f2619f273bc0d509691d0e0d587428f6b07c413947a381aa02523b4c7690f6a1e8c74e84f71cee136a771c5370aad3b8625f84da8f6b192c3da86649dbf12fc26f435f87020d7a76bc2e50c213b2e28286649d930ffc2704ec18c9639aa75fc373040e0c8a3dac4fb0f693a8e1b9867c9d1f0be418f4777880a165a3b4c7690f8203ec03e80791a7e14a40b787a30c3a3a3c3a747699d461f2407d807902de1d3c3b481530eed3ae62de86629d6f13ec26747878bca173a3b4c07b06c20d7c177837f07021da43c3834506f63ace0e283b69d4f14e42aa4ea38c961d0c28586649d430bb41884e9f8aee00b2293c5370a4d39de03e84b7097e39da74ec64b0cc93a5e17283bc8c2b133c30a86649d2b06c42ad4e8f82320c443b44e8d822e137a73fc5770aea00b273cc4bf0a6139de29487c09ceb193c3324e71838606f405f4e6b89ee1992734c10902dd3966103831a9caf14541ff84d89c730dfc1cf4e2f9a7e1e8a712c777139a)) (q (ReplayFast.packedGroup 6 0x10dc6b58ecb15453d9e1be8671170e10dc6b58ab096cf09ec0f5843720823d9c2938b66a09f03ec1884f67894e10dc7b3864b203e413681886649ecf12ec1be8671170e10dc7b38ac8a0830df43388b8714aa2ae43258ecb094e2a9a804c61d061d2abe4d19041131d270e2f28604937b088c2d749b18052007c09143678ce20df44cf8366930b0df4338899e9307120c2c8889b87ae11421b3c247086e407421b82471a7e26146b5898283d709ec1b38247086e402444d89b103d635ac3c38d3f14d126c6123843703d623366b58787155d226e1b3889b119a091c21b89cd136212ec291853d1379233613d83671136270c4668a55209704240515009a01218441538483208d402624782b3208d251680485d0913709ec1b3894503d707ac13180bd08a21d961eb876483d707ac44d4945848e10dc80e89451a7e2612823c26300561142818c4fb151126a61bf868486cf26a41b34f2f87fa3daa72fc5e71cbd3ade0cc80f102bd26a6338836f133f190c33e47db8a6a155a3b2c3c90b210d9e81884a304f6091c21b876506ce3cba3b2c99f20961f6c8238f7b13522ab425d8eb70ec9412e4d08f7b1325267e4cf8a73156e409456e84bb1d6e2a72824c4fb1189411e55c84bb0a4614f454f504589f625ea3edc7db14e9410e80f8ab6a0833dbc4c4503f9ad6174446f86131d9540f61fe8fcea07715cc8135039835e05c2819c5690b6e161a818c641205f0dbc338867ca04f195c2d5502591ca042453950218bca17ac5374a438a6e14e4521501f89763d9a7a6c53d150d26a608488dc934b12e44d2427b935209ea791c4b91d6d34e628284d29353054c222844702a20534047837d13520a3c69c82db1db134e601180b504c526a60f08201135134be05c81d096df13fc73a4b67894e297a566c381137d27661c089d0939f0e0417a49c782121f924d4c263016a00b24d2c1091d6d262e0848f4c913707842c947db9ef6299a1b3c3670fb61f9e27d8e748fb735ac3c38ad48ecb2a7c5488f7b15390d9e6b58787152509ee13d83668ea334bc69c86811a6916d62de866086bf186c188427b86be16d4819902f0cde10dc1238445094e40c479190170eca19f413d852f088e1d443ed862d086e164c3c38d6b139a273a3edd033048e1f6a3a8c247094e1f9c31686590cb61d4422f85968ea31d4444d8acd1cc1226e4e689d88fcf19bc21b8247188e2e1422284a720623c8c80b8765206614bc22381e904c602d481347db886e07a413180b5005a03dc815863e8f3f23a40848a768ecb190c3b28d6b134a1d3408490208ecb226c3a68109203d1d365b38b570d022dba2dac66f06de19f41af8445048e10dc2549025003240bc25390170c861e7c03286250c42019c2da864313521d343f387db0212179c5b7435f8cde091c21b876513160d7c321867d04f610dc4e3835ea06f179c732498b8cde38a431484450eca40c47918621188e2e141a14765888a19bc123843706de19f43b284a920491d963218764913b07bc18a4367913a19bc1b3898b0c8619f413d89c69393042418849c788be16624c5c437048e262c4e389cd1391271e6b589cd138d40ae2b385d0a05313e454f502382120c527e7c2030b313cbe6b5878714d126a66b587870fa926964e68898929706ac41447a5835620aa3a8c9cd13b51d363a68d6b0ea11e7e3d28d6b0f3d251e0d7816a8ecb1d946b5876a913b0d9c44e844520623c8c25190172062091c21b8f2f039e408c4b8888b12de252c4b285e50a7206bc6d7489d86ce40cc817845f088a40c4791852f088e19bc123843709463cbc0e789a513521884316867d04f6165c4a3902b113a40a47e749a9934a26a4321867d04f616624d4d017170a091c21b8947205226a481a889d207240aa4d4d033048e10dc4d4889d205604240d78b44935307a4131857d016a18fc4a9c0f70059251e80a894712a52696320867d202e09ec2cc90330cb240da44ec9a9113a273408487e5134926a64e689a8a07304240d78d20a06f19040f48263016a0abc01680f70c7e15f41749035884e16ba797d03105b20dd47975033803a006c13180b902b940c605780ad04c6009c0ae502f81d60492816c4ff107140ae44e889aa053141427c89cd1381409e01680f70685254621185ae86bf25141af8950839f06440e7436788c61114223866f06de056c1b3836504ae19f48139025005a0384100828ea04f188403180650685262e4c58d6b1319409612a8159017d408e80f9021939a1e1c4d94f2385623c8c0cd8021017d407e4e689b0a03b25ac6b5896ea037133c80cc61d062122764e687871139226e4e6889aa02f0acc2fd4f2f9e5e0ee24a3c35f128b174430d856b06c225121afc35f128d254e4aa894f202e16f44a950178cc2255280ac5050a0e2062797c19103952ebe0628bae96eb08145ba4b4381d22d0a792c5b91fc1017602e8f248fc303243f04733890e3cba395c18d0e5502260658732807700ec044468d80ba1a327b7c5e51edd11be06a846e98f300e463c4731819a1cc2397c47b0e5d1cb623b872c8a9706742a54f33833a3cca809c19302693e660788f98a02316dc6ff4f3181aa3cc275fc3511d7d2d3e06a8b4e98c30bec630452b833a14aa704c2af1c11403e026820ea01b007400f825d017a112a805c5a30d31402630c8528a00f) (q (ReplayFast.packedGroup 6 0x4240ad816b03d223ec0d487fc90fb07ac2eb815303e614bc2e98883021221f481f893690fb12b44c5452f886e14bc475887c869b0c0477a83890cb20d340f3833a91d70f8421b845690fb17542eb9051121114be2e985d7210e24ca0f9c87d03e607ac0a984370a5e269432d85d520da174c21b906b1f124252297c5d50ba6256c447808311d507a632d86711dea14bc80681e91e1600b2475c5d50ba6409c4ad487d92ba07ce0a981eb0bae10dc1ab85d30baa21f447781f311d53d8e29c868292bb07ac2ea85d3086e257421b81eb212e10dc7b150978baa174c2f5895d92ba26944c850958baa41b44de50938a72292a848c3a1212209d274fc5990b26102474f509182d20c5248bc91520a2245a82ad05514b5423e17283b48e471c8c763508d89fe25920f5c4a303d5422e180907f8cb60cfa269c4cf09a618741ed907f062542261bf8686a10b3e9446f507b83e2408a820cac915f31f9454f498b8212262c8208614920b3e944d042e7834a0e82050c2e70141220627d89768ecb146c17441eb82a622040f589050eca22d2482c4371172421c45b906d120907ae0f5888115f2246450c90498106409e21b845895f31d9444081eb086e41b48438af9142b420450a8905142d2be68438915122e241674088898bc226f2440c15303d624144448881115e2214456876511b922b60f883e1115a239c2c586190ad2133447088db89ee2be2456c58b0c32412426648818eca07ac0a98905111210dc83d8881086e22b44d288df210e190424188db08960f5478548ada0da10dc45888ab09063a04843844b0bc222b41eb9026910310dc43f888108ad41ee0a9907b203342144d290191d39421645581f114523a742658f1ea0f7054c43f90851105222643e8765086e2244444888f134b0f846b5845b04d63fb2482c76503d6241483d8437134a042421b9083210219c451f864106021964241844b1f1b0f547c65083921624d41f084d1097224924d2c65d0212059c84190890106116c1f089a4a11328a451950838212242c49a83e109a613ec492507b886e1d9447849058eca420c0f58904920f0dac5c34905920a241c084907b010639a283dc437210e28a4518ca37207e28c2483c109086e241c8428937210e40fc4994907a0da10dc483890d1d02421c2f08909204e0f5c7ff4905920a10dc840892d895a24b2514c1f1062924b6084898b062a07c45144905895a24b44c58904925b04244c58311125a41ea841d0830ecb1d947ff50878ada17ac2e5508587c2115a0f9c1f31ad5420e0f59082a0d741ac74085e10b55420e21b908506ae420c84381f387c23a0414f845b1fda020c04081d903e63c32843d083086e41b48358e810bc216bc308848301c2056475e5083886e420a842cd6b2107256c4779081810611624c9c65b1ff9257e041827291e323c44c9895f07c241e6041845a86cf013404941eb83d6054c1b3836f20f141fe0f78598a0fb04244e3507b8c3a134283cc2dd050e0a2c10080d5012541d629c8e4ca0d7256c4ae90518bd63a0281fcaf909ee406a80ec3d70af90d9e0f5836704ae120c225802500524072815d02b0b2d40767af85910b320f5c105802c92730e2449c501989f6230a4e3d01909a10d9e12381eb20da0dbc338843706ce271c6b58a4b203a13dc81f8eeb14e940fe27f84ad14bd4076329866520a1271e5338a472002194c53285d10b9e159c2f0902714d6199427f84ad14b50d9e1b78671170e0d9c12381eb02a610dc4e38d6b203a40fc4738a3f153e04241f090458972134281fc4ad20d540766b5901d0212185451f83e109a5407674e88e6938f0d9c0a98437095a269412389c720d63b2e7658abe934b2b4c54889a511b9271e123903f203a2afc4e38a94a07f40fc469501d821218521b3c36f0ce22e1c21b81eb048e40748368367205e18843129075132625ec4af904520ef12e41f084cca0eb35ac2e785e10bd616ac4c850738a0a3a72785c67106023c2a838c1af20df14e42ab506d879e122c225506b8a0a13ec5448d6b150941a61018286a0cf0c04832c39506d107ae0f5836f08c60b74145506380f239a2830c3d501f20794228505f88be120c26c84c1097e114282ec1af0352218282dc53d0a454166329853d0d0d415e29b8e4c9297252c451470589b2136c1e48704a0a714e453d427b803e0f2413d4407880e3a32823c34b06713d9e26f8aad81d604724c2c3fb04f7047426f41eb84f607ac4c28165133f009c0148263017a11424c2c0b90176411a4a2c0fb01450d9e4d08d6b132d07ae0f5827b130a0d9a466c4fb0a0a2a121b3c67106fa267c1b38247086e25144664a5381f6133a1b3c67106fa294c1b38aad133e299a556cf7b14e50d9e338837d133e0d9a500c64b10d71424332436786ce294c5568f6714023dec4354f67940221da556ca53155a3dec55b44a5894a02fa529c67106fa294c7b39051970e29d27b3c4371a7d2d9e0d2839e94a70df45c38ab8930b09ec0f58247086e26145b38a531ece41448299057094e296a82bc64b0cca415627f8a46a0a7091c6b550518c9610dc80f8d6b0cca129c820c4fb150928060828a009ecf0df43388b87086e3d9c6b58a6a9ecf19c421b8d6b06fa2e1c21b901f094e2afa765c4f91529294e4c28247086e3d9c7658d6b14a53b2e32584a7048e) (ReplayFast.packedGroup 6 0x13dc71747c18ce2174c5c387c1122a235e1ff8fd08f830ffc2e987c0916f19c41b885d3170e2b241ff87c18f8228c21ebc54b06160f5a22dc5d91e5d11361bf888487af22dc22d815306020dc43218671086e19f42ec844d089e02f401583d507ae0974785863f06d219241bf90870d0e14dc77848b783d222dc22d48c5a09e137a45bc43702a622bc1b888b7086e221445cc37f09a522de3218671086e19f42ec844f07aa0f245188f0b122922be3218aa9210e2b0c2b986710602196c31f8a8b096e416a442c65906021e961b8836903ce052c0a78f8489a717942e586130d09116e0f4845b09a61e9444288af20e63e9448348af925e235c83d8abc910b29cc48c88b914ce07c4442834d1ef629d2442c9e510ff0b0c848480586fe22223d2c153086e07a422d87a5100a221443f901f116e22bc1a689f4915f407c16183a10362216a442c153115d20160a988e48fef0dfc17a47a5886e054c84244d38f4a134c1ed845b03d210dc46288ff13de201421b87f7021234e444248ff925e235c83c8a2a918b0ff426948a78c8617644564833858624b2269c7a508b607a421b883309a627bc4029073110b10dc44288c5069a229a462c8c511c313e47534885a0da10dc44281090fca238447f908113bd23860d78171124a020c51148a79282420451f4885910a229c47382c30c1217842f3903b11c1201640289ef9232286484088b88cc313e483744d383d2116c3d288330bb2134c330867113de0dac5c388e702122be24f7c83303d2116c3d286610bb220147b58a330fca27bc54b89250bce242a519c10911c2393c7d8490791ce04248204805a04a1f9454e46618bb229cc7b58a6d21263ec2269c5d9100a141448385d90cc2134c2dd81091e5e2382483d02509a520164028a72906707a43d2845b086e297c563892f11ae20cc8408a2a906719c42ec890715923dac56085e7106624bc485c2c30c11241e084903109a5239621b8a551bf2292a46ec5730b291e960a987a4915f410c53948058bb2398474e85bb0a0a3cbc53647a586e2190c338867d0bb207aa22dcab702a619140f48437100a241c22d83db07f6177c3d287f788ae22ba3d2cf7d0f49116e4838ab702a612fc21b84df09b203ec22d8ab7097e137c07d8907100a23943fb88dd069a1e9246ec94114522b4a3fbcab7097e137c07d880511ca056c0a98671110a239c46e81f10fee0dac2308b86920f239455b8153097e10dc5648f79201920ce48389fc900b0ffc55b8153097e242c21b84df09b203ec519845b9ece05ac0d5883308b620127b3c4f70aaa393e29c88c494672adc0a988e51466242a51ec5391c9d28ce25f84d909ee155429c8f79153d24fe1368314921712fc21b900d0bb23d9a472c1e9156e054c25f843720d628c41ed83fb11ca115c51990511215239651e893f08b62392835c3ff156e12fc5184ab783d60fec0f4909520d6136484d8ab714fe14e432986830bce2acc3228f0b1d21426e27b8e66a1330f242274f638ca2179c7b150978bb21f0284ac437210b2a9c5449083897a416a835c4c11d21414e1eb8e90a0a307c42c650498c9e198a81fc5d90b21260e2ec89829aff14dc3434909835605aa3fbc8a711ae23140e687f70a7206c46918d7f11f604723d2c7a5128e242481f47a58f4a03fc41547a58f4a05aa81fc1af128e155c07f853910a1409e2eb902ea0330f247ff500d9456235c22d892e9f8f14dc8294f67880a166447d8f669f73196c2bd863e83e714f429b8a8c83d307a40f94f8f83ce0da2735c6450baa3df2189c61d06252cbe6fd8e6b09b128c626c84df09ee03ec4c9492d835e0e82189c313125a162a50ac57703f2164a4c9cfc70cc9262e3268e6a92bb15dc0fd859283d3128c0f4495b89be24d61ed8f1e9267020c6ba427b8cb6088c1a141e983d212fc0a9815b090609ec225445b8106116c0b7892d87b603ec26f492986020e4c1b4490989ee242248bc4f709b124568438ac4921303ec77048fb897e23c602a88ef80a2137a475c8eb14b923b66fc8a4e90773a74285883a91d713fc52442e785760b9a38ec4bb09722a0a386c71d0e1922de55c9073154d16062c0861e915b19c47c748ab8bd622463288682911714f454248898446264a441c1050c2921fe494901f125d21f60f88f4e8a5f188431285aa83d307a40f9c4a303d7120c22641e983d207ac2ea85d702a607cc2978a19117224640418b2f02dd14be0f5815303d214bc2e988b5086e3a0443e85eb116d21f62e988b5086e21fc740452f8a5e07ac0f485d3086e21f444190810baa3e9450e48838ba6175c21b8e81122e21fe2f0909490fb3e94535452f83d207ac2ea85d30bae21f4297906d086e192c33185b9142921f62eb85d30baa14bc83684371d02222448b452fa0da10dc48a9087142907ce0f585d70baa054c0f488ed12ae222c04185d5204e255a0f4c1eb0baa174c2eb843702a607a40f988dd1122221445688ae83e717542e985d703e623c40848a290212420a0f9ca33210224d20f4c43703d214bc4d281eb0ba617540a9887d03e607a48428437203121f6297904903d11fbe38d870c8a5f07a40f981eb02a614bc2e985d5115607c418a81050fdd14be0f981e903d617542e9907b021210dc843892d146107a643e88eb03d6175c2ea815303e614bc7dc867710fe))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c7fe4723841a07940fe864b0e46413452f4723841a07f432e82bd05f607941b88723142622e45304723841a07940fe865d057a0dc41a6864b05f6199428488b910610d363258dfd0cc9083645381fd0cba0af40f2820d05f60d3452a85050e4638c44fa47239d2a216a1a6c2fb0a6e41cc71889e50ab206c4421420d83ca0dc40fe865d057a0bec106834d170e008c012880f18c20dfc82b90730f350d360f281fd0cba0af41a6872305f617948398911121638c44f14723a0e6295a1a6c1e5069a07f22bfc34706390d3683985370f82384450d41fd8afe07f4391898d15921f2c5c3834d125e0dfc7018c608e4707f47d281e514ea2ae481488ec83fb15fc1b881fd0e4626046368aaa8e4707f439182bd12561f144b38b871575259e17d85e5121638c44fc472383ca15fc72c896711c225d20fec8a70e4607f415e8a2f0f9a2e1c1b882fb11722b2a0fec1e50afe39644b484bb03f9380e0f3865906923ff23cac51d16b11c8e3918795057a0bec7184795869a1c8e45381e50e460af43ca8a1d0f5210fc7b78b8714ed1e5639182bd0a6e12ec7018e67170e382c3ca4e038e4614dc7b7843f1c06396a733c4bb1c162902391c57f03ca1c8c72cc37118db0bec72c4b8786e20bec1068b870ba63edc63685929cb30d4c72c4c6d829e31b2732c2070b29396e4f08557036220da727c53d0a49083608a820d064115fe185857e9c23113452b4a79845216c22bfcfa50afd0f461e885b094330b0c303496f87b613324abc5e70c0d2456082831090771794341457f82a60af2227c2c30bca1822201c48d08950af615e8403131207944b387e712e9100e0f282bd080625cc4538963131e12ec4d0844f1c15100e15e81e5080615fc0f288a7057a1c8e6f8844d12ad15fe839896e880707944b487e712ed0af6453840310762aac0f28a59057a13e454142bd92562ae41b887c70f8615fc338830107ae2ad470884b7099a0f6c7e88abb0bca156c2aa86090c0a062429d80cd057a1c8c2e0483b9076245450c84bb14f2380e27c8a25087e407a53cca2f03e6382a50cd0291591245641d8fdd07b623b46f88a2f087e288c48a8fd1159523b67338ac8907707945318a75143a10fc47644038806286483981e51076286252ec509110528660f28a510fce29e2201c8a7080637c450c84bb1c062972563c5d30db1297674e8a1f89f6287a50cd0311d39285e2e985988807100c52e81e5089a309c525440394ba07942014a1189fe28423c7c1b10741100e3c78a190c9614dc34188ab0bca285c50d8fd10ba6100c1f98ac70db129760f28a1303ca297c21f8a23210e298452e85d30db207bc8048e0295f328bc57c8aab1c062b22717c4bb1c05384632185731e1137c625d8f3c9a7308242cc4b878aee15d455b44098bb2007c046840914fd2cbe53a8f3714e12be655584bb14c50c261848368901f203c55b4ac783f22ada557c3890296260e09a833883cb0ffc0f2475d8ada178c2e6444f8a6a25fa0f2c15303c908862d885ab044217ea0f2cff703c90d5629c853712e907961aa81e50232113c4c1875d12b31dac74e48af815602dc25a480f816a09723b5c763101e140c4bb4767876e08cc1dc47638a1613fc40641fd93022564701898c83cb138426f84c3098218e44c1844f06aa16543b181fd041a38440f280ab09691d8e760875c8ec325f470088168ebb26844c48963087e2aba227c54506aa174c7e888af0b2218e42bb857509be113c0888117023200b40f280b50ec21d743b587630ece17fc29b85eb087e37c2561c095030122be2e988af20a607a43bb81fd041a046483084de958320242808926957b217c2808a82956f053c0164ab381623ce254ec92b184e249a184c307061200b23accfcd0eb12a5e21f8df894ff3a4423949fd84121652497cac7125e3c744fe4a6d87b200b2086c10d1cb606d24c1c5d9212e137c4c1817708e524963218f5486ab054c1aa48ff880a236e1e4844a8f8317947e0444d887e149a1aac3ff06a90f5e2b685eb1dfe39921aac92511fe0f5c3e0844d11b617941aa891f8a723fe21aac8db0bca0dc4541891f0c120aec161835513d1236e55c8a7f0a723ec42aa88db1565113655d844d15011f061b886711fa21f0455a8ab911cb15b42f58f3706fe2392492c92507ad113622682f494630dc432186711ea923fe1eb88ff124a28c2519c5391f8128c65188a330bca3f0429c8e9d14cf142c4244a3396de2a02518c85b145b142c74e49258a6e24924f7c65b044615cc2d649258a4a231625b861d1189241e21f9086915f174c4924885887e115a3e0c5d3170d0f5e48383d707fe1f0455485e5115e2aac53c865313522212457c7c1115e2aa24efc38906023e12457c64b0f7e39842dd8aa50ae6165410481f9165d0f5e1eb8405120e1f045168405115d0f5e48387c107ae277c4f78a2d8bca288c50f8a2b8a7a3fe2511c5e5087e172c30c8e0293df28b421f90831515277e2ec892588e605dc2ec8fd2917310fc3c3824711720da2457ca2d087e22ba48cc53d1f81241e553890715922a24329853d089a1a1a483c3ff1d3a28c427b863909c2165445bc0fb11391f061b887c107fe22da472c5cd06023bea45bc6710ba62e1c555864b11c91f062518371116e19c42e98b870f8210fc51783ff11ff192c2e988e58cca) (ReplayFast.packedGroup 6 0x34ba785c19102c93c2602981229ba309341374db79b6e34441358dd09dff2b044984d1f9a3e33047d68cae9df707ac0544ef187f2130426f4ec584ce2e3274dc5d30b253a561c0835c84bf0a9c12f4e9180aa1642733c1e104c1396617d831c9a87066c0b24d21849a2732476ca8311da2a7a5ccce63030239640758b9900a602a41e4802c9963350c6908cb1027a346a096c0e50259350e72d8cbd0286350a72dc1370272330a4d0c9a111e5094e2e382529cb300ac013866f02ca3a6c05d8e4f9d8a02a2224c3d5089130fe19f8c3f067539160f98a830a722aaa4efc65313bd38de15c85fe9c630e041cf4e2f870226b2716c65b12a618fa708c03300d9380e4f38381136934fe19f8c6d81ea18fa5d5c0af015a0e5a4d0c949049a268217fc10f00590bf617e82ff0059254e1818952871b019405a838c8dab013c36a4a51829a169a521ca4314a12e1e4ed85eb13ad2be66fd802d0222136a557c63d06752a761c0835a94a3291429e8a508f7f1efc42b853d10951c2602f87089523068419c40ed81da03bc31f4a89860a0cea53dc195072d299e1c09036871b018c059839706710e2e1c5838c94c30064012806100ce103421a485186fe1d3a421c84309f614244284a4b8a062112487ca7710f613f45504801921e13ec2848800921f243c28187fe9087292c281884294bf118433e4a57923a249c27e880894ab16e42de899a944318bc26c49e587f613823b1c6530ec5277e3288a9a8967086c19f449f893e12cc05f44f38ca613ca476c43f144920ee0f281c506e20e247c347c187de0c6a3d2c94303e2268a3b5ca9f0d662ae23b2c4a103c91d8e29e883a8caf195c3b246958cb21d9217bc2f70d2912a62db85e313c908862548499017d08362818a8483cb083411081e50ec63e9455f8a850a0621823b1c20d044207947d28e9d157d08861068fa503ca0884569876309fe2a423b1c1e51f4a08341108e9d15a511362b685cc87bf13fc1ef422182a6088410681e516de29ec29b844d0f8228842518a9287bf142c4264221841a3e940f2815304422ac2189c3db08ad08361808313041a054c55386b3151108363b58313041a24847008802841b1dac1ef820d0ec63a722bcc5791c6d1dae7d2831302a62aac1ef8fa50626083449881f10ed63e940f98a8d0afe1e923b5c62f0d4d15fe3299088841b15fc106831313bd15fe74e820c87bf15fc1ef876b11d913ce25e853d09e61a1c0948baa8aff0dc42bf83df062623b44efc9e3148a140c41e48ed9d3a0f7a3cec1ef109111061fa84de87bf0c4c7d2898f06263e941b8820d02320c843e6814f08810c4e18989df07be23b429b879d10b7142c27f88008f3b07c43ce476389ee07c418a8f1f01f6216a1efc31313be0f7c3b149df9d3a0c4a4bac34b071225d24c6c34b211d23b60a983130bde3a7243ec1f10d4d1c8629985568d4f0c5418780fb0c36212426f43138d4e147c1068fa507be1c8429b8a9d0a4a07c425b86190625216e1ed84e08e43309c4bf46a78d4e3e940a7815315722a0c29c814b1dea079c4ef865b11562ad2353c1531f4a2a0c29c89f910be2af472143df8d4e083483983de8d4f0dc42bfc1190afd17be27f8a66888308140fb83ef1bf60fc426f43ef83ee081401643e58cb6088c2bc841b0b610f7e10689a51d390f6620e85b0841b08347d281e5157e29ac0a98df1156108866138a94841b0c04106814f1f4a0884564837107ae2b1477a865b03ce052c4ef420d9f4a0884498820d131e07c43e68ac914aa0dc40b389ff02a623b47a78fed07ae3c7c1f283d9048e419c1b483930949088652a82211f4a054c6f8892a84430fbc52a820d1f4a054c3908fa502ce3bd4123844104420f7a220cdf113110f7e0f88f1f07ca0f7c2b58d6b0b9a1ed413785ef018e021c35387111be211021f7cfa502a62a741808fa514aa054c1f787219be22ae21f7c3711f4a2954106815304420f5c0b38df1131227e40f8887d1e3e0f941ec824706d20dfc17a8a8287b307c43da8df704de170c06380871dba1c82110c44d1fda07c44c4420d8c8e29547d28a57041a054c71682211596263457c42219f4a054c5558ac912621f3430085e51a7e279421b843f0b6e07dc1028a2f158a2adc2bc841b07de0f6424b862f044108367d28a57159224c452a89ff02a62aac476820d03de34fc42d84a31595295e52b8a5502a63e945308df110be141c0d88a5f0aad29867d28df113f1297e29c8a8294af053c77a834503ce2aba52acfa514c6054c52c8c27149d286e7058a3693cb3d3c30382670f350946149825091db2b24555893111da28ba4f1c50909f6212a4d2c50b205926362ea88ac8dff0dfc82c46b3897a393a29fc6b30dfe14fa4bac3011f1e3ff24b3c5330d0d24be0288b7a922313e483b48ed887e2692418c53510610d2632c83491c8922e6280855a914f041418a485b9bee171c485478f85861e3a424c3db0b1520c62808556901f14dc29c8a808f97194c41d47bf8a6e14e4424479da01214923cdc56b0b99129624b84a48513019c144479183e20c3a391c3db1f6d0af6025812283cb054c0f2420d868e2bd20fec0bb09690796453820d03fa197415e81e50e462e1c3ce87910f7e38bc3e54723841a07f432e82bd06e21c8c5538aa90bca192c17d868507ae0dfc552865b0446)) (q (ReplayFast.packedGroup 6 0x31ea865c6410c8e25fc3208645149e042446450558c86190432290c294df190c82a8509219612b45378869219b16ec43650cb8a12141486385b910c14156321864514ca12b447585b920a9432640c81f110dd431e282850910c5431645e8105112929be53285bd0b7229ba861ca6b14ee16dc5384a6f8a1221ca532c6430c8a29bc2dd85bd14c929be321864514d216e453750c191c616dc47449a58c82191432389a512fe430452749a5934a142432190c3109a16f442950c3934a142428284ad109526963218645148e16f452684ad134a2912860c10510a942fe284884ca17b1914323880d0fe2042441c50bb89d2139c64150b98cb60d0a766c1911d9942de7cc83429a770aec69d4e0f8c8a383a85ac33b067e067c69f8134a1673f2c29850b183e23dd2857c04b013142b610190ab8bb6164a854c2f1062136f614f829b052636f258ac39b052e2c52853c645214b19bc33e410d81ca06140864095808a0252851c05309b142862f285cc9fef176c7fb509f892a1bc284ec5d90b31426e231804b0f4530461a38c109f9b0acc7e65097953621d427e8a70955f18bc55750958b420a8459441d583aa0972805c47f20153ed601b83c308aa3ed4849c0c300dd42461598262a1130d2c842c22304793ebe06f8564959b2b344f846f1857217ea0dbc1b70da61bc2668cfaf029204f46b14cb7996e052409e8d5c996f32dc09f8cd0a103009c08e50738062021280cc45f203141ae0c2813d00d5419e2d08698a0c313a4286505b878a11dc2095057806201b2829c51509b5145e28b8666a0a310dc298504f81062022812c19d02b923563798730914b0ccc19683ba8dcb076413386e4879b33c467583cd19dd1fd646a87f5036222927fac19303a13e5e0238122961f122c1e7841e8e3f167c7cb86e10e3e16fa386cd3d0826003e0078015161d17c638685f09daf174c76b45e98bd214ec341490d8a82120c298490381962cdc03747fd921a3a744818fa50ffa24327edc055041d0c861b683208ffb140c3fe4fc3840e15cc7bec31b122719ec2c947ff9226200c28287fe9e73247449885071011244e28585091225295e4008a569cef06546eec0d70395376e6fd84d89b47091c5c64d8787220eea6a2c3731a8935de2d484349acb0d147244d45868a304269dc56b204a162268ec4631ced33862eb8f7c99b3168c2cf8ddc99670a547fa4bcd8322037c75a4b7d80b22f325b4c18d09ce04b259dc47d176d23f623b83c5082122be2a981890fc11fde0788f328f8b0e9433e47af831a2df23d6c3fb1e711dee0f7875380ca0184120474b91fa22ba39bcb6f0f150c36186861e8e6b03ec76f44f38e6a3b04833905309e63f6c05b80b30a9a1dd439e80631f4a1ebc3a587370ea60d2c6b2475380c204e41a58cd88e6f1dec03280630e6e0ea43a983428ef7018c659877b1a4604f468e477b8272050c6a2474b8e7a02cc055806303a21e2c65981b11a4604e46a244f38e6a008400c811d01f613dc3ba8fa50ee21d2c0328153060213cc3e2475386021d2e051877a8e6f019403187f706711cd639a8e9d20b61cd639e873520ce14047ed47358e6a02dc059854d20ce1cf403380630a723e946708d771a7604e43a347358e7a3e9439a87b920ae3a7239ac7350f5a1cdc05b80b30a9a33847d2873d0156018c3a587470a0235dc09e8b3b1b551d2e03380631aca37842748dda8e6f2dbc39e47358e7a02dc059854d004200646d18fa50e96338439b877109fe04740318d7702e63f0c39a473799c23e9439e80630e6e2da43a98d8702e635dc3a38fc3827a36aa39bcce109fe018c6bb80fb0042006408e815302e636ac09e87368e9703ec3af874b16d3008400c8b689b471cf407d8021003214e43af8b690a721d2e051874a8eeb3e943ba905b0eea1ee46c3c73d0a021d1a3bacd87209e388483080b7016615347d287750e7a019c7e18da303621d1a7e1d04f1f85361e8278e2120c202dc059854d1f4a1dd439e80ab00ca41443a381d10362361a828ce2120c23e9482850679f4a1ee2830ce210e7a19643d747759f4a1e2a3a5c74b02a61dd26cacd651b2a336282dd05b0e79413e39e9061209d1ec679287b0a0c3388482dc4ff20af142c39d50539f4a1dc2828c6490d06168c32d87e28f5b1cf429c85370f59413e7d2834b0e7a02dc05a80b3209e1fac2a687af0cb61f8c2fe85e71bd1413e032806105ca090a826c3ff1f6d1ebe29c87b88e7b1cf43d750438cb60d1c7cf50418b76198a81dc06500c640c631d862d067d40a62f38d708f9b10b426f473d9f4a1f3439e85030c9e3e9433287cca04b1e6c0f78247050d407e2eb82e10c214036049828ea013196c7aa863b06853ff632d8f9e9ed70ffc7b54ff9811e2f8a7e7c5db1f9d1dde2ec87768077031c01d4c79818a31e24aec5db12b939661b68e58887303a4809424f80fa10e2124c24f049124fe49f83a09fef080c36c4fdd8a2a15923c9c3790f253f4e2c88a151ebd3f3606f8bc89f830bbc7cec0ff062127f618283030cb63e742b983e51ebe27f44a94fad9a66335c09c8d629f1f02e405d85fa9f0f0e043424f858bfe1842067c22b067d025606780949ef707bc5674f798c7618b419e49df8c96277a7b7c377038a06027b3c1a3072d3d5632d85b09e7b12fc26181649e5f18dc19d4d2f815e) (ReplayFast.packedGroup 6 0x3c20b45a581ee33e40788ce701c6008402e80c1017e121c2418cff0e5633ea109c71f19d903de24280f101ee388c350842919523a0c67882131e36108c14dcc7119ed084e84a807281f331a4002821281ef03c4673802900ba2c6458b90f519ea0a6c052818519d2035c07b80f91952107c2d280df2196340a14dc0f119ce038c14d50f581e2339c071818b053704ac14d8ca9084e3c6a14dc0d708560a6c6744e8381e2339c07190f5055a0aa415582a71a0633b467a8cef084e34042cf8ecf1d0610a43648ca91e362ef2749ce931d9d43d602e86928917122c676400180023402865c00d1a0126664cc8cee9fe3008402e80c117913ea62ce8d009db7037c06d8ce9195204f40394c499892122c67882971fe131260108ced0546340c02e84891db52e9e0c690f4963b03c402e8134919b04f40c280e300064434035470d855a2f2237dc0c9029201b2003c6e11d621c3c34d8413000e01c2129c29f04a50fb67418ece853704fc67e405d853633c402e90ff19510a6e680805d1952035c67486fb19da060c14a80cd086610a42178cfd19f233dc2d083c10e1a444c23e86e119fe1c3c0d0841509d2339a02ecd0100ba032487d405d963a1bec676818300ba33e42d0870d05420fb202ec29b19f601f437d8ced174e33fc58e84271f5201cc34f805d07db066c67a429b8df633b458e8183084e10847d48cf700e600dc34e86a30d2e1c6c0008d03119a0a6c14a8cef19e20fb462448cd8df633b40c1819921e50006151800087db166c2108cf7084e33f48368e3308a6128422d911503c2432c2e088cd07d9445605c815904c52c7604f8ba719fe11f467c8b1d0d3601cc2138fa8974f1bec67681830342068c0cb8ce7174e33d2889c0a70df633b42d08218963b3ac405386fb19da2c742cd8218963b027c37d8ced0306444c67a8b1d19fe06840cb8ce7174f2e9c6745113834633fc58ec479161e33ea37dd0fb163a1bec883c13d220d425606680cb19d2035c65441db8532076a37dc71f033633cc1968d0119ce1bec87d4ff1991633d27d4ccfd1e3605240c98ce8973b109c67c4b1d8e3e32a237dc48b0df6340c65480c919ea060c05d80b919e20a5c1cd8e7b0de60b3c30085fa8df732a40648cf5091633c430187310dde43bc34f8b1d19d5122e1168cf283b7180c167400d80ce02fc7898291056a0aac6778ced19e2076c006821501961b8437d8b9d0b8e122c67d4f71856e124c2fc45bf99ee0f042df4b4d845e0eea06bc71f01ad265615b89948e3f08c467940d781ae10cc67e40d78e3e33b468080d700c210bc67b8489085233e41e08b4d19de3dc41598cf518fe33fc23e9094969b33b4680842919f216842178cf721ea2664370870f09d23fc238fc42f1a0233b46818b4d182a1c7a5a6cd010c06440238fcceb21961c7a006c5a10b3e33e45a68d028017062c02d800b1d8e1a3c4ea80110429002e005800d1f5131b60c2911281e703cc636511399ce061c1998cf4a2233054675510f80c2036405f510d82ce0572885c07b053a3b1a743ce8704313b6e14a829b19e23b6c6774fc589123f12884c06516322c5c58e806d19d600bc0ef8037005a0f2c67b510799e60cb467351058b423402881c3b319e5440667890ff847233ca87ec2b3091e3234225802b04c6409c12e47ef84ce0b2a2dfc59d21963c143f785bea1f706446744c8b865233ca000c59f0002322a245c48b00ce167c7898cef03b63b3c5c08eb104ce1a6c675906d08be33dc6388ca9182b08dc67940018002003460a4491832e124487cc5610a9943de0c590f59f32339a879cce71e3639f2878c371030143be1148cf29e73168c1e0847f082d06de38a839b030e06da52dc5090a16296a4ecc9d9140533066c98cc10282350268ac141028e052468a47ff8ffe3ce2421c84310f22b242838a74a1db0f047824fe99fd22b42869cca7190e168c60050bb80aa1032393c0c30e4d3b5602786430c8a3b52092c05302493b561e490d299170a8c76a4c05971632045ae90bb03852fde5fb859f0b42322a5fbcc050b3a2fda009c013082143ae07b815c9d473a8c1bb81209e9715b47a550e98446090a873c207182143961ff88dca1c706a40b5499381fe264a764c5151d9135961b98d64a1c30b743084ee980623ba484950df8ada436a86ec56d0bc6436e12685cca1b307bc1424ce38b42338a86bc2310b61432e675858519ed427e256909e9c2b0dd470a4e9f8bb23a7a7bec62d0c623df27eac4051faa1dda812c029098a40942984fe186de3f8412b83089fc3056c0164f73851a034c0494a558aee07ec3bb42f385e603f4188499589261b6a4c8ca55132216ec4ca4e1f8a5a387a4d2cebd0b5904be072812e842f075c10b48b38c360c3a2c3cea50e2d070e0e189a5099622cc0828fe10c8621347b985869fc3190442a4f819dd223f2459c6410c8e25fc32388398a1220320e1c6450c8e25940e186410c8a20e42858a4e9073191441c41c38c8a291432288391166269432186250c4219e432086450cee04ec0a28147149e291c85888011fc2292462b8b97177e2c440e18193047208c411b82871eaa16b420e82b31f013f863228641149e26947f050bd838a1592459c6450c8e42f48658509116603fc4b250d59dd201c2869c4670819434621a8ca581aa11b465250cf8842))) (q (q (ReplayFast.packedGroup 6 0x17407c80011a021bbc00681db070a33d2007c00b19f2019c060812b19da0a5406b8ca9212a017423a8b1d03ae0d9478d8cf51e2633bc0078d03084233dc01b806d0d363404758859f1d9d003e109800f19fd084e060812b19da0a5484a80d719522c740eb836519ea002c67c806700ba120423c8d0319f60ae475a41d780162e72007cb1d19ce002c67c80d70922003a005c00b00ba084c052813503ad084e06b8ca9018242540958ced052a441434c41d7818204ac676829501ae32a484a805d19ce075c2cd82131a06122434c847d19fe43e4007421381ae32a4060812b19da0a5484a900a83af03040958ced052a42540eb8d030b4611fc3a186ae83af339c060812b19da0a5406b8ca9212a017468085a10e8632cc5848b0119f633fc00781d719de3b3c758869b00e631c478d842d19ed075e7e68c8d004a128c201412b83ae0abc67782b71a06030484a80d71952340430190ef19d60a0c09585c70dde33ec34f90190535075e032805d1d6a33ec10981d719f1084e032805d0d15075e032805d03ae12ac67f41d780ca340406080d71952017405f84891a06167414c8ba7161104ae14987ee818333c4680848b018201742cf85a11a0633e41568288818304ac06b8ca900ca33b403180c103ae33ac1198cf283af085c01a83408257122c0eb8d0301ae32a402e82a304263b6405f8cef02563b3c758869b049233e423f86988493035c654807300de00dc58e8cf708463c6a109c2a301ae32a402e80bd08ea084c34c869319f1084e06b8ca9163a03020ebc05d0265035e8808c150492340c03080db00ba0cbc24280bf19d6084c68086030522425406b8ce90b3e075c10a8b8113aa099c3778cef0e620ac467a424980c2036c02e832f090a02fc84a82bb01ae33a415b82b3057233b46778cf50736305467583cd04921b92197c0db01ae33a4030805d19f20cbc19b8d03091202fc15b82b3057233b46778cf51d9e27543778fef22210cde67c8d010c06305421785be865f036c680806100ba16842ce8ced1a060adc5e44327a20e31b46789095001601746458cf507360cdc679832d065e0c9c6739109119a3a2219bd10718da4254005835706020e1c37b86a90d3e39ec884833719cd03e614a869f13aa03e21b2cce7031643ca060c36519ce4254678805d00d204ac3498cf9019233a406083ed1806074467f84ed0e7612ba1f6d09519e203248818ce886cb0324674909519e2017478d91030dd904ae6548b1d019233a484a8cf100ba339c67983b302561bb478d412ba12a33c41548ced055a340c2cf82a719de3b3c758869b0dba388c04d812b000601c210cc1891e4d04ce070870c801f33a4654813d013e0294053800f00ca39f4676400f80ba003c1568520801f003c67840f78da21a7c37d400f99d232a423a805d001e153402e84ae801f0adc1258cec801700a407b8cf9001611d423e84770e1233fa005c0f119ce3124071802100ba0d9467f82190016003c6818417092a02fc06f8afd01b633a46788ca9027a3aaa007c0f719f2172467685a306ca33fc00585a5043203c46738c490042003c0c28c7f19d1002e10c85c919da03dc67c80f119ce312424681330b66340c2d1800b19ea0ac46778ecf0dc21c3c7948f3919f6152467b41338432172467680f719f203c467380e30136425467882ad054e04cc6818cef0d92168c1f645b3843203c46738c4901c60ae41598cf519de062c77b448d84320d9467f80f119ce3124071852d19f601f424685b31a060ae467a818b0d1d16ce246836519fe14b467d851f0432172467680f719f203c46738c490b46002c7968cf50b8e0ac4677448d84320d9467f80f119ce038c04d909519e20ab415381331a0633bc36187130e5508662e48ced06ca33fc07b8cf901e2339c02e84e919fa086484a85a519e202f42ae82ad054e151c6818cef0b463b3c2d9872a843303dc67c80f119ce13a467e836519fe008410c818519d231fc05e86b4843303dc67c85c919da08642468d03082e441462485c90d5e33b2246c5c919da03dc67c8c490b461abc1b28cff005201f467d848d0d7108661b28cff005202f410c807d0e1333ec35cc52d08a108662e48ced01e2339c02d8c491d8e275410c8d030566266210cc0f719f231242d182188b930d9467f8709055e33bc15b8d0300f631241548cf1212a03c4673805b056a33d40c586b90b921cac05e805d0a9d1cae07b8cf90a3e14b43968cfa8e3f123470f470986ca33fc2d280f719f203c4673805b1892008402e8c7f090e33a405f818501b632a409e870909d233f42ae85470a5a33ec03e87250d363b6a384c0f719f2312438445a58042017406084aa86cb1c7c676872b056a03c4673818d01ee33e42768c4901c61694347807b19de0d945c245a581ee33e47f885a48e571c7c67680f719f2008402e872b01824254678870d055216966818fa90b491cae67a80f719f2038c0788ce70f5e3abc38f8ced031a13b402d8c490d1e442c67782af082e1a04681471f8e5633c407b8cf9162e340c2d1871f01ee33e40788ce701c60a9c6778e930f5d1c7e2d2871e962f1cac67880f119ce063407b8cf909da312407182ad1fe21a3c20bc029004e01ec03e8cef082e33ea395d0950e3f03c4673818d01ee33e42768c49220a003a20bc48f04c6056c228400f9a7a) (ReplayFast.packedGroup 6 0x1da432b80b70166018c03082491b22145439e81b11a821e243dc84ed0a9a36523c4c06300c2092427b8e211f3d1e1676082488f0704641bd84df0c7a0c723c0c06500c638e419c477f8a3613ca39bc505095a1cf232bc6570e6e1e0232bc77f0f12195c74e878a8caf180405b80b500ce019432b851b0f0a17f42f38def1b9e16846f9477f8f12180405b80b500ce018c3c0877f0f16195c75987850bfa138c27390288eff1e2427b878100ce018427d877f1db216f421a83ff0f053b6682487809d671e2432b8fb10f091e263c08789095a1cde39e8fa50e6d396e1fe903e96eb00a401084ef16ea30424c0cb85050d0d561aa8e5b13013abe04180009d570dbc1b44e938a2a1382745cdfb09bd3a0e1f0845c85630d941584e7d89961aba1f5c4cb00820faa6d2c66f0c7e131e26384c5005936266d88da50b4636226fecdfd15962a8427c8a769cf701bc6748033000139ce7048e730675292e27d8a4a86c7066c1b190ea966f032c59b8c709cdf030c8054e5b8a7a25da66ccdeb19b2372a720c943206e24f270fc4030ff2042440b4ddd897e131c08f4d73927a250c2db89369a7b00cc064814300d9344e5db803721a91c1e678870711f934062ed8d1312ba3d7a277c3471e051396318863b0b590de61be84e5117a23241bc88951ff61fea272c37d1bba139427784df097e22c446888c91fd6239a277c37d06f222541b78945113d139627285151a7913961be88e71c3e377469e837906de227c1ba88c9112a0bbc272894509b5139647388b1096e12fc4689099087e187c33f853309ca13bc6808d729c3f15ac2b688df1fee238a6eecd3d094e0df41b7889f06ea22a446488e90702194c3a788e69baf130c08e4d3f8436090269ec37d06ea22a446c836f113e273c4644d3980fe436268ec07f08e51f3610182dd142e18444ae8ca50f9932ae09f8caa9a27344c2c84d018aca064c6804d139cfe082c2cc4d0383ea08040164d019f5e07242b241019a02431408080ff12e5340642387fb0212206248ac2ef12290a8656288ab15910a76150829d1b7133fe1018a1699fb06bc7184cfb87023cfa552c0df154933e60d88e3081ef00dc07b4cf783463f1267ac447204933ce0658072957b19c455e4cf188ee3ef2677c5dd207933b62d48f7080bb038402e46ed83261bb2532ca6520a933ae061905699d300c48494ce789063472672c48f202d2da609d8b689677138c59d45bf82f616fa2e4c1730b9133060cc8e6e995f18ac31985f50b62124c3378e330de202a25ccc3051a7d2af633a8b988bdf17bc55e4ca9819632425a1c01b1685323609d8e5a99170c0c7dc40d181a23f7a642c0511c8131b608e812100a63892624c26920e530560cd8f1287470e8c33e483d854620f2601c62f1fe52fb608b81110af11c8e25b86390e4613325e4c5e113dd2e9e28c8eea973b175c7074b8183ca177445646058bce18125a6c37705c607041de47438e86407a482c1e12121205640a890496530ddc776828892f7087c11185f8902b25ec32786650a06205258ec4950bf52c661a58288962f088c8234b1587024162584ce25203239e2580c5dd205d2bf63218ce4954b12240954a7d82023c8a536c3db1e01278e0808f7e93ab176c1ba82d920d12666084816a91d7374c68982691bad233645d8adb0bd62b7245dc5e50bce2b62449c5d9088e0fdc239483d88fe168c59447ef810609d23e6c28f050a0dbc84847af895a14723a1c48906ea423c74b80df02550a0e2f382828e5b03740e8472b9b06353409e8cc88e3f089c30847199f4a249a389c8b30b111c362f5844c85af10dc73c40c185ae0302384c2e307791bde02882408dcb045c26b8a6c8dbb068c24a909f0a991b260c281b48d8f18ec18283031ebe3eda362c4170afa38ec00e811c8d870ff484e46b982ba058c0ce85308d6b0c6478b450d8a1a1c5c38c8ea50da21044052809f03691abe23e855309c610442c3850c8d5316140388fb307d503de07b88ae8d33321447e4693969a411a347c6c51c6e0da2345c3750bae429a0afc0eb02bd1726075819102bd16fe06885b38096024a2d2ce7f0b2914867e98a151cfe3d7c69c44ab83520e7a248c37903fe30421a2c37305f235141a286c7076912360f390b8891718fc85c80f50269105e014801f0239100e2018101020a224a201c8bb01fe25c21b2cfe306ca14242858a4487db120c74543cda18e23aa1dcc8e901fe268a1c3c67b07690d967f18a8d1fc6141c527434194fa14e45524337901e2aa2197c36b076d0c9e0c88ddc85630ac4433884709f22152190cfad0642345c0a38cb88643050409d8cae85630ac44f1883c85631414816429b8c5e18f419e428986ee3aca141c5b70c0909266688cc0842f0f6c21b8ff884271f3426d400d823623ec00641db9c8a1a0a0ebc63b0c5a0cea095c2b91e4103e60908d1e81af05a458a40c186ee0ee202ec2ad17d9003e23190070f4500060078ced163a339c00080d71952037c0708ce9049633c2007c00101ae32a406f80e1064e33a2006c2fb0641002e2af871e8003003c0058cf900ce03040958ced052a035c654909500b201742428001017e0acc677807b001a3b1c34f8c71084233da006c001001633e4033848500ba02fc15c90f719e90006681800b19f2121400780c1025633b406b8ca9212a)) (q (ReplayFast.packedGroup 6 0x64099412b803204aa3a0c0191fc11cfe00c8e2c8e7b006473f42118032084239cc0191bb51cde00c8fcc86130064184471380322f32290c0190a411c1600c8ab6871700641c546e180322be217ec01905f9088600c8220893f006424f46578032254a252c01909490fbe00c83ee8c0f006474f458d80321c122a7c0191e2513ce00c8e70895f006463f447180322e521fac019178502fe00c80be86a70064257402d803200b217fc0191bf50a0e7cc833c84932c043b241c9848e27320bdc1f10e2503ce16c8580816f1774047828c816b34ec30340b387c240ca055c0991eba012c26f406780321f02032c67b1d45018e785818080c30fd426c40258b7e05ec08e812101de3942011c019022a0bfa010c0f3026900667d28063004207241a983770ece019c00c80b3004a018420681c900463f242c68e6308d60e8a031c58d06a602cc03081c900463f240e280b48043006405981c90042008c09183510ea501860e4801901660084011812306a201940308248804707241a983770b1a0b64055801900c62b0c05b80630046019c0e4835306ee1634731818108e22ffa05bc0631f560a0a031c023016607241a9858d038a018c75f80b58a3a1ce2031c1c906a6071427940238032191c2c681c905b2008c321820f00ca018403183a70481018e0e4806500c6411a033c1c9069616340e482d9016a019c032806300c2008c05b8d611a9a32e46b38d5f0782168401b825d1aaa3b3c3708eb10e1e1a6c209809f00dd02de03380610b1a153c0e482e5016e02d4032865719a6335466483c1107a3ff42fe8cdc8caf153c3bd82830e6e04f42c681c900ca018c8238ffd06fe0eac39f86571b2d1cde0e4835306ee018c03083231a8e331c09e81731af5153e00c80b30042048c1a9858d03920b64172806500c2008c120820f05063eac0e2874a816707241a980b701661cdc39e87830f1613cc712854f21791cf639b81c900ce01841a8878b08691cde0e4834b07fe16340e482d900ca018400c80230e6e07241a981191ac90d4e2c681c900ca018c01080190e7a04741a9874106a60a0e81d81c900ca018c823837f0b1a0b940338f5505051d1628189928e833eac1d583388e7b07241a8858d05ca02dc05a806500c6411c6a28ffd06fe17f439f86570e7a37aa39fc58d03920b943f590370fc51cf60e4806500c6411c1a8858d1a8a0eac1bf8ffd0cae0064055858d03920b6404882e50506018439f8d911a221cf466d473f80ca018c030872a8e7b0a8c737473b87820f9a39cc1c91cc6019c03084351836298239bc20f0481195e10381c905ca1cdc32b87690e6f16e42de87de8caf072417282070fa91636032806104860d4e1a581c885d30ddc76842838e8e1d1472f874083930ba40e4858d050613dc39b42e98506262c0e4c2830392195c0e482e90e8e0d4c3d48105068e1dc21a9c28303920d4c3d482830f7212e427b84ce8caf0d1c3c5435386a61dfa2c6c1c90cae13cc1a9873d00ca019c2c685af0bc2247c3dc46578b1a0a0c27b851b0a2a1ee43d484b920861ea43a38f430ee1163676082838506195c03280670b5e02dc05a85fa8507195c141806700c21f7c21a858d1f4a3a743f1458d8e8216343d084fd0f6516361ed83ff0fa216347d287e28b1b0194030858d0b7a07bc7d1860a8e6f39d43d9465783921cdc256873d050602dc0338065004a128c39c85af0896178430686570e8e28cc39d4657816602ac0e8873d0506195c0d8873f0a1614043dc473f80ce01846668cc31b4236a46c7847719651ce63a08a2d0fc51cde256835309e50a0e14182e9869e0722141c2e90e6e195c05a80ab00c601843a387d705061ce40d8873d095a0bac3ac8cb6850701842cd80650e7e08fc0ff82830fd612b4279473f85760b743f5875f0c151ce63eb856900c2195c0328739047e0aec1d047398fae0184033879d08691a561ed8f6885d31cdc0338061086a0ffc17487b90f521d1c1ed84fd1c690ba6174806100ce10d41fe80ab016e1a5425a42e980ce018421a83ff0e6e12b417480b30156074439e865700ce01943a387a90362141c3c442e98eea0ba239bc64d1e4a1cdc82087848e6f3c94326806700c2199421a8737095a1cf4285873f07fe1ce23c4cd851b4216846d6478580ce01843a287d5086a0ffc43587a68f030df414347698b761f423afc5bd0b6e1f8a2c0c37d011e1774147409b813601b21c6c5810999092610382408393019c03081c904921ce43af8515086a1da40e4874704921ce41ff873f1e4a1d04032806321160e323afc73d03921da43a3806300ca0ce41bf90750e7509260e487690e8e1f9c39d41c98ed2019c0318061004200640e482490992048c1908d1f1f76157c3af87710f72041468b8d3109da34d23afc06300c2006401084c902460c8427b88831c021d7a124c1c90ed2195c031806104921ea43c58cd10f0109260e4806300c21e143c482490f1714542794789816602ac03181d10a2a0194601838d09b2422c1ff864b0cca140c3d887b28f0b018c03080210032048c76083208393072403080630f0a1da43c487a903923eac07d8f490f7107263b4878b0f721da43c4878b0f52072407d8f488f171e247cf86490cca14242818798839302cc0558f0303911e2605980ab00c601843c481d10392145408c83208f13) (q (ReplayFast.packedGroup 6 0x213a07ac0f50f6603d41ef47f190c2141441f40f58b7203d43ea85b901ea3a743f1c50b09fe213a3ebc3f10dc11f564318e9d0a062a1a3e0c36b071226323dcc88b15451d1621c83388dff06ec1db465f897e42ca30ac4e5067d123618083891dea3adc24645ef87220e3c192c49d0649163633d8610872b0e4c1ca80be89eb0cec19f83931815139617c832b026a03a418e44ab872e1632211c11b0dfd103e31c875f09b50e5e85184da81eb0e341cb84ad01e90f461e8880b0a0625921e8c4fb10710e5e1a582e50e86422487480490696088c32d83e50f7213d41074325896202fa07ac0f5071a2564111865b05f20d1c1e8833f072e0cea07ac0f5064a209451689ea864b03d45b78e01104d03d632e822307ca3a7432f82b101ea0c94425840f06fe108c25588c088473d44211440f9096088c32d840f118206a471888fb1371103e111865b11f6108c4dc85e11f0d0c9632e82b109ee142c192837f0cd635fc3f8883d0bdd0c96285865d0562196c19287f10cd60e0447d881a864b142c27b865b0cba23ec41e881b0bde0e046bf40f59d3a1974158865f09ee03d418584ff0a0613941bf83250e8a103c30a8ee102b631b2207c65d0562391c27f850309ee103c58488568e8b0f9441e86158f7e3932272c22309ca20742f9c3011f3242e2272c8111f7e215c2998b0881eb1974111865b071a3a7427b82b109ca0cec19f819f026a03a407a84da89cb0f9411184e50cae01d487482dd00b915fe25f87d689eb009c181833b0fc60cfa1cbc19f182e0e5c87485f3111113c61f8802c871b18542dc85bd071a2a647008872871b196c30a85bd0f82192c111838d09e225f442984f510d62932278ce0109e113d617c834706760cfc0cf813501d203d482944f1871a1fe4111865b0f8218542de881705f20d1c24883d106760cfc4038821033e04d4074831f10ee07bc126895f094220d21c6c7f90c2a16f427a87d1071a26fc1778f9d10a50e363fc87450719058e0758162871b1fe418581670c2a16f43e0864b071a292c542885d044628ac3ea840e871b18542de84f50fa22084177834b0ff20c2c0b382230f82192c1c68845150a217425e865b0afe14f431d84f089eb1fe430a85bd09ea27c4429882981fe438a27ac6150b7a1f043fc830b02ce192c74e8a4b0a062a14416885d10222084180840f8a7a12f411189190d0e17841bf89bd2172103c09484f4902314f47df47f98f8218542de88110ff2207c46348118446196c3e086150b7a1fe446388531d3a142452684230bc2192c40885bd159a1a123fcc6150b7a20a470087f8905318542de83e51cea13dc5258503107a108c42e85e11231204647d8393072a0d4a3f5c4011d1913c63258f55081e13c21c6c4b907191f0630a85bd0f823a72211c2230cb626f42d686390ebe136c21184de8f831f04545850310c91f0628584ff10a51e867008a4c8c2b18543f546ff822600b230ac5bb0c2a21b20e3c1c706960b8c1dd46158cb61e8437f86151186088c1a587d107ca26ec3dc87c0865f0e2419745438aca150c1a946158dfe1e8444186151d3a140c35988588fab178427246158696196c11183e50f721f445428f830faa18544088a7d12d5185630a87e78a0613ec41f46158fa2185405189ae8fab22d444787f3122a226237fc65b0f421bfc46189ed044621340d48e31137638e447d457f8a7a15fc19d46ff8f421f9c37f88a3129e1d1441446ff8faa088c32d8e750a061bfa3f3c2230cb60be41a383d1067628cc19f47d58f42220c3ea87e714c22a1628a8ee101d631b2530ce01107d1f56111865b05f20d1c1e8833f0faa28ce0cf8979982e0e5c87482b9111310a44de47a18f421fac2dd886d951e16ec70088688f431fac44187a106963b043a5481f86ee07141a5898b076d1e864418889103e1e8470089ec8f43220c444881f0446196c325886d11f60dfc3d0839c90db21b474e850312f226ec1c082ef073e0514188481f8446196c41f884d105214541f2883d0dff216458a881f0dfe23ea41ec6450cde12fc41e8c8b022e1b82444ca011111264e144898b871e254e1c8835291f70c0485b48898fce2132441c3df0f6508961128f5490db196c1bd82f916ea0d1c1118c3e907b191433784bf1916137c20083f102a200b23f5c86d1c022a4a3f1c39102690f7e1ef8e9c8fbf10c426f47d78c8a19bc47d81e28fab088c19c865b06762a241f28657026a01d405c80ad21d209043b482ea8fa30e241a588888def1bdc08e457986fe091c75543d195ea0814248836d0c8e0c04338865b04460cfc5a180670af20f423dcc2f91aca1ee4074833e8f8325e41778f9d10991ee61f78d448f672a1470088608f630b0c5fc4709838e1c223d4c0eb023d1e9e1c58308821b04dc08647a18c061a123cec5e501691d2e0e2874b21791e660d78f7e8f171914706478986ea310a3c2c93f02e10b6e16882db017d1e0e08c8e5884f73e6413d42e79dde0b9c2c040b786fa02da3bfc11909dd0846171821081a7034c04b401980323a2a3bdc01920051dd600c8da4898f00642634771803232123b4c0191a051d9e00c8d008ebf00645f6475980322a923a9c01918291d2e00c8b288e8700643a140a180320282372c0190dc9169600c85a48d8f00643634579803215e2060c01901811d1e00c8eb48267) (ReplayFast.packedGroup 6 0x1f5212fc1130236191c01683cb12c108ee0cf850483db0be419d81191d1e2bd460b823a83af086c11e82eb04be305c0eb81ec8a0b3a7432e87b30a0a0f7c3268eb884770cfc7f2823a8f4f0be41b68af503ee260446087a6933706c40d488d891d723ac4c181b111b126365698a3715a2241c558415f9302057a4c1c82f11d622a24c0c0b904ba41924bec75d14e912a650684a9120125e6437897194d62a547ab88de92db0fc4211496b8a0a243a4b4c8790bca21ea4b2c87b1e3a20ba451c8a30ff5258608d873892bf2744126893692b321e441b886f1fda211a4a7c66d05610c7653a831d1369252e0f78588816b16dc05a493b8bca29da49acf73050d246e4e88ad51406299c568491994ea28fc83b8a9e91d706ac0d489fe91a716dc43d48c785fe1392451c867035e20ba168c2d1102f2afc8378a948f732b1429c8a9a8e8b177c85342eb817202b4175471d90f2217c411886f106e3d1c40444cf8e3a133a1b9c5b712790d464a187b910f50d065648539153d0c5e4ef81da83ff23346f441d386820c6a08ccd6506a204644c981191a8a0c5c1b9835103a604646a281f703fd074e0e9898b0e891ee65208a7713c623a23a2c3b5044e0ce2285c3df0f710cde4518e4083ff142c40b843c823335941b98351023217bc847411983fe0464725851d05621d140678351066e392c41c48c1843e260a3a2c1ff06a2392c08c881c85fb1d141dd41ff85fa0e246a281ff03ee0d44445822711810bf61a88d4506e60bf44618339044e2d1c1dd48c388720eda460c3bb18c2185412e48b587c229da451c8cd11d5226625285de8f732ad479d8a7086831ee41a085b71f8d1ee61a085b70f71223e2448f2a8daf061436b893a91170e24444cf990671220e42a853d10bd22066e381411a9921de43b859f0b42377a43bcdc30b3a3732436c86d19961674667486d8b3e338a407c029003e047a30ac0af0172072a0dcc0c903710d1654a853d15610c6e407831a866f0dcc17c865b068a0e441118614863b093448e431b951614f419b41d386360c7402881d29073233441c486b8cde2bf2432c3fb1dbd218e1ed845c90c3033c73048599faa101452a820b0031214e5088a12909f1cf474d484d8c9e095a425c4051c49210608b81110e7920f6076811e8807387c2018844907317d46f24777840e1b0a363c7770d8e3f52168c2d120ba252c4fd483581863122032c67500c9181e30381dd8aea0772220c4c108811b9626a86e4905b017c75d46a9806a1aa23f9c0370d311a4e1a58692836f03340db43df87be425a151c2a320150b4645187f30362234a146c5d71885098e147828d05a2098a413c65f104b112c05d812690430f2c1f7c05308190c7e31e84c309820fbc18f44e58a1610f20cfc2f90cb60d1c111833b067e067c272837306da25e240ec2b10a3a378a40bc35106e618f426184c100cd142e20083f108460bfc8294257819e198a10ec21d04ad14262f2891e84ff09fc77c43598a2a389477384bf121a0d641f8844a84af095c0f64505949629342848852871714141c589688a0b141484644ff886e1e1a1c5c505110105561c58154841b13fc285820c89ff213427f886089f729a427d8a9290270ffc7e747f187fe285a3e9c5af206a16b42108a208f9b047401683f100310f367e387b88613260411f4255803a07d4806415586de00a400d830904aa055405f4341868214dc7a64363879a16e4191ca5b0fe10bf61b1819b024e0c72011c2fd040a07dc01142fd86f63064191811505f9008e1bd802305fa0c723d3c2fb06da2bd43e983688f430dac3d3476f926a38923b6c5d70f9916ee2e684cd8bc23b5a1acc65f1dc10d362ee8c428653048400042f78daa3dba0eec3f7207d03d61228329047d039e1ff81dc819f033c07a83ff1d821f9c07384d883bb145421e87e701cf130426181f8819f07743d080cf01ea039c2dd82f7069a0d1c17c8fc31c0229221a6c48b12d90bde50081dc81cf1e8406780f501ce25c41a382f9040e3f0c7be881681cf03d4073834705f2081c7478c1921ce19ec70980530f51039e07a80cf0f420774245864b12fa12e44cd88150bd6142407384a106990776067882103ba21142dd884083bb208407a87a1103a16ec40983df109e0d1c1038e8f0972294a073c8150ada1db43b78961099e187c2e684cd1e6e01041ac81dd01ce0f7417b47a18f4216ec41083df1d39208606780f5091727bc1118caf13fa122a3d0c821019e1e8440e482194ba20760678845019e3a7427d8852902f17d44b88a7320420d1c17c820709222bd448d8e73136609346e9481186960ba616c82e88413176c71441f9841207e4016480ba10e14cc828448b8ae6196c3218f9b0b5a107424547e78b2a18e426c46c78aea15dc21144dd815e02f425a448b8cb63e3c378848a819f12b407a85d3142a148400d880b07fe0bfc067811109bd033e40580f50ba6148400d8a1505fe0ffc0678e130fce3b0426e40cf901603d436385d30a4200a446b83ff1d82033a405c65d05623a72067ca1716b208dc2e98591142e2d6431680ce900f141450f47f9884a08ac7cd47f58fea06a40d788628fcf03a408e80510b32164c205c40b0e790e3666b8d330286364a076ce3b01d903d607a84ad07191ece3f390bf148d0f7e1ef8a490a0621021efc50909f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ee0dd8d86840b0b6416241fd87fe14543f341f7833a02fa0f6c2590f41075e2808a3c815b02b40fe4115822a3bfa0cfc85f087e20da0afca37156210fc5694159809a09fa089ca2f0226287208dcecb14d5046649380831449045642d88030a062482089c4f91449008e0cf80228167298c1f08a2e80cf03a461f4053809e098a011c3490046124405987650166008c1b68c1103ee0d1c724849105f6057c10284c701d6019c22385311302203c46385a68047075c059811306f6014c08c8491068e13bc8738c1101f604540f781f702b2129c15880230236076e263844714a214c20ebc77f0227044c25180b28227075c0ed84910166014c08c81ed13be233407d84a90d0a0e04250811283db1ddc05941d783ae07bc05981ed00a6124408c815883af02cc0ed82f9068e124408c823b19ea075c211423b80a6233405984a1062d081e4ef868283db081c36341db823212441a380531d1e07bc1038159919a12a40ac89df1f0d05664eb89d120222772089c9b513821f944e5410f9536270486e8a9e81673e941a3805302260bec3c98af5040e02cc72c810f01f607dc0f7878306f604640f2815313021e9c12f849f02b2295c48783df058609bc123836920220dfc5589059152905662678a7114d6404453b41139f4a02cc3bf837b21ce04640298c1103de25640fb84ef022a03ec08983650236131c4b0896d1232202c4554113895a044a08dc4cf1c062cba089c0b300a61dfc1bd8c1103de439c08c891a816702cc1a38af5040a39643d483470166044c17d879302b605643d382eb01660d1c0898af506da0bec3c982070e89044e059834715ea07dc17d87931cb20db40af40b39f4a08ec0ed866f05f2191c089865f0166081c08d40b380a6191c0ed866f068e0be411d81130cbe124408c8c1103da19ec10d826110420a8426280fb1bba011c05984ad0f2902ce4ef849f119a0d444bc868501660e047018f4913810a8633790b3203a18fa130ce130b260fcc31c8260822708ec0ed862f04c2203c08981ef0c5a08ec0ed862f216609841e48e65003e00ac58784370c92014c24880fb0232231c712833f039a193427b831f13360a841688d9b0d0a1a1c3dc859d1bfd044e0ed823b0c5e0984089880e84c3209485941138476076c31790b3086e19240298491215e03ec08c811306b2209c0e6864d00560c7c130899b05420cfc6be8d8d1a161a1c13587b9210e250219fcbc10172049a150c9d90fc60e045c38e808477076c08c834705f2014c7248e8f03de081c11d891b0c960a84623833e85430d1c7248e8f0232014c0f7820703b608ec48d864b0542311c19c42a18c9218bc0ed811906fe2f0405c80bd02ba00a422589670a6108ee0298119097e08ec26f905309ee10c40e68c471a3e20bc3fd885520e2219a08dc2051079044e08d811303b6081c873882707f21cf20edcfa5023219941c9820700a6263415081ef01f61e647f485690b12245c40789df095a1ebc24e81db1c8a1514158841f0b3a37b21c9c0530cca04641c9898d07a612b4722896d13be22ac3f1868687a704640298491054203ec332850b07270d1c608867b0cca014c24882a101f6046417c85211c2603a47be833d03da2eac10f8a7b1ece0e4c2568e450c9a10bc6ca439387a60e4a332c05309220a8485780fb0232046c34a81f7040e1c7446386648d2b0a8408d811300a6124485780fb02321c7c427871d095a19967228545039a0c7c4cd86951a1a199404189df0d0e38bc4f047e3941a0e044ed471f868e0a8408d8053092203ec17c81190e3e1f8c0eb88c68e3f304433d81130a410a867d283471d1e081c0f7811900a61c7c4a584ad1c8a1e647f482a113be1a0c4558b87141a273c54f494b868e3a3c0298207040a07dc0f7801907b61e663cc898c8e3f0d1c747820703de0464029871f1237252c48d471f8232014c1a384911d1e081c25488cd0bea08140fb88c71c8a15140e6871f133636ba48bc91b122e257a285c91b093e0d442858a670bce16dc50c88f88e7b19ec39e859692db2a6c5388a3b12222b124b0ca9514d61f9455f48b5916a29024afc58b0c3215a42688a7092971e6448bcfe920222b745208fed14ed23064af8ad28cbf209c7c6865e8fc71c74254899b0d2a19940b88083148228ec4d690dd147d1f5627e8a6a86a30d4443d40b3906e21d405988468f33162c78f856915b11c7e41b885510be219c54b88788d2b266c46488d910622342332c927125624c432ecac10fb51936326882e893f127c507435191d206a41a8464d901220dc3fd879910cd14165358507157d12a65078a030952282218fc31f1201127e5018a0913c202cc4f3431f915227844c18f7e841b100476f405389220834873867b1c26083410383471d1e014c17c8c19063e1ea21c9c42f04890c7e1ff820c81431274050420d833e0832175c3930649097e1c9849e84770c7c26d420d847612b474e80cf041a0bac2b4894b0a0a3a7427b82eb041a033c12f862f0d2a136212fcc110cea14141a38e8f02263a7417c8c3f09ee086c1a382f904be3a3a325c67b043e394c38f45058c9608ec32e84ad056219921e5c43109b507b617c8c19067e38ac0f6423b879608140fb8e9d047613dc17f84db12da245a1e5c119068e0be457a81d7068e3a7427b823b1d1e25b44b042eb8fc6) (ReplayFast.packedGroup 6 0xe441c7837f1116078c12d864902ba123c0bb8861066d057612b81e0826b01941a5800300ae0bf41c8888b024d01961a5800300ae191403a821b05fe019419883350c7e01ac362411790c22332032c21b00ea0194035c433080501961a583270775015e32280750036086c0c5864a80370bfc1e580188007392c1a580030cb6088c874830305b20b94120849f041e006c03540039c960d2c1cc805705ca045c09a82b10a3a335c035812102ce01941c883ab167e364c0018d6280cb0194372406b8562147466b83991a6600cc44483ab1b260e3438e806b02ce0cfc08041358696045c445805705ca0b64322818b026a05741c88b3f02c204443c5816302cb076c2ef4163872205920b0c365048105761a58339167e03a4263834b0ded04d617182d9069605741bb8263075606ec09a415d85b20d2c0a783910482057401386fe829f0d2c444411780ae0b9416c8e4b0696089c0a780fb022e0ac428e8de31b6a033c4b0814b86e607c42774117829e015c10d8163071205840a5811682c30d2c0b041638c8a053c02b822704360b4c17282d91c12058c141839111320e8a141c34b098e045e08b8403022200b416982e30696084459f84191ef21d1c18342458722049a0b1c2e305b2326472582e5168e058c43084bf06960914245837310fa13ba122cd971b6e16d20a7c057044e0b64725834b029e0ac428e8de31b6a033c0ab8f990641055e8648808829f015c10d834b02ae0e24141862f02c2053c26f87eb09e10586766832e82af015c11382e51c960d2c0ab824502c1098e0c086650f5a137a0b0c2bb02c109160a884c482c315140ff80cf1bce182c18d415780ae089c1728e4b06963b340b0824502ae1312122c34b0a8a07840678d9719b6379c69b81430f7d07861a581fe82c3015c16c8ecd1c960d2c0b08f99097e347c430880910de21f440c40578696015c121418b8c5e101a02bc18b0712392c1a583990666015c158851d19ae358c0f0812102ce2d1c0018d9283c337546b18387031a30dc6f040578316086c1a580570b12098c14d8377048a127c0bb81e085370d2c131818b0c8a0cd410d8417048a127c076876884c7062c1a583890cca084a02bc18b07122d1c02b41ff8bea151472281fe80af062c1d28645066a0cc410d83890722142c131805705fe006431f83f10af9098e10d834b048a15fc131418b8696090c1a583bb1c963e6414d82b10a3a37646ea8d6303160e1c0b98120870f358c66b83211a6617dc0728e8885370a6c1ba834b070e310a14dc34b1f320a6c10d86ff04890d563df8355020a290a39ccdc308fa372209ac33904822d0c09a471d830a3e646b1470993b241622c8cabf15a22a547b18ad485a30ffc168859080072e84001906a8c9b2574016820b0c0d17ee3b4828484bf091c3ae415f95a6057c7b242558bb60dd416c89d51c2a1c2412a825e89172afc54a88df03ae21ba04bc0e7038e264c04b41c78c86122a04bc4a11c9609844668097154221ec4d18ffb14ed025e4ef810102421c74342837f038e025c00085fb0c9a1c7c7fd89270106232238fc71f101117ee2fd8a708e3f20dc0908101012e3abc3fd471d92c6287441b8ffb144917be4c7893110ce2b2413089cb049a2b2c2f28a8d0ca61a0c7fd85cf0a66391416b8a62884717bc8478377084517ee18e897c8917196c4fe82230ae627bc65790b4821f122c13088cd0bf6247c08789268bf72b6c4a18add04c223342b690db13b90f1e2b989ef04463d5424983c705a617ea1e3c2230ae6196c32189ef195e2e647aa8493210a07e41e385910de20e1a205c40b05a10a0e18082828dff083c7ed88ee84c7083c807826280cf196c03346e591860ce2363c8e7021229d234aca710212238a332ce051e79197e48e8109110d085e7bb82170b95193640c88951eae25fa1b9c37312850c161118023060a3c5c7cb82408c2b008471d81348bff105c220442385ca108c84783bb0c2a389c2ff858c8c971f7c26d41e185160a3c0f0825e8bd713dc2aa45b5926220240d588868b1319ec1de450b81be072a0f1c7eb0c8a078c11e450386ee0b6417183ab1e7a350c07587eb158513e67cc9030891f1bc424a848f0a62054409a8c0283b70fec0ed821b06720e3c1c884a4898f0ddc1c886fe841b045c10644078c7218f485a41db9dbe12fc203811103b600b200dc2230cb6006c03a8401187e090431e88ee860b0c1407484c689df268c2db899c899f263c80a8972898f088c83f44c59dc23b7c20083f1086234fc01644a9900e214a24fc051041d019e033907e8923086c0fa823c888f06fc6c344238446196c1dd8b171512404a045c0b9017617fa02bc08b040201d4200811700ad0c0e0138303043630fa201c7d70e710fe67288dd713c90e4e1c98eee87a730bc67443d188d611b455e8e0c872703ac784431f863e378a1bdcf8f02650db625b84da86cb01445bd811c86a31a74038434986961d0a1a3c2e521110cfe7c185b508050c7e40087b321620f4210ec57b043901862608060860f044437241e38046078a10ec30704390c5e1cc87f4804b012c0124309830203ac6a142fb86fa21aa17cc42f06110bae196824485a318e442084de858b17ac86f42a1803624d213fc4db072e2ab2131c01b022e018a130c3891dea079c444425f871230ea12cc36b12e9)) (q (ReplayFast.packedGroup 6 0x125c2a381a3152106860c88d83026a371c264806908be37141e281cb0d5e06846e441cb88be37140c88d83026a371c22984c91a9a13a41e280690d5e1c1c12a8dc8832304d45f881cb08d6064462143739f0233aa0c8c0db03223312140c7bf1b91072e71285c8826b114c264806917e210cc26b8cc91b8200dc09a84271b861cec38186a519d601b468780cb050236ea09acdc1086633246c180c9006e01a4213806d1b861a7434b873a80d301a46c183a3199204d41d08d0f074633240348d8301b6158c1e581cb0d82064c6e48d4d084e10b46e187391b8213b41b943cb82ce01a46c185630742343c1d18cc90062030c5f78bf1079605f42168dc10c1e109c6748dcb0486370c34d869d07823a9476e8f05010e3734229888e879710b40348d830746332469481391a9a064c37683a11a1e37042138ce91b96090c6e1869b026608441e08ea510ee11d420943a3886610bc1d18d29008e008c1d28069078f05cc6c143a58242047407784d88747371c09d8364874301a46c1817500d2360c06d83a119920e8c0e585631b8e051c69484a10b7d0e8e03481911b050e860348d83008a314421980230942371c1fc81211c3a34a409d8d4c871b033c2e141359b8e22040a384391a5101a60348cc9026a353409f8386826b01a466481351a5205141c3c4331b8d04d60348cc9085e03a40348cc900463e5c5c88aaf02690dee011812080d301a40d28f990e55048e011812286e70f04774841086cb3e646a640e18e4e00ec13282691b661f746dc40db81b60384121435f8312061c6e48cf71b7d0cd65b68b6b0cf9085e2b5821686670d2c1e341a18342169a183c37b0b0224147b041dd83ba07e430342e99382293c825897e80d71b5c4e9402980523bbc07582030c0d00a6047837d0bb6190c035802305d200a400f83f711263fe433e856307aa19c47c9806285d301ac047837d0bb6190c24c867d0d7a393a035c2e903ba19340358f9102a21142174c3fd1ff105c61838a090666238c1af8a7102e22b140d78023133226720b8c2e9095a0d7c199869511c629c40b8833513ae272456c88cd05da185c18f85790d090d7e19a89d70ce205c41b7834d062d0cbe3408558862f0c5c562830714120ccc47181af0f72156218bcad9147612b456d833513ae0c042f281711536277c7f5874f0d062ad41bf85331d5639e412384fe82e30c1c504893d06ca0b0c56d8023133a0ccc471832f02e2129c18b878482e324f4011899d060e2824197833311c628ec041835f02e10cbe199832e86cb0c1c504833311c60e841afc1a910e90cce1af833315690d7e19a815313ad0d5621f84d2867f0e7c1ce81a505763bbc45b858084b72b3c0f7839d171a0aec123825a867325145b38eee866b0ba41838cfb141106ae07f81ab02e10cbe19788e2860f0ba419a83070146275a19bc34b0f910cd607d8d6506662ad4337809686671acc54d432f81fe21d2193c9df0d090c7e1af85cc860f008c17ec671012d0ba6011899c8537138c14d42e38046205214dcb3b0e161bd42884283808a2d3c33e84a11e61098e26b8f0884b7175c3c0401589de265a003c01d2101001623f85a3000e3e5400a800521aa104a12bc07b17d1095628f8544848b00b432b84b28477197c47941c18046025a060c0c1038202fa113c1db1d35082e82682b083f7082c0fd802c82bb11f40ae41e39f6e15d47ff406780be01f423b8ec680ab019c0c0405380aa014a0f0c75f09bd076e25681e51ccd071e1f0907c831718cc85640b58bc602d20b2c64311ed058e28a89e482c32024126882282bb032c14a9066829f00cc64840139cba3a94276847d00263f62087ccb11a2a043c64681451969043e68a8cab1959025e02b810f0296218404b414b86960ba46778254812f0d2c04b410f8696043c211834b1c962074067851d0562071c41c410f87fe3f3c087413588661362087c13510c2043a09ac34b0845043e725834b021e17ba04bc4ad012d01ae16c82030b01015e02b80031316053a032c8610201015e02b80030696087c0328121098e0d4a032c21f069604d410f895306963854032806b019e0c7a035c34b1c2a0a24111821f1c96040469983df00d60b94113890f1a6e34942db815701f31f5454a406b869601aa032c4f71d3a0d2c70a82890446087c725810100ca0b941138d2502ae0d4c05d81bf1c3203e40d0875080cb0d2c10f806a80af0d2c00186450a2a1d2c02b806503160e5c08e80e913160ce2032c34b0006087c0328135845e01ae223835280cb000c111834b0a2a1d2c02b841716b210045564057a0a63a4c31784c308020c0c3e640038006015c032806781d63e5a032c34b1c96015c28e82b11a66000c03a806700ca0b6417282351b6a378c067814b0b21019e1a58e4b056214740338c530cb60f9411183030cae13e43ba40658696015c0328889071e0e441928e4b05620d2c28e806b019e378a035c34b0562147441c40678a8a0d546f040658696392c02b851d056234cc10f8de3019e040411d83251071015e0018075069601941f282230cae019c02b40658c8a000c1a5805700ca0b64172822f11163e6419c8391074609140b282d3094a140a032c34b0006015c03282fd071e0e44192834b000604d403a815d092201aa0aec13500ca0d2c0018e4b0c8a062c11e805705fa) (ReplayFast.packedGroup 6 0x121c2a78db9001637142108dc3078a372c23883f51b9a3d646de88771b763c1430185f080733724216800b1b8a109c6e1847700be01f403480db1b82121c2198cc91b9603246318e9910ee1a6c1af83ca801700e421380e11a1e002c6c1803d1a5205a402d8dc1008200e4034818d08a610cc0918cc881c3118c0058d830072109c0c6400b80b6370401c803d1a5201a40498d4d01ca002c6e480f11b861ce407040f1884e00e2070cfd909da1b2c3878bb6812703c4809405b885a00e601c8d0f01b6120c231805b02ce024a02dc0db0072343c2318483012600e4687805b1b92118c2418dc702ea360c2258553007a34a403483bf07920f3c6e08dc30996138c286405b8a5a0fb201ccdc7007a34a403f803900b6360c0628169026a372429685491b82132c0708d4d021a15442a540e18a5a06843fb405b80b610dc0708dc90ac2152a02dcdc7007a34a4034842f1b82372c265866d09c2016a09ac43701c200f46948dc700d203140c481690aa606d421786d11b823b0c59d811e81c333240618dc5007a34a4664803300d204d4070806d0d363a9480c8dc71b822cec8368dc281c300f4694803300d2036c5f78bf108a6118c2308d0f00da048c34e816702d23b746c181cf07621f146dd8dbf01c21a046e641358aa2371c01e8d29199200cc034806d0d421bd480c8dc1099604d428941cb8842370a0d0d0f1198106360c68433199106366e18483007a34a406d80c902fa1a6c3508ea50da606340b381691a1e024e049801f08950636241806901b610b46e0818d096a372c8768dcd0c1a0d7c0988dbb0e8e03bc0f1418d80d215442ae81b5031237220bec03d1a7a34a2098c069055a0ae46dd80ef1b7d047e2148dc281df033436f405b819e211a01ec1a11b86072c6e0803d0852332401b83a0807b1a7434b81a11b86072c6e081db007a016c06d8429094212b466485b31b9619b401b8d0f01de0efc1e7841b1b8a115451c83e881df06846e1842901de35340748bef17e2047c31e86310ee2090208fc1a11b86036c01e848501de3534623811f1746196c27a411f81de353402d81db08721592077c11f03b6072c07784d902f9047e0e581db007a047c2e48b471c4a014208fc11f1b9206340ed8dc709ce06846e181cb1b8201a46c1842919920a0434d8e5d0261047e0e581db007a14ac7e584d900a3048408f805115e90a0601b86fa8343072c0ed8dc7007a016c2a8806902fa132426c80ef0342353427490610e2e3a9400988fd1b923ccc6e241a182fa072c0ed84d901de13246e083c11b8e01a421c8d830d5e06820f1c19b1b7d072e0ed8dc7007a01a42108dc3194a343c80c8dc5085e33240e5837283b7016c28a817d86f600f601e81771a1d021e2178cc8807b05cc6c18087199200f46e0805b02fa10b46e3417d8186059c2a8806901b633ac34e86a11dba1b4c0da88af030e37246df84870ea60fd46dc88351b75021e01e8061885e370201ec05b0aa201a401e80c3018a33246c184330ac2371c6e484291b96370c067829a807b016c01e8dc700c2353421981670aa201a466485631b06021c3644061807a371c02d81670aa201a40748c891b92018466485631b0606240da808783c61b42030c515008d00f61b2803d02ce016c2a8806900c213a42738dc31b9205cc6c186c90d9e3b74043845308aa385c6e2406180b613dc3a5803d02ce05f438586ad00c2021c6e1845308aa41b46e2417d82ce016c2a880690da61b241e34061878200f42a8806917de2cec20a841111fa37242cd80a508fe37142b08dcd1b061b245d786cf04ca3b7402e80871b76114c13490fd1b71016e5f78bf100b60a04030817914bd048e67580c317f5018602d848301b612d4140806117de2fc40ed8d8302fa048c219860e83b7372c02d848301b612d415e8d0f0502059c18b8dc100d20f546e183c10746371c2198cc919d61ca434d82651d4a3c146e6860d1b7609b41348db303b636e21eac167084e10a46e38cc901ee385c6e4438b8716133a15ec28100b6120c5f78bf1009605fc237867c80b70c5c6e080611b8a016c07480471992372c15e811f009601441ea8d0e857b0c5c6e0806100b6011c66480371b8a01a40b382bd1a1e33ac061845517f50af602d80e900c2008c15e405b9a9a371402d83a31b8d0f566d985851f69016e18b8dc100d210cc2138cc91b8611dc68984271b8611dc2198cc900fa0c5c6e084ed1b92121c02d86b11b05016e243805b00d2036c06481851d321a6c1e5c725052207da1d1c4f700c2253a1d0ccc900d201c218bc061085a048e4a78dc6808f03a40238122850301841bd41e38d3e3a620e5c4e309d2372464a8d4c83230644866886e832316e44694135819e372a030c0610502064473c406180c23ffc0e58dc70866332403484c9026a370403080db0906372c2138dc307821aa46d984b503c613545f8802b0046105c5ce86fe850301a42a2828083970184241813509ee389422484d8834332246e44135a03204d20c8c19d0b4d04d603080db0842370c6e283c51b9610bc26b8dc7099201a40678135096a121c2448dc91b9a138c78285870a1d04d67d38dcb0cda16bc43b80cf062d018609a81911b861084242806101b6136431c841f0fa6300c4918aae832304d46e384c900d206446c181a11b8238941e086af1b92))) (q (q (ReplayFast.packedGroup 6 0x10c4215801b1dbe086c2a281d31ade16846a942d1885a3b7c2a281d3197d0af686088de8173414c74984010a2a18bc31a863905fe033c10d8171055a008405c80bb084217f4217886c855b32f46a884250b4235b20b1c16302e90a960c8887310d20a7e2de817080a303ac5a3817300a10a76459858a853704144e3429385262dbc30085390ca61a1c34183810bca075c4b4866910550a4e7b185390ca61a0c2f281d710e10a0e077884a84ef0a4c0ec8f1884af3e94129c823109a206a120c3a509c108961ce8acf057607bc6d18286843b14dc34442198af608920fac1f50439085e3b089a28413296c28241e384da40e20edc37106d1073e0849023138e07bc1ed909c83970d2c70a41c98ba60b420dac977109a3e944c741b38d0614cc16b85ca834307c443f419f85b20dd449c4197832e033c82489b8832f3e944e54119823223220bec0cf002a05d40be8170831b030c78a8e7a830b20244798105123905f6082819082eb033c8614159819e05c209ac1350a3214540f2830b11f20bbc1ae866f0a2a079428c8097012904d60a8820d0a3214540f2817503de07c40ac82ef026a14641ff88c1139905660ac89d082eb12fc28c831501f63b7c1ff8acf10fa27420acc3ff0b4904d639a8310826307bc0f886c3156104be7ce88d0825b0bbc3c88ab0824724fc81c411f81fe1e12086c0ff11b103c642f80a51bf103be760851910aa145443385391d82146428a85eb10cd036e28d866680b7036c02d40e19a7235d206dc0cf20922032066c36f11c903162e38814814b067c43c409d9d22164a04dc837209e1fea04ac8f907022402048c87719b1021e2f2821680d3040419440678c860822030c37f1631017e02580eb02ee047202dcfa51031011631c858f09bd01060e480b6807b00ac00f820e802b264400a40399f4a298c06786630c9e2912008c0af055a2692005c039008a00f46948041199200cc0348351007a34a402d8dc7099601a40208cc9001637141e180331b961aa46d980111b06036c34b83e708a61154687817506cd016e2138038808310a401ccf991b86353401c804109d20e1a020cd4d001637146e188fd007a34a4034870b1c4604ba01ccd4d1b86002c6e2803d1a5201a46648033008200e447e40419a9a370c27684e91b92371c0088d830abe065c2d340398e161c3c71186a5013604b2008c0110312002c6e2803d1a5201a401c8dc10082016c02f8433084e33246e180c900da1a7c033405f9b8e002c6e2807d0072370400884790312016c0708cc9007a34a426583c300d210a43578dc280b7016c664801100c210a42198dc309c6371a02dc09d052200f469480391b8201040058dc5002211e4034805b00da1a6c0438dc318c6004c6a6805f0332372c6dd813310ed021e01e8d2901b6109c2428dc716d235340cc80be80c302740308cc9007a34a401c8dc10082002c6e2801108f201a4036869b0d423a9437a8bb71b86109c6e385531e1d01860058dc5007237041e18011007a34a403484290866370c73e8dc680bf036c14b82991b7e248c6e6405b9c461a840be40398072016c0cc8087001637140088479031200f4694806901b6016401980c900da1a6c3508ea50e2208643698291036a02fc24484851b9a370c1e288fd20b614d42f6844280b7004401e8d2900d235342178cc900660324036869b0026072a01cc03d1a52059c0b48ca51a1d00460058dc5002211dc6e18039008b10846e040399b9200e40058dc5002211ec6e68dc7007a34a40228cc900661bec35086d30d3a1a5c34d8a07014a11d406d84cb07860f9c22984550876343c0ce877b017e04cc6dc81311b76059c78383671b6501160058dc5002211dc08f40118022373402d8dbf030e00e46e38dc90016371403e803d1a52036c0228cc90066032404a8060808b00446e6805b1b7e372406d804500be024404ac29d033a1dea022cdc9092a00e46e3803d1a5201a45f78bf1018a03346878dbb008a18345a78dcb046a10bc1418db30b323704795858513ca132c41f40919b9200446e6849500b636fc0c380391b8e002c6e2807d01b631cc35b87251dba1bcc36680f11a1e011404a8167012209940ce80bf055a1c546dd4095830e002c6e2807d18e63b7439286cd01e2343c763870100d203bc6dd842f1b9602546e040f1830e00f4694806902d231e407781b304ca36ec1cc805c80c30164030401180b636fc15281870072371c0058dc500fa00f469480111992016401980c900c3301c37d401180c2016c6df82a5030e00e46e3800b1b8a01f40708cc90022017e02f811e8023002c6e2807d0072371c02d8dbf030e0a940708cc9002203140668d0f1b76372c04a86fd1d4a43b408f4095801637141e1803d1a52132c02083eb07ce161422981591b6500460058dc500fa061c15280e119920f0c01e8d29099601040348ec718e6346435f87011da61b341f3845308aa343c0228c51012a059c13280ef16e236ec008827704a636e2070c0590192301c140405b8072371c6e4800b1b8a036c0d184870a9e36e402d8dc107860384664805901920a0434d869f0e2211c46e682570e5e061428f8d4d072a3302070cdc901b603842388dcc81c3016c6e481a301b6121c2a783f51b7636e414f800b1b8a171c6e08dcb0c06047c876859d0be1016e6e481a301b6) (ReplayFast.packedGroup 6 0x190c0f7809b105e008c02d85db159e094c3388e0d0f1204020bac1ef023b008c18a805a816b026c0e0882e8137008c02d809b016a07d408e40b5816a21ec0ba84a7106d026e04d817519de20da0bac1b310be02d443d84ad10ce21e421f8df910a9026e0d981f5106e02940ba809b08b105d60ba80b5061a21ea0bac1b303ea029443c80b510f6008c02d825702c205d4567900110de07bc563817083eb02d4251887a82eb2024011805b02d33d4c12b40b590f2008c02d816910de05d405a880902ae0b0c0d08dd10ff61d94129417582d221bc3008879036602944b48e80816b008c02d817501f602d412b8acf03de0b9c0ed40b582ea03ec01180b503b7098408040b582d221bc43c85dd06de02d40b881f502ea03ec173820107ca1c120bac16910de008c02d88790bba05d4188836f0c2e02d40b8865b0446214447d4169804605a40ed826f02ea008c02d816903b621e413783110c2e0bb430d90a10af21d3a137c02901f6216408041db82d221e40d980a51eca09c20b4c87903662024161816904ae05846e8828d014a1d742e78bc902e105a640482c30c02008c02d8399050620dc1468965062a09bc1bf82471fae09d4187816903b50a360f786c28507202443c81b310be10fc7b28171050607bc18988dc8507008c02d8601073225941bf82c3061e37dc3f7824703b71fec17681da839f095c01182b4838f1f9442a41b38046016c1818253051a21ec0e7886f05061fec0d0880906de21e40d985dd038e211c0809023138e16143ce41c783660a3418182530046016c0e7886f10f60a0c3fd81a1101219bc16b41b3839e21bc43c856b051a25a414187fb0046016c41b81c7108e215432981b285070c0c0a98252839f0c0c12981530606094c0e7836f10f20c041eb82719fee05c20e7c30304a60a3443d880905860e741bf8301039e026c138824706d219ec0ad8520839f008c02d87fb0506073c423428d8606094c2518837095a219c1468809061a24cc3fd430d895a0792146c28d05f61db2146c30304a6128c41b866f0046016c437830d10120dbc0a987fb038e0a34423430d894621bc011805b03e220dc43c8fed108e12fc35343038702008c79f805a84c303bc4f241bb90aa21e441b885f110619fa08ec867106e21bc08e8091108d0476185886710aa03bc07884bf1dc20e5c07d80eb023a05b60a981748123244442a407d92c6225404188f280f3218403c407b8352016a03ccfa500f61e3403e875500f205b40d4874880fb02440a98fa500fa1f1a048cfa5037501f67d2807d012104d623187a280f7392c03d4091826a14a203dc7e9012212b43f6807d00f61e1a09ac4bd0f75024604881351c961f1c03e8df90f7504d672587ce8123392c0118773026a02440a987548377008c09a8772812302440118772812301e40dd875b1cd21eac0b780910e6906ee83187ab00fa01ec34587ed0f0e1fa209ad0050ef902461ed807d00f201ec3da87d920f210143cb408b86960982024c08b012204d43a18049068d04d62178fd08093012432d81348123022c17290e88117022c56b809681170b9404581bb0479022e7d282ff04560c0c03b8429093a12b40488e3701163314847430385ca3a5c1dd858d093a38da17fc86102e10b5e1b7834c821f043c0da42d1916227840d78a2e825f04bc42f42bd90c20ab215acacf00b50ab647588a284ff283c565903911d1091656789b4837708bc122827f055a06ec11883b5056a0c92156c27f048a0ab411883b4855b12b473b427f8456351433a8096848b08ac45282450b1a12241a38e370d25091662c83bc841b2d4c5aa867c83ff14ac13f41d3959e095a0bac05b0146095a0b1d0bb16b1057e54a8709156104de0118216826b083c1a58302821f028c0cb41039ad2337c09e8d9e817315642aa81a509ee0604270807f10c5024e43780ff11bd006e07d82a50046005408281750126006c74985151f32034200dc0fb054a008c00a8105019e006c05c8aa111722b2a068c42f021d02e60b885b7152a0a9405c88b9157d02e60b885b702ea058c82984bf02bd024e07d82a500460054082817501fe033c15e81710036040c0498129027603442db80b9140604dc8298e930a2a18bc31e84c1080204d4370413782e216dc40b40d1854a03ec011801501fe0414081801b019e024c09d812902ea0af455080d1159604dc76f87db157504de56581711542195456a8569004600541ed813681730d2c05c41378aae162c275830c81a305d48298e930a2a0714317863d098210043708135141d024e0ba82bd14ca024c0688abf20a63a4c28a81bd038a18bc31a86390c7a130420086e10042280c09ac21b1c720d0a068ca9511720a92049c175057a05c453282a50b6e2a84049834b026a2b2c7c88501184e034455d83fb11b61c8473c413595ba05d40b88a65054a058c8298e930a2a06f451a862f0c6a18e426084bf0802426437080211576086c21f8c1f1976353c21286f881a32b2c5508edf184e2aea049c2bd0046005404990531d2606f431786350982130c20086150489024e5508acb184e2aec770820d1dbe219409a843104ca024c0688cb9031a341205cc023038a000c33781fe80370a940118015020a05d453280fb028a04dc0a180cf02e202e47cc801b09c232f46b182310559006e0b882d100ea)) (q (ReplayFast.packedGroup 6 0x5620bbc199027a050c0bb81ff9f322d020bbc051002206640a4813d039e08cc32086450c8e26c47cc8b9316ee1474075817704c62c6c2508b890b0a3ed47ff8b8e839f2efc1228f99172d0666320813390c20072008c0510c82315c0088133017a06560cc82008267190462b86250c4208bc0058429189a03662d085b102b100463208c5700a2004406e80a101b208bc005813302e2073c0ca4133819e315a06ec64101790046028864118ae004405080bd819e0072008c0110c4a188411783d9221d02865d486790cee2bec1008143167e0832028c0dd014204cc0ca8051083a1224297405181ba02840998c57032a02f419286430cf2190432286770036014410641cf8b42167c626849318b5065605f8ebd042904ce3108629032a064c19e40a1845a0ecc05080dd0c4218a43968d2f039e06541a140a1845a095c3128621037a028400885b1083a13ca050c861045a095c0de83b30142126c256813305b607fa050c0a10411095e1d980dd0c4218a45f98bdb0685094e4ee85e513b508061008b82848b04f411c8b108023189431080bd0021087632086450c8e2e5c04c8b40842b188431482ab0675082632085f5119a329a100cafb027a2ea20ffc6470c86190400a86210c5219e46b9835305560a9c1548929067623341198be518de07c44ec41fb8f4a0c52062c3810a6e148c6bf821d0c2e03141ad41f7870208920facff713aa097c0b8406185de018479a40c7818e09b41644163959e276a01ec03d02c5044e254811283c723640b5810d821a06d20edc9d103e225220eac3770611074e0f18314839f3e4436d40538aea25742ed81fb005a014c2cc40bba15a073c05d80bd0649073e2b9836f0c761a3c2ed90e0838f06d444a895519fa25220ddcfa505fd06ce4308fa513cd062e7bd8ac682eb062c033401f82ea008c4b981ef003d05d60f7802312e628c4122407980f220b20b6c0790a7d05a603c8e5482cb01e45be416180f21c9200bc079002d055e03c869082ab01e4166413580f239b208ec495186503ce68f801c81e3028c07f801c81a7008c5678988814f2aac49689f8813f2b3c4e2405d92563d4c4e2404d809a09ac1368c08809b2f1c1348bca801f064c39b40099f3211f42408009009a35e2004c4790a66308c004847d04ca027c6b68b8b1ac2003c6ad805d0c1a0eb41198a5f1f1210b433e85950bbd003e132800e813f2c3c04f80a704ca166c2d480d30066109c6a8806f0d363ac476780f105663562078cecf042a07546ac40d384ca109c68d909b1a1228146ae826904da35643ee8d4a81631ad418c892e809b109c6b8400f809a355c3ee800f1a9209b4683404d84ca09a41338d071a92013409a40a58c02166c1c6409b854a37f41b182090b6e05c204cc0cf0201024624381f680d31ecc54a402791d21794473401d804600740348027086e39e40778ee103fe03ec0b64027804e20dc00e806908ae0f6c0778e2480b7016c437801d10f2008c048815700d203bc3b74069816a219c0138068812302d44338027003a026c048882e80b702d44338027003a026c41781c900b60246345806981e2215202dc7fb1012009c41b887900b615b40b88a6d1fa1016e01388790ba6026c417801d00b605841b590a7014a13342e5405b90f2026c2dd882e804f007404d882f004603bc7288635012d0076011801d020202d442381c710cd007600e8879016a07940b082570046273402d401d803a009c01482fb0149009e0138023011e007421b8be30726069405a88670562156a013c86f106e02d4423809110cd007600e809910f601a412388790162026c41782e10bae12c43b380270c2212740aa9090813301a4123801d10f235ac3ae827110dd01a604d882f003a0dd4423806903de026443782d911ea0a1441b807f1d05026604d882f13aa0072034c01d00d2026c4ea882e80d3026c417801d10de0b6443c88470046016c7f68837062a3d84080401d816a21e4011805b1012007404c816104d601a204cc879004602d442380d30132055c2e886190ada05c446e82b112dd0266011805b0132074a069c02300b602d40f7806903de073a058cd6b10dd00764048879003a07bc058816104e502c60f780998046016c05a806983ca007e0808314803b02d443c801d03ca0584079801f12d2173a00fc02300b621e440480b503ca05843da886f0baa0ff40b48808803b20240118101024201a400e811d0e3e026406980b1003e112c69382671a590476011810102ca119c08e909d02ad00760118069101200740b2846908ce05a61398879004640ac0ab4165804604840808d270d86055a00ec0230242040438f8099015e02c400e801f04ba112c69540f388b220da05ac0f3037619bc05a40f382ea026c417802300b606cc079880902ca21bc3b2816882cb026c4178175036607141bb864302ca176431983d10b2d06ce04d882f03b6094c0cf81db04a619c404d882f06d605940d9802300b6055c18a41db8366008c051805a8367008c07d81da82eb026c41781f502ea03ec10081b3011e3dba0d9c023013620bc0fa83750402381c0ba80fb10f206cc43781ef12b60402100c1b310de21e40f78f1f07b620dc7f6884701de38940dd41f5804606cc404886f013620bc02d8f5305fa094a0d9c1ef0046016c0e981b30136022c41741b382ea) (q (ReplayFast.packedGroup 6 0x2f2c01a869909d20bac5bf403b809e0364002802f084202c410f80110c86190432284530942125c23684a50186060c01d8c31179600d46488dfd0b6e028201dc0c300762f5c58f847700620594654869905320a5c2cd84e317ca2f445b18bde807700d4634869d1dba00ec5988ca90b3616742fc8b3c809f03640028011009e114c22f846d17b230d40638b32809f0364002802f084202c410f80df0022190c32280e901aa434476a804f02ce31f45ec8c35081a00d463483bf0d361a8475286d31e0a325c24484b5017e154427981830fc22ed2074c6430c8a2c8406c80050162087c32380e9024a218480c8677002219e414786410c8a191c5ec8c3516662d84136823a81d3030c008816701d22f6461a8b33185630bc16a40e98c8619e432283c907de03a206cc0050162087c32186790c8a036458383c91daa117c1f780f501d31c4c0c040d981d2004457b80df0842036408d80d521a21b5425a80bf02ce09942a884f315d615940db81a315fd046e0028aef00222bdc33c86410c8a19dc1478adf04da295a07acaef00222bdc56f826d0cee19e414786430c8a2c843208647024a218411d8ae281d3108458283c501be03640028aef00222bdc058802f08a611b456f803b0d563b0c782905b1626166c0a740e595de161458140df81be02c4111818c809b00440268b27163e099c59140df81be109c01780050022190c31286210cf2190432286770c8e16ac072828f01ea05f402f874c81cb001401784270162188431285ab0022190c32080cf03ce35cc4668c4517ca099c61040df8aba1904322851c81630014058402f800a00bc00880f481b32c1458586410c4e120c2438497160e2c34298886109c623b2017c02f000a0044111823e80e30044323806f0df601c40618ba5028e00945a840d78022032c0618c310b7e138c0e18b50805f00bc2fa800500222c446208be118d6328465380cb006a0a5c0c7848102c9031e1e9803a8187004406580c3164d02c6008823e805f121c2998005002200bc0428c7b162231045f080cb0162037c2b084b508a601bc34d869d0e223b7434b803b1672339c64983c307ce031c2138c870fe638f467840c78cf219dc3238c9d0996009419a40b180223104588800517c2032c0178085177e01bc35186f3047e00446208c6b07360a5c7f780c7183a2ce415780d50121021606c8b0300862bba017c421000a00445888c4117c231ac64380cb006a00bc257856109ba01bc229846d0d3a2ce476e803a805f2c4401a801118820a5c32186790c8a19dc5df8187005e11dc6498ed50792117c59c83ef01ae0cd2017cb11002231040658164800b00bc00282290c42189421085b10c8221840b885f500a32fdc8694005805e1894310805114f200bc002805101ca19043228229019e05c405886b501d20212072c6430c82046c00d40e38b4205c2058cb5d0b422d2a042c0cf0c4a18843148641045216c41a181711eda2fda028c0e3000a00bc00886430c8a191c2138b0b187231d4065803718e21a7476e805116ca08a435a80b102422ff4074826502ce2e4c0428b35004a092c5dc4051806e190c320801b0b36004461c822900a22ff2071c005005e037407280e315c604ec7cc8ae681c7191407140e581ba00443218645028204e411486b5016203a41328b7f16f20a54072413981ba051c0a081fe817b00443208b51028e02f2072c0e50dde1a7c6798c7102822e22072c0cb0c4218a432082cb0c06033c1a1801d028205245cd875916e5001601786790c8a19dc002833501c703ac35a4005800a109c64e8b11028e433c26581ef0c861904322883f1eea0072002c02f0cf219dc5888c7b190e00dc1e080e3066a00145cb8229002231040658c8718020a8c65380e516be3072072c641001e21845df81430039038e0088c410196190c3228647045202c40908c010d6a09940b38c6901c61a743468edd183a021413e8b38800b321c08d800504523002002c139002231040658e110d36004c6508e5d01ca00145de8ca716c631aa08dc6250c4229e2017c02f15f6312c0bb8c570842313408d859b0b3a316c0c6c489029f0adc2fc411b989610846268011184a032c32186790c8a19dc323811b21760f24627814f1362083208dc011184a032c625845f02363d0462741778022090a028c2951d0e31a2017c02f0022190c33c86450cee191c6128afb18b60a6401b824318ae077c3018c7112061a6c1328ea5093e43b41068c4d084e314c2658147108900be008824302ee122415b802f00a206642fc405187b6339c21a856318ae014406e402f83be004432186790c82191433b8647032a073c10787dd093e00bc6128afb18ae2cac606820d04d206340b380cf0475073e00886790cee339414541998b3600446128afb189a313c01b8ca8832b0f6c33b84730c8619041118c571656313c22a8a3482ef004467682428237312c2368b2a81b300dc01a8bd481430c8c08d4099959e065a028c1950141004632086450c8e0144008822d046608e40cc81cf01b2048404c8b4916962d145718035019204f4037821d0d360cac7588fe716ad03660288011047206640e7822d02ee2bac7cc8ae7027e2c2c57886250c42190421380d9160905de02880110332073c11686250c4219040bb8b9f1f322dcc0a08bb9084e03645d941598b42) (ReplayFast.packedGroup 6 0x2aec0118987119e217407f800b039a27dc55481af063615145408d230a02048428c8daa801f0014580400b9c962184011898900162714177812e8017002c1c48ab90046262446887c115760c0475582470ce217943cd831f156204242ed878914b1002e0058abb0f82003c0b88013925627141628ab88023008c7a98988801f002c55d892b091a27140118989025a062c4e2400b92561804011898900162ac455c833302e243744e2830106d60f5a005c1f120222b3c0b887d113890026011898902f624aa002c005001210a429780110cee184400586410c8a25ac1ef80510462316c612860318ad002e0028433000a10a464e8009193e3204297859d037500260028009046e001421980050852003c00d81c30026218400280110c8619e432086450cee191c00e81010562051427e897314d601dc5f0800b177e07c40de80350309006e64e801390c200240028013003608c4012401b8026002400286250c42435c00786430c82013c00d401388520012007c861001200140078231002610a4012cbfd193a18943108641190216c4071401388660012007c005002219e432086450cee191c007828f0026048402a82b114ae06f439b804c802719dc0088679001e0a3c32086450026295a007c64110c200743218645006e00cc01d800f1692161407c400f800a13dc32086450c8e0094023800f0aca0ac201dc00509ee19e432286770c8e0cd40128047177e04fc5cb4037885e0012019c00509ee19143238b5b004a011c5d8813f1711004e0088b4916a209b4000400f8012001431086290dba042a005cca1193a321c27181c28013001431286210c8210cc2148c5718a63134004800b0b62168453781708013001462b842f189610cc62986430c821914323822b179e161403487b3003a29ac7fd8996800b18a40098005095a002400786210d76169a009c009000a12b40088677023a1842007c0050012121c00886770446087c7c24009800a190432287af000a013c0078009000a128c04d808500b2004432186450c8e326c61c8c651902032c14b818f08fa058434d8435193a2c840ae806f00f22ff401984ed1e120cb45a0400f8012001424e84b1010a004433b8611124604ac0388b9319362ee4640813d164a004c34d4009800a004433b8611001e0022018c861149d003e15c819b064900260028009009e3192004c005084200240278c74801300140428009001e063c25184ad00b2004432186410c8a00dc0188c9d172e31040a080a10226032c14b83e100da00e434d853b02c100c60028009001e128c25680110c861904322803116fe30e427380a102260f840678a4e8063021401b8005001e063c31384a3095a180432186450c8e032c14b8c71166e0594351826508f21c6c052803d161e2f6429885850799003e0278c9a801300140088421095a12c404d80850c020cac0048c3d18ee319c065829718e21a8c37982cf0e620e647fa8bba801300143008085096212b400886770c2200c4210849d0012317c6148bad019631c40c98e1b0d46074406086f307320a441674009800a180404284b1095a004433b8611006204a40c7803b006e003c61c80cb052e240c0048164801f001400886770c2212b425880850c0201cc5df8c410326003c0e88c1d073226540448c0080e7021401b8005002219dc30884a3095a12c40398ba5001e265405e8c0917d616fc0618b5e80e700dc0c7860101960a5c63881650d461c6c05286430c8219141b1853b0166171201dc421002230b45d88193001e26540e88c1317ea0e640444031884200440648031185a31d40a4892300e6317c46a86a2806300440188c3918e2248c35188d518c900c600886450c8e154c0a4828101ee00e40da86a102ce0424369803b00622d441cd892316ad026e002804f000a190432287af18a5021600286410c8a01c43d78b0a80e30014027c6410c8a12b4158403b831206e201ac77b050d00c63228647024100be0678d72800b004432186410c8a001401780df006200d457b8b0b01ca08fc01d8d771626180c27d8ad480770014008802f006200d457b80e5047e190c32080cf15aa180c0c68b12806b037c0178031000a0214008803518722f2c616858500e21a8c38d804f00222f2c2c2803a809f190c322859b009d00d60028011047e088c01a404f8f66170201ac641006a19144b5802f0c82013c048c5b7053d013e0178035007729943208643019e037427e8a94806b0014018802f01be10d45ee8c750b0a02c401a860319da327a01ac6430c82033c56a403181be00c480c8c8f01be00c45858011187200145ee803518d21a6c7528421190202c401783c519523c142cd818d193d00c621080b1043e004406c804f007600c405f80c9174a12bc06b8c3c8063004433c8677000a00c436a8287005e108406f90d102ce0354321864500762c8402780d90162087c31286210c82032c074803518d2031c35086d301ea02446418c05115e2ecc36d800f093616ac04d40f58c8a191c78440e981961084322864717ae031c0198f09169100c601d804f01b200140178421018602fc0748bd7163e00c406340e9818619dc0088679051e190c3228b210c82191c01a8c690d3a3b740638b3104da0b540b3812510c208ec5ae40c78c86190465486990b36299427e8190817f001405880111862))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc5d3801d009e19bc7cc8097055a0734003862d0cb6396c0e380370946011a01bc3fb1dbe12fc01b80eb07f6008c4c2876900ea128c2fa88cd1b3a36046d881030b0a276201bc19b024d001e011801909420fec3378097039a2e9c15684bf1dbe013c8598445000e3e6477385ff006e3f3c251803d084e01440268c3b178203ac15585fa80a300141118b8512f6233407685fb045a3662026d00902e217d44668d891b4e05646c5403d8046017a01bc023003212843378097174e0ab42518ba70046013200cc4a3003100d6011834b012e19bc2a28e4518a9006600283fb0076006476f8179214900662508ba707f600ec2a28e45006a00dc046803d09c2137c00c862f0c72086c02885f5084e0862028c5ad02e22334448403d89422e9c2a28e45004600ec01a8037022205fc621862315d900de5d38e450a8a00ec01183fb08e629fc24b889b07ca110472d85f5119a03ec01b8df5012200f201ac3fb1c1e023c01a8aec809f001401d902f09422e9c0278009004619c41fd803b012e07942ff8a7f00fe128c156801d00a201547eb83b904fd0156498865d124d01464f9883113fd013e5d380230ce2025c77384a30a2a0794156804d808e23cc0da821712aa20cc44a4047974e3b9c28a83fb1dbe03ec25f804d008e283c49f827e809b24c44808947110d011e5d3887d1fae280c44e86c28077008c5d385d90bba17542508861007603ec023801d0ce6025c026804f11e606d410b878f12a9013e0118097003a12fc07d804f03ca21f448090e3110d013e07d80a313ba065c4d5878f11f101360028997126e2b5455f8a031066237c0518b8113a1011e5d384a110c217642ea803710c22e9c01d80fb004617742ea803d009a011c00481f10e321d8c4a040478012008c023404d8012008c18a804792fe1d8c40a403d83f6085a01dcba7094221841fd8edf09be12dc7228525001100de7228ad315aa1f2c54a403588e610cc82f403397f2099c54e401b8bca2052008c38104b500267d280088017088c2f9400990c2004455880350012161401b400980222ac400d8033157612b40048a27001600ec1f08a591c8a15146518b9c807700d401bc1ef003600cc55d85d700160df416e828f00fe002422e8a26806700cc0088ab10046262404882230cb62a0c329803705de271447d8851157100de01a802300222ac42c289890122007414d8a591506194c11185830622187c01b80fb096e23142f0895109b500de011898906220a6c30f868301f6296425b90531c8900d601189890012289c0088ab1006a2aac18a80fb061e186c2c583db07c23a4c52c4035957200dc55d8023131200445588acf138a3d3c01a87d1012100de002802313122b3c4e2801b1572338401ac011156215ac2a880231312002451389f9062a3fb42c580fb14b20f6c27084f701de3914721401b8036002c0f280231312004402e8ab08037006c52c892b00222ac40048a2707c2008c4c4802583e20a7200dc02313120044558892b002707c418a830f01f6186c4248e92802300440098ab9019a09c2009cab90022080c2ed800b06fa004c55d8cff05ba0be2009c0111fee05c44e281f514ce27e2008c023131224ac00889c51a422ae2008c00b1076004455d8ab90bca24ac48589f88023001400585d3115a001425685d31256002c4e2801302e215cc7e88ac7044e02740e483f314b22ae4126865b0ff22b8439f820b0e450026005801b138a0024558802908b62ae449582c502e10026002800915761754005802506ee19f4008892b011e0b8475481ca804b006c4e289f90702002c008892b067200d2008c01b00222712004c00b00122ac401485d9081200dc1fb8025142a1c12012cab91256271401286d903de034a01bcab90bca002c0048ab1081200a449580370ace15d42bb870521b6271201bc009207e2ac2004c0231312002449581310036027a004c00900462624048800b06fa023c2ee8037051602dc15d82d9046607bc4fc8acf073a20144e240378012024401b801b138900de300800b06ae0c1c5c285af1c6610847fc4009801600240438ab8806b008c4c4403393862ae2012d0dd02e1006e00282490017002c00d88611f4a02d2005c8611f4a008c4c4800b13f220a4468401b9f4a002c00d886113f1006e00d88611555006e00d802510c2234401989c50046262400580bb125600d4053402580462184468800b15622ae405382bb006627144c4801b004a24ac01ac1d301fe016a012c02311a219ac1bf89890ad606bc0128247065e1732019c02319f633f4446401b80363e944308aba8037002c00d80350066269c450829313d100d600d8033006a225c4e788be806b06bc7d28e31138a2dbc4db40338036215c01181b5119603fc08740259d560bb4070830e8037218400d8fa511a1006e00d800b10c200944fc803306fe27d400585e50d0a194c4f4402590c20c040128aab0cb200d400d802506fe2a9c3de85e5073e134c1ce8685035a069c15f86530d1211e40b64025806e218400d802500160c040d7803b0cd60dfc1c283831d56091c01987c3157217942e6816b014e184c2b78571020e03f416385e902d100ce1808eb70cb200ca01dcfa5125500de0058023129a06d443089890cb20c04335837f006b3adc019c34f067900960058fa513f220cc555401b90c2) (ReplayFast.packedGroup 6 0x31e06481af015502f63cd8000817702cc0998ffb010d02e607081f10ff902d601c81b30cd601ca053c12d01aa037c050c5390ab101fe4e780f080db036406180e901da14e405180fb017101360e4876c803b050400e804d00fd01ae7e08132803b000403f801d017a008c40a80a7018e01ac03680b50022028205ac05500fd01ae0008023102a029c063801d017a01ac05a80bb0a7a04f2053c01d017a01fc67d80a100aa01b405380dd835204ca05dc0b50ca61a1c341837f00160432053c39f06fe002c17f80910c0901fe00e80bd014e04e4036807f018e02ec00081a105c502ee03f80c7027e0374053801d017a04e403682c3023e1fbc41981ef03fa02ea09fc007023d04e608f800705c601fc06380a701ba12b405d8083035604ca08fc023003a04fc05e80c7102a047c871813280ff029c09c800900fe054c050407f803a02f41c0839d004601fc40a414388b6000209fc13f02830b8c00e80bd00d702841c0806a827f04e409ec1530011048e0d7812282773fdc17f41398d6602d2000c861000104d643082528033218400c401f90c2007a098c86103b504be43081f480fb218403e40f390c203ca013c861004d04b643082d08233218408c409590c20252095c86105d104a643089a0824b21843d2412190c2197a08fc8610d8d0476430879e8237218445a411390c20c72088c8611275043e4308378821b218445d410b90c2380a083c861170d040e43081f2820321843ab40fd90c21eda07cc861154103de43089c081eb218454640f190c225fa076c861135503a643089fe81cb218450740e390c22872070c86112c5037e4308a2481bb218451f40d990c2278206bc861148103564308a2e81a7218445840cf90c22362065c86111d103264308886818f218447340c390c22552060c861129102fe4308972817b218450640bb90c22b2205ac861153d02ce430891c816321844a140af90c224c2055c8611201029e4308940814b218456540a190c2276a04fc8611359027643088f8813721844ee409390c226d2047c8610ef1023643088a88113218444f408790c2249a03cc86111e501de430889480eb2184464407390c222f200ec8610ed601cc0cf886100ea29d44ed801d122a0b8a03ac86100e601d44088ac9153e0d042aa8501003901d643080730d162b744ed88e706b201d2039c861004620544a08073000207c4045816280e7218403b84ad15ba01cc1bf903700f101ce03b8b1900e501de4308a9f159201dc56e8f6300f30ccc0b8407790c22a7c56480730392210c753407595920a4c54f407390c2239c04589db004603c440a406b90c23cfc4ed406390c2250c2f289408037006c10b406182a2002202bc4bf0011012e76f80088077078401d402b80560e7a023c531001100d60ab86e680570dfc005400d801a19cc1bb82d9050e2f4c2c08337047a19bc1d48efa801b0ddc0068235046e0ef41da8b4d040a1224095400d95ae0ddc00680a905b219bc0f5866f0ce2001c0478f61133e1ad4031400d8cde19c41328399075207541d38229065601ac047827d15ca1b8c5e28af305be1b74576800d0c0207ac0aa847915d1003637183990de211d409a4001801a0004023806080030004039400d808e00d45014001803a00ac0008a95008e280c569800d00120d1400e804b11be021c0f2404b897a382c51b8653008e280c7ab868314d6179403b4001804600045698a950ce200241a284bd008e280c0258a1a808f01cc02388df00ae24dc437805b8352047a02bca95013a00245698345097a382c03a8a36808f02740048a95097a0d1402383710ce22b4c7058a3700b61d8c56a4047813a00241cc80888057237c07f8078801b008c000c08d00022afc46f8997003a03fc4844001813a280c050800d132e024c1b58005011a237c33780011cf200ac51b804701363b7a015c16f02d6020c0d283891dea027c49b400181422a54329800115aa14cc34185e515a5003625f84e5001a1454486802b0a8606fc1a9402b805602bc0f6400180aa12fc04684a3015624dc46f8a37010602340118057132e024c00040a1803a02344b8409f84f23e8204ec08d11be02740d4886e813b01cc04688df012605aa04dc08d0cde0b5c02b409381260236046815313a102360468a030702008c79f8996811b021c011866f0005015e49b88df0cde02d407d8057140606a40468f7f146d02362518fd715a902263848a94810f0e64030ca0310220182042c6371ce6303a030ca03004624dc4cb8ad3107601844e8407f9d8a2b3a03cc0a313a101de7358ad480eb0e6428f807513a20dbc338805b15aa2b4c3b18a9480eb0d5c0af40738046265a038c86114ed01be3388afc809b176c026406d90c22b72025c5dd009501a67d2886113e5010656781ef0081017e1ed89c6800b00148524021800a008202ec0051e21016e0028be680b3001439f4055800a409a028c0051915013e00288ac809b0014817404b800a38a2023c00508c900f6002867c8077001431f4037800a2e02003c861000d00664bf80ff1191001e5d380230942001c2a28e4500320d2c62a80968033008c00c84a1174e001c7228545003a0fec15681cd006e138469184f70aae043201bc023003212845d38007055a0fec2ff803b14fe0074025824109ee3914011855703c5001e01180190942)) (q (ReplayFast.packedGroup 6 0x48e47080f6821f043c0b184ad07b605a409180c70cc2021a091c02302d205ac091803682d701dc03d81af0a6640542ab4169804606d406780af20f6408c00081ef142d058e0878023016601cc08f80be821f008c0158005021e33ec049410f8056008c0028163021e059e07981658fca03da087c023000a028c01180050bae043a0b1c02b004600142eb81630146043e0848381021e08920b1c4ad032d05863388925009d057e3b680610ecd0576084904482470424091412980ce04a20adc2b1203504ee48a8132819b0ccc17f40559ff604ca01bc8e100e900ae02a800f801e04ec000801d0602008c2f2856b06de09941ab80051d021e6c123813f1d56185c329837f061e01a407e8689073a0e7c0ec8479058e00da007c01d019a0bfc072800f019604cc0d4802a82b3075c09941498046001209dc01d019a04ea06ec0dd073d051e082801d06e2013c188829b062a0bb41ed81ef07ae237417f414581aa09ac0b7405f9452000418a81ef0622185c18f826b048e214418083690cf605bc2cc805f00e504e612380d4826303ac41286b88253028c04e819701da1e3c04d40d38046034a089cf530001035606a82fe81ff437417f40f58a6603c43298683095a006a079c0890212024a073c29b0265036e78e808681ab007408b844c81a721f410b40d183e2051205ec023018502e67f5801c811704f40078087003a019c25687630161013e027806f00ce003c25685de80df003c3b24067801e0792026c02300f100de0c48250801f00740118005006e003c1bf9059027900de007837f027a19c401b805d102201a407c8355067e037a007c3711de604f4338805d009a0004123801d0ad6003c2e68f45004100de09e806f006e019c06a406f80de019e033801c80df015401b813901bd019e21f8527210603d2026c37100dd0066094803f0226093408281970a0e406a00ac0db002a02e440f8097017a019c1bf80190696022c1dd81a50099019e05c808b017a036c01e8066817b036c01180b900f200f404580bc812f036c40f80d10266008c04b80070291025e06d802301720d2c02480d3022e17d462e809681a7022c0118019062a028c04e83330261034606d802300ee02e4068808b0111034600c80a28173036c0e5838906fe008c002834900cf00640518311026a185c342404d8146027404f8f7f0111005601180db00320b64026834b00ce005405c807700fa05ba05cc023051206741bf8211028a051a00ac0db00ce0b64172801505a6006405180b9163a27ba05cc00114521f4404e40a983de008c4e383db11ba00041f080b880cf019c1a583ab002a088c32d8f2f0381019e1a5801500323f741828b550381013602681bf06960e440e08675076d01361698220805f02f403c401581b6008c099801501ce0b6417282bb0032045c017803f017a028c304809a807f02cc03c8915013900be16c808a802b036c17f82d905ca008c000801505b20b9415d802301b637fc4ab8124802b000400c802f1452005200cc019007e008c7d28064807f03ec7b78811009a0704315803f165a02a40cd838f0dd6019c7728a0a809b0ddc0e282e51d59006600c803d86960122010c5e501ad006628b80fb004200f400e8e93009a008c0028133003203fc069402181f6414c31c86350c5e145c749851501a206fc0108133085e0c82068d05309863a4c28b8fdd085e3224079403d81f6414c26185151d26145c01e8fdd19120344099403d800e03ec82986351d920ebc2ef803c81a7001c82980d31fd6015a0a8c7630039053607d805709b505260a880be817b006c05e404780ae011a03dc07700f605240a68216829312b40a44155842e01dc03d814d800a3f5c03c414980ee06d40d7814d0182251c07d8155026e052429b8ee31be2149427b836d017d05260da81e9008e05242ad4155836a01dc002883300f1054e0da838b0ab5053603b8cfd0369052602b838a8013053400441478a820022097c15b001103163378008810b392c09740678ce2021200fcfa5003d013640882f68093008c0244005809a085c02a804d042e0d2406180c10702019c2f085d7018a0024002839d05761632062c04d042e0d240a380c280cf013410b8349018601540a480c0809b0074033804d0182054c062874e82a70dfc1c081cb018505467ab80f082930e0434280c58ca603c2033c01d00121d8c078404d8c02006c02684bf01e2194c48f81b50a2a10f41cb83f113521d02026c01d009a00041b7856b017e03c425c86530c3e0bb409f404d809a085c7fb8066809b01540264067809a052417f801d01c203c47f5800904060dbc2ed875d048e14840a982a0809b013433780c1018a12b40338151042d0316062814f817e06d447080f0818b03140da80f10266052e2808ea6818b013433780c10bb612b43c4821701860e0481b8f6b05fd01360608009009a085c0a081b50296052407080c307020d5400e404d809a002406080bf0976053c1a484ad018603140da414f829203840a7800882a3030c533813a829f085c511801c829305d4061802900ee04cc0d48e31001e03020a3c381028b416407840bd825200740a280c1003a051c0618129066602f20a3cf870702185c79a41458036113417f4141803a1424078413fa1423bf43a7413981ae04b6284801c823f016c099410d815e) (ReplayFast.packedGroup 6 0x9e01c81b480170064000800b004d006600a8035005603b401180c30032005401a802b01da000c01e801b0046030c177851501b201a400e8feb029a0c4201ec015000601a400d803506fa00ac011806c806b008c00a80ab01860004001887d000600d402b403b870203da01cc00310fa02ba01bc01500563cfc82c80f6806b005435980688027004c001403181ee02240ac81968017008c1bf80010062032c03b838102f602240058090806304cc0d48fd700b6085a016c00d015e031c2ac4029805a00a400a803100d20bd425680e88063000400180dd00ea4164011805710fa01da014c015005100b600a8001004e00a605580dd0191009e001802901f241640134029802a000c78e806920b2015c43e80bc804f015c069401980d6023200ac0150031007e10b81410369006600c865b003e067c12c401f8696006c00c803d0006007c062805700a2196c39984dd015a084c02380eb09061d1c0938b4709563e2c795875f0776109c01d83311ea9007e1a5810304aa31540e0401b800e000a00cc03d002a006408180c50381006608b8206802304bc016400f80ae04c2006c0af0a72021a001c00f004600540a78003001a006c00c819701e60594049400d801e067c05d801b0006004400e8027001a1424067400d804e00340f781f10002004400f8601021205741ed88dd0289009e001801f003601d4084815a803f006c0088039025a00c2006c01f00360044007800d007200c47b187d105fd007e00c801b032e024c00181668033000c1858065014500364538132800700640078811003e00341858002803f003c008808500390066007801500ce0c2c0088601003e009c0f786c3003a04cc01f80191a42035404981050151009e0338026803f013c00f80278266229c5678092803f003c00a800103e202cc0b580ae802300441a5800e803700540074011801e01240084017842e0494567401180e2004405288e101f100460088097001d004601180710022000408d80e7042d004600e800f002227547fb81388023003c06680b10e1a091c1268ef50135003e0088017026e006c0148011002e0474051800f0135006e0088029002e032c09b80b1023e039200bc037008200440148037003e005c01380230035009e019802907021a24299802300f5005e00e80270bca042418a803507020e0c04789c920fa0bcc854831f0c36010c2e583c3002e1ba47868e68806b1a1430b89c8804f33ec044401f802200a4007801f0192009c485401f804600a401b801d0022003c01a801f00421ff4070810900bd007e01180290022003c01b801d003e00040aa80530342021a029c15d07b612e42b585e50ca63a0430f843705da04fc33d8d1d1cd1007e0118029006e1b0c0f784a12046007a01bc035003a038c0088111006e003c0188653036602cc0148073004602fc34181a10a7a000409781dc806b004400e8029006a044401b800f0166008c05f806500bd00de0498023036633ec05f4035803a00a42f28037006a023c044802301822724079902320fa0bcc178831f00860f740ab86090dce09da01ac0410022007400780350e9e194c06d4035808200742f280370706008c014803500f603d400f40358022003c2298029006a12e408c8e6900e900d64858029020203240908e69062a134417990a9063e020478683dd00690106014808d013201a201bc029006e023482580bc806f00a400e835707021d3c3298075004604aa014c023003a014c01b808b005201bc02a8041000200dc04583e102660a6c002803e80ab00dc04580bf0126042c79f404180aa014c01b808b00520104037c0e119f6027a020c5e500820e0434286171d290106045809d04060102029c037011606cc07680230276030a020c5db06fa42ac2cc805307b622140304037808200dc020805501da00742f2824d0b9a186c1b04063889e0072020c01d089e0152014c0230052018c020800480c70074014805500c601bc03c856b028501e601480550bca436a037c0ff0039018e00e806f002202540318327005202cc011807905de116c04380010972194c2b5861e8053008c03780ed00220154014809d058604d4304402980aa00a4000807f05fe02442f3901103de3d6c2c0407f80de0304049807f02c612840cb407f80de030407681ef016e3a1417380fb1d4209ea02ac011026e004403880550276026a02ac147026500de00e806f01b201a47f5813c8067008c0604011804601542568011036a007c0b0807f0181007e0da8077035e054a008c055095a00dc008801f05de2b3c05080330165028656782ef014238d401987fe814300cc0434037895a00dc0b080930246065a01bc055095a007c01b803900e600c40d780a0806f41f401b80ce8023007c073802b095a0154049810b002202d204ccf570265015601180c30366039c00fc023003e030c0d9805500d1007e1ed8023021e058404c8093017e004405980930226174c00f85988133043c04c802302c203040998cf9095a06d204cc10f02c202642eb837d094605a42eb83db07c200047e8859905fe3dec00e81071e96057a0b4c1f7013d0266087816902c205b404c416186e2058204cc4ad013105b6087816907b607bc50b800107c207c43fe84a7015d05a60b4816b91c2021a0b4c55100ce0f6c0b181ef03e2285c0004163959e))) (q (q (ReplayFast.packedGroup 4 0x4002801b01fa037c04380750016008c07881f105e600943f7830f07c612b4160861d05e2040c1278522802700a4006c149000a00dc00a802b0032001401d80b90069001600284ad00320054006802b002600c415e8e3080270034062805d000900360028019026612b40098115015e003472140138006015c0098133009e001400c800110fa005c0d884ad0046009a00bc0191c6200ca009c005095a005401680010006015c43e80230006015c00c801b000201dc01380f100fa075c81c80ef029900160028013002e002c00a802c802f005c00280130002000c02b80c50a2a10f41cb83db07e2002c058809d20660bfc0288010802f0014009800300ae005c82980fb0016028c0264017800a004c00c8015001604347184013800a00640998013002e00e405789cf010d00e600281330026005c01c87b1003100e600c8cf90149005e002800300ae04cc00987eb0002145421e802307e21b8400b800300ae00641c080c5206e014417f4013809e000404e80390046004c060403981ee052c0cb4005807200640118cfb000900e601c8001002a00ac00180570036065c04d9053087a0f6c1f8903305fe003c0018057087a0fc428a8397018a103c02c4039802a00ac01c80f7026a247a01cc019070204cc71f8018806b006400d8381013d) (ReplayFast.packedGroup 3 0x4f40018001039200bc00a80130032005c07d81290265005e001804b03022acc00b4019800a000c000817307fe012a00bc001000623fc2a680468027000c00280571cae0002006c005027a000c000800d1de203ec0e481ef062a00ba006c00500c207e400040058002000c00d8005002612b40e4825500f60034005c4ad002a002c053400d800600040e4811f00e9002e25681031456002c00640138036001403180f90172035a006c2ff120e0072005c0010006007433f88d70041001604380b90ff9000600286b300460034005804f000a0064000803b010e03dc07880d1159d002e00286b30032004c1c18385001a)) (q (ReplayFast.packedGroup 2 0x2600184df01f605ba002c0010012000c00280571cad0026002801b00120034007c00300ae000482687f10aee15d402288f10022003a006c01f001a0bfc001800500020ffc87288b70095003600280030b36194400e81170ada172c21b80470a661a0a004c005001a000c00080610816244c00280090036) (q (ReplayFast.packedGroup 1 0xc034800108a600240e4800b001d002600e8005002a02ac004808d00d2030c7f5813d1a4203b2004c01501ca01a404180031e020f6c004815100ad) (ReplayFast.packedGroup 0 0xfa50002000c4098023002a000c0028009000e0362004c015000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30153 : (runProg 6 (evenMask 217) (s30153,get4 s30153 0) p30153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h100 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30153 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4775 u76 76) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z902 84),(R Z5639 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1753 100),(R Z6442 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2878⟩,⟨⟨Z265,Z4927,Z265,Z265⟩,⟨Z1116,(R Z5793 u107 107),Z1116,Z1116⟩,⟨(R u7 Z1997 7),Z6638,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z3231 63)⟩,⟨⟨Z453,Z5245,Z453,Z453⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5996,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2249,(R Z6899 u116 116),Z2249,Z2249⟩,Z3635⟩,⟨⟨(R Z704 u110 110),Z5390,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u63 Z1557 63),Z6192,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2563,Z7410,Z2563,Z2563⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4823 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z950 84),(R Z5719 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6490,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z308 7),Z4983,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5814 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6702 u116 116),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3355⟩,⟨⟨(R Z489 u76 76),(R Z5278 u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1339,Z6052,Z1339,Z1339⟩,⟨Z2306,Z7078,Z2306,Z2306⟩,Z3794⟩,⟨⟨(R u71 Z749 71),(R Z5413 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6300,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2623,Z7470,Z2623,Z2623⟩,Z4570⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4863 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5750,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1893,(R Z6526 u116 116),Z1893,Z1893⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z334,(R Z5022 u107 107),Z334,Z334⟩,⟨Z1196,(R Z5843 u117 117),Z1196,Z1196⟩,⟨(R u121 Z2117 121),(R Z6783 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422⟩,⟨⟨Z555,(R Z5308 u117 117),Z555,Z555⟩,⟨(R u91 Z1392 91),Z6102,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2429,(R Z7192 u28 28),Z2429,Z2429⟩,(R Z4030 u76 76)⟩,⟨⟨Z798,(R Z5557 u107 107),Z798,Z798⟩,⟨(R u1 Z1663 1),(R Z6344 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7589 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z4631⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4883 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5771,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 Z1953 104),Z6576,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5047 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1223,Z5956,Z1223,Z1223⟩,⟨(R Z2188 u110 110),Z6866,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3506⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5370,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),Z6146,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2489 104),(R Z7250 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4282⟩,⟨⟨(R u65 Z843 65),Z5606,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z6394 u116 116),Z1729,Z1729⟩,⟨Z2825,(R Z7763 u28 28),Z2825,Z2825⟩,Z4699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4782 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z906 84),Z5645,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1757,Z6450,Z1757,Z1757⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z270,Z4941,Z270,Z270⟩,⟨Z1125,(R (R Z5798 u107 107) u117 117),Z1125,Z1125⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6648 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z459,Z5263,Z459,Z459⟩,⟨(R u121 Z1280 121),Z6008,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,Z6913,Z2258,Z2258⟩,Z3645⟩,⟨⟨(R u7 Z714 7),Z5395,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1580 91),Z6202,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7421 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4832 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),Z5732,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6498,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z317 7),Z4989,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5820,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2071 104),Z6713,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3373⟩,⟨⟨Z493,(R Z5288 u117 117),Z493,Z493⟩,⟨(R u91 Z1372 91),Z6060,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R Z7097 u28 28),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,Z3823⟩,⟨⟨Z770,(R Z5517 u117 117),Z770,Z770⟩,⟨Z1638,(R Z6310 u28 28),Z1638,Z1638⟩,⟨Z2658,Z7475,Z2658,Z2658⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4868 u76 76) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R Z5756 u107 107),Z1025,Z1025⟩,⟨(R Z1919 u69 69),(R Z6536 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3018⟩,⟨⟨(R u7 Z339 7),(R Z5027 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R Z5848 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,(R Z6808 u28 28),Z2136,Z2136⟩,Z3428⟩,⟨⟨Z564,Z5338,Z564,Z564⟩,⟨(R u91 Z1424 91),Z6114,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7208,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,(R Z4043 u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5568 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1692 65),Z6356,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2738,(R Z7594 u28 28),Z2738,Z2738⟩,Z4655⟩⟩,⟨⟨⟨Z141,(R Z4889 u76 76),Z141,Z141⟩,⟨Z1079,Z5776,Z1079,Z1079⟩,⟨Z1960,Z6592,Z1960,Z1960⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u65 Z415 65),Z5054,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,Z5964,Z1228,Z1228⟩,⟨Z2198,Z6886,Z2198,Z2198⟩,Z3524⟩,⟨⟨Z663,Z5375,Z663,Z663⟩,⟨Z1495,Z6160,Z1495,Z1495⟩,⟨(R u57 Z2509 57),Z7271,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4295⟩,⟨⟨(R u65 Z854 65),(R Z5617 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u36 36),Z6404,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2833 63),(R Z7767 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4793 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5708 u107 107),Z917,Z917⟩,⟨(R Z1787 u36 36),Z6460,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R Z294 u69 69),(R Z4948 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1129,(R (R Z5803 u107 107) u117 117),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z6664,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3321⟩,⟨⟨Z473,Z5269,Z473,Z473⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6022 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2267 u36 36),(R (R Z6999 u28 28) u116 116),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3661⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5403,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u91 Z1585 91),Z6212,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2607 u116 116),(R Z7446 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4526⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4852 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),Z5738,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1859 100),Z6506,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z322 71),Z5010,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5826,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6744,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3384⟩,⟨⟨(R Z518 u27 27),Z5296,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1378 91),Z6074,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2342 u110 110),(R Z7130 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3866⟩,⟨⟨Z777,(R Z5547 u117 117),Z777,Z777⟩,⟨Z1646,Z6318,Z1646,Z1646⟩,⟨(R Z2663 u116 116),(R Z7488 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,Z5761,Z1044,Z1044⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6548 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z362 71),Z5034,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1209 84),Z5855,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6835,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3471⟩,⟨⟨(R u77 Z632 77),(R Z5348 u117 117),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u84 Z1431 84),Z6126,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2454,Z7223,Z2454,Z2454⟩,(R Z4106 u117 117)⟩,⟨⟨(R Z809 u76 76),Z5575,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1700 65),Z6366,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7650 u28 28) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4674⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4894 u76 76) u117 117),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5781,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1969,Z6600,Z1969,Z1969⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5204 u117 117),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u57 Z1244 57),Z5978,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2210 u171 171),Z6890,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3548⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5379,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1536 126),Z6168,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2525 57),Z7277,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4306⟩,⟨⟨Z882,(R Z5622 u107 107),Z882,Z882⟩,⟨(R u100 Z1740 100),(R Z6412 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2848,Z7841,Z2848,Z2848⟩,(R (R Z4742 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4797 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5713 u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u100 Z1792 100),Z6472,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z298 u69 69),Z4973,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1139 7),(R Z5808 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2058 104),Z6672,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3326⟩,⟨⟨Z485,(R Z5273 u117 117),Z485,Z485⟩,⟨Z1328,Z6032,Z1328,Z1328⟩,⟨(R u100 Z2282 100),Z7047,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3727⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z5408 u117 117),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1606,(R Z6228 u116 116),Z1606,Z1606⟩,⟨(R Z2612 u116 116),(R Z7452 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4859 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),Z5744,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1873,Z6518,Z1873,Z1873⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z330 71),(R Z5017 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5833 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z6754 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3390⟩,⟨⟨Z548,(R Z5303 u117 117),Z548,Z548⟩,⟨(R u91 Z1388 91),(R Z6094 u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u63 Z2407 63),(R Z7136 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,(R Z4010 u76 76)⟩,⟨⟨Z783,(R Z5552 u107 107),Z783,Z783⟩,⟨(R Z1656 u128 128),Z6334,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2668,(R Z7568 u28 28),Z2668,Z2668⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4877 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,Z5766,Z1060,Z1060⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z6564 u28 28) u116 116),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z366 71),Z5040,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),(R Z5864 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2183 u110 110),(R Z6845 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3500⟩,⟨⟨(R u77 Z641 77),Z5366,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1458,Z6136,Z1458,Z1458⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7234,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4246⟩,⟨⟨(R u1 Z817 1),(R Z5581 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,Z6378,Z1706,Z1706⟩,⟨(R u126 Z2815 126),(R Z7737 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4687⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4899 u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R Z5789 u107 107),Z1106,Z1106⟩,⟨(R u7 Z1992 7),Z6620,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5233,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5988,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2243,Z6894,Z2243,Z2243⟩,Z3611⟩,⟨⟨(R u77 Z684 77),(R Z5384 u107 107),(R u77 Z684 77),(R u77 Z684 77)⟩,⟨(R u126 Z1544 126),Z6182,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),Z7289,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4413⟩,⟨⟨(R u84 Z894 84),Z5630,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,Z6424,Z1746,Z1746⟩,(R Z2874 u117 117),(R Z4748 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4777 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),Z5641,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1754 100),(R Z6444 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2885⟩,⟨⟨Z267,Z4931,Z267,Z267⟩,⟨Z1118,(R Z5794 u107 107),Z1118,Z1118⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6642,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z454,(R Z5259 u107 107),Z454,Z454⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5998,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2252,Z6900,Z2252,Z2252⟩,Z3641⟩,⟨⟨Z705,Z5391,Z705,Z705⟩,⟨(R u63 Z1562 63),(R Z6194 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2564,(R Z7413 u28 28),Z2564,Z2564⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4824 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R Z5721 u107 107) u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u100 Z1846 100),Z6492,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z314 7),Z4985,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z5817,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6704 u116 116),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z3357⟩,⟨⟨(R Z490 u76 76),(R Z5280 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1340,Z6054,Z1340,Z1340⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7079,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3795⟩,⟨⟨(R u71 Z751 71),Z5415,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1634,Z6304,Z1634,Z1634⟩,⟨Z2632,Z7471,Z2632,Z2632⟩,Z4571⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4864 u76 76) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5753 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1897,(R Z6528 u116 116),Z1897,Z1897⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z335 7),(R Z5023 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,Z5844,Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z6789,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424⟩,⟨⟨Z557,Z5310,Z557,Z557⟩,⟨(R u91 Z1393 91),Z6104,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2431,Z7198,Z2431,Z2431⟩,(R Z4031 u76 76)⟩,⟨⟨Z799,(R Z5562 u117 117),Z799,Z799⟩,⟨(R u1 Z1666 1),Z6348,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7590 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4641⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4884 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5772,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z1954 104),Z6580,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z387,Z5049,Z387,Z387⟩,⟨(R u84 Z1225 84),Z5958,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2194,Z6868,Z2194,Z2194⟩,Z3517⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5371,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u77 Z1485 77),Z6148,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u104 Z2498 104),(R Z7253 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4286⟩,⟨⟨(R u65 Z845 65),Z5609,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1731,(R Z6396 u116 116),Z1731,Z1731⟩,⟨Z2826,(R (R Z7764 u28 28) u116 116),Z2826,Z2826⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4789 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5647 u117 117),Z909,Z909⟩,⟨Z1758,Z6452,Z1758,Z1758⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z290,Z4942,Z290,Z290⟩,⟨Z1126,(R Z5799 u107 107),Z1126,Z1126⟩,⟨(R u71 Z2016 71),Z6650,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3318⟩,⟨⟨Z461,(R Z5264 u117 117),Z461,Z461⟩,⟨Z1288,Z6014,Z1288,Z1288⟩,⟨Z2261,Z6937,Z2261,Z2261⟩,Z3647⟩,⟨⟨(R u7 Z722 7),Z5397,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,Z6206,Z1581,Z1581⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7422,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4834 u76 76) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R Z5734 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1853 100),Z6500,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z319 71),Z5006,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z5821,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2072 104),Z6731,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3375⟩,⟨⟨(R Z514 u27 27),Z5290,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1373 91),(R Z6062 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u77 Z2334 77),Z7112,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3824⟩,⟨⟨Z771,Z5519,Z771,Z771⟩,⟨Z1640,(R Z6312 u28 28),Z1640,Z1640⟩,⟨(R Z2660 u116 116),Z7483,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4869 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R (R Z5757 u107 107) u117 117),Z1027,Z1027⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6538 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z340 7),Z5029,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),Z5850,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2151,Z6811,Z2151,Z2151⟩,Z3430⟩,⟨⟨(R u77 Z628 77),Z5342,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6118,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R Z2451 u127 127),Z7211,(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4086 u107 107)⟩,⟨⟨(R Z806 u76 76),Z5570,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1694 65),Z6358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7595 u28 28) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4890 u76 76) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1082,Z5777,Z1082,Z1082⟩,⟨(R u104 Z1962 104),(R Z6594 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z5197,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1232,Z5970,Z1232,Z1232⟩,⟨Z2202,Z6887,Z2202,Z2202⟩,Z3545⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),Z5376,(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1530 126),(R Z6162 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2512 57),Z7272,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4298 u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5618 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1736 u36 36),Z6406,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2836 63),(R (R Z7768 u28 28) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4794 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z5710,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1788 u36 36),Z6462,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z295 u69 69),Z4949,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1132 7),(R Z5804 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z6666 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3322⟩,⟨⟨Z476,Z5270,Z476,Z476⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6026,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2268 u36 36),(R Z7000 u28 28),(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3663⟩,⟨⟨(R u71 Z736 71),(R Z5404 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u91 Z1590 91),Z6218,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2608 u116 116),(R Z7449 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4535⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4855 u76 76) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),(R Z5739 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6508,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z327 71),(R Z5012 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5828 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2076 104),Z6745,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3385⟩,⟨⟨(R Z519 u27 27),Z5298,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1384 91),Z6078,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,(R Z7133 u28 28),Z2401,Z2401⟩,Z3868⟩,⟨⟨Z779,Z5548,Z779,Z779⟩,⟨Z1649,Z6322,Z1649,Z1649⟩,⟨(R Z2664 u116 116),(R Z7491 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4873 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z5762,Z1046,Z1046⟩,⟨Z1924,(R Z6554 u28 28),Z1924,Z1924⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z363 71),Z5036,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R Z5858 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6840 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3472⟩,⟨⟨(R u77 Z635 77),Z5349,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u84 Z1435 84),(R Z6130 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2461,Z7224,Z2461,Z2461⟩,Z4114⟩,⟨⟨(R Z810 u76 76),(R Z5577 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1701 65),Z6368,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2809 126),(R Z7651 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4675⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4895 u76 76),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5783 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1975 u110 110),Z6608,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z427 65),Z5206,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),Z5980,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2212 u171 171),(R Z6891 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3550⟩,⟨⟨(R u77 Z679 77),Z5380,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R u126 Z1539 126),Z6174,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2535 121),Z7279,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4307⟩,⟨⟨(R Z885 u20 20),(R Z5623 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1741 100),Z6416,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2858,(R Z7851 u116 116),Z2858,Z2858⟩,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4817 u76 76) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5714,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u100 Z1794 100),Z6484,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z304 7),(R Z4975 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5809 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6690,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z3351⟩,⟨⟨Z486,Z5274,Z486,Z486⟩,⟨Z1336,Z6034,Z1336,Z1336⟩,⟨(R u100 Z2285 100),Z7049,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3729⟩,⟨⟨(R u77 (R u71 Z745 71) 77),Z5409,(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1614,Z6230,Z1614,Z1614⟩,⟨Z2613,Z7454,Z2613,Z2613⟩,Z4558⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4860 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),Z5745,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1874,Z6520,Z1874,Z1874⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z331 71),Z5018,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5835,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6758,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3412⟩,⟨⟨Z550,Z5304,Z550,Z550⟩,⟨(R u91 Z1389 91),(R Z6096 u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u63 Z2409 63),Z7155,(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z787,(R Z5553 u107 107),Z787,Z787⟩,⟨(R Z1657 u128 128),Z6338,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2671,(R Z7578 u28 28),Z2671,Z2671⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4879 u76 76) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u69 69),Z5768,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6566 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5042,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1220 84),Z5866,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2185 u110 110),(R (R Z6846 u28 28) u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3501⟩,⟨⟨(R u77 Z644 77),Z5367,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6138,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z7241,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4247⟩,⟨⟨(R u1 Z823 1),(R Z5582 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z6380,Z1712,Z1712⟩,⟨(R u126 Z2816 126),(R Z7751 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4694 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4901 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R Z5790 u107 107),Z1107,Z1107⟩,⟨(R u7 Z1993 7),(R Z6622 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3208 126)⟩,⟨⟨Z440,Z5236,Z440,Z440⟩,⟨(R u121 Z1268 121),(R Z5990 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,Z6895,Z2245,Z2245⟩,Z3613⟩,⟨⟨Z689,(R (R Z5386 u107 107) u117 117),Z689,Z689⟩,⟨(R u126 Z1545 126),Z6184,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),(R Z7401 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4414⟩,⟨⟨Z897,Z5632,Z897,Z897⟩,⟨(R u100 Z1749 100),Z6428,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2875 u117 117) u127 127),(R Z4749 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4780 u76 76) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),(R Z5643 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1755,Z6446,Z1755,Z1755⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z268,(R Z4933 u117 117),Z268,Z268⟩,⟨Z1123,(R Z5796 u107 107),Z1123,Z1123⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6644,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z456,Z5261,Z456,Z456⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6002,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2254,(R Z6907 u28 28),Z2254,Z2254⟩,Z3642⟩,⟨⟨(R u7 Z710 7),(R Z5393 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1563 63),(R Z6196 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2576,Z7419,Z2576,Z2576⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4829 u76 76) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z958 91),(R Z5723 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u100 Z1848 100),(R Z6494 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z315 7),Z4986,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5818,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6708,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3359⟩,⟨⟨Z491,(R (R Z5281 u107 107) u117 117),Z491,Z491⟩,⟨(R u91 Z1368 91),Z6056,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R Z7085 u28 28),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,Z3799⟩,⟨⟨Z758,(R Z5512 u107 107),Z758,Z758⟩,⟨Z1635,Z6306,Z1635,Z1635⟩,⟨Z2651,(R Z7472 u116 116),Z2651,Z2651⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4865 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5754 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1899,Z6530,Z1899,Z1899⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z5025 u107 107) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1198,Z5845,Z1198,Z1198⟩,⟨(R u121 Z2126 121),Z6790,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3425⟩,⟨⟨Z559,Z5334,Z559,Z559⟩,⟨(R u91 Z1421 91),Z6110,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7199,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,(R Z4038 u76 76)⟩,⟨⟨Z800,Z5564,Z800,Z800⟩,⟨(R u1 Z1672 1),Z6352,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7591 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z4642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4886 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5774,Z1076,Z1076⟩,⟨Z1956,Z6586,Z1956,Z1956⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u1 Z389 1),(R Z5051 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),Z5960,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2195,Z6878,Z2195,Z2195⟩,Z3519⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5373 u107 107),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u77 Z1487 77),Z6154,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7254 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z4290⟩,⟨⟨(R u65 Z847 65),(R Z5613 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1732,Z6398,Z1732,Z1732⟩,⟨(R u63 Z2827 63),(R Z7765 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4790 u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z910,(R Z5648 u117 117),Z910,Z910⟩,⟨Z1763,(R Z6454 u28 28),Z1763,Z1763⟩,(R u104 Z2914 104)⟩,⟨⟨Z291,Z4944,Z291,Z291⟩,⟨Z1127,(R Z5800 u107 107),Z1127,Z1127⟩,⟨(R u71 Z2018 71),Z6652,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3319⟩,⟨⟨Z462,Z5266,Z462,Z462⟩,⟨Z1296,Z6018,Z1296,Z1296⟩,⟨(R Z2264 u36 36),Z6943,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3649⟩,⟨⟨(R u7 Z723 7),(R Z5399 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1582,Z6208,Z1582,Z1582⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7425,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4463⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4835 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1001 84),Z5735,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6502,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),Z5007,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5824 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6733,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3376⟩,⟨⟨Z515,Z5292,Z515,Z515⟩,⟨(R u91 Z1375 91),(R Z6064 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u77 Z2336 77),Z7122,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3825⟩,⟨⟨Z772,Z5540,Z772,Z772⟩,⟨Z1643,Z6314,Z1643,Z1643⟩,⟨(R Z2661 u116 116),(R Z7484 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4870 u76 76) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z5758 u107 107),Z1032,Z1032⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6542 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z342 7),(R Z5032 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1206,(R Z5853 u117 117),Z1206,Z1206⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6814,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨(R u77 Z629 77),Z5344,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u91 Z1427 91),Z6120,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7217 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z4098⟩,⟨⟨(R Z807 u76 76),(R Z5573 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1695 65),Z6360,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7596 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4666⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4891 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1088,(R Z5779 u117 117),Z1088,Z1088⟩,⟨(R u104 Z1963 104),(R Z6596 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u65 Z421 65),Z5198,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5972,Z1235,Z1235⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,Z3546⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),Z5377,(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1533 126),(R Z6164 u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2518 57),Z7274,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4301⟩,⟨⟨Z859,(R Z5619 u107 107),Z859,Z859⟩,⟨(R Z1738 u36 36),Z6408,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2838,Z7827,Z2838,Z2838⟩,Z4723⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4795 u76 76) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),Z5711,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1789 u36 36),Z6464,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z296 u69 69),Z4950,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1135 7),(R Z5805 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z6668 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3323⟩,⟨⟨Z483,Z5271,Z483,Z483⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6028,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u100 Z2279 100),Z7038,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3670⟩,⟨⟨(R u71 Z739 71),Z5405,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u91 Z1591 91),Z6224,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2610 u116 116),(R Z7450 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4546⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4856 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),Z5740,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6510,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z328 71),Z5015,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z5830,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2080 104),Z6749,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3386⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5299 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1385 91),Z6086,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2402,(R Z7134 u28 28),Z2402,Z2402⟩,(R Z3986 u76 76)⟩,⟨⟨Z780,Z5549,Z780,Z780⟩,⟨(R Z1654 u128 128),Z6326,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2665,(R Z7527 u28 28),Z2665,Z2665⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4874 u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,(R Z5764 u117 117),Z1051,Z1051⟩,⟨Z1931,(R Z6560 u28 28),Z1931,Z1931⟩,(R u57 Z3032 57)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5037,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1215 84),Z5860,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2166,(R Z6841 u28 28),Z2166,Z2166⟩,Z3491⟩,⟨⟨(R u77 Z637 77),Z5350,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u84 Z1438 84),(R Z6132 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z7228 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4115⟩,⟨⟨Z811,Z5578,Z811,Z811⟩,⟨(R u65 Z1703 65),Z6370,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2812 126),(R Z7693 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4682⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4896 u76 76),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5784 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1977,Z6614,Z1977,Z1977⟩,(R u126 Z3199 126)⟩,⟨⟨(R u65 Z428 65),Z5222,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),Z5984,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2215 u171 171),Z6892,(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3559⟩,⟨⟨(R u77 Z680 77),(R Z5382 u107 107),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R u126 Z1541 126),Z6176,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z7280,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4386 u107 107)⟩,⟨⟨(R u84 Z891 84),(R Z5628 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,Z6418,Z1743,Z1743⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7852 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4819 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z947 84),Z5715,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1797 100),(R Z6486 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z305 7),Z4976,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R Z5811 u107 107) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6694 u116 116),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z3352⟩,⟨⟨(R Z487 u76 76),Z5275,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1337,Z6044,Z1337,Z1337⟩,⟨(R (R Z2291 u76 76) u107 107),Z7050,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3754⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z5410,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6232,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2619,Z7460,Z2619,Z2619⟩,Z4562⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4861 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5747 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1876,Z6522,Z1876,Z1876⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z332 71),Z5019,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1186,(R Z5839 u117 117),Z1186,Z1186⟩,⟨(R u57 Z2095 57),Z6760,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3413⟩,⟨⟨Z551,Z5305,Z551,Z551⟩,⟨(R u91 Z1390 91),Z6098,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u63 Z2413 63),Z7159,(R u63 Z2413 63),(R u63 Z2413 63)⟩,(R Z4022 u76 76)⟩,⟨⟨Z788,(R (R Z5555 u107 107) u117 117),Z788,Z788⟩,⟨(R Z1658 u128 128),Z6340,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2677,Z7587,Z2677,Z2677⟩,Z4621⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4880 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5769,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6568 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3071⟩,⟨⟨(R u71 Z368 71),(R Z5043 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1221 84),(R Z5869 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2186,(R Z6847 u28 28),Z2186,Z2186⟩,Z3503⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5368,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z6142,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2485 104),Z7244,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4270⟩,⟨⟨(R u1 Z828 1),Z5584,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1717,Z6386,Z1717,Z1717⟩,⟨(R u126 Z2818 126),(R (R Z7752 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4921,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z5791 u107 107),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z6630,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩,⟨⟨Z446,Z5239,Z446,Z446⟩,⟨(R u121 Z1270 121),(R Z5992 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2246,Z6897,Z2246,Z2246⟩,Z3632⟩,⟨⟨Z690,(R Z5387 u107 107),Z690,Z690⟩,⟨(R u126 Z1546 126),Z6188,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2556 u117 117),Z7402,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4415⟩,⟨⟨Z899,(R Z5634 u117 117),Z899,Z899⟩,⟨(R u100 Z1750 100),Z6434,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2876 u127 127),(R Z4773 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4781 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z905 84),Z5644,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1756,Z6448,Z1756,Z1756⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z269,Z4935,Z269,Z269⟩,⟨Z1124,(R Z5797 u107 107),Z1124,Z1124⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6646 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z457,Z5262,Z457,Z457⟩,⟨(R u121 Z1279 121),Z6006,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,Z6910,Z2255,Z2255⟩,Z3644⟩,⟨⟨(R u7 Z713 7),Z5394,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1574 u27 27),Z6200,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7420,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4451⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4831 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),Z5730,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6496 u28 28),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z316 7),(R Z4987 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5819 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2070 104),(R Z6710 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3372⟩,⟨⟨(R Z492 u76 76),(R Z5283 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1369 91),Z6058,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),Z7089,(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,Z3800⟩,⟨⟨Z761,Z5513,Z761,Z761⟩,⟨Z1637,Z6308,Z1637,Z1637⟩,⟨Z2656,Z7473,Z2656,Z2656⟩,Z4578⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4866 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5755 u107 107),Z1023,Z1023⟩,⟨Z1902,Z6532,Z1902,Z1902⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z337 7),(R Z5026 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1202,(R Z5847 u117 117),Z1202,Z1202⟩,⟨(R u121 Z2128 121),(R Z6796 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3427⟩,⟨⟨Z561,(R Z5336 u117 117),Z561,Z561⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6112,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R Z2449 u107 107),(R Z7205 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4042 u76 76)⟩,⟨⟨Z804,Z5566,Z804,Z804⟩,⟨(R u65 Z1689 65),Z6354,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,(R Z7593 u28 28),Z2735,Z2735⟩,Z4643⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4887 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5775 u117 117),Z1077,Z1077⟩,⟨Z1957,Z6590,Z1957,Z1957⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u1 Z395 1),(R Z5052 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1227 84),Z5962,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2196,Z6884,Z2196,Z2196⟩,Z3521⟩,⟨⟨Z652,Z5374,Z652,Z652⟩,⟨(R u77 Z1490 77),Z6158,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2507,(R (R Z7255 u28 28) u116 116),Z2507,Z2507⟩,Z4294⟩,⟨⟨(R u65 Z849 65),Z5615,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u36 36),Z6400,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2830 63),(R (R Z7766 u28 28) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4710 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4792 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z915,Z5650,Z915,Z915⟩,⟨Z1765,(R Z6456 u28 28),Z1765,Z1765⟩,(R u104 Z2920 104)⟩,⟨⟨Z293,Z4946,Z293,Z293⟩,⟨Z1128,(R Z5802 u107 107),Z1128,Z1128⟩,⟨(R u71 Z2019 71),Z6658,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3320⟩,⟨⟨Z472,(R Z5268 u107 107),Z472,Z472⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6020,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2266 u36 36),(R Z6961 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3651⟩,⟨⟨(R u7 Z725 7),Z5401,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1584 91),Z6210,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2596,Z7440,Z2596,Z2596⟩,Z4514⟩⟩,⟨⟨⟨Z35,(R Z4836 u76 76),Z35,Z35⟩,⟨(R u84 Z1002 84),Z5736,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6504,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),(R Z5008 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5825,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6738 u28 28),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3382⟩,⟨⟨(R Z517 u27 27),(R Z5294 u117 117),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1376 91),Z6068,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u77 Z2339 77),(R Z7128 u28 28),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3854⟩,⟨⟨Z774,Z5545,Z774,Z774⟩,⟨Z1644,Z6316,Z1644,Z1644⟩,⟨(R Z2662 u116 116),Z7487,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4871 u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,(R Z5759 u107 107),Z1038,Z1038⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6546 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z361 71),Z5033,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1207 u20 20),Z5854,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6817,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3470⟩,⟨⟨(R u77 Z631 77),Z5346,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6124,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7221,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4103⟩,⟨⟨Z808,Z5574,Z808,Z808⟩,⟨(R u65 Z1698 65),(R Z6362 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7629,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4667⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4892 u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5780,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1966 104),Z6598,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z422 65),Z5202,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5974,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2208,Z6889,Z2208,Z2208⟩,Z3547⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R Z5378 u117 117),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1535 126),Z6166,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2524 57),Z7275,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4303⟩,⟨⟨Z864,(R (R Z5621 u107 107) u117 117),Z864,Z864⟩,⟨(R u100 Z1739 100),(R Z6410 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u63 Z2839 63),Z7829,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4796 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z5712,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1791,Z6468,Z1791,Z1791⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z297 u69 69),Z4971,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1137 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6670,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,Z3325⟩,⟨⟨Z484,Z5272,Z484,Z484⟩,⟨Z1322,Z6030,Z1322,Z1322⟩,⟨Z2280,(R Z7043 u28 28),Z2280,Z2280⟩,Z3725⟩,⟨⟨(R u71 Z740 71),Z5406,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1603 u127 127),(R Z6226 u116 116),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2611,(R (R Z7451 u28 28) u116 116),Z2611,Z2611⟩,Z4547⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4857 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),Z5741,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,Z6512,Z1871,Z1871⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z329 71),Z5016,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5832 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6753,Z2083,Z2083⟩,Z3388⟩,⟨⟨Z547,Z5301,Z547,Z547⟩,⟨(R u91 Z1387 91),Z6092,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u63 Z2404 63),(R (R Z7135 u28 28) u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R Z3994 u76 76)⟩,⟨⟨Z782,(R Z5551 u107 107),Z782,Z782⟩,⟨(R Z1655 u128 128),Z6328,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2667,(R (R Z7529 u28 28) u116 116),Z2667,Z2667⟩,(R Z4613 u107 107)⟩⟩,⟨⟨⟨Z87,(R Z4876 u76 76),Z87,Z87⟩,⟨Z1054,Z5765,Z1054,Z1054⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z6562 u28 28) u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z365 71),(R Z5038 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1217,(R Z5863 u117 117),Z1217,Z1217⟩,⟨Z2177,(R Z6844 u28 28),Z2177,Z2177⟩,Z3498⟩,⟨⟨(R u77 Z638 77),Z5363,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1447,Z6134,Z1447,Z1447⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7231,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4245⟩,⟨⟨(R u1 Z814 1),Z5579,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z6374,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2813 126),(R Z7696 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4686⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4898 u76 76) u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1105,Z5786,Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6618,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5231 u117 117),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R Z1256 u27 27),Z5986,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2242,Z6893,Z2242,Z2242⟩,Z3609⟩,⟨⟨(R u77 Z683 77),(R Z5383 u107 107),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u126 Z1542 126),Z6178,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z7287,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4403⟩,⟨⟨(R u84 Z892 84),Z5629,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,Z6422,Z1744,Z1744⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4747 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4820 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5718 u107 107),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1817 u107 107),(R Z6488 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z306 7),Z4977,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2064 104),Z6698,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3353⟩,⟨⟨(R Z488 u76 76),(R Z5277 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1338,Z6046,Z1338,Z1338⟩,⟨Z2295,(R Z7072 u28 28),Z2295,Z2295⟩,Z3756⟩,⟨⟨(R u71 Z748 71),(R Z5412 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6298,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2620,Z7467,Z2620,Z2620⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4862 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5748 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1879,Z6524,Z1879,Z1879⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5021 u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1191,Z5841,Z1191,Z1191⟩,⟨(R u121 Z2115 121),Z6761,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3415⟩,⟨⟨Z553,(R Z5307 u117 117),Z553,Z553⟩,⟨(R u91 Z1391 91),Z6100,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2423,Z7167,Z2423,Z2423⟩,(R Z4026 u76 76)⟩,⟨⟨Z794,(R Z5556 u107 107),Z794,Z794⟩,⟨Z1659,(R Z6342 u116 116),Z1659,Z1659⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7588 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4622⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4881 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5770 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 Z1951 104),Z6570,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3079⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5045,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1222,Z5954,Z1222,Z1222⟩,⟨(R Z2187 u110 110),Z6862,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3505⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z5369 u117 117),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),Z6144,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2487,(R Z7249 u28 28),Z2487,Z2487⟩,(R Z4278 u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5604 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,Z6390,Z1720,Z1720⟩,⟨(R Z2821 u117 117),(R Z7753 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4698⟩⟩,⟨⟨⟨Z247,Z4926,Z247,Z247⟩,⟨Z1114,(R (R Z5792 u107 107) u117 117),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6632,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z3230 63)⟩,⟨⟨Z452,(R Z5243 u117 117),Z452,Z452⟩,⟨(R u121 Z1271 121),Z5994,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z6898,Z2248,Z2248⟩,Z3633⟩,⟨⟨Z695,(R Z5388 u107 107),Z695,Z695⟩,⟨Z1553,Z6190,Z1553,Z1553⟩,⟨Z2560,Z7408,Z2560,Z2560⟩,Z4430⟩,⟨⟨(R u84 Z901 84),Z5636,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1752 100),Z6440,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2877 u117 117) u127 127),(R Z4774 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30153 ok30153)
