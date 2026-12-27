import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562176553024) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 1035926877187407924) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 134702523777060) (lf 14161600707) (lf 14161600707)) (node (lf 15503777959) (lf 7969885235038023893014) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 126451354222603) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 981884781841825846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 7010438362724686807048) (lf 1679437) (lf 1679437)) (node (lf 136356019617974) (lf 972886377069330464) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14026940553) (lf 83570400493592) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 8412724209487914467392) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 8191246156226359771144) (lf 6107603027) (lf 6107603027)) (node (lf 3260711) (lf 999900283755282474) (lf 3260711) (lf 3260711))) (node (node (lf 972878684850667656) (lf 6863008545114027376684) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16711688377) (lf 136353669840980) (lf 16711688377) (lf 16711688377)) (node (lf 6510338139) (lf 8191210129628363997196) (lf 6510338139) (lf 6510338139)) (node (lf 136349643497496) (lf 7969930296323065118788) (lf 136349643497496) (lf 136349643497496)))) (node (node (node (lf 1138823) (lf 116557292929096) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 981883682330198068) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 1103512761730449446) (lf 125908377247941) (lf 125908377247941)) (node (lf 15235375275) (lf 8191120065332397817882) (lf 15235375275) (lf 15235375275))) (node (node (lf 95118293082253) (lf 8412490000317058220056) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 8412580091001303466042) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 101164196823048) (lf 130305886822541) (lf 130305886822541)) (node (lf 7382745150) (lf 7969786163542802956324) (lf 7382745150) (lf 7382745150))) (node (node (lf 12147957907) (lf 8486484142194890063896) (lf 12147957907) (lf 12147957907)) (node (lf 12550824099) (lf 1008922871206674504) (lf 12550824099) (lf 12550824099)) (node (lf 14295916741) (lf 7969669056758351577100) (lf 14295916741) (lf 14295916741)) (node (lf 3342661) (lf 7674737344151785357360) (lf 3342661) (lf 3342661))) (node (node (lf 6862900449933387776138) (lf 954857684640268332) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155389082) (lf 1117019166726733924) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332689952801) (lf 7010456384819777716246) (lf 53332689952801) (lf 53332689952801)) (lf 837764092583575563))) (node (node (node (lf 4630618117) (lf 112159246647372) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 8486340043499488362550) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 134705074077790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210991) (lf 8191291202118238208026) (lf 7584210991) (lf 7584210991))) (node (node (lf 647199) (lf 7084369463003828371480) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 8412697184591615311930) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 7231871349203642138632) (lf 7449862223) (lf 7449862223)) (node (lf 3326217) (lf 7969930278730879074340) (lf 3326217) (lf 3326217))) (node (node (lf 954848893111255172) (lf 1116991674103791644) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 105015777091763) (lf 136354877718600) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385241) (lf 828752500785184780) (lf 5973385241) (lf 5973385241)) (node (lf 3342673) (lf 972885284000301124) (lf 3342673) (lf 3342673))) (node (node (lf 2214846487) (lf 1117009267363840044) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405471) (lf 1103503963624030216) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 7231862349700968775702) (lf 6913040483) (lf 6913040483)) (lf 98960878764043))) (node (node (node (lf 581639) (lf 119854284357643) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 100063074910262) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852041) (lf 1103512764549021776) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007251) (lf 111063023042592) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581133446) (lf 1116994972370288664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 105560633049152) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 936849886690279432) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293463) (lf 7305793449980110340134) (lf 3293463) (lf 3293463))) (node (node (lf 819742003801809030) (lf 136349911416860) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416639157) (lf 1117019165116121164) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 7305703363693911605260) (lf 1794139) (lf 1794139)) (node (lf 83571943997464) (lf 1071975470918910040) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 18144022470681) (lf 8486322028001467220020) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197744825) (lf 1103478675795738646) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778552356) (lf 936849887629803542) (lf 6778552356) (lf 6778552356)) (lf 100063074762763)))) (node (node (node (node (lf 548869) (lf 981890277923356679) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 8043699249423435006004) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 1103492970386636836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040039) (lf 8191291199919214952470) (lf 2040039) (lf 2040039))) (node (node (lf 614411) (lf 702645109585575960) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 1008906379606097974) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 7969669054559328321544) (lf 44535388872717) (lf 44535388872717)) (node (lf 17249018073) (lf 972891874627551264) (lf 17249018073) (lf 17249018073))) (node (node (lf 1812127763) (lf 8265060162915189489688) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 8486529200181396406336) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 8781587002582412951560) (lf 14295916691) (lf 14295916691)) (node (lf 3195179) (lf 7969930282029413957674) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 8412535047308448284716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 1117015867520712794) (lf 1531963) (lf 1531963)) (node (lf 778271) (lf 7969885229540465754124) (lf 778271) (lf 778271)) (node (lf 864776894657298443) (lf 7969930297422576746566) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1204363) (lf 123151745351691) (lf 1204363) (lf 1204363)) (node (lf 10773348927598900822020) (lf 1008905280094470196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276964839618) (lf 1103486374122078256) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 129757540335786) (lf 882806692369694746) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 112710479093893) (lf 6715425574329711493144) (lf 112710479093893) (lf 112710479093893)) (node (lf 26391299260428) (lf 1008908577555415098) (lf 26391299260428) (lf 26391299260428)) (node (lf 1062962225558880396) (lf 972852292208558088) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303889002688) (lf 972878685588357156) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14295670931) (lf 1008889886931681304) (lf 14295670931) (lf 14295670931)) (node (lf 3557179428) (lf 1008926169741606984) (lf 3557179428) (lf 3557179428)) (node (lf 6376071239) (lf 7010456379322219577356) (lf 6376071239) (lf 6376071239)) (node (lf 3260743) (lf 8191327243009885143088) (lf 3260743) (lf 3260743))) (node (node (lf 8043618172539877081226) (lf 1035922479140896812) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 1103464381204840456) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332622835744) (lf 792716001010778134) (lf 53332622835744) (lf 53332622835744)) (lf 94567060275244))) (node (node (node (lf 11074084997) (lf 136353133191244) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 7822284278442500816950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457193447558) (lf 1103490773510832196) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407076245678) (lf 972867685371379744) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 8264961083723387158552) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 8412724206189379584058) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 6494019600652427411464) (lf 16040730831) (lf 16040730831)) (node (lf 3260685) (lf 828759099599880230) (lf 3260685) (lf 3260685))) (node (node (lf 954862087519273092) (lf 7822239228152575868956) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 105015642841255) (lf 8486457149184428113996) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332425) (lf 828753600296828940) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 936857586492899398) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 981879284283686956) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 1103473177566429196) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 7231871356900223533078) (lf 15369789635) (lf 15369789635)) (lf 98963563118603))) (node (node (node (lf 1630343) (lf 1026943867054456843) (lf 1630343) (lf 1630343)) (node (lf 1450151) (lf 8486421108292781178934) (lf 1450151) (lf 1450151)) (node (lf 12175202411205714526218) (lf 6051162634893771505672) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023603) (lf 130854232637472) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 8043645190834743672856) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 918839884616663104) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298487312) (lf 7231979435594699227144) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3277083) (lf 7969885243834116915238) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233367) (lf 8265123215508996046876) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288719513) (lf 8486484175180238897236) (lf 106115288719513) (lf 106115288719513)) (node (lf 51683154018330) (lf 882806691430170636) (lf 51683154018330) (lf 51683154018330)) (node (lf 954846692946640920) (lf 7969876249829001691198) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 35736342732825) (lf 8043618184630142189620) (lf 35736342732825) (lf 35736342732825)) (node (lf 140750441922744) (lf 1103496267982045206) (lf 140750441922744) (lf 140750441922744)) (node (lf 9003074083391570215076) (lf 7231979443291280621590) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 864793387331960843)))) (node (node (node (node (lf 548883) (lf 1026926274868150283) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 8043735278220454035508) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 1103512761596231716) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040960203) (lf 101165404782618) (lf 16040960203) (lf 16040960203))) (node (node (lf 1663115) (lf 1116978479695626264) (lf 1663115) (lf 1663115)) (node (lf 11745452195) (lf 1117018064128081974) (lf 11745452195) (lf 11745452195)) (node (lf 43985633050636) (lf 6125012661583527231496) (lf 43985633050636) (lf 43985633050636)) (node (lf 2105589) (lf 828753601907441700) (lf 2105589) (lf 2105589))) (node (node (lf 1466515) (lf 8043735262827291246616) (lf 1466515) (lf 1466515)) (node (lf 3959873587) (lf 136352327663680) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 6124994649384040972300) (lf 1744981) (lf 1744981)) (node (lf 3211569) (lf 891813893100847152) (lf 3211569) (lf 3211569))) (node (node (lf 102815008792731) (lf 837764093523214380) (lf 102815008792731) (lf 102815008792731)) (node (lf 34088820228122) (lf 1117019166055645274) (lf 34088820228122) (lf 34088820228122)) (node (lf 1008928926708908190) (lf 8781559983183671934988) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 981870490002604060) (lf 8781623065464292442182) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1597587) (lf 126452897726536) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 1117018063993864244) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 1103500667773452336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941677) (lf 972878684917268506) (lf 1941677) (lf 1941677))) (node (node (lf 7526974222789667537028) (lf 7822230218754297856024) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 136351924682810) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 828752500516749320) (lf 5436465223) (lf 5436465223)) (node (lf 3318163) (lf 7969849213937586257956) (lf 3318163) (lf 3318163))) (node (node (lf 12147957893) (lf 1117019161626460184) (lf 12147957893) (lf 12147957893)) (node (lf 12416622771) (lf 136354072313928) (lf 12416622771) (lf 12416622771)) (node (lf 6375923735) (lf 747674506507845644) (lf 6375923735) (lf 6375923735)) (node (lf 3195211) (lf 909831590682116158) (lf 3195211) (lf 3195211))) (node (node (lf 2147721242) (lf 8412634126500250615852) (lf 2147721242) (lf 2147721242)) (node (lf 4362592287) (lf 1103478674856214536) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 891795194289324054) (lf 141302345490641) (lf 141302345490641)) (lf 1008900880973791243))) (node (node (node (lf 13221601413) (lf 1035944469373550603) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 8486367065097252634678) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 1103512763743715396) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129789599792) (lf 936839987327189024) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1433739) (lf 1116992773347000344) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 8486529196882861523002) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 828759097586614280) (lf 14966972615) (lf 14966972615)) (node (lf 3211535) (lf 891813892429758502) (lf 3211535) (lf 3211535))) (node (node (lf 30238650343447) (lf 7084387479601361141788) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 981896876469731404) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762026649) (lf 7010528436916257636364) (lf 136903762026649) (lf 136903762026649)) (node (lf 123154362793995) (lf 936859785516154954) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 6375858207) (lf 1117018063456993324) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299262110) (lf 1103489670241091596) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007331) (lf 828759098526138390) (lf 15504007331) (lf 15504007331)) (lf 837769590141796363))) (node (node (node (lf 9739988966106397196292) (lf 136354475016203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450149) (lf 8265096208204882935862) (lf 1450149) (lf 1450149)) (node (lf 13893214411) (lf 7305541231908302716936) (lf 13893214411) (lf 13893214411)) (node (lf 1108019663920054450) (lf 936853181466918944) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957257) (lf 864774698855563288) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 8486457142587358347328) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123159329751244) (lf 8191210127429340741640) (lf 123159329751244) (lf 123159329751244)) (node (lf 3277089) (lf 828759099868315690) (lf 3277089) (lf 3277089))) (node (node (lf 12416393367) (lf 8412724189696705167388) (lf 12416393367) (lf 12416393367)) (node (lf 136901614297241) (lf 8486511196778003169364) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410684874907) (lf 972878683977744396) (lf 120410684874907) (lf 120410684874907)) (node (lf 1008889888743620632) (lf 8191246185913173721150) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 53330676293661) (lf 8486367063997741006900) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 134701985955872) (lf 4765294659) (lf 4765294659)) (node (lf 60480052543558) (lf 7969849206241004863510) (lf 60480052543558) (lf 60480052543558)) (lf 981886979388424203)))) (node (node (node (node (lf 1138821) (lf 136352327852096) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 954862084565925940) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115941660810297348) (lf 1103490771497566246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906463915) (lf 7010528444612839030810) (lf 15906463915) (lf 15906463915))) (node (node (lf 81000833945388945089052676) (lf 7527046284777389129752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 864793387868880954) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 7674539163777948139528) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449862207) (lf 7969759141945038684196) (lf 7449862207) (lf 7449862207))) (node (node (lf 14161207443) (lf 954846691403137048) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1026932871938015304) (lf 12148170899) (lf 12148170899)) (node (lf 5704925252) (lf 7231799293808627335180) (lf 5704925252) (lf 5704925252)) (node (lf 3244351) (lf 1071957878195994672) (lf 3244351) (lf 3244351))) (node (node (lf 120409073885339) (lf 8043645201829859950636) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 1117018066946654304) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610177917086) (lf 8781650055176219508748) (lf 122610177917086) (lf 122610177917086)) (lf 136349911932956))) (node (node (node (lf 872488965) (lf 16644104264) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 837769591081353270) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 134703463465030) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 7969849208440028119066) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 8486313005409049673752) (lf 253969) (lf 253969)) (node (lf 1062946280693907620) (lf 8043735281518988918842) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 7674584199774221926408) (lf 6375989323) (lf 6375989323)) (node (lf 3211529) (lf 7969876235535350530084) (lf 3211529) (lf 3211529))) (node (node (lf 14295474309) (lf 1116987276057215004) (lf 14295474309) (lf 14295474309)) (node (lf 1499191) (lf 136354475016264) (lf 1499191) (lf 1499191)) (node (lf 51682550005782) (lf 909804095509102604) (lf 51682550005782) (lf 51682550005782)) (node (lf 3178833) (lf 1071961177267748926) (lf 3178833) (lf 3178833))) (node (node (lf 10537361549) (lf 8265096202707324796972) (lf 10537361549) (lf 10537361549)) (node (lf 4228309039) (lf 1103490769484300296) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668568) (lf 1071939182068498454) (lf 140752589668568) (lf 140752589668568)) (lf 136350984929291))) (node (node (node (lf 1105927) (lf 1008926169741606923) (lf 1105927) (lf 1105927)) (node (lf 12282290339) (lf 954863182198407222) (lf 12282290339) (lf 12282290339)) (node (lf 48933166964745) (lf 1103503967784779846) (lf 48933166964745) (lf 48933166964745)) (node (lf 679987) (lf 972874282441244704) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 7822257240352062128152) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 918839882200711232) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 855785093397463048) (lf 62127843434569) (lf 62127843434569)) (node (lf 3326223) (lf 999900283486847014) (lf 3326223) (lf 3326223))) (node (node (lf 100615985504407) (lf 8043645193033766928412) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 1117015866581188684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454554264) (lf 8191120057635816423436) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 774702701744422923) (lf 972891881070067792) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 12819095703) (lf 819754093060210740) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 1103512759985618956) (lf 35738356162593) (lf 35738356162593)) (node (lf 55531981545509) (lf 855785094336987158) (lf 55531981545509) (lf 55531981545509)) (lf 981884780365135883))) (node (node (node (lf 9731907717) (lf 125351842578443) (lf 9731907717) (lf 9731907717)) (node (lf 1450121) (lf 1117009268034928694) (lf 1450121) (lf 1450121)) (node (lf 13893198019) (lf 675614713043927048) (lf 13893198019) (lf 13893198019)) (node (lf 2007221) (lf 891820483057057824) (lf 2007221) (lf 2007221))) (node (node (lf 9731940489) (lf 981868287690866712) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 8412697187890150195264) (lf 11879702701) (lf 11879702701)) (node (lf 123159329751184) (lf 7969876220142187741192) (lf 123159329751184) (lf 123159329751184)) (node (lf 3227941) (lf 891813892698193962) (lf 3227941) (lf 3227941))) (node (node (lf 12416393353) (lf 136349911744540) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 1026937270790029396) (lf 12416622745) (lf 12416622745)) (node (lf 120410617757850) (lf 7305766414088694906892) (lf 120410617757850) (lf 120410617757850)) (node (lf 1035911486507892760) (lf 8781650082664010203198) (lf 1035911486507892760) (lf 1035911486507892760))) (node (node (lf 87046201075363972919820312) (lf 954862082686779444) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 13624713411) (lf 134704133701664) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 7969876227838769135638) (lf 16577847527) (lf 16577847527)) (lf 102262098051083))))) (node (node (node (node (node (lf 90117) (lf 105557948629003) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 98963563282484) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1103486373316771876) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 8191246163922941165590) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 136354877718539) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 1117012566569861174) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 7231799291609604079624) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018103) (lf 999907975236206624) (lf 17249018103) (lf 17249018103))) (node (node (lf 14027202705) (lf 136349642981400) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 8486511185782886891584) (lf 12953460881) (lf 12953460881)) (node (lf 745555) (lf 7674755336560062316552) (lf 745555) (lf 745555)) (node (lf 3309863) (lf 1071957877793341482) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 7084369473998944649260) (lf 1269787) (lf 1269787)) (node (lf 136902151184537) (lf 8412724223781565628506) (lf 136902151184537) (lf 136902151184537)) (node (lf 794719) (lf 7969876222341210996748) (lf 794719) (lf 794719)) (node (lf 136349643530264) (lf 8191291225207982391364) (lf 136349643530264) (lf 136349643530264)))) (node (node (node (lf 1204359) (lf 116553870278667) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 1117012566435643444) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289221) (lf 134702523826218) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857723248842) (lf 828759098794573850) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 112710479126669) (lf 8486276976612030644248) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309604) (lf 8486367067296275890234) (lf 26391299309604) (lf 26391299309604)) (node (lf 1062963875027697860) (lf 855758700152094728) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17249018081) (lf 882806693040783396) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295441555) (lf 981868289167409176) (lf 14295441555) (lf 14295441555)) (node (lf 12550824083) (lf 1035944469373550664) (lf 12550824083) (lf 12550824083)) (node (lf 14564368581) (lf 8781325796003048243212) (lf 14564368581) (lf 14564368581)) (node (lf 3162439) (lf 7969885249331675054128) (lf 3162439) (lf 3162439))) (node (node (lf 8043492070650799079562) (lf 981879282807144492) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 102816283967642) (lf 136354743582820) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287299617) (lf 7453178242589612261398) (lf 53332287299617) (lf 53332287299617)) (lf 837764098019508268))) (node (node (node (lf 4630814725) (lf 112157702848523) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 837769593765707830) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486173379) (lf 134706147819630) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927759) (lf 8191327230915257237530) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723245044590002182) (lf 819738699897421848) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8486484160886587736122) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 7305658325498614562824) (lf 14027448523) (lf 14027448523)) (node (lf 3178765) (lf 8191291207615796346916) (lf 3178765) (lf 3178765))) (node (node (lf 954862087519273106) (lf 6863008536317934354460) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 101717107957911) (lf 16643915848) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288969) (lf 7010501415318493364236) (lf 6510288969) (lf 6510288969)) (node (lf 3318163) (lf 999906881764573252) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 8265123224305089069100) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 1103512759717183496) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806339) (lf 7305649325995941199894) (lf 6778806339) (lf 6778806339)) (lf 918833285130780683))) (node (node (node (lf 1122439) (lf 136354072313867) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 136351656247350) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 396360752573235268) (lf 1103503968992739416) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 2007219) (lf 114361557975072) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 864774696171208728) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 136352327336000) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 972878683709308936) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162395) (lf 7674728331454972461094) (lf 3162395) (lf 3162395))) (node (node (lf 819742003734659206) (lf 8412670146501176623132) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107974297) (lf 136353132970060) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909840411) (lf 7969786150348663422988) (lf 52232909840411) (lf 52232909840411)) (node (lf 83567715745803) (lf 1071978769453793374) (lf 83567715745803) (lf 83567715745803))) (node (node (lf 35736342749213) (lf 819754095744565300) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744817) (lf 134702523662358) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789637) (lf 972878684648833046) (lf 15369789637) (lf 15369789637)) (lf 136351656763446)))) (node (node (node (node (lf 548871) (lf 981890277923356683) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 8486421107193269551156) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1103496268921569316) (lf 1613893) (lf 1613893)) (node (lf 2040037) (lf 8191327228716233981974) (lf 2040037) (lf 2040037))) (node (node (lf 1155211) (lf 7822122132363240767512) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 1117015865104793654) (lf 11611234467) (lf 11611234467)) (node (lf 43985633099844) (lf 8191029983444245594120) (lf 43985633099844) (lf 43985633099844)) (node (lf 17249018041) (lf 999913472794427424) (lf 17249018041) (lf 17249018041))) (node (node (lf 3422740499) (lf 8412634115505134338072) (lf 3422740499) (lf 3422740499)) (node (lf 3959857203) (lf 1026926275673751616) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 8191327221019652587528) (lf 14698569923) (lf 14698569923)) (node (lf 3244331) (lf 8191327239711350259754) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897477251082) (lf 819749697698054188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 8486529214475047567450) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 8191246158425383026700) (lf 123710025195727) (lf 123710025195727)) (node (lf 85770967253020) (lf 8191291226307494019142) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 1335435) (lf 123154631229512) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 1117015864970575924) (lf 11611185315) (lf 11611185315)) (node (lf 954875284410613892) (lf 1103489672657010736) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130857051963562) (lf 891813891624452122) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 112711552835717) (lf 7084360455804573614104) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 1026922976333332538) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027648652) (lf 6125057697579801018376) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3187075) (lf 999900283352629284) (lf 3187075) (lf 3187075))) (node (node (lf 10537345157) (lf 1117015863091527704) (lf 10537345157) (lf 10537345157)) (node (lf 434226) (lf 1026940568519524424) (lf 434226) (lf 434226)) (node (lf 6376071191) (lf 7453178237092054122508) (lf 6376071191) (lf 6376071191)) (node (lf 3293511) (lf 8781623053369664536624) (lf 3293511) (lf 3293511))) (node (node (lf 1286173) (lf 94565516771372) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 134699301470216) (lf 4362592315) (lf 4362592315)) (node (lf 53332220182560) (lf 101165136347158) (lf 53332220182560) (lf 53332220182560)) (lf 94567328710700))) (node (node (node (lf 13221568645) (lf 981901273039798283) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 8043645207327418089526) (lf 1368103) (lf 1368103)) (node (lf 126457663250566) (lf 1103496271069052996) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856716849) (lf 101166210138144) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 8412535036313332006936) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8486511182484352008250) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 828755799051681800) (lf 13893198023) (lf 13893198023)) (node (lf 3293453) (lf 7305703377987562766374) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 8043600157037493141532) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 954875278705459276) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 7305658327697637818380) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 972886383511928902) (lf 3219847) (lf 3219847))) (node (node (lf 6375596059) (lf 1117012565898772524) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 1103478675124649996) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789603) (lf 7305658333195195957270) (lf 15369789603) (lf 15369789603)) (lf 136351521865735))) (node (node (node (lf 1122313) (lf 1035951066443415563) (lf 1122313) (lf 1122313)) (node (lf 1515687) (lf 918834387058524214) (lf 1515687) (lf 1515687)) (node (lf 12175256455500821782538) (lf 6272523563778688778248) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1859795) (lf 882809985133166624) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 8265006119719660945432) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446959) (lf 1117004870659440704) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298454544) (lf 7305766411889671651336) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178785) (lf 8191246172719034187814) (lf 3178785) (lf 3178785))) (node (node (lf 48929945346057) (lf 8486484144393913319452) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184567) (lf 981901274516242516) (lf 136902151184567) (lf 136902151184567)) (node (lf 50033282596890) (lf 891813890684928012) (lf 50033282596890) (lf 50033282596890)) (node (lf 981868287690473483) (lf 8191237178713918963774) (lf 981868287690473483) (lf 981868287690473483))) (node (node (lf 53328528777241) (lf 1116994974249336884) (lf 53328528777241) (lf 53328528777241)) (node (lf 140750441922736) (lf 1103503964563554326) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892455) (lf 7305766419586253045782) (lf 1892455) (lf 1892455)) (lf 102263641669690)))) (node (node (node (node (lf 548899) (lf 1035933474257109003) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 8265096207105371308084) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 1103478676869480486) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040960171) (lf 855768595756744730) (lf 16040960171) (lf 16040960171))) (node (node (lf 1155085) (lf 6715389545532692463640) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 1035927977370370102) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 828747002958528520) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105581) (lf 7305658340891777351716) (lf 2105581) (lf 2105581))) (node (node (lf 1728659) (lf 8265096191712208519192) (lf 1728659) (lf 1728659)) (node (lf 12282405043) (lf 954875276826345544) (lf 12282405043) (lf 12282405043)) (node (lf 48384216547396) (lf 6272568601973985820684) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244337) (lf 936849889374634032) (lf 3244337) (lf 3244337))) (node (node (lf 120407194837147) (lf 8486340038001930223660) (lf 120407194837147) (lf 120407194837147)) (node (lf 32438948806682) (lf 136354072494170) (lf 32438948806682) (lf 32438948806682)) (node (lf 123160269373598) (lf 7969930265536739541004) (lf 123160269373598) (lf 123160269373598)) (node (lf 1008892084880637963) (lf 8781587038866296668234) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1597603) (lf 126450682888203) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 1035926877858742324) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839556) (lf 1103503966308384816) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676941) (lf 999900282681540634) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 8043591147639215128600) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 7822338323837052616762) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 7010501413119470108680) (lf 6376005711) (lf 6376005711)) (node (lf 3326211) (lf 8191210142822503530532) (lf 3326211) (lf 3326211))) (node (node (lf 14295441541) (lf 136349643309080) (lf 14295441541) (lf 14295441541)) (node (lf 12148170917) (lf 1026943867054456904) (lf 12148170917) (lf 12148170917)) (node (lf 51682952757318) (lf 101164465258508) (lf 51682952757318) (lf 51682952757318)) (node (lf 3244363) (lf 936853188446388286) (lf 3244363) (lf 3244363))) (node (node (lf 17594132414476) (lf 8486421102795223040044) (lf 17594132414476) (lf 17594132414476)) (node (lf 34638576148527) (lf 134702523547656) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345441489) (lf 909809593067241494) (lf 141302345441489) (lf 141302345441489)) (lf 1035922479140667403))) (node (node (node (lf 1351813) (lf 116557293158484) (lf 1351813) (lf 1351813)) (node (lf 10847144912193109417990) (lf 864791191529979958) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 1103492972668338246) (lf 40136939708425) (lf 40136939708425)) (node (lf 7583957040) (lf 1071947978161569824) (lf 7583957040) (lf 7583957040))) (node (node (lf 1695883) (lf 7084387477402337886232) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 1117018064396517434) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 7231916385199915925512) (lf 16040714439) (lf 16040714439)) (node (lf 3244303) (lf 909828290939273254) (lf 3244303) (lf 3244303))) (node (node (lf 3691192343) (lf 8043618171436002656284) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 1117012568046256204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930329) (lf 7305676342096147333132) (lf 136904298930329) (lf 136904298930329)) (node (lf 126452897726475) (lf 972888582535184458) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 10671579287) (lf 1035922479812231212) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 1103490769752735756) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859779) (lf 7231916392896497319958) (lf 1859779) (lf 1859779)) (lf 864791188308672523))) (node (node (node (lf 79791760533807327459983364) (lf 1035953267681312868) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1515685) (lf 8412670160794827784246) (lf 1515685) (lf 1515685)) (node (lf 120410282221763) (lf 7453115184498247565320) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 972881979022753824) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 1116998270905221144) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 954868681635692608) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008921229322190992) (lf 7305793433487435923464) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326241) (lf 7305703380186586021930) (lf 3326241) (lf 3326241))) (node (node (lf 14563877015) (lf 1117015863359963164) (lf 14563877015) (lf 14563877015)) (node (lf 12953526453) (lf 1008922872280514644) (lf 12953526453) (lf 12953526453)) (node (lf 122060489244874) (lf 999900281742016524) (lf 122060489244874) (lf 122060489244874)) (node (lf 1026904286984699928) (lf 7969930293024530235454) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 53330676293657) (lf 864790092018352180) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 16443179040) (lf 5033730115) (lf 5033730115)) (node (lf 60480052543526) (lf 8191210135125922136086) (lf 60480052543526) (lf 60480052543526)) (lf 981886982677020730)))) (node (node (node (node (lf 1204357) (lf 136352327270411) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1117009267900710964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 1103496269055787046) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040878283) (lf 7453250302382673575962) (lf 16040878283) (lf 16040878283))) (node (node (lf 81000834017446539126980612) (lf 7822194189957278826520) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 7822284280641524072506) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 738665108095631368) (lf 130306155323589) (lf 130306155323589)) (node (lf 901214) (lf 828759099465662500) (lf 901214) (lf 901214))) (node (node (lf 12013756563) (lf 1117009266021662744) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 1035940071326974024) (lf 12550856883) (lf 12550856883)) (node (lf 5906276420) (lf 7305586270103599759372) (lf 5906276420) (lf 5906276420)) (node (lf 3277119) (lf 7453340386469849055280) (lf 3277119) (lf 3277119))) (node (node (lf 120407194820755) (lf 864785693971841068) (lf 120407194820755) (lf 120407194820755)) (node (lf 102816351084699) (lf 1035951067114553440) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 693636808134836246) (lf 1843297) (lf 1843297)) (lf 136349911056395))) (node (node (node (lf 2483101701) (lf 16643588107) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 7822257256844736544822) (lf 15369347237) (lf 15369347237)) (node (lf 6912811079) (lf 134703731900490) (lf 6912811079) (lf 6912811079)) (node (lf 7584211047) (lf 8191210137324945391642) (lf 7584211047) (lf 7584211047))) (node (node (lf 647185) (lf 810731503327019032) (lf 647185) (lf 647185)) (node (lf 1062946280693907596) (lf 8265096210403906191418) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 7969732104954111623176) (lf 7449731147) (lf 7449731147)) (node (lf 3227913) (lf 7674737337554715590692) (lf 3227913) (lf 3227913))) (node (node (lf 14295670941) (lf 810733699665920028) (lf 14295670941) (lf 14295670941)) (node (lf 34638307581975) (lf 1035953265466703944) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 936825693675978764) (lf 1777753) (lf 1777753)) (node (lf 3211601) (lf 891820490707484740) (lf 3211601) (lf 3211601))) (node (node (lf 10537353356) (lf 8412670155297269645356) (lf 10537353356) (lf 10537353356)) (node (lf 96111964126363120197550110) (lf 1103492968507588616) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140752589668560) (lf 6272631657866327261206) (lf 140752589668560) (lf 140752589668560)) (lf 136350985707564))) (node (node (node (lf 73735) (lf 1008926172627337306) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 1008906378532159542) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852101) (lf 1103500669518282826) (lf 48933703852101) (lf 48933703852101)) (node (lf 6577340466) (lf 104465953177632) (lf 6577340466) (lf 6577340466))) (node (node (lf 1433759) (lf 8412553050711841521688) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 954868679756546112) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192783) (lf 882806691161735176) (lf 62128917192783) (lf 62128917192783)) (node (lf 3162391) (lf 1071957877524906022) (lf 3162391) (lf 3162391))) (node (node (lf 6715326495144419672198) (lf 8412580074508629049372) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 8486529206778466173004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006204568) (lf 8781415867995595816972) (lf 136354006204568) (lf 136354006204568)) (node (lf 819738704393715736) (lf 999913478834339920) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 14966579351) (lf 7822239241346715402292) (lf 14966579351) (lf 14966579351)) (node (lf 4362584112) (lf 134700240994326) (lf 4362584112) (lf 4362584112)) (node (lf 6778798148) (lf 882806692101259286) (lf 6778798148) (lf 6778798148)) (lf 1008906381149601846))) (node (node (node (lf 10268778629) (lf 136354743484423) (lf 10268778629) (lf 10268778629)) (node (lf 1515657) (lf 8265123229802647207990) (lf 1515657) (lf 1515657)) (node (lf 14698537163) (lf 6051207670890045292552) (lf 14698537163) (lf 14698537163)) (node (lf 16712130791) (lf 936856480001851424) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 1008889885857742872) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 8486484164185122619456) (lf 12953460911) (lf 12953460911)) (node (lf 123159329734800) (lf 8191237149027105013768) (lf 123159329734800) (lf 123159329734800)) (node (lf 3162407) (lf 909828291207708714) (lf 3162407) (lf 3162407))) (node (node (lf 14563877001) (lf 810742495758942252) (lf 14563877001) (lf 14563877001)) (node (lf 16711622837) (lf 1117018066141347924) (lf 16711622837) (lf 16711622837)) (node (lf 999919527894007962) (lf 7453340366678639755276) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 83571944325144) (lf 7674737355146901635140) (lf 83571944325144) (lf 83571944325144))) (node (node (lf 87046201075363972919820304) (lf 981883680853655604) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 134705073340448) (lf 14161584323) (lf 14161584323)) (node (lf 16040911047) (lf 8191237156723686408214) (lf 16040911047) (lf 16040911047)) (lf 102263910432826))))) (node (node (node (node (node (lf 155653) (lf 918839886160166976) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 136351522029620) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 1103489671851704356) (lf 14161633475) (lf 14161633475)) (node (lf 16711999717) (lf 7674755344256643710998) (lf 16711999717) (lf 16711999717))) (node (node (lf 221195) (lf 16644104304) (lf 221195) (lf 221195)) (node (lf 10994520702000933650442) (lf 8412724203990356328502) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 7305586267904576503816) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130777) (lf 936859778536783904) (lf 16712130777) (lf 16712130777))) (node (node (lf 936845489248239752) (lf 7822338305145354944536) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 864788446912544912) (lf 1008911877164236864) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698586323) (lf 7969930263337716285448) (lf 14698586323) (lf 14698586323)) (node (lf 3326247) (lf 7453340383171314171946) (lf 3326247) (lf 3326247))) (node (node (lf 50031738724379) (lf 819749695013699628) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622809) (lf 8486511200076538052698) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 7453376395475658784780) (lf 778331) (lf 778331)) (node (lf 774704900767711243) (lf 8191327254005001420868) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1335431) (lf 119852807815179) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 8412724202890844700724) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 1103503965905731626) (lf 125907840311429) (lf 125907840311429)) (node (lf 130857723248810) (lf 8191147086930162090010) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 112711552868493) (lf 774702706307989528) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299309580) (lf 1116998273186922554) (lf 26391299309580) (lf 26391299309580)) (node (lf 936861435992506508) (lf 882780298318970888) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17249018049) (lf 891813892295540772) (lf 17249018049) (lf 17249018049))) (node (node (lf 12147990675) (lf 1117012564556595224) (lf 12147990675) (lf 12147990675)) (node (lf 6863008549520194945170) (lf 116555749425224) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098997070630109380) (lf 6272586616372495335436) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211591) (lf 8191246178216592326704) (lf 3211591) (lf 3211591))) (node (node (lf 8043618172539944263818) (lf 1008900880974020652) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 136354877800550) (lf 1564735) (lf 1564735)) (node (lf 53332622901328) (lf 7674539171474529533974) (lf 53332622901328) (lf 53332622901328)) (lf 864785690750451723))) (node (node (node (lf 9463472261) (lf 136353133158476) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 1116994974383554614) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263053914246) (lf 1103489673596534846) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040911055) (lf 8781650062872800903194) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187979) (lf 7822239225953552613400) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 981886980865081402) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 7674593206973476683784) (lf 14027448519) (lf 14027448519)) (node (lf 3195149) (lf 8191327236412815376420) (lf 3195149) (lf 3195149))) (node (node (lf 954862087250788484) (lf 7084369465202851627036) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 105015777091735) (lf 8043735291414593568844) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288921) (lf 7305649320498383061004) (lf 6510288921) (lf 6510288921)) (node (lf 3285391) (lf 1071964475802632260) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 8412697176895033917484) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 134699569905676) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504023779) (lf 7969732112650693017622) (lf 15504023779) (lf 15504023779)) (lf 1035926877187244043))) (node (node (node (lf 1237127) (lf 136354072715354) (lf 1237127) (lf 1237127)) (node (lf 1368229) (lf 7822338321638029361206) (lf 1368229) (lf 1368229)) (node (lf 1663051) (lf 1103512765085892696) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 118759604551712) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 7527136356769936703512) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 7822338327135587500096) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 999900281473581064) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195163) (lf 7969876236634862157862) (lf 3195163) (lf 3195163))) (node (node (lf 1253401) (lf 954848890426392604) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 8265123246295321624660) (lf 136901614297269) (lf 136901614297269)) (node (lf 51683154083914) (lf 8191147079233580695564) (lf 51683154083914) (lf 51683154083914)) (node (lf 83572212432920) (lf 7305793463174249873470) (lf 83572212432920) (lf 83572212432920))) (node (node (lf 35736342749209) (lf 1116992775226048564) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115624272048) (lf 1103486372377247766) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676933) (lf 999900282413105174) (lf 15906676933) (lf 15906676933)) (lf 136351656099851)))) (node (node (node (node (lf 548875) (lf 981890281211904064) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 918833287546896436) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150531) (lf 1103500666968145956) (lf 55530505150531) (lf 55530505150531)) (node (lf 16644882660) (lf 747682203089240090) (lf 16644882660) (lf 16644882660))) (node (node (lf 1269899) (lf 8043483061248158040088) (lf 1269899) (lf 1269899)) (node (lf 12550774955) (lf 8486529194683838267446) (lf 12550774955) (lf 12550774955)) (node (lf 43985633099788) (lf 693629111553441800) (lf 43985633099788) (lf 43985633099788)) (node (lf 16711884985) (lf 1071971067906097184) (lf 16711884985) (lf 16711884985))) (node (node (lf 1237139) (lf 918817894384107544) (lf 1237139) (lf 1237139)) (node (lf 3557187619) (lf 1117018064799170624) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 675616912067182604) (lf 14698569875) (lf 14698569875)) (node (lf 3309867) (lf 855785096081817648) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897410068490) (lf 1116992774689177644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820293674) (lf 1026940569324912730) (lf 34088820293674) (lf 34088820293674)) (node (lf 123710025195679) (lf 8781541968785162420236) (lf 123710025195679) (lf 123710025195679)) (node (lf 918820090991050763) (lf 8781587036667273412678) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1597579) (lf 125353386082376) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 8486529193584326639668) (lf 12148056227) (lf 12148056227)) (node (lf 1026932878448541828) (lf 1103490772168654896) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941733) (lf 909828290133966874) (lf 1941733) (lf 1941733))) (node (node (lf 112711552966797) (lf 810731500642664472) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 1035930175722291258) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 6272631650169745866760) (lf 1695823) (lf 1695823)) (node (lf 3195139) (lf 7231979450987862016036) (lf 3195139) (lf 3195139))) (node (node (lf 12147990681) (lf 1026904285441196056) (lf 12147990681) (lf 12147990681)) (node (lf 3557179428) (lf 1035947767908483144) (lf 3557179428) (lf 3557179428)) (node (lf 5973270551) (lf 8191048000041778364428) (lf 5973270551) (lf 5973270551)) (node (lf 3342663) (lf 882809992917844030) (lf 3342663) (lf 3342663))) (node (node (lf 18143888236557) (lf 136350985158700) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592311) (lf 1103472077786349576) (lf 4362592311) (lf 4362592311)) (node (lf 123710025179345) (lf 855766396733489174) (lf 123710025179345) (lf 123710025179345)) (lf 918828891043889196))) (node (node (node (lf 1155205) (lf 1008922873824018516) (lf 1155205) (lf 1155205)) (node (lf 10846928735012479320070) (lf 8265006136212335362102) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 1103500669115629636) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584202832) (lf 855775192826560544) (lf 7584202832) (lf 7584202832))) (node (node (lf 1695889) (lf 8486322012608304431128) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1008908578629353530) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 7231889363602151653384) (lf 14966972619) (lf 14966972619)) (node (lf 3326221) (lf 855785095410728998) (lf 3326221) (lf 3326221))) (node (node (lf 30238247673875) (lf 8486322014807327686684) (lf 30238247673875) (lf 30238247673875)) (node (lf 100617327796375) (lf 1117009269511323724) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 8191102043237306908684) (lf 136904298930389) (lf 136904298930389)) (node (lf 83571943604235) (lf 999907981276201030) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 4228112407) (lf 8486511174787770613804) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327662) (lf 134702523580428) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1892579) (lf 7969741119849947774998) (lf 1892579) (lf 1892579)) (lf 136351521865739))) (node (node (node (lf 40133852209157) (lf 123152819290123) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368201) (lf 1117004869988352054) (lf 1368201) (lf 1368201)) (node (lf 12175256455500754599946) (lf 6493884492663606050824) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 891817184522125344) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 8412580072309605793816) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 8265096213702441074752) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573325) (lf 7674701293364533772296) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211553) (lf 7969930279830390702118) (lf 3211553) (lf 3211553))) (node (node (lf 48930482233353) (lf 981870488190664732) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416639129) (lf 1117012568583127124) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 909828289194442764) (lf 122610245066907) (lf 122610245066907)) (node (lf 981868290979348504) (lf 7674737351848366751806) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 35736342732817) (lf 864790089333997620) (lf 35736342732817) (lf 35736342732817)) (node (lf 140750441873584) (lf 134701180551200) (lf 140750441873584) (lf 140750441873584)) (node (lf 61029808365607) (lf 7453340372176197894166) (lf 61029808365607) (lf 61029808365607)) (lf 102263910105146)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176880704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 8412670159695316156468) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 134702523793446) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906660555) (lf 828753601236353050) (lf 15906660555) (lf 15906660555))) (node (node (lf 42334217805837) (lf 6862963498122637312024) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550758563) (lf 1117019163639726134) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 7010456377123196321800) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007277) (lf 828755800930730020) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 8412670144302153367576) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 981896874993221704) (lf 12550840499) (lf 12550840499)) (node (lf 5906276434) (lf 6493929530858903093260) (lf 5906276434) (lf 5906276434)) (node (lf 3260721) (lf 972878686393663536) (lf 3260721) (lf 3260721))) (node (node (lf 102814874558611) (lf 1116994973712465964) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 8486529217773582450784) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708908190) (lf 8191291194421656813580) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1035913683047514123) (lf 8191327260602071187536) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 7158066364012550996100) (lf 126453166161992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 1117019163505508404) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1103512762401538096) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 7231979445490303877146) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 8264952076524132401176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 918836586081779770) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 7231862342004387381256) (lf 7449747535) (lf 7449747535)) (node (lf 3350935) (lf 7305793448880598712356) (lf 3350935) (lf 3350935))) (node (node (lf 14295670937) (lf 774704902646890524) (lf 14295670937) (lf 14295670937)) (node (lf 12416622757) (lf 1035951066443415624) (lf 12416622757) (lf 12416622757)) (node (lf 51682952757270) (lf 855760899175350284) (lf 51682952757270) (lf 51682952757270)) (node (lf 3260747) (lf 972881985465417790) (lf 3260747) (lf 3260747))) (node (node (lf 1946370060) (lf 1117004869317263404) (lf 1946370060) (lf 1946370060)) (node (lf 4228341815) (lf 1103486371437723656) (lf 4228341815) (lf 4228341815)) (node (lf 1153045214564909264) (lf 936831191234117654) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 94565516541963))) (node (node (node (lf 1613957) (lf 136353669611531) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 1116998272918487094) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 1103496271203270726) (lf 48933703852103) (lf 48933703852103)) (node (lf 811091) (lf 101166478606368) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 837753098406936600) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 1117019163908161594) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 7305703361494888349704) (lf 16040845519) (lf 16040845519)) (node (lf 3260687) (lf 936849888703545382) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 1116994972638724124) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 8412724216084984234060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354476007636) (lf 7453250294686092181516) (lf 136354476007636) (lf 136354476007636)) (node (lf 16644104203) (lf 999910180299456586) (lf 16644104203) (lf 16644104203))) (node (node (lf 12819095707) (lf 1117019162968637484) (lf 12819095707) (lf 12819095707)) (node (lf 860289795624386718) (lf 1103496267310956556) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1859747) (lf 7305703369191469744150) (lf 1859747) (lf 1859747)) (lf 864791193341919286))) (node (node (node (lf 9740205138888510980100) (lf 1035953265466703883) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351817) (lf 8486457137089800208438) (lf 1351817) (lf 1351817)) (node (lf 13758980291) (lf 7674476113383164837896) (lf 13758980291) (lf 13758980291)) (node (lf 2007269) (lf 999903577189629984) (lf 2007269) (lf 2007269))) (node (node (lf 5436088337) (lf 918817891968155672) (lf 5436088337) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 1117009268706017344) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 114912791199888) (lf 7453367386077380771848) (lf 114912791199888) (lf 114912791199888)) (node (lf 3178789) (lf 7969786166841337839658) (lf 3178789) (lf 3178789))) (node (node (lf 119307280507017) (lf 1117018062383251484) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288703129) (lf 1117015867118059604) (lf 106115288703129) (lf 106115288703129)) (node (lf 122060489244826) (lf 1071957875780075532) (lf 122060489244826) (lf 122060489244826)) (node (lf 1026904287253135384) (lf 8191291221909447508030) (lf 1026904287253135384) (lf 1026904287253135384))) (node (node (lf 87045020344130017658339344) (lf 1116998272784269364) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 134703328296992) (lf 5033746499) (lf 5033746499)) (node (lf 16040911075) (lf 7305793441184017317910) (lf 16040911075) (lf 16040911075)) (lf 1008908580441292858)))) (node (node (node (node (lf 1335429) (lf 112159246352456) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 8412697181293080428596) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 1103500667102363686) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040878251) (lf 7674611231267590848538) (lf 16040878251) (lf 16040878251))) (node (node (lf 81000834017453136398098442) (lf 8043555118842196099096) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 8043645209526441345082) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 747672307484590088) (lf 114912724033677) (lf 114912724033677)) (node (lf 901182) (lf 7010555471708161441828) (lf 901182) (lf 901182))) (node (node (lf 14161240211) (lf 8265123213309972791320) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 112157702848584) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 7453160222693544607756) (lf 119311307530437) (lf 119311307530437)) (node (lf 3350935) (lf 7969849220534656024624) (lf 3350935) (lf 3350935))) (node (node (lf 120409073901723) (lf 1116998272247398444) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155454634) (lf 136354475147360) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690018385) (lf 6125012669280108625942) (lf 53332690018385) (lf 53332690018385)) (lf 136349911965724))) (node (node (node (lf 4630585349) (lf 1026932871938015243) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 8264979114614571089974) (lf 12148056197) (lf 12148056197)) (node (lf 6912794691) (lf 134704134553680) (lf 6912794691) (lf 6912794691)) (node (lf 62129856897071) (lf 7674737332057157451802) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 253963) (lf 1116991673835356184) (lf 253963) (lf 253963)) (node (lf 1062944631225090188) (lf 8412670162993851039802) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 828753600028393480) (lf 6375989319) (lf 6375989319)) (node (lf 3260681) (lf 7969885242734605287460) (lf 3260681) (lf 3260681))) (node (node (lf 14295670917) (lf 8043591149838238384156) (lf 14295670917) (lf 14295670917)) (node (lf 34088551858214) (lf 125351842578504) (lf 34088551858214) (lf 34088551858214)) (node (lf 6510288981) (lf 972854491231813644) (lf 6510288981) (lf 6510288981)) (node (lf 3244369) (lf 909834889216999492) (lf 3244369) (lf 3244369))) (node (node (lf 1302559) (lf 8486457131592242069548) (lf 1302559) (lf 1302559)) (node (lf 106115691405495) (lf 1103496267042521096) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589619408) (lf 6493992586751244533782) (lf 140752589619408) (lf 140752589619408)) (lf 864790088797028363))) (node (node (node (lf 188423) (lf 1026940571136852058) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 1026920777310076982) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 1103512764146368586) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023669) (lf 107764488110112) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 8486340027006813945880) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 1026926274868215872) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 891813890416492552) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227927) (lf 7969849215037097885734) (lf 3227927) (lf 3227927))) (node (node (lf 711652314142883974) (lf 1116998271173656604) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9076653868811560468630) (lf 1026932872743518284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354476007576) (lf 828759097855049740) (lf 136354476007576) (lf 136354476007576)) (node (lf 837753097467133963) (lf 1071971072872398928) (lf 837753097467133963) (lf 837753097467133963))) (node (node (lf 14966841503) (lf 8043600170231632674868) (lf 14966841503) (lf 14966841503)) (node (lf 4362584096) (lf 1103472078725873686) (lf 4362584096) (lf 4362584096)) (node (lf 6778798116) (lf 891813891356016662) (lf 6778798116) (lf 6778798116)) (lf 1008906378532012043))) (node (node (node (lf 10268844169) (lf 136354743484427) (lf 10268844169) (lf 10268844169)) (node (lf 828759099600830600) (lf 8412697182392592056374) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698504387) (lf 6493929528659879837704) (lf 14698504387) (lf 14698504387)) (node (lf 16712130743) (lf 999906875724562464) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940557) (lf 1026904284635660312) (lf 14026940557) (lf 14026940557)) (node (lf 12953460909) (lf 981890279399964736) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 7674737322161552801800) (lf 1728595) (lf 1728595)) (node (lf 3211559) (lf 936849888971980842) (lf 3211559) (lf 3211559))) (node (node (lf 14564139161) (lf 8043591158634331406380) (lf 14564139161) (lf 14564139161)) (node (lf 136901614280857) (lf 1035944470044786772) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826911) (lf 7674701295563557027852) (lf 1826911) (lf 1826911)) (node (lf 83572212760600) (lf 7969885260326791331908) (lf 83572212760600) (lf 83572212760600))) (node (node (lf 87046201075363972919787536) (lf 1008905279020531764) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 1103473179177041956) (lf 15235326147) (lf 15235326147)) (node (lf 16040911015) (lf 7453376400973216923670) (lf 16040911015) (lf 16040911015)) (lf 136351924568075))))) (node (node (node (node (node (lf 286725) (lf 918839882200645643) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 7822338320538517733428) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 1103490771363348516) (lf 15235375299) (lf 15235375299)) (node (lf 1892581) (lf 7969930271034297679894) (lf 1892581) (lf 1892581))) (node (node (lf 352267) (lf 16643915787) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 8486511180285328752694) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 7674521149379438624776) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130745) (lf 1071967769371164704) (lf 16712130745) (lf 16712130745))) (node (node (lf 1204243) (lf 8043699234030272217112) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1117015865775882304) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 8191291192222633558024) (lf 14295916739) (lf 14295916739)) (node (lf 3162411) (lf 8191210146121038413866) (lf 3162411) (lf 3162411))) (node (node (lf 85231410240267290920763402) (lf 8043600165833586163756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9150449853405433594008) (lf 1008926170815397978) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 778319) (lf 7674737324360576057356) (lf 778319) (lf 778319)) (node (lf 837755296490422283) (lf 7674755370644922777670) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1597575) (lf 123154362794056) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 8486511179185817124916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 134702523875376) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857723052202) (lf 855785094605422618) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 95118293049477) (lf 1116987275788779544) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741830492172) (lf 918836583665827898) (lf 24741830492172) (lf 24741830492172)) (node (lf 1062963875027697804) (lf 891787497707929608) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17248821441) (lf 936849888569327652) (lf 17248821441) (lf 17248821441))) (node (node (lf 14295474323) (lf 8412724187497681911832) (lf 14295474323) (lf 14295474323)) (node (lf 1482805) (lf 136353669611592) (lf 1482805) (lf 1482805)) (node (lf 5973368903) (lf 828747003226963980) (lf 5973368903) (lf 5973368903)) (node (lf 3227975) (lf 7969930285327948841008) (lf 3227975) (lf 3227975))) (node (node (lf 8043618171440365453450) (lf 1026915279751938092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244535) (lf 1103458883646619656) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332622901280) (lf 747680004065984534) (lf 53332622901280) (lf 53332622901280)) (lf 94562832187399))) (node (node (node (lf 1122437) (lf 136353132675083) (lf 1122437) (lf 1122437)) (node (lf 125906229436549) (lf 864791188845625398) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 1103500668712976446) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 101166075904032) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187975) (lf 8043600154838469885976) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 1117012566838296634) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 7969741112153366380552) (lf 14966989007) (lf 14966989007)) (node (lf 3244301) (lf 828755801064947750) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519223940) (lf 819740898920677404) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 135802505339063) (lf 8265096220299510841420) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973286937) (lf 7969732107153134878732) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 909835988728627270) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 8486484153190006341676) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 1103472078054785036) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876195) (lf 828753600967917590) (lf 1876195) (lf 1876195)) (lf 1035926879670681652))) (node (node (node (lf 1368199) (lf 1026943869403299936) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 8043699250522946633782) (lf 11879637129) (lf 11879637129)) (node (lf 99739700883462732043010058) (lf 5534653800828964536328) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 122058139484192) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 7822284261949826400280) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 8412634137495366893632) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 1071957875511640072) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3244315) (lf 7674737338654227218470) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768329) (lf 1117009266290098204) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526455) (lf 8412697198885266473044) (lf 12953526455) (lf 12953526455)) (node (lf 51683154083866) (lf 855785093665898508) (lf 51683154083866) (lf 51683154083866)) (node (lf 918817895927611416) (lf 7674728344649111994430) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 53330676293663) (lf 837768491569725492) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231119024) (lf 1103490770423824406) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369543845) (lf 1071957876451164182) (lf 15369543845) (lf 15369543845)) (lf 136351656796214)))) (node (node (node (node (lf 286739) (lf 1008911876090232843) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 1117004869854134324) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 1103503965503078436) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040960227) (lf 765696601867157530) (lf 16040960227) (lf 16040960227))) (node (node (lf 1400971) (lf 8412417942723020161048) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 1026920778115612726) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336164282380) (lf 6051225685288554807304) (lf 42336164282380) (lf 42336164282380)) (node (lf 9445854497302812229816) (lf 999917870841004064) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269907) (lf 1117004867975086104) (lf 1269907) (lf 1269907)) (node (lf 3557187603) (lf 1117019164310814784) (lf 3557187603) (lf 3557187603)) (node (lf 981901281160872082) (lf 6051207673089068548108) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178801) (lf 882806693846089776) (lf 3178801) (lf 3178801))) (node (node (lf 87421711769747) (lf 7084387488397454164012) (lf 87421711769747) (lf 87421711769747)) (node (lf 34088820293658) (lf 1117018066544001114) (lf 34088820293658) (lf 34088820293658)) (node (lf 123160269373646) (lf 8191264172823892541452) (lf 123160269373646) (lf 123160269373646)) (node (lf 981870486713761803) (lf 8191327255104513048646) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1335443) (lf 125351037042699) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 1026919678603984948) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276495052932) (lf 1103496269726875696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941709) (lf 936849887898239002) (lf 1941709) (lf 1941709))) (node (node (lf 6346382602072256233604) (lf 7527082313574408159256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 102262098165818) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 6493992579054663139336) (lf 5436465227) (lf 5436465227)) (node (lf 3227907) (lf 7674701308757696561188) (lf 3227907) (lf 3227907))) (node (node (lf 14295474329) (lf 1117018062114816024) (lf 14295474329) (lf 14295474329)) (node (lf 434212) (lf 119854284357704) (lf 434212) (lf 434212)) (node (lf 6376022039) (lf 8781343810401557757964) (lf 6376022039) (lf 6376022039)) (node (lf 3162443) (lf 891817192172601406) (lf 3162443) (lf 3162443))) (node (node (lf 17594132414476) (lf 8043699245025388494892) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362592303) (lf 1103473177297993736) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 882787994900365334) (lf 141302345490649) (lf 141302345490649)) (lf 918828887084204043))) (node (node (node (lf 11074117765) (lf 1026937272333533268) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 8412580088802280210486) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 1103503967650562116) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584202800) (lf 891803990382395424) (lf 7584202800) (lf 7584202800))) (node (node (lf 1302667) (lf 819738702581776408) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 1117015865373229114) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 7674611221371986198536) (lf 16040714443) (lf 16040714443)) (node (lf 3162383) (lf 882806693175001126) (lf 3162383) (lf 3162383))) (node (node (lf 1677910035) (lf 1116992773615435804) (lf 1677910035) (lf 1677910035)) (node (lf 105015642742935) (lf 8265123241897275113548) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622493337) (lf 828755799320117260) (lf 123709622493337) (lf 123709622493337)) (node (lf 105562176487435) (lf 1071965575314260038) (lf 105562176487435) (lf 105562176487435))) (node (node (lf 6375596055) (lf 1117015864433705004) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327646) (lf 1103486371706159116) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504007363) (lf 6494019608349008805910) (lf 15504007363) (lf 15504007363)) (lf 136351522578484))) (node (node (node (lf 40133852274697) (lf 136354475335776) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879620745) (lf 8043735279319965663286) (lf 11879620745) (lf 11879620745)) (node (lf 120410416455883) (lf 828739306377019400) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 909831583300042784) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 8486367048604578218008) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446929) (lf 8412670166292385923136) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085556881) (lf 7969849198544423469064) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244321) (lf 8191327237512327004198) (lf 3244321) (lf 3244321))) (node (node (lf 10268893321) (lf 1117012564825030684) (lf 10268893321) (lf 10268893321)) (node (lf 16711622839) (lf 8412724220483030745172) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 936849886958714892) (lf 122610245001371) (lf 122610245001371)) (node (lf 1008889888475185176) (lf 7969885257028256448574) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 53328528777233) (lf 8043645206227906461748) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 134701314785312) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7674701301061115166742) (lf 61029808136231) (lf 61029808136231)) (lf 918836583665713163)))) (node (node (node (node (lf 1106053) (lf 105560632983563) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 8486457135990288580660) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 1103489671985922086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906660523) (lf 828755800259641370) (lf 15906660523) (lf 15906660523))) (node (node (lf 80999653353768227677749252) (lf 774702703623634968) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 136351656575030) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 7305604282303086018568) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181868268) (lf 7305676355290286866468) (lf 17181868268) (lf 17181868268))) (node (node (lf 12013723795) (lf 8486457120597125791768) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 1008918473160097864) (lf 12148170915) (lf 12148170915)) (node (lf 48384216547396) (lf 7010438364923710062604) (lf 48384216547396) (lf 48384216547396)) (node (lf 3309873) (lf 999900284157935664) (lf 3309873) (lf 3309873))) (node (node (lf 120407060603027) (lf 864785691287486508) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276699) (lf 1026943867859796064) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269275294) (lf 8191327223218675843084) (lf 123160269275294) (lf 123160269275294)) (lf 85769423388683))) (node (node (node (lf 1089541) (lf 9060614216) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 136351522357300) (lf 12148121765) (lf 12148121765)) (node (lf 5302198343) (lf 134703329247300) (lf 5302198343) (lf 5302198343)) (node (lf 15906480301) (lf 7674701303260138422298) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 8412526029114077249560) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 1117004870256787514) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 7305649318299359805448) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 7674728330355460833316) (lf 3178761) (lf 3178761))) (node (node (lf 12147990661) (lf 8043555121041219354652) (lf 12147990661) (lf 12147990661)) (node (lf 1098979476296319140) (lf 123152819290184) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48384015122454) (lf 891789696731185164) (lf 48384015122454) (lf 48384015122454)) (node (lf 3342667) (lf 999903583229689918) (lf 3342667) (lf 3342667))) (node (node (lf 2147721228) (lf 8043735273822407524396) (lf 2147721228) (lf 2147721228)) (node (lf 4228341791) (lf 1103489669972656136) (lf 4228341791) (lf 4228341791)) (node (lf 123709958062288) (lf 972859988789952534) (lf 123709958062288) (lf 123709958062288)) (lf 136350984929287))) (node (node (node (lf 13221798021) (lf 136353670062164) (lf 13221798021) (lf 13221798021)) (node (lf 11745419427) (lf 918834384642572342) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453641) (lf 1103500669249847366) (lf 44535120453641) (lf 44535120453641)) (node (lf 811059) (lf 999892582073188384) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 7527109335172172431384) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 136351925010490) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 7969786148149640167432) (lf 1712209) (lf 1712209)) (node (lf 3293455) (lf 972878685722574886) (lf 3293455) (lf 3293455))) (node (node (lf 100615582834835) (lf 864776895194464284) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 8486511192379956658252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866671256) (lf 7969759128750899150860) (lf 123159866671256) (lf 123159866671256)) (node (lf 702645114081869848) (lf 1071967774337515594) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 14966579355) (lf 136350985486380) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 1103500665357533196) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 7969786155846221561878) (lf 1876069) (lf 1876069)) (lf 100064618414134))) (node (node (node (lf 9740205143287027277830) (lf 1035953267949748324) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515697) (lf 954863184077553718) (lf 1515697) (lf 1515697)) (node (lf 14698520779) (lf 7969624018563054534664) (lf 14698520779) (lf 14698520779)) (node (lf 2007253) (lf 1071961172301299744) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 954846689523990552) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 8265123235300205346880) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229322190992) (lf 7674728314962298044424) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195173) (lf 882806693443436586) (lf 3195173) (lf 3195173))) (node (node (lf 119309428007063) (lf 1117019161894895644) (lf 119309428007063) (lf 119309428007063)) (node (lf 136902151184565) (lf 8486529211176512684116) (lf 136902151184565) (lf 136902151184565)) (node (lf 122060489179290) (lf 7231979437793722482700) (lf 122060489179290) (lf 122060489179290)) (node (lf 1035911486239457304) (lf 8191327250706466537534) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 87046200935750735069642768) (lf 918833285130944564) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 134703462531104) (lf 13356277955) (lf 13356277955)) (node (lf 15504007367) (lf 7674728322658879438870) (lf 15504007367) (lf 15504007367)) (lf 1035930175722176523)))) (node (node (node (node (lf 1597573) (lf 112155286896651) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 8486484157588052852788) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182403) (lf 1103503965637296166) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040681643) (lf 7969759136447480545306) (lf 16040681643) (lf 16040681643))) (node (node (lf 95117487743109) (lf 8264916047727113371672) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 8265006138411358617658) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 792708304429383688) (lf 130306155323533) (lf 130306155323533)) (node (lf 770110) (lf 7305703376888051138596) (lf 770110) (lf 770110))) (node (node (lf 10537345171) (lf 8412697165899917639704) (lf 10537345171) (lf 10537345171)) (node (lf 12282388627) (lf 136353132675144) (lf 12282388627) (lf 12282388627)) (node (lf 14564368595) (lf 7674521151578461880332) (lf 14564368595) (lf 14564368595)) (node (lf 3195205) (lf 7969876242132420296752) (lf 3195205) (lf 3195205))) (node (node (lf 120409073868947) (lf 918828887084433452) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454618) (lf 1035953266137808996) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690018337) (lf 828747003898052630) (lf 53332690018337) (lf 53332690018337)) (lf 819749693805658123))) (node (node (node (lf 2483134469) (lf 1035940071326973963) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 8412553067204515938358) (lf 15369412773) (lf 15369412773)) (node (lf 6912860231) (lf 134704671424600) (lf 6912860231) (lf 6912860231)) (node (lf 7584211023) (lf 7674755346455666966554) (lf 7584211023) (lf 7584211023))) (node (node (lf 385055) (lf 6863008534118911098904) (lf 385055) (lf 385055)) (node (lf 1062946280693858444) (lf 1117009268303364154) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 7010510420318724866056) (lf 7449731143) (lf 7449731143)) (node (lf 3293449) (lf 8191246171619522560036) (lf 3293449) (lf 3293449))) (node (node (lf 810733705035399300) (lf 810733702350274588) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 34088551858198) (lf 136354743484488) (lf 34088551858198) (lf 34088551858198)) (node (lf 5973385289) (lf 1071933684510359564) (lf 5973385289) (lf 5973385289)) (node (lf 3260753) (lf 936856486981271620) (lf 3260753) (lf 3260753))) (node (node (lf 2214846491) (lf 954857686519414828) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405487) (lf 1103500665089097736) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859683) (lf 828752501456273430) (lf 1859683) (lf 1859683)) (lf 98965106786356))) (node (node (node (lf 319495) (lf 1035947767908483083) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 1035927976699035702) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 1103500669920936016) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007267) (lf 108863999754272) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 837753101091291160) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 1035933474257174592) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 909828288926007304) (lf 62127843418185) (lf 62127843418185)) (node (lf 3277079) (lf 8191210143922015158310) (lf 3277079) (lf 3277079))) (node (node (lf 819738705199775878) (lf 954848888547246108) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288719541) (lf 1117018065604477004) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117015867454554264) (lf 7010555458514021908492) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 837753102903230488) (lf 999917876880851032) (lf 837753102903230488) (lf 837753102903230488))) (node (node (lf 999903581552459926) (lf 8412535051706494795828) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362469408) (lf 1103473178237517846) (lf 4362469408) (lf 4362469408)) (node (lf 55531914428452) (lf 909828289865531414) (lf 55531914428452) (lf 55531914428452)) (lf 100064618741814))) (node (node (node (lf 684626317392527492) (lf 136354743804004) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 8486484158687564480566) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 828744803935240200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577781943) (lf 936857579513495584) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456905) (lf 1035911484024619032) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 1117012567240949824) (lf 11879686289) (lf 11879686289)) (node (lf 696403) (lf 7969885227341442498568) (lf 696403) (lf 696403)) (node (lf 3227943) (lf 972878685991010346) (lf 3227943) (lf 3227943))) (node (node (lf 119309428007049) (lf 1116991675177533484) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526425) (lf 1117019165652992084) (lf 12953526425) (lf 12953526425)) (node (lf 6510338139) (lf 7969849200743446724620) (lf 6510338139) (lf 6510338139)) (node (lf 136349642588167) (lf 8191246189211708604484) (lf 136349642588167) (lf 136349642588167))) (node (node (lf 87046201075363972785569808) (lf 1026919677798449204) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13624729795) (lf 1103478676735262756) (lf 13624729795) (lf 13624729795)) (node (lf 16577781959) (lf 7674737329858134196246) (lf 16577781959) (lf 16577781959)) (lf 136351925231674))))))
set_option maxRecDepth 524288 in
private def p37176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7a359c74b0ded005635980148d5f1abc00a46ad8d5a0052848c0ed00b64242876c38b03920b341dd502180be408281ec10900ba40f27f3c08f1fcd091e0348246a1d704047d9447f812211fa05bc08b016d02ce04580b284c7019c1314297811e0a5a7d6c08f1f59056e032815a82c701940b140b1811602c2057c08b015d02d604580b482bb01940ae45e98cea17a2292c6770a490cde33c83368d1f19cc3474fa7811a3e9a0d1c08d0345068604681a0834f02340d3444980d21122225c069089541b60b8906c9f9b19e47e650e987fe3f1a7cfc0671f3d1c1e3838282a1cf18cc34b50e582e2436a871c16d03ed43860b290daa1bf17242045091a12201c286ec5d30069436e086815f80ca057a86cc6a90d2d05860328160a1af18dc15c50d58d4e3eaa841c1c90d9e420c0fa508d8c6e128a367c1c900be0cec84640c3818612cc2d086cf0e921bac39c81fd05da13a2226c0690899434e1508224a1a31a342ae50cf819a165a38cc63105751bfe37f87470e314336769833b1bbd1cde38e87368dc71d2437150cb810603a4150803f012d432604681d72181431e018801b085d43160258fb0849f017c127407f80c601fa061c0f70966030a36ac6d50185430e08184c501c1430608184c701c12546821809a9287250c1d68950a17f0bec07050bd8c96139a85dc7230d6d1ad602d80890d6a429a85cc36d06a942de84181fca08f411c061502185964082398c74b0e6142d61a783d4a16715f434f50b188ba13924abc3d912ad42be2638598a15b0cec37050ab8072026a853c4af00b60fd485350a980b6429e22b8440a14b030c36787490d6e01d27dec5a11f79428e35d873ca1431b3c061509fa046093a827c05b209d4276076807780b601da827c03b00e140c60b380ed058a1b823a1c05b207d1c0e2d084ea8dc3016c37087430e060934007800720611b8602d86bf0dc2413a823d04704a51c6e3a2871aa06b030c81a81fca1370b6483c5039802a030c81c86ac8e1b1d0c3865099821a425284bc0df09f1425603281db02b9424e10582baa0db0434836472d8e3a1cb2821d04301851b4636880c29f7b030c2758fbd0d9d424683281f4a11f1aec363508d82120552845c5030afe159a844c1d5210f0b641e84281810e0a02842c3ab07b5420e36e86eea1031d0438e86cca0ff1c343a186ca8d631ac43a046d78dae030a7e9c30b06551c1e3838fd305e141f61858392a0f7160c34f507983aa0f5283bc311076a0e3a83ac30b071d41ce2c289caa0e31324070506f89aa165236cc0f90db1406606480cf203141b603281d9068a056a835c30b06511c2614180c320721c22834c7490e0d419e3a386fea0cb1bbc35dc7470d75418e0b381f4a0c303741ea46c58e961b12387c70f05e54156043805f040e415414186fd20bf1d2c3845047a08e1bfa82ec4110bc1416e0df81ad01860264821c6cf0e921b0a37dc0e905420bca36cc08b008a02ba35ac72d0d63030c35a86d88d571bec38186ab0d621adc39590428da71b4c0615043a08601d282cc0c308821b4c393c7470e4d415e38187430e554156103824ea0a70384014815ca0a30424822504f80e200140aa504d812e0bc4825c6c50e961c42824c09109860382822d04501851b763a386dca08f1d1c36950458daa3f3c0aa47178d621c5a821c00908811b6e3a486daa083017401d80ed02ce40fe038901d8186407435b46e98e8a1ba2816d02d0df540f60e38154a0771d2437d46e58e961b92391c7490e4540e63a586d0a06f1bac0fb5035a03a1baa0d2c08d034940ce1ea82d907d91b7e36f87450e0140c60aa8071205f1b6c816c7490d6d40ae1d2869ca05309a41f650278d621c0a812c0f503e9408e38180c30d621b5a0d4c08d03514086103824c835304540d4501f85e21c3e061870f203b1d24367501b84e20fb280cc04d015d405e064901581960f52809c4d70945404604681a8879f13442cc43cd879e036c1e6500f81ba0f4210ac213042a19c2806c4e30b49402e18183eca01301f40c0500783d6169a802c0a30955400e0c281b0a0030b9c1ed4fff89fe14527fec43b0a653fee0ee83d11ff3037c2cb4ff78cfa19cc352836b0d1d3fd67e480349fe7140c2b34ff183e20f727c6c63b08763e327f7c153067d3fb6352867307021a3a7f5c0a303753fa62a281530a693f9e16f829689f718bc23b84a289e313c406684fa9fcb0eb419e4fe38a7e3f8627f85129fbf006c018842a9b07360c1508f1e9fbb083410583a29f6f0ffc7db4fdb8cf20dcc19b4fd9821a04fa7ebc2f31fab1bec7e9c7490e1d164606480cd0b213f4626881db0b21111603484449f9f1d1436f45f78bee17fc3384fcd862a0cda7e5c0d301b200d27e4c20d041e19c27e3c069099611127e2c4d501c13f0e089850e9f8304340a04fbf898e13e27dec7490e713eee090823100693ee616d86489f6f0244265847e9f6b16c434b4faf8d4e1a5a2c9c09107f23eba223c06907ee111a2c7c59301ba163a7d9c4c509f13ec6031810100fd3ebe24984c308fd091e2628444846b091c11a80349f5b084414b4fab8c6e1a5a7d4c0a90d2613bc02a84aa9f4f04740d14fa58a0e142401a4fa385da194a7d0c311074e0e327cfc21105ba098a7cec57f0a0615927cdcb070a862b8a7ccc2ed05453e5e26f84e316b1) (ReplayFast.packedGroup 6 0x482e1808637014a0aea904c2c3040a0a6c14142f78c960bda903c1d3022a058a43ac4cb10e9481633e83650d1d480e04a8490a4030e948ffc27f073947f615980fb016547ae1de91e186360e728e2c3b50d3d386e16c83d4910322041f6488389aa3ee2440d1650b7921ae27f853d0a29217e2e085dc90a3154c2dc481385fa0fb23d9c237066d1e5635286968293043c0d041438292006c0a14433810610cc3ca8085036910ce21987b310be021404488130ad221aa409c8830f66217c04280890a9a46bc42847f7810a02242b447b3910619cc3d986970d4a204c04280870fee220c33987b30d2e220435288130106021c8e28199110619cc3d986970d4621ac0428083010e386c1468d249fb70b7c1e947b39fb618c43d947c58a0a14923d9c7b30d2622044418083010e0a9c152822105ce0bb43e2881306ee0fb23fbc3910fed386e0dc80850112021c8f084770c5e15e42bb8e1b0cd6188c17091c789aa192243ac3ff089920ce2de85b907da45941f44433906610cc8f58875238e21448fdc4131fc5471e8e385249fb747ac43a475389fe1462219c8830ce610cc3a987b30c6e47dc21987530f6618dc44186730d2e21ac2198fdb10a2108443a87530f66102c41988830d4a204c44084e30c6e178410e81b30ca61e5417380ad057d3f6e21987530f6618dc205883323f63f6c43551fb910647e633991f78d461a5a3a9c833081610cc3a98fe310a13f6e2a4851a8ea701543a980810842106c43a91f50f8a04a401a83170106021c15282a7043a3f6c40982ed110147d60418087107f08841534433907e102c0448083091d10a6214801f086547ce24a84f0a3e3125c21951ef81fa02ca8f6c051092e0fe421551eb8c16220a8f4c66d0bd1479e32b85daa3cb0c541d1439187560e428f1c083010e470a8f0c83f236a22028efc309075a0cfa8eec4210bd1476e14683a2a3b3171c31151d7874a0e7a8eac4770ae5474e0cc8574a3a30c1c19545698b0215a28e3c085011213f428291c6a39f0b7c1e851cd8816176a8e5c5cb0b9200d28e4c5050ae5471e2b5885ea38b1ecc8e1c2ed0549470611f8336a37f0dfc1f651bd851a18928ddc6750d2d46e633b8696a36f0a341ce51b58112020c8d851b385fa0f9a8d8c4e1091906ce042808303e206ca8d7c5010ad541e616f839920f146b604484bb0e5d46ae02880b0a177110485d8074a353173431151a7807a114c22090bb00e5469602280b0a347074c08a81a0a34318dc254519f8ada3e9a8cec0cd0b9a448a8a9c09722a607da8cdc11b062a06820b8c17102b546661ec81c32121465e0e6833b02a945263169148a32b06840d2811d0ae5464e2698408a32307640ae518f807601d286ec5d521b946362638596a31715842cc518985b20c1236fc403080219c2367c33b0d9e1b7c12650cda19a3cc28c3c4c508994456086816f02b943b615991148e371c6c876518584f2337a8c1c5010ac946062bf81f6a05b080c827902d049945fe1898336a2fb12cc397517b80ca0764070517980721174244917780e645d68478098a2e718bc31451718b82177a8b7c0e5007201c2279c0df09e50a161c582cd0dc641a48b7800f050945be1c581c9030d45b61e8916b87a645a618d83a2a2cf0f04070516585b20774860516383ba3f128b0c1410292044419b515f8c9245762e68628a2b7168c2725159821a058a8abc15d22ab00c422251538d8a1bb28a8d0f9085d453e26a9122a29b13442264fc585ca3f128a5c4d1089545262e38628a28f01dc85184e4a28b07641ad514388c2168c03b9141a0ca07da89fc3f7227b1344222507f853e41fa89dc4c5225944e62448098a26f168c0fb5135898a13ca899c30b071944c606580c907a144be15a869687c30f8434b512d87ee1112895c033085944a6188838ea06f1cbc81b5127805e0922892c1ab028d448e1728648a24318a42e385d50491447e7e48248a23b1aec03a511b89a6111a879c0ef08c243ca88cc6790ce60e1a88bc3f10881445624f80b2a22718c415c511183b20582887c2e507a1443639c84e4a21718bc34b5109874a0f72883c5e7085d441635d8076a207001c880c6bb00e143fe07e849d016543f62f390fb87ee10ba83fc03f040a025c83f82828e0f021c14d82050e0d43e61fe83fb0ce143de0e5872ea1eb01c4817903ca1e7192c25a84e6a1e30b941e950ef86120ca2861c2c501d200fc150904ca1631044855c4df09150d6e086815c86a70d4c334835aa1530a6424080b2a143094c82bd0570881030e07b80c28e0f0b0c383504d810641324a8c08312a1427e02f909ea08f017c823505b81ce416a35ac4b70d691aae03086aaa08307048204fbb82623eea82ac0f121611c0e2598702a06301a4861474b838240c23a4c4b121511d1e04190aa8e8b0b2c82a407580b601d2038c05b00e101ce02d8072830f02140c3424d80be093204dc08301350a0e0438282831302140c4418d810a0632220c0610881025e041809688d30224234418b810a062a128c05f04a1095602f825484a7017c129415580ba0552233c08908cd11ae044846a8133020c04c409d810602723a0c4e109150a16043828488db022423646af8e8e1aba37cc7470df11cbe3a490a08e431d24397471d8e3a1d0238fc71d0e411bc63a286f08d5b1d2c35646f78e96)) (q (ReplayFast.packedGroup 6 0x4b2e0b38e78a17711dc3114dbf8ade1652669c637015a12aa65ac4e302a22212439c60d04ee09cc2f58cd3196a207610192c48fbf0fd4233476f8a02144a3a6c2210bc10546031874d25ba1a340a887df0ede115c227852319b51dbe2a8868d25a21dba3efc06900c6009c00b87df19ba4b3497547df80c6009c00b8457089e1f7a3f5d2eb19b9054696e81510ec2209c2a8881c82a34b74342868d00ce01940a892cf06b20c6c3f58fd30f7d05460a8816525ba1a3403292d30fae214e0a98daa909b004c00390ba82a3054496e874d109a15443b7484d8c162132427c3a520f5213630492dd0a76213441688732596213a426c84d106e213442992dd10cf14ec96a484d8e9a4b7429d8dbf104e213443392d588263f826dfc4e3103b21ac410476f8ede1d823efd2cd19b5054603292dd0d1a019c0a883530f170e9434f4151a5ba1a343a692e302a21e2c22b845d00d21f6e2918f3a8f174b74971868d0d4a1d3433988270fae054c305882d0d2e1e2c3ed881d09c220da3edc7bf00ca4b5431b8dbf04421ea23c5c13b104e01943c581eb1b5505460a887db0fad054696e868d0e9a054427187df0fb7054c96e868d00ca018c63f41518fb60194031815318fd05360a8814d20714bae22b845d1e754b9601380170bca10ba971d2dd02ca155a96fc6350d2d4b7696e874d25be4b9c03480631a16115c7c7477b82ce3a023b7c76f09c61dea96fd2df25ba01943b092e307020dbc96987d702a636da96fd2dd070a4b9296ed2ef00ca018c1c28180a59f19f41b292cea34f0fc48d3477780d2019c031845508c2330a3a6d2dd070a4b7c97592dd01b2031c034806700ca018c13b82730c1213e49778d051c0e3bb47c48ec11d123c9c0b392d3058a1d343bb8439208139266e28cbb02ce3922977d2ef0a8a151c41352ef8ede150c3b052ed8dee105a975c38125b9322e034806500c6342c645852d1a014b7697392dca5d318ec34d52e781b203542cb52e381b2035403292e325ca05ac2cb8de4a5cb036406a85971ebd4b8e06c80d500c6165c67252e199c605a463f52df81b203542cb868d25bb036406392d8a5b7059c73352d989f23d6a96bc3ad0d3d4b5600b80250c6618dc12452d3904e1d840f98800a5a301a403280631bba33740b38e5ea3d318d412191e9066d4b3e033806506260d62966c60b085d4b2e27f8ffca5930364963c0c709f14b16162909e8d571aac12752c38cd619bc10d52c186360e7a95fc1d3257b05d40ae52bb84064ae6169824ea23b139488e873ca56f011407c807ea56b3f2c22652b389a6113285ac2e321694ac624b870b87f211fa357c03f059e081414f86af0e160a0a957c2c901d21b4a956c56d2021101e2038670a557031c06283f900aa00d2954c56f1f6d09561658254a54f06e40a452a5884e014c2f452a38376043c80852a186ce0fa2829c06520a54a7e0c28566a53b19f494dc36f0d1d4a6620885daa52f06ec02680b2a52b11dc25452938b82176a8f3d1e706554a463498471094d4a3e34984ab0b661492946c5810ac94a2e31b80ad05754a261d683dca503014405b515d8122023c8ae484987ce1fee173864e8f4732f476784531da11e763d1879c8fdb022c047863504860af23d1c08b011e0bf411b82b68f3b1e743ff879d24be21243d187fb0fea034c06287ed09f2138c045808f1ade3bf414e829f1e2609c4753479da5021e74424d25f0d4e494c42b868f0a9a212242bc0d301a2024404786650cf649ba424c0290032154c0a047e786220e323ced2530fce497c3dd879d1092024404791490c5e18a42e6860c90930244045808f011a212404a914910ae4a24432485790fe212406880cf011600b400c926110ae10c41ea8415076a35da944c1851a4d4a1e1508d4ea507137c3265281a50615f49409285812202342bb52838fce497c06980d1019e0f542cb83b51e6d4a062c2858310b549fe1fa9038a4fb138c326527b89c2169293cc4f9094949de06980c50122022c3199254a4eb15142d347e78fce1a9492f80d1019e0f541f4526b8122023c8a4808b005a0064317926aa4e710542ed52718c7218aa937c6490c5549b631c869ca4bf0e0492f526b885e12a2934c30906553a76110906a9abf0a7c14d8d5e9a87350c14e8e9ca4c302440469260a4cf13fc2a08514a4cb054c2a08534a4bf022c046925f03761e72931c21d20d549862828578a4bf06ac014801906fe0dcc09f45f58bea19c292ec1851c4d496e26b864c8fab0ed41d587d4a4b308dc15e524ba496389a92bc6790d2d495627c84a69c7338e473981ad1afd494e0459251811a06ea927c029019e058a926c5010a291fce2c087f2a497359c0d68e5aa493085c10c8670a48f021c16186d69cd7165c06484f69c6b39ac0d68e34a48b022425c872ea4870b440e886d2a483080c112523f809a48ea91ec483091235ea91dc0fb055602ca91cc1d50732068291bcf4108ba3d6291ac4d3089548ce26284f4a463082c14b522f806248347d28140a45b012403f522b8c762d0a914c4130bc1489e2808566a44b0bb41ed52238c5618bc23f40158e6e0052910c039243f121404c521d8ac6119a90dc46108ba37e290cc0530289061e0e38109030d485e88086c6a42b023c16f80e0a42718bc312521182364042907c057006948362e7867f0ce1) (q (ReplayFast.packedGroup 6 0x16f2439c0271899206643780150ece16c42de8767002a019403488191c023a040b380ed1e9632d44398f7d007a01c403280691c023a040e0816701da019c77480d701aa1af437881fd07ae09dc791874b07b20ce41e98f6e90e7206426b840b08c51abe06c80c70d5d20663b3845f10de00542d8881900d23124422c0c701b24c0a40cc0c701b213d443780150ece16c401392fc902b03bc03480671d26352c01d82a1242e1d1a3aac03921e916c603487551032205442285b104ee3c92422c06904ee3c842308f229033115c22c88190b624bcc7ac48199ebe09dc794475581b2031c033806500b203bc3aa845708a6116440c88451ebe3e147ca8e0b04e613d47628e8f0902127401d81c10872365a422c6a701ae035403285b11d12381c3a5833906760f4c7b948199dde16c4776475580d2019c40a87551dd616c43bb48159e963d3423085b11e911d563aa82c5103203bc034881504e63af240ac16b08c220540e690ac902b1a8c35380d701aa01a442283d306da1e023aac2c5103203bc35186a701ae035403488150eaa3a040b58461205a0ce419d83d310891d5616287552081206603480651c02380c23085b11bfd205616280ef0d461a9c0608815110a21cc40c48858d4e035c06a8069110a3a040b590ad205a211419c83d2910b01a40328db090e70b1407786a701ae0354034806507b221141e983390e9640b40b68e00908b3db42d88f70902b1a8c26c88848ecf0054437806900ca018c3b387e3108a33fc3bb8cfd190a09cc65b82030b7a1a9c3518277194e33540b480f50f0221cc1ec874f09b22052439c06300d2035c06a8ceb06da0f4a422c7e300c6211468284b104e632ec2de806700c6331c10180651912035c06a80590d4e1a8c13b8ca919ae070407a82c50e9e33bc1e98339049a419c3aa86d28e9f0b140e0805906760f64126874f20452116031806508aa14b464347e380d2018c66e8ce308aa33823ccccdd18fe14b467147678ece4bea388c6b30e211da6150870e88730b1410182a112a2026c21c86c720ce093a3b3c86f002a322c3b387690c5e3ed23b4c06900c62efc5dc8451176d1d9e013849b10de00547da8c8a804f009c00b86770cea10ba357c49b09e900564378769002a16b42d980d9018e13d40318bc1221500563b480630f3200546838ce5089e05f43468cfb0a46156a00ac86f0ed21e6403185af002a113c357817d0a9e2ecc97c8cda8d5f018c01380170ece1abc7bf8cda8ecf019c0318027002e3dfc66046af80ca018c0a786af190632940e080f50d1a12c40318767199a021c31688728ecf018c316861910e6022467a46af8a464b920a7d2570046005c8dc8144802b21bc2d7876900c62ef434b862f0f321da40318ce1189e148c67b83f10d1a05f40328c8700ce33140638059002e1f8c2b0884502760cd40588cb918ea010c1018083002a340c2b78c990c2218640848d090d5e333a00ac08307e2016425b84870ece119c0a78014908b018c0118017027e21146fd856f0372340c2438c749bf7031c318929698b306649604c4f8d1a05f42ad47998f321da403180691a021f8e06c80d50b311e66031876900d201946428067198633740be8ca703821a343c0856101ae03540a781530fc6313c40c81e90f3209dc1398cd5196e0b141ec820319d609341e886fd07120664372818d192d313e031806906ce33723b4c86f196a01a40328c4f08ba114c3b4854f0a9a31646ff87731cfd316603480650b5a380c741877382ce1e023b4c45308ba102c06c80c700d201946fd85ad0b663d347018e8318b205f40b387690d2e104c27a86330ee537ee03480650046005c9698dff02fa05140a08e7f066a06ac076816703824b2c75d4c4f90de32d40348027002e313c2d685af1bf605f42a78e7b085e4b948dd4229804e005c21785d701da01a403380650046115c6ee8ed10382441c752803b0406413c35c86bd0d661bc411481f7064e44926fdc86f196a313c2d785ad00d2009c00b8dfb1efe39ee9758f3e9bf721bc65a8c4f0b5a16bc73d8dfb21ce03b403480650046005c0a281410cf20cd40d5869725ca3adc22b8df51d163ad275bc0ed00ca37dc75b8e8b83824b2a73dc069004e005c73d8e7d0a4610bc215817d1d7d39f673184571cbd39ee73c84571cf5313e0348027002e313c7458e7d1d863dfe291842f1d7e10aa761c17d1ccd3a2e2d98e8a9d7f18cc97b4c4f9bf601a40328023002e03b46278f7f1e9a380c291817d038205140a0833503564b2c75f4c4f9bf6115c76185b3189e153c873c54d0f01313e06c80c721ce313c981c697260318bc27a50e7804e005c217842b1f0719d48734ec381da019401180171f063d6c704852302fa070488381411d8606ac965d141209d37ee0348065004e005c6fd8523085e10ac33a86330d2e16cc2d78e8b02ce380c22b8e089d173a2c22b8e829bf701a40328dfb08ae4b2c6fa4dfb9bf637dc0b38e7a9bf716b46fd81671cf91dde03480671dd21ddc77352ff9d7a118475d52fd89361a5a97dc0d9018e13d297cd2e50d2d21be65a815110dd32d62cd8cb4a5ef008c00b92570289416e042905aa5eb0b4485652f384ee3c9a65accb525e3150c2d252ef83823832971c039207d4b766ed81671cb94b4e7a492cf88a63cfa883c027002e441a966c6590a65) (ReplayFast.packedGroup 6 0x1e02761c03b24813afe07591389d77040c9194eb789fe499275ac0eb22f11c0e07a8702994f12bc6534c8b83ae322a749c1d708713a2e0ec90b49cf7045495f4e7983ba43c2727c0fd21d91d1e07287469bfb0c541ce48238c5a476208ec1d702391f060eb919e85bb0b747d642a7904618b443c87c10c621ed41108083010e0a9c3da42558bde09526fdc1990aed370e0cc88558aea19bc1d1483d810a021c83e483b89aa20be17080e090471a4c3e0883d0c5a020c044848f236a37ec24684d709be20ec2de882f1046215241dc089010620f424684d7236a37ec349883b0b7920be20a80890106370c417483b907a0224041854d1b8620ea6fdc083010e18c431687b1107e21a26eac19919a9208e2a6882f082a208a41ec62d1baa18bc41e4dd5a3ea18c431787ae9ba70c6c1aa4dcb85ce0fb23e1c6931b811f063e087c29b93153434747c18112020c3e087c91b87137c2464dc18a4a199c34747c38c5e1f0a6dfd2230c4936de3378358909b0c541cf46ab81fa02d212ac84d0d55081e10382549a97014c0a34d19882a480a684cb7f082a2d8208ec11d2559340e03180f91f8933ee07c91a499eb011c086816f028133562828574999f075c0a44cb58ba200d2653c3f30906119a652c5fb2565325e08e85712021322e2668dbe868718bc2e984750c4505c6086834302e131c60ec83d298cf0a3415c48458d661bf2420c051015d20562a0854516e92016025807e8f5b0c2432d474f8bde4ae237cc6c70df2089a370c3f508d110e62b781a2850319dc339855483c70a043869246829f0bb41ef40d9882614fc7be40d7839a4bd206ac1c12121031e0f182f080df07040768ca480b34404377402789fe14ca00ac0d9002a031c27c806f004e01a4031805919ba336c2278ce080b31b840be90d1002b01bc00a806900c60164653806300ca14c463c405980de005402c806300d23374032875080b3053c03780270dc2005421c805901aa15f406b85b31089035e031806918e233cc2dd8cfd0d261a9c2448273095609dc4208805057e335417687ac81ab018c0348065190a15f406b80d5102a16ec67e86a7096603d41398277196e335410182c50e9e33ac66783d106720d841c4824d19f61bf40d586e50372061c64b48158b661a5c06c80c7093e13d202cc0150afa009c03788150d2616ec0a781c501b2031c27a849f00b1205600a86e1004e01bc21c86970b6614c4032806319061dce2278c868873008c00b86790cee05f40a240598a620364063806500c601646418c67089e01040738c8709ea09cc13b848118f610e463e414f80de009c370806900ce018c6618cc1089e33142d9806300ce2ebc422406f8dc20364063806900ce0194037877308ba053c7688dcb1dce30640be90d10b66393c0b3869709ea09cc13b8481093e2054765414f80de1b840348c8b196a33d42d9814f18721a5a67dc023002e051c2a7813e829f16cc0be814e99eb03649638cb58ee6117403786e1002a15f403480651e9237fc0be81cf0d1a09dc7908cb50ab9333619d874a996b0b14077806500d237fc06b80d51cfe16ec0b3874b0d4e42b419c83d31ed932960b3914100e1322e645877308ba009c06c80c700d24c049694c8b8dc21a340be801501b2031c98086930afa16ec2ae47818542026a3b9c06f004e1b840348e7900d23cec346817d00ca1dcc6fa406f804e0194229878125ba115c2298015004e019403785311bed01be3708cb50b6632943c0806f00da05942298027002a322c240806700ca01646e48daf038a053c24f8d1904e609dc6e084391ba532d63c0816508ae009c37090d100d24b249694781802a1b8401384530a6201946ed868d02fa1e02652c02708a6115c06c80c700ca322c27a8df6991714c400a4c4f8a4610aa013c0270dc2148c62747e38d6213a23ccc20304991dee31d85f08d5f18ec114c3ad0d39009e11486af004e1b8496487778b661a5a114c6e10a46005403282290eee14c46f04777802a08a4031806508ae1d462988c7e845300540348f491cbe1684031806919ba4b441148e5e8dc3005403280630f321b843a88777199a14a43bbc06900c601946528cfe8ea31f8c03480650ef61d44230852b1bfd1d4603487770afa01947c48f231c0212cc162827325fe16dc74085a10ea241023bdc06508b2115c2988e068dc31e6400a80d9018e019402c8cb519161b8422984590ef633d46eb8df901de09cc6e284f51b6e00ec240849d038a10e46904cf5802a14c4370477b80ce01942988dcc8dc30054034806700ca1b84774852b1b951b8600a8799196a322c06c80c700d2019402c86e11c02375422f80ef058a37d413984f51b8636c4249803b02da07146fe8071248a1ada370c0150f3201a4370852b1e451b8665a80690dc205ac3bd46e1858a32d40778015039e4b242be86e1215a0ce429580691ede16e4667c0d701aa1a9c1e94c8b996a01a46458014996b0054034806500c632d467f8ccd8a62322265cc6930b7132d600a806900ca018c2948ca58a5632123ccc01500d2019403182770f3201a4645c06519163d2c2958ddc9917019422c88198a62378a3f1c0690fc6206422c886f88ae3d6240ccf4b0ecf11847a445b198aa117462440158ece206443780150b612216103909e90e7088419745b188a6116443985b1108a)))) (q (q (ReplayFast.packedGroup 6 0x51ac97391070cea51ac14685c70c6218a431284cf060202b415e85e709f212aa883c28d0b8e18c43148625099e441c23f5167877e459a973c301033221541d092e722c551ae3188fae8603028418082baa8d32e042a089329bef51a42a08df6a8d3246c2a38b269bef14fc4814df5938215044534c839bee320c22b8df4a8cf08844c55465833215e2a31c5790b315186351929ca8bf0e5c94b545d819603241e9545b93aa088451a5459894602caa2bc4831f5951561fb8448a5431a9c1de92a0a8a70b641e95451a85a0cdaa1cc4152871513e84084e8a89b275c1108a369b07360c75c544ba5ae29e2a24c37707d1511e398873aa88b10eca21c5c10ef551060668598a87f18245b4543d875a4892a1dc60914fd50e62098b1ea86f10542098b14a86b13bc27680e0a55f16049575433a4d22a4265ac5cf19694abe2819311074a4abaa18d37f006950bea0f839ea85b08b411e8034a85711942b254298b022492a13d08109c9509639086c283c70b0c0f1470f81ee192c164870ea84748944534b1d882a104c58e5421882a104c58b541f874a4c42a0ec1832837140c2c28566a833152c3b753e183064f82a0bc3ad14f5449e0299126a82b213c1f454138a7a4cb2a08c57f24e9503e1328358a81b15142d2540b8b420f7aa04c3a52449501e1b8868ea80b159c32c8328a8070e041f454018c1226a29ffc57f0b494ff619486570bb94fee00e802f02894fe6019850ea7ef104c3b753f58dbe11329f9c1bb27e301340a253ef8a86151447b53eda3de06ea9f5c53f0a8223ea9f4d3bd0af1467e280919f0bd14f9e2d0848c89ef037427b501388ca404a9f2c183244d4e9e27093a6a7c7138426e8b249fd3140c2bf8fe8a7c33f6c06492969fb70e8c7ed839ea7bf0b5c1ce53dd8d260fb29edc4df1f454f660f983dea7af103c7f146ff803a00cc21543bb8dfe0eea9eaca8b0a92298a9e9ca051456152450d52558116024406280d324a94f4600a8760a793023401093b8a78f4f1c9e453cf80c606029e6d3b3073920569e4853d102a246a9e4d3c916e94f2e2c28f8ea79314fc59c53c78a7a150c59353c582ba0d4a9e1c5cb045e17a29e0c4e109c627da9dfd3810a494ef62668596a777150c2a288aca7730e7c1d0808f27654ede046808f074139d69db8f750b4639d29dbc59f0b3a39c29dace731ee616847bb53b386420c8c01a53b189524ebe07e84f8a0a301748284b2f89c2137459753ad8a86169a9d5c58325e14ea627192f0a74f13744d552afa55e159a9a4c67f26914e963028b84a74718ec32651ff863647fa9d0c5850d353e3626f8f8ca6f70bb49bd539f89c214f49c8539d874a4b029cdc2ed0ca14e66176864ea72f0bb49cac4e10ca54e4e110885ea00f160c80353918b0616929c7c2a1065d4e362328f9ca717160497453898c764d62989c50326254e1e2c292e8a70b013405753838442271a9c0c12f0ab94dfe33f85d10ce14d7618d935d021e0e8a9bec42309554dee0f883dea6f319b41ce53778a0a14949bac3f926e70154216537186da4d029b7c25b0ba2086a9b6c31b078e0e729b5c0f310394da61d683daa6cf19cc18d867d0ce14d961e9839ca6c710543b7534184c24d029b0c30707394d7e9268b8ea6bb0c6c1d1932703454d6e04a8d72a2d7068c8b583a0a6b3160c34d53578cfa0dac1aa5355874a40029a9c3ad20f5490e27f858324854d4618d934f8cfe0d629a6c5710ce14d2e5459345139d4d2613090b8a68f08841945171844245c29a2c22121dd101e2028406a6870c6c1de839ea68319fc6e9448f812a123a3ebc0150fad4cfe02780b0a67b0984301533b898616d299cc41520594cde07e80b0a66b087419453338a1a067c2ba5331843a1782816d02d0a314cbe29e8b98a65b13fc20a8512a657160c2d3532984760ae2883c3f9220d45ae0d1916aa64f0c6c1e4839ca64b0e8c991c39d03aa068a990cd291a5e1a64696531f8c06183298ec4c309f14c6e33d8602a633160c2818ffc924f07c40f48926a62f02447d2852507f24c560938034a62716142b253118b0a1a7a987c6890d2d439e873895aa61b03741e9530b86ce0d4a984c5250aa24c1e087813ea60b005441c4801802a2002981c2ad055609f2980d01103754bfe16f92fd83aa0f4297dc031003e051297cc3ab07194bde0179010a5eb135c32952f3832206ea972c18303754b4e2c291c4a5a3135c2dd52c98a761452963c18520f94afe1ab92b983a604540d152af83060e7a956c68d194143b617e90eca4cb0f241ab524793da0eb44ec524587060fa2921c5130a66113c2d252418b0a4b5a91bc057085d488e0f885a6a42f160434f51f5a46e338a8ecd159030146ee0ea81ba8f2b19cc3ca51a5833206ea8cfc40b0a3145e61d58ad2a2a70eac83d514385fa0afa8a0c425227309142f451258c761a72413c015104d447610e832ea20f08ec2f447bf802a1efa880c279057d43b611d82bea1cf07ac47650e383e206c2868c3ab20e942d617f82bea15b0e941f5504d8a2a40b632c832aa04715245024fc583e216aa7d6c0f122393dfe07391529e4b03c48a14d5f81d241326a1cd5f1a853c8604192ae9ddf104494942f781ee0bda775c05f24853b2e07690e29cd7131c73546cf85a21b3a35ac0f10d69340e0458d0298cf18c46334781807e) (ReplayFast.packedGroup 6 0x564ea5b835cab2351ec01a549d86aa0d640ec949d02b9563e2bc8ccf0ae5563614483a2a2570074895558b81de413aac4c04d016d561e21085249bf711dc6fd4d5789aa13348d4471183ae355a186c30d0655081607782c3040a00ec14d82f10e220892a6ec5a103f54d3602d80ef05861b52012c0330056009400e93cc808b0114a6e47e7809e47ba2e1c0550a4910361da87e6844f4d341d140138542004c00486fd0d8a1acc3c082270b8610342ed52e7821e4b9aac2c36122fd38ee0df81c5038638eaac1c9310a822dfaac0c2d104a55226333948895472a8c1da8a5084ab12fc12a557f81ca01d232cc4c5089514de19f86590a6d55f643f87bb04421f3a37cc03f05421be43c0557b807601ca38ac6f10e294b86970816d02ce378a63ecc7d02da059c6eb4c7d98fa05a466b5579805e04faabbc02d085955d601c8096aae704240c45249a4920a5aab8c4cd0ade1c2aab7c1d50732465202cc05903fd55b601c806eaad715840d15569853a0b0c1785567a4923f9aab2c6a707d540d616390349b43070c6d055638d2e126c08184f4aac31a9c8dc555f87ea12dc220555d807201caaadc0c901ba13d2aaac01b2aa955660eb81a0aaaf021c0428d24aaab00c421650b7838242dc0aa501f810e0b0c14d901eaaa717ac101824eaaa306b401f8098aa9f131c27a554d9da20cec797471f8e3e1b32aa5c63123f1552635185bca26f03d489b53b59cea4ed2a5bc115296d3f660238fd8aa8f011c0a2554582c2057c064801b00fd456e22a915aaa3718b4a8d5543a56e09f2aa0c4770af14cee2c5933b0ae5139e25784e6aa7f015c124553da8f60512a9dc121006954e6266847ea96319e4a5855378c5e1e52a9acfa50a4954ce2c386d4a26709fc8995531878a0f92424c63b10924492a97c2fd18cd54b623e8572877307441dc952690930e94424552b86d20f92a94c35f22fd549e07b84b3203d549602b8e989f2712e425984c11f25548e2b18e14aa430e7c331910aa17b03dc85e51778372068a852c05b21493b2e22f848722ed086614b82190c45167e2cf81c51d95547e08a8e92aa3b03f426184950162007c23f551b8b8e1892a8cced706763cd2a8bc311067d0ea61d483daaa2b17348de5513830641d2a88c31b06b11d560728754a79f01949e7550f86da0d4a96dcde525b6339282bc4bf0406415aa86c4650c45542e0c2908a904f03b40fa906500e5054641393050b060542a84c37f0301541e336866506b1541665e85ef19b9540e18883a70679540633b851f0ce153fe8de828d26f146f631891bca48b1a9492242f785920bda8d0c0ad234153f635385baa28318dc8a051dd8c664772681c1dd1a051e060748780a52b18bc94a48518d462142a7dc67d0d460dc4a76522f806648ba0a6c05d0299030e0e280c2a08b017482248338d4e20ca965c0ed2595415e2f790570e9d53e622e803d00e501260248ff4a71f4e3c1ef54f780aa3f7c0a054f58cee53ce2ad8c3ea9e3011c03f54ef8c721932a76c5530d1d53ae02a842aa9d3153c2dc54e78c4a0b7430154e59e2a3aa46b890c31dad538e04580910951538604680910af1537e25c85630fbd0d1e1a38670a793055c1ac516d811a023c06780d122da4f22a6ec0f90165536e74c8578a9b30eac4f345cb8b9608bc12c831d0435535e336866506ad53562e5822f29a7096410d54d1819e165aa67c5990b7122fe1d588bea99b07741e854cb8a0a142480851bba376473aa64c1bb021e4862a63c0550289531618f9010a77300d40ca93b8a5ef06ec09292f6a9630c4c90652f7811a00d2943c08d011e0e8a778cef1250e3a5277ad2f7052d3a867968f430d323d1274cc0912961358e2ca8c8b1aaf07741cf4d479a8e3bd46b1829f1d41351e6a3829b0542355a6a3cd47053a3a624c0c3ad075626021c7c3ab071d530e8c68576a983065c97354bf8b2e15daa5ec2d705b61892a5dc2d7052d13de06484f6a9733aa46b882a11e2952de0e9815c9d7f010475f54b583a604540ad54b383aa4042a58c3f9006952be06f8296a95b101423f519186b246441aa51078b8e441aa55c5850b062e22a54cef71996114c77c544181925102a53c3ab07b93ca67478f7707b23ca273ece7d1941529679a8f5f0d323d82a51c1930ae952866f18ce31e2a3b5c3a58e64846b049411a548f8cfe5244338547fa8fe523a51cc3ab1471527e1fb9496a93b0d6408cc1190ce1526e78a8ea905363bfaa4cc1250069525e18b83190069524618e9490a1ff014487f5495935a273c2a489c0a927076c0c05107a20e1892a48c31f00693c960b68f24a91f2a941da8a5496cb160c5b2548d87561a7a7fec5030b0a3ff2a45c0ad094d52263378354a7ab4f5453c54879e6a3c541ec8e6496cb16145b254858b06161448e53ef8a7a4fbaa41cb730a7e2cdaa40c6810ce12a6e54d83b5149151fe1d683ab14892ae62c28ab8a8fb19f4a3c547b8222044c3385479863e0d52a3bc37106a951d608781baa20f171c3188629099e08ec883547387564492a37c4df0ca551b626e946ea5cf14342ba51078572181c7dc48558b8e18c4146862525ce441c0cc885507420b940ee916ca20f51b48835471941a13745014b1589c62cbc58a546f881e15247c0546d8c620a34056823b05794b9e2e38631051a189431480910cea)) (q (ReplayFast.packedGroup 6 0x473428289a323f226940f59410a39b182c4d38135112e04ec49a837b1f9a264430489a90b825a944d2854d239a1492b52c1eb2526400c20589a30f8a06c429d81830b4e15f466a56a38b8249cab14c62d2c515a86357898cad3f102c949569d89c613844cf471f8082105c38f8098a4a359443359540a33b467434896a124a25a740dd81dd05ca51040cc83d506ce402a8cec2e503ba06ec26a919d2d3d2c7658e8b2508222d2a8ced6a124a206ecb4e84d5077a0474b2b86a7229e19fc8ce86710682402ab50d3050c12453ab4fc59903320f52b4ec2e503ba06ec26a83d103321662b4dc16702d231dab4cc1c103ed4946928916281ab059c06a53ff8a864ffab27c5c72ca218ccb149295009e0ab4b2754498d4a5122a4fc069293d5a5e25d960c9b9f015497d842e9b77024c6878dbb0542373ab4ac093053a3bc2b49c6df08895a4600e802f02815a3e4fb841513f15a3602a9150ad170cd490c568980a24542b43c375066d5a1655481f315315a0e261847ea0cb117c2cf90652c35487625c921cad0301340dd4c6d811231b2b3fc05b058a40fa992c28d2bb22154992567d8c621e52a18c313296250c299bc10f03452d460269336816301340584b2f8dbe112258acb15165e2d42958c629057a133c95854a38b1a528a85dc62f2175435632e90d4acf700cc14b82e1068559e62ea9650acef05ecaf656758c620a3415e526582b20c6c932567383d20f72b38c2372b0959be31b82beacdb00c400f813eacd7275c4e784e1136959a634983e6accf160c5c256658b062e1aa62c31b2989598e333866f06ad598635383e8acbf2a8c22e8cfeab7317342e3860ca6af1a94adc9356a5c318dc27a48858596221254fd2e1153d596618d9658acbb18d42f4565b8c72546ab2cd1d328ca1c449de565783ba165ab2ac631051a18a2b29c0350baa0a54b28c47722e5593e05780fd09f55936349964b894612a4b16c0fd015d522e31b948aa2ef043c8bb48d381e658b245fc8bf075a0ed4469564985b60c128bec0f522f9591e0288e98ac8b19242678628ac87022c05493b8ac8311c4b1fc62f235140be0aa902f209d58f601e845d20c558ee2fd9234ac7300ec03a86b72c6f41a490442f385320bcab1ac4f521aa13e2b19c49309e958c622b9062ac5f1adc3908468ac5b0b2436951178962113c88b562b84260d3413156298b8e17a2b13c5fb088e329430684030c5a17a2b10c1c32c4158961fb8ca4ac4718c415f562187b207f2838c10320e13ef60e28fbcac3f12d416a86d2ac3b12fc2f78440a0e30b6c838561b81da05b40395619803e01fab0bc71d09c9585606e844aac2703c4852561183b2058ab07c4af2c1b0fcc2344119822e04627dec4b31f79518e0ee861f28c5582e2f58648ac13018c07f80e0ac0f070c163872eac0b021c16686d29fab13247ea56038bf621d2907c6df048d45e687c920ea153003c126506381e201d2442c08711093f562d685969cab3f541294dbd85361d12274c0f7096a192c27490a905e50ac615890fe8beb17e42fa4dab825e0522551caa319f2115c7c04aa3889e114c6824aa18b423952527c33700a60502520d179161928fe51f8a4f076a2a8251fc3ad075628fa4c7caa3075a0eac52049819302260c1da898e953f3994650816b1b55293652683b5153d345607690629a1f343c14f829b1a29343e687829d1b79580696e8cda9a1334245d055ff809a051a8f8c0510cea19dc8f855fd8e6211a2afdc055028d139e24184e6a303071c37486f123020622367c2030d9d57e6078846109d6428c03955a180a25682afbc3a303aa0e7245fc8bf118157d62089202abe70874633531b8b9a4c6a51ec3ab075a28f2af8c595297e0382af7c11b034157b608094f094730eb451c55eb8aa6163aaf4c01d2bcf00cc21752f78c664bdaaf2c1e903614966045808f24b14bde21094e2a1db18d48764021a4c20084045802d00520064015814125ee0512a5fc0d3019e024404694beabc7022c0478693057949fe318915c8f3b32b43ce5169a2be189a657ce5b02ce3762636c4b724fd31ae047808d22d10636374818c98d331ac6578c69053631b2657c29d053e32ba937c0d301a20244047926ea9a306b40fb51e58a4610ba664c0d329a132b6047808d23c931ae6358cad05423322af0c875230e129a192c03300620c92aefc0310a1657762bc95590ae5576e15582d907460754070446f88de162c2b955d98b8e00c41468323237a45241d184cf033e11faaebc08f0122452289cc635084e44e2aeac28d18ce574e15e80fb0161574611b82b8861f0c3c19555cf8b1616eaae6c6750cbe1974339860d04d2180aae5c2e50c49423e26791228e8f423c3a355c3ab86286aae4c457180d571e2388622ab8b19d433982610c19570e20a8a0eab8303c40778c2e8413080c104832884a3080c12846578cae0ca2adfc199268556f624a80fd098613d2addc28d23d556e613483e6ab6f09e41f655b588be118462555b385a60b1461a55b1840656be162824eab5b09cc5d955ab893a46aaad4c6c50131569e131827ca9f303c4a7c55a58d2207742dc55a38cf219cc33b93d30cea5254110932fa65e2deaad0c6750cee43eaacfc8bd044224ba1ddc2d106760eec129559d8cfe0d72acdc3b50d39566631895978b9a1892acac3812365) (q (ReplayFast.packedGroup 6 0x3e1e1fb80cd08893dee29f8af49b0f361c7c384871ef534ae04180891a5541460429050ae431cc4b4b571f810e0214710571d9cce35cc0d68e32ae37033c65683d0a10312bc24284e52102026ab8cc3f120b15c5eb8b85310a563dbab8bcf710a5a3dda82cc061097e41626e8cdd907b23742202c091080a5aaab8ac671296314342858034880b1014a58571386ea0f92b88c4b50c9613aa85bc109216d5976b7093ee9a97352cafd85e8a5df595426791bc9c27171cb2e4da792662b5cb6e8b109b43160c5cb470787b21c1a6cecd9d037e071c6d34d9da5de36726cdc6310baa0a2c31241c98392071c0e081cd1c2507266cd81bf039236b26cdcda11b355c3e14687189077023c41d50f7810a43dab86c1d5072e57ba81fc0ef00b60b2425f903e96932c6c5a4841316b55c2e0728254ab23032406e84f89f1b018c0239590913322944518f8d11315c2689289d4ae0f174c23e862a8c2b19ac30a8578868f52441a3570584ea3382b81c08705861b4ab80c10309f15bfe59c8545120500267b08ea91eb23d2c0048ed6adfb1a4c2de56fb810e020c6a956f9a746135c2db857d25d15bde294852b1bd5210625388410945597611d965ca9a70a2c2ea94d2adeb01f413e56f388ee58fab78d6930c054c66ac3866b23b9412e2a193188df71e0482586faaaef0064abb56ef881658a2b76c4cf08fd5bae0c29076add300a409f56e784fe5662b72c0312dc7007c0a356e18c8e46a287ed66305c633ca4a2c05721f9250e4a28942adbf08ac11c80348e2b03cc178871503f925161d583b512893ce61d391289e1b3ccc786864b1e715b760f494a6adb7188433842cd85a20b34763434186820f32b6cc1f1294d5b5e08b96108a67140c29956d5a1d23294b6a82170cda18aa299c5850a655b56222806901a65b4e09181330069445e0df9116a48714fc92155df83e6529a804c37f2011419601e90649fab07747ea447388e6577aab4c0e92ad134560e08d14a69b021c9a6555181ce5542b68c0ef00ed42f625a90bc8fbf12dc3ef560f8906583ab63c65f2d8d5b3e0818224a9d31a9ca7456cd8d4e16e2b65c17b29e156ae08196489fb305bc7ec555d81ca5572abfc0392afd55d61b49530a2db00b48b655578106555a0d4c1d30351534607e95aaa45f00b4917404980c601226b1c4cd1ac51c3e25a870e9067153c419516d803245b29bfc31d26fd511e2c18b28a32f43a489d84a6905f188c31484d3105d3fd60298ff4a22f039ca6850a9827e050c02a87c48e5b12e424185a1194e511c82a417982f257b2382c5bd0d26128a274c6dd20ce42a48cb42f7853a55d2179c05d039a1b5a004c2f3001235c2179c2030e9e40ec35b803f2c62338c00981e784f23c52004c2030e9e1c1439685ef222e3d04833871305a6087412581e71ea6125c0048f1504fa03dc32582f30089079e101874f0e0a1cb42f791171e820144b6690670e261c7416984bf07ea429cb658ce31e2a03e407b82f709d2427c0f38e64ad9b080c3a787050e5a17bc0418089086635c47a986072b7a3d6488b8f412c6701441fc8497085900262f792bb20761adcb6580092c6258cab65c5ef25761c1439687492c6709e467155e7898658ca3b4c0e90ed142860ea92149b6f0f8c34b4cf785a64282679c6671b6d2a8e6798aa308b211542288cf699e7579c679845f08b633f2679cf7b08c233caaf3d5e71ef91fae3f58f48ad93153435185b4ad8f19943368b2ead4f1a94b5350138b4a404c2b247098e120e4a31ec2eb0c7a193a97ac2e725e9545e1d39516a80f1544a0356c589c64ffab61c1531c0d5b067df84c70192165ab5fc68d1cc55af61da907aad770dacb3056b9a2b253ec1ad48818d4e2204b3056b786ae4ae41cf56b586ce5982b59d0e921195ac60b291e4ad5f098498556ad87564c4296fc67525bd545e0a99516acbf18dc8dc5503aa061d147d055e7acbe3e22994c63505fa4ca2a6dc5ab1f3e0e72971c66f06360c740d094da9e07579c1244d759e0635d414e8f18995f32bc66c4de79cd2379c0b38ce68d5b020c02d80e525c5089626484f88027080c02f82a1007e020c37e80130d661ab41878224a14312fc2f790a0ad5704c4a9d42a9812a0aa2b54c4772b1e14340a080552d3b013494a53ef8c52188c9f5c2e10c914b26353925692274fbc9f58b210a8e244a8f2c5231b9d1c2604387089b7701548f24d0f9b76343c6895003864a1b7a1bed003130a0df4934897aa5370a5410d527580aa148c7ef8144a0070df480189971fee0dac35292750a9a50544d2527592f626847fb853b2099400e80192751342499c44b5275a006225c33e91cd134a1a8c2a6929aa39b07cc2c19274a00726aca7d89a50c124e244d449a38c7617ca4c8ce4b1b8e059c65e47ab84fa16ae171826286fb16ac1be89a10a8213fc3d5436586ca45fa3d5c51513410df64d587ab132e16ac4d0889706fa3f344c88935075641ec4d286a329f61a3c4c2867b0d5e26a249ac4ff25911eae2d589a109fe1a9496496a68b571eac3d4813d027604d449a8897239a1a4cb54899706ee5a9c7e683370a7615344c89497134a07ac4d590030b4e16ac4d1857d2d3a11cc8e456a9826a04ec49a889703d20decac2898521b6214ab53c37728215a960f49002a8230cdc334868ea39b04d444b813b126a) (ReplayFast.packedGroup 6 0xf241a957c586d20f14be1c15906a50aee99f82baaf83006c05957bf972a21ac5bb57bd83264a5abddc2190c4d5ee62a785bcaf6f1414ac757b586b60d62867c0c9219d5ece33b85050ce15ec633b8fa5291d5ebe1e383c901c148be00f922eaf3704f4bcd57adaf56149420d96d2af57141cb6957a98b2e075c2bc57a79bc2059c67057a58cd6173cbd1c5c3085a1492bb3c31b2ece0e7ab44c4a32d12129abd0c5990b755e7e0ee80e0af3b043c0d352bf86360ef495f9342af3704a401a5799877a0fa294fc5030b0a4a7abcbc67f04c20db49e48679026250c29e4c31f279141661fa9058af2b162c23d8572af2752dcace5791877a0d9c9a04fbb821a0d621b1c31306c63eec19b578f821e05029f1d3e316255e3623e9654af170dfc2af576f86fe5e22bb6c37f10715b9e0f49288a4c7498c8005599876a485aa23c47d0c4549462c29446a25342cc2dc448f815a06ea196c32d14c62ac49288b31076a1a7c2be848f225149469698ab0891f060c66a438d85fa550c8a1432d871a2cfc5a18a6315622814188959b0c7218ec196840d16825b9cbb7438d871a2c9c59f8b4314c62ac483b840d030609fcbb689612b3618e431d8b410b9a4944315959928722c7c232848f13595db6593976d025a37dabb6c3b520ee10340c1827f0d3e15f42ba866b265a594458f438d964e298c5588b3106220ed4280865b0b7e1a741c6863904fe1894317976caf13494c440c8812d992a66322864701c128e651c8a99148d5e1e01d806e953328e41da8a98af0b37c467781671ce55d7ebaf91a8af074d144d4485383d2214abc0c2f92eff0bfc070577d996a1832bbdd0dd0c553cf6bbd8f3d090a120c6b44f3d9e7a12246b6577b9ade3d442438f3ea5eb4bd46694e5998fa3962bbcd49106b15dde20d93beaeeb3f4c50252c384b64b0abb7d76f14095dce07f807eaee32b8c7d18b42ade319ac33796f0aedf08844d6543783aa5d5c2dd849f03752caea1b8b2aa17f0c0c85f573381f602d200ac0152e655c9e00a97269077005441d5715802a5c52a58c0152961101600a84049feb00547fa56df802a5b7ab69c0152da50d1e00a8346905f005441752e3802a4b8a850c01521415aae00a96aa910300544404cb5802a32d2a18c0152861590e00a9642a09300548245647802a591a8bcc01522f1549600a9524a0e3005483855db802a576aa47c015291d472e00a91caabe30054af850bf802a42faa9ac0152a694f3600a93ccaa770054a9d53b9802a4ee274cc0151d3108d600a8234a2cf00548b35315802a4c52a4bc015292d50d600a9434a9230054a48542d802a50b29d9c01527654c5e00a9316a45f00549175215802a4852419c0151065458e00a9162a2cb00548b250c9802a4322860c01521813eee00a8fba81c300540704035802a00d27d2c0151f495db6b298518aed7088442f860911fd5da620a88f4aecf52dc1ab5765862a0de43d954e796862c7cb2994e716715d8e5a18ae32ec348944d6575fa1d2180abaec12d0aad5d6e9c989ecaeb3182459a5195a32a15dababd55b0b75539e2708f80a0271734a73476f8ede102c809575584fe1892ba9c6791f555d4631b80ad05794f8e9f18b20a7f300bc9fc46138c261a5aba7c6730c19067e20d8423033d4de614693792ca95d3631083a2a50302dc940804f2c515d2ea5e974981f60c12ba3c3791f995d16ba283992a815d1631784772ca2189c2e6914eaadf47546fd866b2add5d0e26a8596ae8300540cc91d3026e5ccaab7c4772ca255bc2bb5653964e50e459f552d802a52c4a968034833f00542169541033e594ab9fd0dd0ce15cf604a81e9036d596e1918315027d437600a90dca9330484a28c01528a14f4620a8adaa60b0054116942d0ba65c52817c62d0c192086050970e8ec309fcb2d41518c621a5a08cc0151b86474c14494b080cf106c292406581de40ba031c3990349008e00a81372931005e08c815c802b00540339305002e01940a896a70a9a14ec7ff8820802f4c140338381002e0544982802300c64f4200bc01502a24c142a68023002e1d82771c4531dc50196033930507020192b9dc3a52165019603393050d4a406a031c06300ca2a7ab8bc6a70b795c2e1389528aa330b4cb8553cf87e2105a82bc3f120ad36a61ba96609b47090c15f4c9f8c5e4b2241cc6a707d907fe2c18f5e83f318c431240b983fe02e40fc40238aa64f3a00bc1650046005c0a24831993e36a40b58e588f7f04243df482d8ac211fa3dfc56103111ea604480851b45019e00a80671062182441c4067aa32019c00a9305105a0dec3df885f04421ea4aa58150aa33182c982531b98ce0f426f9d7171be54006056966e906f07140fb4801aa32378a034c54f0a49019e982880100d20194033801506a60e94031860b0c1220b4418885f043a400413e47d78b82104c2ed40698fae200400a8837045201a403386390c764c6c41857398cf61a3aaa6d54d1bd55cde63c84531b615cd6b8b8df0ae6719bca589731852a0e8ab97c28d23b60e84336831b03ba43c48de572d8ce20e6c924572b84ca4c7ab94c6230c520b849244ab581be0f52553cab5154e13845574ab589ba138c55a54078cfa501ab93c67728f614847fa49698b0a25a2b92d7251ade03dc6ae572581d203ac78957238d220fb26a0c29b1a81))))) (q (q (q (ReplayFast.packedGroup 6 0x32943155713a90a5f22b43c4f12b225b3c824963e9b7f240447f863b310136a62c28b2c9b2f52ec83083d509ea448c6cb8dbe86eb0dd4a949687062e0dcc6d497130f571a9430487aa9b5304c41ba96870cda0c6418b83731f9a0bf4a5d986b311e54a43ce94972fc60cb43068da9300a1014551983da1d217ec3154da986ea0dcc7e697e32a521554c1e8da8b0d758a474c9148b07b1a9c64f8e1b2ab607742dd57e386ea0bf40988303015e0dcc7e69687062e52eca94879d292e0c64336866f2fc61824305983d289261acc46988f081211e4891588f88523a648b9588d868618acb83842908f2595cc45c7eb06fa4944c44cd731d560a7c780577b89ea132482480d32ef5621e91a862a880b13c4b67834286eb08dc116823f06e609c4c4295b90c1a0f941f6971306ea1a4c2028fe70c5162161389870b10761e4c41988519fe32242988d0ab10b115c7a558839c0e3e242988f94a8db3e5c5b18b8128da2e72776cee91dca113c776588191aa566c461486f9e9621bc671587f9da2115c76a587d8c62187c23a95d286eb0dd4beb9712ac8b5914312587ba1d217ec4115879a4a23d7ac3bc2e1052d48a64479229111561d6c398fb92c8a174c7e558738c4a189c04890dcb0e30ddcc2b4ec180aa5f7265dccbb1d82115c75e536380aa10ba47cc8fd11ee23d49b188f8b0df03940768d32b0db4f1c8fa5835b06a398ac35d0610895331e6638ee908ae3bb2c34cf111e1e114c6685867abd64944770cf371bca0cec76c4cc1a46a1022527cee119810d7e1af8a4eb0cb00c400f8140b0c717fcb495015a0c2564480a84f8ae270dd441c97130aaa5842c30d0db06263f0285cc67f2171617e2629700b07341c41238602b06f111455157b5862619fc1aa83c5062619fcbda4ee78196032407f83d52e253b8e2ff8cc38dbe3f2cb494a4f8cf2293a660ccc51982113c6614ee19dc6117422b8ee09dc73b8c77357e38c121964352983d02625f8c27898370d1e034c26186670cca602cc1c8408b0bb03b40fe585b88ba114c6ff47ab8f560f9ac2cc27502f65a9abf1c6a52b22615c138917f1f9a386cbf158578d4a0fb2c2ac4c70b71614e2c28b8eb0a316145c952eb827a01fa967c6a720151fae3f592eb259e3382c27c5430a8e24aac26d80d0a4a106c094984bafd651423b3c76719c2115466e476788b21d9ac24c203002656bac23c633237161162788aa2b08719b42044a4f949e19fca3d5833b0663d02c20d267164960fe7ff8b26b07b0dd441c86a729f6154ca08826f300960ee26e8b62b073126c3ca5837ae020fb2b32c5852cc94bae975844f19b5418606f9060956b077455a9656b06b117472e4fc1866e014c7e0583399c6114c7a54dbb80aa36ecc18c031028160be8a58408a55b148c8f44243a3d2090cc0b4ca9a55a32a2c16d6bf1d1160ae9068a49996a523a4a4c0af09de16f21c7ca49129228ec5378185071d60a697b91dd024604cc8e558218fda090c8f4833702626082c13c54f2f5560962aa8ed6a7a310449e85747847e5d1abd5c63325ee1084ac393c32f55608e1d195f7266d608620e9496b03f2bbc56e93d715cd60768ee8139024e472ac0dccd31d32522a97ad2f52001550e05080e0a1cf0ae415f8f9f2a85256e8a585ba924f256c49390e716015ee622484010a493b2e0728ecaaedf153cbb75499862a526208cd28502315d069429740ae2303dcb8842f781ca0bda8adc0f522b54f3607a93ccadaf1a9cbdc406383aa018aacac6a52b2934ae0428d2aad2b0d2cb6b52b1a56218929abc36b26ad4b8e18f92e298db0184636567f81de59faa18c6792861589e2699626949f0c4c527518182124602a31c4d528c501660768058abb7022caed4ecb80823b2ab03c2e72d2957560799606a2fb07148be54dd8c62575212ac2d304a9456e258915aa79b0714a6e43bb839a0eea883c631220d4ede9db93cc846b08d4bf9495b92b6223c0f98970b03309c441c581780aa45829b2d0e9094542d612f82f904f9375e13b90009b9b18dc05290b4920b104c2088a6502a624126e2d5f726c921166f88dc51bae373464482c7040621147615815a1f210c602a8430908b21141275813882610444824ab388261044559568d8cf25a323b4c0830ed15c6e068971ab02309841aa914506b1603e1769084b0170de4a4b980ab01b0dcc33785090513141ca28425b84b60a22bdec0c92f79602ea9d802f28a160260cc8fdab00f0dccbc45801a2220fa2b08c18130025842a4cc379293160161bc8da923b20764a8442898512086a961d2c31f490aa617682a8b0070bf4bb65801821a0602bffc8cb075a23b2961c28925855ff67978dd90a623cda878c1d521e137f64268dfd2ff7064414980e0833b0674bfc85770cde1c42bfcc19d0af15fde3888fdaaccf1614b3357f5afe608b401157f3866e04dca4b42bb85760ae2bf8c41f00695fbea2085baafdb107cbf5c3172f355fa60eb8596afcf4b842dd57e5881e2d72bf1c17d07d15f8620f9314afbf033418257dda8f60502bedc0db002d5f6628497ccafaf0ef41f257d5a96215cabe9c23f2b095f4617e8838af9f5e240a157cd848208bc01a57cb90720fa42dc91650b79368e31a8da29c8713542dd4d978b1a16ea3aaca9f290a365c6858e0b0eaa390abe4cd971c8606b474757c782b2) (ReplayFast.packedGroup 6 0x2dc490b8b68909b06441e0884c913f224c44a889f2b32227293cc17b00fd486e3179644a3fb08c4011509ba8422c8280dd7e516f12d565b7840f16a92d1e2088413168d405623a91489e4f022c04880c501a649e2785c975171e2b4cb758a909e13180413e4d939bc23ccc19d8ed494b7298452d8a56921324246c94e898cf2049409b8331239619c2644c52329ed2c5e7b9845d1ed1184658b861108a611747b64b179ece33a422b8f64893322442a5896687ab120c58b43738e164fba12fc9c10a96229a06ac37301aa097c096813700fe032c064830307ca09d4a948fcd07a90dde0ee943681ab097c06a8c891d1204b41bb813b0aae04dcc0c83772cc220e492986a52a525fcc7e683370cde19b48fc909b0376393c25084990c1260bc2dd4e8999120ddc74488392e16097c09b8c891d120ddcc0c83772cc220e47e691f923fa426c0dd4e8984be04b406a8e078276155a644c0d504be04b409d855a81ab0354c4296a68f3b381c90d8c88840b13c4b6140d5a036097c1b9978901aa08142f3841d24ee5fca102c0d504be04b41b99789156a406c02a860d1e16436c3ce984d2fea43ec10282371a0b0ff41fd8031006619e41a1988f0bea0c54b3d42058c5e2a7c0969257040a09a41f1880111a108167e6832d2f1204b41eb832707ca09f4800901505ba32ec66b82051266138c49540d584be04b41b99789156a406c02a84f11a7a04ec2f38fdf085654a40af83f71e1203547ff88f681ab06ac1eb8cbb0f563414703803b01aa3a22784d01b04be04ec09695291fbe057c54f4d3d827610a266bccd71e4e115c79142059a0a08147844d219a425a6c69e56c3ad86240a80dd01b2dff08fcb1456c394c62ce4b61501b84be04b41b9860d20361a4c12f8f0b0f3a5fd4b7f971308ea128ab89d01b2dfe0dcc12f813b0d4e4f1cc3694e6adff18341b9825f1e161e74bfa86a709e25644ab1c69308ea0d0c25480a31531406e80d86792215406e12f98072035539e27894e6a03713c412f812d0c1a0dcc785901b0c1a0dcc12f879d2fea173c0198fcd065a2a8c87485fb0c0209f417e94bb0c552ce65a18b1f09c22ce212fc37304bd3cae95d824f058a3caa47ac90111ea138447d522f8a0e5e6a308cceb089e33b212fc25f026a184497580c5025248bc019831728a148be12f81350c224bac0648303018a0f94065979b245e0f54a8ec2751f9948be12f81350c224bac18180c5301a4b3cc38855d0a4a107c33c8313245e1832a4fc09107f25e6a9add55b2ef53e369a183bd1b1352dc1a9490d8c5e12a2308c25f026a19e43088055121a56e42918d89025254a419b8fcd21b61e743378669062e527cbf6984d1d321834bdb8f8d2e521a4c1f6832d0c1a56e413486030c8a558c2de8ab5153e4b262c787ab290a3e527c6c63105fa46a4773c5fd04f93626308825f121a04d411f8ee70f3a08b4bcd83f9301a18341388679066617d49ee91a8921b184412f98850a465a9a484c46108ae3622437c76710dd1eae486892909be2422308c25f0f5656e49ad83372c5219bc3068525066e0c5ca94879d2f3619a43378fcd026a157496486311f1a09f4a5d983d08121844301535b8f56097c09a823f1dce1e74c06852504be04d413888390ab91eae12f86092a6e6214a9483371f9a5a9c3ce866f0cda0c5c09e854d09e25e6c3d5967d0f2a47f4a5d914308121fac23e837d24a2163cc445143a1d2621a817d0e9246a208a814c89711ea4d6c4444a5b89c2296a7c6c6a72051320ec3f8cbc8ee7320cc2d87729e170984bda4eed8b0a2492773c60d04ca5ed2642c9cb132a273ca8589388ee71dcc6424d978b1e2a8cc3c4ab5b09e5bfa486c4dd09c6243236cc6a52e71097e33c837304be365ca9483371f9a1e7433786690cda0c5c02397dd1f1a616455a86d9205e5ca41fc951c8db3097c55a86d906e6365c33c83370cda011c33497dd02f66164a948fcd1dce1e7418b8f8d0bd6450c87483f908ea11e423e962909ea0cb413c83e510723f9cb2b93c71a8e09b477694ab0e8a3c2a8a1c25f156a0dcc6cb8679066e19b43348fcd0cde5ca434995b6956b0dcc6cb825f0cf20cdc33680470cd25f740bd98592a523f3418c866f0c620bf4c0195d122860f949e3923919f6550455a9669a9563d7a6cbc27504bd0dd6048847530150d7e27c80d309920d0cc05425f9b2e0dd41b9825f06be54a4b4898170f565476b14860ca02708fc3064eb791fe217c47e4c9f8b1e61e2589ca571d6e2c4a1afc23f04be365cc38860c84bf365c1ba83730b9a1824303835f0ab6327cc0b83371f9a09f4334832d22c2180412f85fd009a2a8ca2490130c5e59a4aad83d4a89318c48a14c9f86ea18246fb8607047a48a464f983ea45360c42174c9f993e08f41ba86090ab62a8c2e686790bfe5f7264fc23706ea181c3048df70ab60dcc26b9229193e4b3c21484f5098a60cc59f8961164e26b468c8b1ea45308dc11e821d06ea18246fb855b0b9a181c6cb837330c219e427883ed153e240c91497dd0282199c018810f085e5504b26951d0b1e5c4a6cbc37306ea0c0c17e82fb04e254a4b489817066e3f34b1486690cda52ec8b0801f2f925f8c30686a52d4e155c64f8d9728916016b0990a501ca35babf1c79d05f60c0c304855b065a2a8c13496873072327caad57c9a1d2)) (q (ReplayFast.packedGroup 6 0x222c54f88bf0ebe1d5c92e876c9117056c14480cf018a008406985991116496434997e69117035414480c501a200ac445823f0c0e227a445c289005a034c00c8029018a050422285230122022c19687eb121a13d2221c6a30d1d0a261448443047e605cb1444438512619406a844302b64d8c44586a30c12112489488bf1472151cc19488b81aa0a2422183cd0feb37dc71a44438512110c3058dbb0cf2056c22186a32216110c30490db01aa1fd41e697f28feb110c305815b0d46182486d80d50a760a241e687f5156632bc57292d511b2244494f888a95cb223c46d929f123d2ace51f895b92b6263a3fac2892d22056c3fa85ad2ab64b9ca968149003e15d4337945092b717042ed8eef08262acc53283a715c9110e2ad828982b60a2411b844312b62606351941092b7035414484430f6619bc29290db153e08dc20283172f36019c73a866d060e18c4958827f11e64be447044438512056c2a692ad065a183411b90b521b6148c3d983172f360c6433780d5079a19e4c0c8631034e1a5c3bb85af0fd6077c78484432efd250e65c86288eb73dcc67784571edd0a260ad875b02520a24292813d1286256c21683f907fa44ac73a89810d461dc24c0c60d0ee21a4c31496e1052d1dc62de85b928821dc24add7ed23810a2633782889287106cc25475b8a465bfc3ad47f592b61faa3eac5ff0d011d6e094875b285a0ccc11680d502b6153419690db0a46147c09e867921ba606433886811dc61fac20484d708ea1fd41e68caf1286260451f95f51aed1d6e0ad83370a9a04f418b860d292e19b433480d5065a436c291851f02525f74c0c80b70eb61dc40658103052e3c243ea87f5917e1fce499942311e51f561e68caf130231a4687816725ba114c72f4771aab613d406f82972ef51d6e06a86790fd60ffc2218f092e524bac34997a082b703540ad80c5195a5c6ca788021249e034c06785950eb632bc96d87d50fe61fd23adc75b0ee21d7cacc876c9ceb4ddcbdb4e35a8fe3cd26dfcd77247a32126bbcab716a65a945754c859c6a35da202c66f2fda1492121c0df2fbd056e06a815b0f6608dc3188315205210148b098170486007c02682bd057e0a1c17f855721b62a7c642832d0c1236fa642ca9f117e0f3473a84490fd6244c64296a909e139d63049687102a2c5e58b8cee880b056c3d983150cde0c5cbcd9819046e40a406a83cd063218c475b815f0b1e569c54f8609117e52148738c85080a09a473a8ee1119140a6a7892b701fe588a75bc15b0c62035492b86890d51056e0ad823d1d6e5f7481481410226043caa080311f8218bc06a8557245218249598fdb019203743889591245a11344899882a567182411e8141006203541e692b3122660d4af694b4a45303540ad823f047a40a49148eb72fba3f042ab8141021e00c4bfc8fdb01920374ac8922d153e60dc48157f9a05203540ad823d1d6e5f747e081410226043caa082752b4d5fce51c8caf1b7d5f7618a94972cf65fca75bd7dd2052056c11f823d045a48a410e80d509e25fe430490db3062525c01a8449021e60d47ed80c9245a2a7c5518eb6b06b244c11f823d245203541e6980d305f28e479a580d84ea2a8abfcd0290aad4f4656e8ad927a2177a959c44d256621d406f97baafbb40a440a855f02b608fc11e922929ce056c11f9029047a48a4278855f0cf218342e697dd04ea17fc5514a479002521c5235609b06a3282a6dc6991bcd40a60ad822d047a5e6c2e980311f4a08fc10e80d50cf2603418a8671205253c406490cf259354b46f850298062057c2e98fa5205211f4bfc952d219e165c8c684d109aa037c204834307a60c142058c89153e4b2433d94db11821d9c2f088fc9183521c40088c0a5932ad4a4388f2a05300c40af858f1be2036c06e90192b2260bcb04867b290a192422583430d0a40a43b392c8b05f00c40af8ab50aba2a7c48180672591603606a82753019606601897c8b01b00c40af85d30cf20cccc0386712b4e582445f94850d3d58263428a9eab4f0f3455a855d296b2a7c45f8c84a5d7036c06483049be3068c7ed4d75a96a44441cf492799de114c7b7415b82b6605cb149161008e03547e683cd21b6155c4898a9f117e3da47398df1124e3214b5484f1120a23d47b94c858b1e52147bb489f860a569a0adc33702223f3418b979b300e04f406a83cd0cda19a497580cb0192033414b815b0b2a5fcc05b8c85290a227c45f8d811e0e0a7c7594c85827a02dc7e682972f36601c6ba8a9f2c123214304868f0d265912642cab51a8e32126bacfcd052e04f405b84f101aa0f34bcd98070b2a1574291860904c619242259529301a1194b0498191e1a263c4c0863b1ae96066b328ee115123e74540580da5b61fac92852eb81aa0cdc7e683172f36601c1e692eb117e163ca428f36a5d74bac19b8fcd062e5e6cc03866d0cf2436c2c78a9f25b6157429192510c121a2434b862f09e21faca57c44b295e450ac03c47d2f6d5fce336969b292d5f9623994bf00695846b088315073e481c0c057e3852e5912be4c47d2bb95ed635384cd0b755ce6265862aae27073c719570b8a36259c5b6929f157d59a62c79668ad4f5c1c8a7952c9f97174cc398fcb0c915a6e23a9172aa53174c31554f78b1e53da9f4d3e90ae953deb328f5ea86f2de49268b8ca843) (q (ReplayFast.packedGroup 6 0x56c11b8631113e1ecc3368135034e4964c0586091f3e0a1c06a83cd085213c44ad896312ce188c23e83ff12e233ec88049719546163c9288eb31ee23dac7bc90571dbd259e336866f0c3e464c32449638c621a2492b495b947e214c51c87d7131d069e06a802102b608dc0d397530262578cc05947f24da0d0a0d3c0d50042056c11b8135065a51fc21487b3079a04c43189259301618344ad8631065a51fc214866d0cde0f3417f81a723520ffc23c827909ea18424adc2bf19f62d447848610834f10a4c3e81a6913f574c15c48918aaa4f1c2c794ab1eed176e5a68d0f16f50e3e9f780dd09aa05242bd41a7ac4e10220adc02102b604d4098837524d6069cc05822d0ba635da0adc021026219e40ad823f066e048433786690cda0c5c450415b8042056c1c785db01aa28fc34f857d10a1215e35185b88c2b2b4c5d18b0d28e62e822edc32d004204c41c78615045a3c2c43f85da8c2b008409a8131071e0cdc4488615157a258c5b396eb14e5185629f935e8bb736ecc05438f871e1854010813102b604d406a8429113e1a8c4c0868f043a08b4333866510ae52bcc05812108125f2423285db0bc2177434f8b1d0b8236a48588b48913f0e3c306485395360eac1d68a3a871f008409a8609065a214c1c748918cde0c6459c438f81aa1854304832d004204d40988337024219bc1838b3911220e3ca1c8752871f0354a3f838f01aa1a7c7bd8ab91e722db40c28966912310a419683cd28fe2d347b446158042056c2a9832d0a9e1854429c21d169a178230ac02102b6154c196854f0a7604c419b81210cde2ce45a6970a8bb72acc51c415b8042056c6be81a7866e04c433786690cda227a0adcae50042256c2ed860902b6112465c822d047a54ec046808f0052034493781a70c2a3f2a0adcae50bb618244ad860b112210a401985d3295e056c71a81a7843a2b9427886090c16224421480d510a660343f9415b81aa0f344ad801f016e174c018803300422b942ed860b09e2182444884290cf20cdca08866f0cd21a4c59c97292fc6163c0d3846501b652f49da91d904da056ca418b4716662d546428970968f163c5a3925121363daa5a3d0b1168e4a4c5ab4cb9866e0484098866d062e49bc01a45db92b62b9430588910852008406a85db1b7e08b411e953b01a61114a5f86091971176e572895b0c16224421480d50066174c2ed8609295e32e471ac47d0a16102265cc21d09e20f344298cb90fe7494452e92d715b9176e4ad801f15ca182c4488031004214ec19b866f1672176c30497bf224a50da2edc60b0c121fcc2ed8b1d224a50849398b4892b72244572860b01aa28e451f860912b536fe19b8121026219b418b80350c1249ba6ddc03108fa52c4aee4d7fafca11cc014953a997309d43084ae581aa51fc65c823f065a22441e680211afa10a42788ae528da3dcc7b38b4d265d35f611e822d06ea18bc6bb85d324aa54ea6bbc62f22e661dc3114d0f881e104c5af4b4d8822104c5a64cb995ca0cdc18b866d0cd219bc01081310242224433c88a101aa0cb4a3f83cd113e2ce421484f1016e3c2ca368eaf1ee635f47b394950542194c58e4b39abba024423e980a95cb22442aa48d99f2e2ce2450d6290c5a3a64b94489f8cf20dd43179728912304d4010488f9266449449848538d3e17742e096668fe719542e085152841101606d80c9113d0a26335926f1f49056ea438eb11afe3b7478e8e392185008601094f100f21fcc0ad802129e2040414485b7019a01e406480c504ea0cdc7e6866f080a525c0338e750b310a2601094f100f20a243f9c27522c10a26010951d05111f560a98a9685130084a7892b701fe0a2411b9622851300841448275066d0a2601094f10cde040406a92b70cf219a40628079292e03240a4815b2a8a03fc0659249051222fc2a687f28513032406685230faa51742a680cb05120ffcac785990b761a4c8af947f1e663c346df89788fab11cc94797a085131534a2e8289300e5102144d47f2ff900860ad80d500420c547e687b3045a08fc11e82890d461f544298141021e3f6c38885b890a71a8c3478667062a35d47e6821d195a5e6c292806708162a7caa484d70bc2223c450920312151f5601083151f9a08f40ad82890a9a050408783a30d4619e4342947b0c2e1a5a144c021062a35d47e6823d047e035414487d5028261949b1810f1fb6037454f84451bee60cc48147d5804204a46568fcd0cf208b418a815b051208f47d2852522f25e6ca4f8067047e1ecc3ea840b10a6135c445c8a7121e480c44848538b7a1a4c30685f923511f560108289062a35d454f475792c21d7cb398ae28513156c0108129195a3f34116979b062a03543ab82890e2239e41e98df105be5c1a3abc0211f9a08fc2918129047a32b41168fa52f360c5433c839f05123a4c3ab8ee322951d5ebbe8408851300847e687571206148c0ad8129062a08f41168cad05111d5e01083151aea03543ab8ae312c2214c531475f95c60eb4531475780420c54291815b1f9a32b4116979b0cf21d5c2d687eb229617fc36f47578a4604a46568fcd045a08f418a828981aa0a243f585b3259219e4885955a851332b47e6822d2f360c5433c87d50dbd00860ad8289003200a406780d3004205043ab854d0d46533a3abc28901aa0f34010924f011a) (ReplayFast.packedGroup 6 0x240a307c1ab073e06e466c8e5b1bb255b46b345dd804204b4010860901aa04ec1e6855b0fe9069e0cc850b08fa15e203cc07900420c5465697f5034e0d0c0968fcd047e04ec06a827104ea09942ee8609085213c42ab89130c1e184c22596572e82365a309c0df2619177603c8fcd04ea008418a8cad2fea069c1a18125047a08fc116812d02761774306460f9aea2a7c46045dd8cf23b8c21484f10abe2054551835e8807184c1ce41a7804201e40d38315195a035433c86090b9e17741cf8dfd080606e426492912215177689182e52619100e01080790276069c2788fcd047e10a430485cf04ca09d41388cad062a04b46ba80d51bfa134c3f58e071226291a0d3c02100f20c54096813b102a157c7e6823f195a5fd406a867904ea183435485fb0bea442c1fd984506bd01e6010860f034e01e41a141a7804201e40d3861d0276177420180330c4618c4a5745dd87ee03541e686090c0e13c49e38555065a51fca368f728a83214c45f85410bb9257e3379842834f007c018802d006601e401085d3034e188ca948631052e032c06d80df01664c042cb952c9123214c93388be834f174c0d3860907f211f401980211122257c13a812d282253c4814869301965f8a4afc4f1004204ec06a83cd154628e44af812d1225257e551858f24a23dda448c0210276224228ac6110a2a259a448d75d0041069e01083f92dfe01e430683f90ba613c409d8607065a069c301812d04da157c55141a78cd20cdc2aa81a680f3008403c860fa4a65fd203cc0790c1e134c304844a8c1f008403c813b0802187406a83cd28fe183c44847ed8bf6183230ec09107fe5fd203cc61d00f200843f6860b12be015409d842f006600c41fe8d77046e606cb67900092bf18bca7191a12fea251e2e987f3acf65a6a3f6c0d500f2195633c86a92215187603c8021012211d4bfa460f8ae615e426a97e88bbb3f844294079804204b403c860b004234f403c86090b9e53c427880d50c7200847038aa314721a722e7c0cb019a1922252d0dd0c3a183c0688fca82b719bc336815a834f13c469e81a6871f178430a415b881249bcbfa4079804204b403c82370aba008481480d5027620541e684f106ea0aa203cc0d50042157409d815b0cf2205427882a9071e09d4a788337018a032c03c81250cde19a433683172fea0a5c450988f08110e3e06a83cd06eb51fc3ad415b804204b40ad8237099e0dd47dc863121cd0dd6304815b00420244bfa83f923d208dc09d855f2052611419641a7b01a0cb20adc02101225fd40ad90db0c3e0fe409d80d5079a244c15484f1034d0aa61e6982e834f035455192b704f209b413a94871002351c4c1415b9c0e00860ad8cad00425264018838f02c6069c7e682750301069e15481a706ea056c6568021293203540188315071e37c428585730cf216bc885438f8042056c18a8cad29320dd415497650cf2037480c862f0686174c25493ef07f617d20d3c3750552056c656802129323f3406a84a5071e069a252c031062a37c428585730b2e13541a1438f804204d41c786850aa90e3e0ad8cad00425264bb282a906ea0c5480c867921f25644252437585520084098837485531774154815b062a19e4656802129321b7c200803101aa17fc2e786810d461964225838f267637c22e7c5530d010e3e38885b6855300840ad9747026a10a42ee8fcd043a035413a82a90aa618241c787f315450e3e4b3865516762cf452e86af15b90aa60ad8fcd04ea0084ba3813508525d94098821d195a52640188033062a035433c860d0b9e1fb4154838f0fe7556c8ec42a9935a258458f8ae305522d0a3f6c429006200cc29d87f308121fb4aad847d1be11fb621487ec8fe710a4a588df12ab61fb228ac5d30a2a146c92684fd081211f459547ed8fda1fac59f94390a351fb621487eb164d1776010815b0fda17743f9465592e217822eec0d52eca3f34ba38cad29320c5433c82750bba1b7c342844b01ba47622eec4f1026a10a47e6821d12be2a8c4b385dd0caa14644a38971303e4d4c599497190be10545a44947930a251c52e8a5b1a32295a2eed3d10bba2cec59e86af14b9259e5918b2515b61abc52c495f826a14ec7ff84f108521fac9f18adb12be3f14590496388fa10223f9c7ed01aa00840ad81311f9a32b4a4c8031062a19e413a87f30d024c124adc5e117451fce09a83150cf2174c34096110ce213f429d851516ca1fca3f6c6090fd91fcea258af48fdb056c656802129325d1c098803100663f3409a83150cf210a42788555278e0d7c1c7c2751dc62a8a1afc42929cd069e13a961082b70084098815b0f6608dc337866d026a069c30386350fda47a43059821113e602c20583f907ee3e7c41193ef06be132406680dd09aa5e7405882bf22b209e406a947f079a2a6c06a947f079a0e3c28d8b26871f28ec28d838f1c4e5534866856308762da21c7c58514dd0d7e1c78822834f0084098815b12b618dc92c980b0f660c5c11b81a712c635fc09a8dcd01aa19b41e683752d360d7c1a182870c7218244b393ef1f3e102c87d80dd09aa45643f989711e6a2a6eb7b8f368fe70f340bd827d05ce25c454d98670fe64a4c52f4a9b879a28ec3279664947733c47b884571ee925c651f9293131d256e010815b046e069c4ad89638aa626024adc0210262)))) (q (q (ReplayFast.packedGroup 6 0x1d7c2e68679195a35d494d80230ab637dc1af83430bb622848f7865508090d7e31c869d074a0e7c20181910372558c2ed8654866702dc092802106620cd409d80d506f60de433c827704d60ccc1e6832d0ab637dc0af8aa30f3a2c5c2fd85f721d228fc42984fd2c7e241428b4333824a04dc2e686791aea4a6c771855b1bee2a8c4818b4315c626b41768e58840b0c5465685cd046e319c8de828d05fe57dc54c40b7816e0084139820501aa0dec1bc83310ab60d7c19683cd21b6148c33c85cd2a0217fc24c947f0c22135c3bb85ad2ab618c40a48cd506ea0eeca3f83cd0812194c34f833320e6104424882a11d5912661e685230cf218bc3bb947f0c210d7e0108379016e0dec13b827304d6156c28f8523025204f419885eb0cf232b42fa8cb52a0217fc1af44098faa24ca1ddcde91902114c6f5435f80420de4094833106f60354633929b06be0d0c204846508fa37c4aad87570712436c527877309320cec1dd894f131a29b4b9e88d089330dd434f985120e642c49128aea816f035405b802106f60de4102827304d60cc413b84990d665e9473a832d079a1d6c307803322561494333947f094a17ec12396fd2ebd1d6e0478091019e034c2cc89428c1f04f40948679245e5e6c30785f507f2188c34986310ee11ace196813d0bd619e419385cd221618bc8ae875b04360a2c42285210bea19c485d963f0bfe125c24986b30a8e23844798eed29192116292964d0cce43a430f8602816f0354010837b06f2081413b827304d6126409e8129066232b465a8845253604f40948cad196a35d433c922f2f36183c2fa83f90816319c31180b70d2616f426b85b90afa222c46088e50a8e5dc2472cd211c920a8472c48c1931a4b5c4ce484581aa00841bd8379040a09dc139826b0662126409e8129195a32d494d875ba45e019cbcd449989320f34196947f0fea1294c328247065a1fd46fb875a89331fd4b4883310cf232b43ab84990bb635d4c328c67108a2d444508247094a37dc32acee51b0637e419d898c89331fd43ab86551aea319c3178fb511ca230412f849911ce24cc468943d11e5239e2a58a792dce2bd2472d3332d3a54b2460c75730ca3f0c2fa91a92b7a230449792d5123523067248d211cb20a844c689392dce26723abc7571205195631786549143517430984f4908b173455185fb21d25bf43114655a6ca2a8a102c02106f61834010827b04090d7e656979a840b00841bd80d50caa00841bd837909e2081440a855f08520d7ca3685db1f011d6e1e688a0840b04ec3ad802104e604a4278826b04ee17ac1bd80d50d520de433c8327108a32b418a8d75027a4b0c65a85f50aba2ad433882050bfe1acc058869701960abc6e24845853204a427885eb064e0f34196947f0aba2ad40af884519de3dcc73981670f551d6e010827304d609dc06a837b06f204ec09484f10bd619e419385cd0eb632b418a8d75027a157455a80b7253648bc77185f52d861ace65d8cd7198e080c79586fd0d66230401f90d29183242463b475b825213c433c83cd065a23048959577245e157455a947f0b861d6c1988ee291830cb41e684f1156a1574450d47f162d22468e49484911f23dcbb488fc8feb61949b1415b8baa056a3bed0cf2329183e09e9534894b183c25289268ef3151c7a5460f9eca33a422c8f688bbb524c8ec45418a425202252c45f08a233aa202c55b1bee3da21bacb5f174627449ed8b0c86672adc4878aeb2a2e29b218cd31d0951056e86e84a5011e61ca03cd285296215d2010c15b062a00840968d7501aa01e465697f50b3619e40d3833306321a8c8fc910b080a183ca2e861306ee13d4bd043338042056c0928fcd047a32b486e97f5034e177418a812d1aea035403c823f027619e41d2839d06321a8c8fc910b0806101430c827106660dd428ad14b0cb216ea1bac4290d461024333868f0a7623e428a98690fd60f642d68e6706ea14c472f451591da239c47296a311dd0cce03c802102b60c5409686a3080a35d454f813b1f9a08fc21483a5073e06e41168125047a19e43428cc3066616b4a6d92da86eb5cdc6d743338b761fac79e857d16250c660ad8fcd047e1fd218bcd790a62345a0adc0d5079a1774010815b066e04b411f81250276057c19983192fea031418b94f1195d0c66010815b027601e418c8337047e47e43178429045a1ecc2ee85d3295e38d406a83cd0042056c09d807906320cdc11f91f90bba08b43d985d3295e04b4199823d0cf204940af8374880b53c4af697ee86eb174c31784290d4609d41ba84090cce1a3c29d8caf11f21844aad901127d90dd631786a3080e1a143b8433390a628fc51c84130a810c66010815b024a0cdc09680d50bba057c13a947f079a32bca3f888e862f1df4892877882b70084096833302b50aa639886ec82b700842ee866d24de5fd400f8319062e01e406a813b0552552c30586a313025f74a57842902b611f444883751f625fbca784375885214ecaa5801f079a101480893ed0a290aa6010813b06321774336926f2fea007c18b86690cde03541e686790fea58a431688a11bee156c81783f90c464fbc81482a909920dd23fac5dd0c19187631d89308bbb00842ee813b0c12181c09690db1f9a32b4bfa81a70c391d7e3af97628c3b09d46fb855b153e24bc48d892527ee) (q (ReplayFast.packedGroup 6 0x13d22e8c5c30a4a555409f44e98baa4a6a12dc5d104b50cee19d84e895cb19dc8854abd8ba65a6a033c50700cd2ae6010911e956703d47de425b8642096a1bbc69306ed2a6e942952c94b75d14ab74a59838e4142274c2d109d1295e0779638949f03ecaed4375a4a65e541ba4a4d8cee51aa523c631051a46f4afb8a992c8928f631d9282947732c42298ea4864b0c942034983a4c21414a4749819d325f524b8c31b2b260e7a075c0eb2101259ec2a85bc92c74a0c85589618c7254324adc25925350fb606f900e86d30da41f649438b864c1a472c50511ca5eca493d7c125452426a3c909506a524161b4883891f3076c66a48f78c5a23d633a8fae91db44e4bf048e78d4e16e41f281dd0b312396af793e8914311dc85d965527de135406e91948f670a3495847478e8e45ba38ac2c707b21c523adca390876263a355d4dd00a259d230ac47721764fbc2e785418992210228bcb7d08762c92252c20300261d3a24cc46506c10dee21d899e86cb2a6435943618c72208a19bc545200d0c460ae8a9e847b1aac2de422d8b9a5d7a09ec4f11eb104c6335862282530cdc118979a824b14fc7ff40b7973225d40f88b0c804319e406a8021024a32b418a80b706c219fc130934f2b0a4d04be9810d03b20874116823d074a0f1c8c89451286232d409a81730dbe239430486030c7219143ad812929561a82094c5b709ae50d4326838f12b50496188802101aa19e409280b7062619fc130934f21720564b8d83d12f2e037c17296f0824b0c4401080b7062619fcc084021827a0dec01080b7062619f40968365024a145a010c0b702521264252813d0cfa04c4189967106f6182c01080d50cf245fc1ac8355045a05ccb8d96ab2d1a4814203964c893302dc0948499027904a609e867d06260dec0948135232209941b244998cfa0dec2528614851350d4253423fa78e163ca5585551ebd04f605b97d30c190486146982280430c44090813d062a3f340968125047e1504010423f8622048409e813b1f9a08fc18a87b3043a04b406a849911420a246fa94692b060bb4151827f073a217c1d29311171d1fce17287568c1f031403f42899ffe2dfc42f8b7a827b04f4090831101aa008418997d3025a5614092821d0512150633e8516894b0994ac2413d827604863078311004204f47e6823d195a129418a867911ce19f498281210a81183e2528311027a3f3411e8cad045a52c4bcd847d0af204d409483150042183c13287f28c3b187449944a5827a0c5418888e7004219f447b9265266e0e7c1d28fcd045a32b4a4c85d3047a23b447a84f10cf21b7c203823f302a1294902980d0d26494431186390d4123de188813d1f9a239c116823d11da150401048f5a9f61502476ccad02523e9486e9367016d239e188813d20263f32472d4b12e36522230ac02106263f041ac44a582e6503a1c7c5db2ca504f609e8311004259c406a84a5045a08f41c7854104ca048433e83130cf20d641aa81732e363f9c94e96ab21ba1a4c20386288a8319f41898fc1281d0e3e252821d027a0c4401097d301aa0a261c78d0910be185209ec13d01aa0c4401081350252150486e97d3062619e4473822d0512239433848e7ab0a0082472c67d0c19230612c825d2fc51f563ea8034913f0a2c44f48a1961a2c3c57596a315e9222e31286270ba611fa422d4dd009a59d23d5c7ab11e91fd601d96308fe736241cf47d5a962258a3aac58f0ea91dce335875729ae468c84a85748ee309743ab475fa1ba1fcc01a475ba88216648b197c28eaf4bf4a6685748d6761cc04790dd288e00d232ac10104f91846b7a80e08c1f0e64b534541819e5c6c937815d29ad145e1329190894b561405b4499995a069cbfa4409849610162e085f2880713549f743798c764e62188c361016d098e51e8a4c846f505c57b40b7816e08fc06a802106f60de4b7f8277046e0f34201893316222a5ca3f8ad70622529c0f48979027610144eb826304fe4be2202cfa104fe350c8f6914888070354010837b046e02dc30396ff0b8e08fc13b95d706f21014bf68402880b1014a3f95d7081212646d19001014e10ac1fd86811d11126691297088813171c33c86811d811016a3f9125161d100e33c8540846f02dcb7f840b01aa00841bd8379046e2d0c4998b11152e5b9c4bc840502762e4ca0c8b80846f00841bd80b70c0e08dc2018409273200841bd80b70c0e08dc20196a113a9102631d840888070354010837b06f202dc30396ff047e171c18a84032bae18b4587863b0932101409d8aff233e2bd224cc055062a1a741d2839f021e5fc4bc74409952a50f44ea4405862a0664bfb9740846f0c5406a8237051a319c17c8dc488074a6c14a82571b890eee04a82a482d705ac0b68169190105ae651816b1b590dd6a5180e0816f00841bd80b70c190cce29187f4866321d488d862284c718c4ae84205ad8e450a09bc0df04c502de010827b026e08dc10280b7004204ec6eb8428826f081405b813b026e4d8c6828428840b008405b833306f60814196927f0c6217340928137066208dc09d837906f619e413b82bf20025744050828b0ab63b8c55195bd2ab62a64311435f820646249ef830486670ccc05b802106620cd406a837b02761d7c1bc867904ee09ac1af83cd0ab60dd4a3f84a486eb17fc907435f826e) (ReplayFast.packedGroup 6 0x400218fc0130f310bc6acf88a68597199c75b41e785e20d9c165867f1b060ef40f386a710263f9c13083c507860c7c1818a4685970b2c306431f86ce20e2178d6b503cd081e76884bd1db1079e165836707ae157455a81e703560dd41e283bd0c1a17ac33f82611b06081c95b835b269e0c7caa3813900fe0c0c13a94e4840f0d9c73282f11dae338c10380ed05fa52ec85f8eff095a2212178c1c1037e378ca5b8e30840f0ce41ad94a083cf0b2c55a855d06ce0f5c19c8701256e35c438d83c3077a3994073860d0bd619fc1308d831dae079c14c82fd1e2a0b1417841e786ce0f5c19c82971dfe081c83387132ad2079a38dcab50aba0dd61ba860c8e030b2c55a855d0c1a0dd41e283672f220ce46f5835b029204fc854804d0ea90dd61b382611dae19fc6c197910bd60f5c19c8f352d5e0f94ac094b705fa52ec3808e310e363bfa165c36705960dd4526814285970d9c3528ff70aae3ec484d82cb2372402ca7883c51fee155c1b3867d0c1254dc3188fc31bd209f2165d09b1f6259f478683c506ce3fdc2ab867d11ca06942c783c31b0618247f382051f9642ac18182792a6e49d427880b50fd6494476c8ce51e0235cc755971d0596039483f50ab86ce182413e93dd2c8a3f64a83509b84d20d9cc2b4fb186ce3ec2841d4b7037529065209310a1032e645d09389174541ce292841f2da53dd633591391f49365e87e8d9691eb18d447a438d847618d430382fd21da0e347ba9531014e0964a5893e9032e171c7c08034a0df153cb698fa5083e149244cc899112d415e43a865928aa128a29cca590a7137265a089d5174a4f6c5b04a4d8cfa37221bad789149a0dd42ad5051881640ce10e9628a053171cb22476f8a021dba20dc6070483171c2109829278609047d2841b2da5404e65d964ea01f019c98c97d92b0d3bce14f8ef2a00f171c85d4fdb899620ba771c3f72f991dc633588f929ae1dc4a83475f85ba097433e868f0d26360cb228ee329ae17442e1810d0ebd3f2e33e8d831bad3f0e33e8d83027209227e0c47b2f753ef626e8b5c9f631a941f44fa1a97a61d27cbc5d32f1a04826ddc67f1b753e06318847d080634827bdc4650c5137263518dc886330c642784a478b9a2a6407097390c05208618d91b723b60f1c7bc8a4705fe20827bcc5d3032a4374b6f80a72ce90dd635388132a6e0dd22a0c0cd08e21504bdd4f678c5e486c460923104f93c3618d83bd26ad381e0a48e0691cb3c344724de99b063d9c13494b706b2531409c8de89eef100c8e44df9863a37e27bac58f295613c47b5c8d9156a15747ca4f6785fa0c0c94b4f39a8fa4f1278ec6a72b9e42fa786c66b2a0e3c2ea5b93e89ddb52dc2ba4edf8c5e033423884ed10810dd6353883920163b7cbcc82fb04d2249c76083749dbb18bc76e883a96cb15347fb4a4d949a1a9cbcc8ae516c93b8e33588c11d813b7e1e283e89bd356fc69097bd2296165c26a87d501be37a42164b658d4e20e4b30900b05f60f145b289269dbb55040cb815a9d8319f43398eb78cd619bca4e48f9a96e23e47034a078826281a3eac139024e43743ea4eb391f64e24480419f8a0a20ec8ea95410cda433ca5b8fbf06ae067c7fd4eb188ea4682757c0671d5b04e498a4deb863e04346f54e898036170c33791909cb313c421485551cb139e618d91b69cef013cb164e73a1d2465c2544e59871e4f1c46c8f809cab173cb244e4982b2060271ccca31a6a393473695191ced38d62a88ff691b323645ce983b1685389e09181332da65b7ca4894d29bf308aca69483ba3aa42ecb289541219e075c41d4df19bf237c46fc885f1c4e26d420889ac9bf337e494989d49c4f08842ec8a0f25322812703c50527d137f631791d508ee100a6fcc74d252628d26fac4e3274537c65a0841116c137ae130934e9bd30a5cb834dd780a609226dfc4712f7536ee9a7810d2321256e18d895a9b5f0c6cc154dad9532484a6d4c28b1a410bc672a82f099830064016842f29c5106e20d834308ea33024afcfa50cee00d4b9f841b068611d491a895e9b472af420d8475055a12a26cbc3d12cc511bea70846f01c1362631b822b2a4a5b7c04584a69b0700bc18e8259232135fe13c8cd89afb428c03b4d7985165d426bac249041644826b3c62f094e188c8b980a31075100e20186229a8f11d401a4d43832a61ca69ed70f04e259d265dccc30cd632ea690d4c11535346631784710992128a687d03307d1342624d8fae8397111412384d129f9071e0e397131b3d071e0e381cb1bc9341607b80ef19c133c607a908299af0d0c90982950069331e33692870baa174c9dc80550baa174c336862f073a590c31084a8998711dca3245958c5e165483795c6997711dc85d8dfb033a5d0a180c30122cd32e60cc91d32d020052642cb4d27713206adc862a98ef075cbab4b658a0a0dd2493d297124e40425afc4772f6d293e1468c672cea2af404580ab27664edc3098a4e96af0c1c10e8b3296ab02ac2174b51851a37125a6c295276d067e282819f09f52d26390910c94b711dcb2a93790cd6296a5a3c28d236e4bbc905916696730a34a8a86471b8913a619084e8966746dc9aa8c6696571734a474b27af06297a4d1c3a5242d242e2e089a291fb242c48a840f11f9223ec09888e962f0dfc2a796d729d2131c2ee8b138202))) (q (ReplayFast.packedGroup 6 0x330e4ec82211309183e00c860e993f2b8c1d58ab098d30a348b54b19a9b227b252bc245046600d2523c16729f128ee2f784bf258926060308089096e1b4a4afc2c50f3112ae34984aa921331ac6d748f98116024425348e599be22866728563192522661058021049122168b3839e8fe711dc92d948a8fcf18bc45086148fab476c3369654833b18bc23b8cc31bf60674330866b1f6a359a3b3c2210ecd1dce3538f828ee3181c2e386332ca242ec23b88a1050e190ca4547678042279215ac7e7056a3ed23afc4571e5d1d5e07497028eab12bc2419054872f0e5c90847139cc6080c01d80212c4a39a416994550bd617fc127903b0d6e418c2308e6501e22fccb1e904f1cba05948f2852300aa178ca9e4701807a01cca7c80ed1ca1186ec04859882d705acbc245d3adee37ca2a0c2870579147e203847e89e7032c2794443889611240669618884719f422143739ad631bc2298d68863f59b4224431180b6018466e4251898212fc7a6419f858a0c7a032c065071a0ce40cf83110bd619fc3048d83156a3b5cb348c3f059637ac6dd90a9063606ac1b98dcf028a48649f88f41006e3aa46b8838f09020944aa38ce284a3094407295a90df90dce2e18423277d0c46306819f00ca0e3433e8ec11b060dcc0a183110a134adc1a6d4752a8d0c46188867d1b060dcc4898f4b1b9e3d041f88ed702860ce41a6983319ee3d844108c9f0fe60d4c4848eec86e719f434786931d1214941be8eaf024e4c5498b919106360dcc211c8f913023fec1a9437387fa0dcc31480dd239e3ce21bed66d027e52447dd419f80ca157433e8557071a0df42118047024e01fc8c880cb01920c6c0cf442386fa157433e80651fb2011cb36977886fb0e34032855d069a19cc1be434d8cfa360c6eb827d25d63ce41ad9511210d0c46b63844b26ce037c06e819f87a23ce2032c31100ca13c4130860d0cfa09b41348265033e155c489868f1eb21a4c3d582bf27e2043454f419f871a0984032819f04b204e40938fa5006a0d34b2c87711f010d3612c838d04c21834032826d033e049c09c80350ce61c4c1a6837d2a690d3633e867323ca43e41a68a9e86fb1a240a8419f84ca09a413684f104c2183433e867304ba050cb36844926e61fac1be819f11f2108c86780b1056e1424633813f006e433c058966d26e6050c3e288f90a0a13c43f5867d0ce61dccaee8ccf0eae19c430f81c9195e0c1c6f382d50a3e5a141d5832b13d9147e72f8ca11a665afc258808330091426087947b2e5e1dc2211c1430a0a4724973857525b604fc02682b70c3e48e46f38699195d067e27887eb0b1e49444228ce51cce3d0c7ad8f4d25b63c5cbce805b01da00f403a84b1069e38cc35b8f37010a5752032c2610c1a19f412e838d04d20994800966d00ca56441ad966f009a524498d835680cb0e3412c826104da09a4132900100ca59b422481430c6e183433e867304ba423425587eb009a3e9409f930929220434a3d83570c361884633819f07a2533492881bd19ca3c5c75592db1e9a5c7c7b1803b207d01960a1860d0cfa067c032437d9d6623fa188c37d09e209b41888557122610a47ac91f50f56499c9f1437d84c2183433e825904da09a413283110aae244c3478ea919c63c5434980ef0076050c0d5905725f6373cc19837d00ea526ca5c86b705ba590c0dc86e307120d3c71881871bc50cce51d8ea2862309641998fa50272141433b82610c1a19f43378b2f0a0e0994134826d0eaa09647d280370a0a163c28482610c1a19f413683390846150428f804d0f8612acbb3935d2b220c64188834f2472038ca428ce51bca43d4719454184c219ac134826d04ba3d9a199c2610c1a09642a093670e020ccc27882610c1a4d9c33b867d06362cbc132826904da09742e9875511f20d5cac483c9020a038423d93730fd63cf41be89f710e62c623aac4f10b1e1c4c9b987eb24a2339478b8eab1cce4b6c7ad805b01de00ec03a94b7069e1aec34d8e331c763cdc38dc0852c3d1c4e2c784f10f5652147ad433384c218349b3825906661c062e98eac86670984306867d26ce0994134826d04b20e340cf862f26ba1884032890d009a592a032c58f06720ccc211895f020e04340878a9f038e52146728f171d5601946f24643899219222a0c38d0a82190c12e8259052e0984306867d040a1c043ea877111821a4c8f2868e8e03097412c829704c20814278860d0cfa0994134826d0b1e04e409390dd11821a4c34791e50fd649446728f171e02295c7554643871a13c412e8259052e0984306867d04ca09a41368677040a1c0473a88f9300e381c34495890ee21d5c06e81bd0d2e5c943388649060e524401b87131bce32bc16a83330fd60df463482a7065642943218a008e2713c43d588991e26581c6b7470189e2163cb36958926e6622a2a0c54104c2183412c8eaf0d122b922a0c38d04c259b4224860d0cfa09b412e8339033e2b9431785410b1e1a24324875f0a4a5eec89892fd1d164e14af38a9f0eaa52143b3971d11110e361b381e70cea0e3416587130c161c042ad97ce8e27182c1b3855d156a04f609e96690b8e20ea1c6c1e70c160d9c380855b1bee050cbc4838d06ce5e24130860b2cd256fc2e3862d11811c060f388f70c160d9c2ae8ab5201e04f646c813c871b0e341bac2fd0476) (q (ReplayFast.packedGroup 6 0x398a05dc187034a0bf4181812b038e02ec07680e501e23a1469d808b016642fc24084d109aa39fc74683f5039257f439241c9ac3a09a472841c786fe061c0d2816503560c0c03b86b90d8a071c0e4822f011a06e485f91630482134473083312442398a198cd3704aa09a4698422f837607240b280770d821c741bf806b030214ec0958187034a15f417e8303011602cc85f8481095a13441178e850b4e1392117c2fd06fe04ac18180b302ca01dc35b87211cbe120437041c982ca01dc35e86f106fe06ac1eb81f51a2a06fc6cf816500ee1af437881ab07ae34540e386b90d8a0dfc0c381a5060602340dc90bf22c613446ef81c91a46346c12a82691a21072601c8099090a37820e3c16500ee1af437886b90d8a0dfc0c381a503560c0c17d83d72cc257c426884d5038e07240dc822f1a2a070c68b8ded244237ba117c22f039a36cc6da92211a1908be03582691c71071e1bf82fb030e0c0cb3095f109aa1344256816500ee1af437886b90d8a1adc39081a503560f5c0fa81c7037209041178e6f1cda39c469a83f50553121423442419d0e34fc01c921f1d1908be02d82d50d5a46b469c41c782ca06ac1eb837f05f6061c18196612be2135426881a5045e09a40e34187834a0dfc0b281ab05fa0c0c1eb80dd037a07740eb81db07d204ac34981bb0166128c89f823f00ee1af437881f51cb60f5c03b86bd0de207d435b87230d76016c17d81871b661ea46da8db12c3e557cb058db8830f0f5c03b86bd0de207d435b86e30db61aec72f8e611c22260481e83b3030d08be117823f81da03c4731422f80ee1af435d86f103ea396c16880d71b6626046d841a586fe024426690bf03ba076cb309245025e069403585550301071e0e380ed01e239420e3c05b00ee1af435d86f103ea39347288e0d0e36394a0d2c27907ae06ac1bf8091099a42fc0de81dd03ae076cb3081bb23e609a40b281c7045e31fc0d28c8d192a3244812833b0ddd06960d2902519461b3c64e422f998a33b464386cf1931071e1bf8091099a42fc0ed83d703ba075cb3081bb23e609a40b28ce1035609c46598cab18f6323c6788c9a834b1bb437281090312055e2b0858e827b0084aeb838d045e384c87680511bf2182caeb836906ce055c01a83fb083e15549e3813c82af08bc17e957502ca384c2e3862d0c0e0cc4994828721da08ec30595d706d20d9c1de8339020e055c11f848106ea1dc41208dcd0b2a125c0d293c70aaa03847a981c71e9638c46f18f5f095a158c1fa846702aa3f3c39a423f806208bc70995d71c4e3f7a117d5d700420e34305862d0b8e575c1b48367077a0f5c30388c107865f14117831d29aa0a441e2862d063a535414893c30b8e40bc0b295d7055218443218651048208fa328c58f0e2118462c7862d104636fc2c9871085530a441548fc0878b42fc30842a98ac20a4430f86490c86100c7bb84ad278e155437f8f4b1eb239947a98f5f090203d42d083f5038a119c15481fc8787181c31685c7077a5f8c1e194bd2a550da60108369071a0da4010801900520e3e929813e86d300841de94fb30060da4aeb87ff2afa41ac3e743698d4e0da432894fb2d6a0f1485f838f20e21314411860d0cfe173499e438fad6a0f1485f865130060f0c35383bd071e11e4bdd438f86ce5ad441983c5217e0c0c328980329f60594353859b077a0f5c316862f110216ec78e84d1124e10a405a81a51e7a0e3c0ba87eb163d194648296b5078a0f0c18190bf20925ed21c7c429071e0ce479f8e291cba376c07a90b688f341c472143bd877a0d9cb30831b250e00841de8ae10ca24d0c0c8831b250e42fc4b9862f0ca211e418d92872f2200848f58295077a3c341c6812b198e4ee43118d19083a18324b9cf0d077a47ac149979106ce11e432895bf07d21a4c4b985c71046100c321871092e73c34bc8860c8ca30ef41b3865107c91c46a5588d91eb51946786847906ce5e44add9343077a194438889731eaa5ccc6b98841090a29862788f5a90832d849748b628e2356ec786802106060c6c94384792f2247ac14987111106430441188411be24202420c62f108125ce530847906ce5e4455787e68ca315f418182e708f20d9cbc891eb052609fcadd83bd1e1a0fa43498aaf0c4618e4321884112e6275cb35865092e7160c4b983bb16b12abe33586650ae64afa23ccb2504d22c9423c836706364a1c9a183bd155d2c961b397d688f30c6c9438021077a2b849a18191032a0c6c94391eb06ce0a5485f8479006a09a40958f8c95c354ac1c64aaf9f1a0d4cbe392b908f642fa530d2b904d24c2a501c1391f4926ae2a997169203077490a453d8d4653b209ac1351685109621296288a6b171c8a0867514b60a348de9655202a4edc9d9908f23b62d1cafb8b391f4e2caa09ac1350a6a41ec59b45358a6a154c2a69841120114d63519129026b182c59e813514c20eb457080d5140614d49a289aa8a6b04d453083ad1bd504d61d28de9155e0dbc33e9767063619f43058b3d06e253ec1ab814b0a6a2c9409a8a0310e639e44d54535966e160c29e84ff0a691aae31a85c710aa0a34b1487b32ca21aaa6f5c3a52b2a2b826f4cde9166e454c57086a506d650526f4cde91b9e2c926f4d4fb24ce24026e7c36f14992d069158b409b5f0dbc9a04971a69225c26b3d2010545) (ReplayFast.packedGroup 6 0x26c89d8ecf0bf6329443a83ef1da6121c25c8468813732f402d803901061e8c103852300aa57543ab8ecd1d8e026c7488781219612040d581ad1fbe48e470a409b8662179c24088990532026a4bbccbd12e63b5c01c85ad2c761e8c02a84f109021e0404d8e9105320a742f388991d8d25ce22f84591d9e58947684931838a24c476c8ed708be1164767913f1da110e60d581ad1c2a043c21c472b818e135c3954961ac063b6a498c1c503863b647ea8ecc920b05cc1ad48c1820204560648882818f040465e80fd1a9200e407180c7120a3b6446087a3022a01cc493c1652132264208ac8c11da212fc4828ed902063b241648101197a016c07e8d490106392c07186b7022a1cbc0df8e149183241476c80c71d9e040c76482c9020232f402d80fd1a9200e472588c121d23b4c25d848720b6385408a916e920b031c0818ec90592040465e805b01fa352401c80831c96038c06484c1038a3c8435d87ff0f461d0c460c101019a03240b2915713211ffe65e86bf9106557208ac6b90d8a1adc0638ecf02063b241648101197a016c07e8d490072020c72580e30d7e57543978ecd0382371c08a87ff090e3b4c2b7951f035206ac17b83991d8d1ffe04d8099053a06ac91c8ec68d7f032406580c5097e12ec7688ed3255215bca1a8590818f040c76482c9020232f402d80fd1a9200e40418e4b01c6305489d8ed1097e1ffc76b84592c361adc35c86bf2baa1cbc36287171d9a07140df81c11db238546e388c11d22432c15080c69183045406480c522b25a541a8917921f2083c7e497270ada4fe23ffd13b1da212fc0818ec90592040465e80fd1a9200e404180e301921ffc3a1888382ca0d6c4c847ff9c96071476c85ad219d1ea60b089908cc337f4330910a8f3b18245b84711815a4a543ce84770c6e42ec6cd86270cd619b432f8665050e550438891792c45174e0cc828d0ba51e760cb850d2a811dc633e94768ebf18c415f9113014e36a239ac1db23191cae32681348e5311847d64711a91643242b94651891e043c32885c72282575c52b8d790069194620e8eb08b4f09dc13480088a6b070c39743e390aa14d21e1c5a70ca20f0c1f18ad50e521c44527472987c62b5418d86510b4e296c8db941f17211c6e34c85a88b4f19442d383e315aa1c444224713a97a0aea388c21d00420cbc51a465193aa19445bf8021146a21cc5d086ffa05a41441974651804228d43288ba128b60cba328c021146a44743288b61004228d44ea83c3161e169c4bb982912621b3e0f4938f036d19461e18b0f09023722308c27f26c1174eb978dc28b4f0f8c56a85a7074a0f0c58783ad152a0c6c1cf81830ba6506c5c845d3874a0f8c56a83c3161e31641d68a948b4f0f0c58783e315aa4c445c88199174a48944ea968121660462236d08505ce498a1e1c3c308da49a454a459592c21a6a206c6392eaa1032236c3bd15aa0f8e0108fd314690f0e0108a348767124caf3912b2aaa4aaa1bad15d15310cc62f3842884ab174cb9a42538ade54e2120c3f3090e4874a128098847f131cbcf421382f6072629194c6838f110ca2a84490cb200c40af879c834b095c1098dc4830f147421740bb803a55e205cc37f017202ec0c3827104d209e4b048e7d1c8e32843898e4a830f09e4181837f017606940e4818706fe02e405d886f0fd6573411f812f038d08feae681a507c6442a0e3c4290c1617947d78554834b0dfc05c80bb02ca06ac1eb823f095a134426a81a500b603b412081c303ea424437580030e5e0b540e34241834a08fc268837f017202ec3af8f32834b0dfc66c823f09a20f5c1bf81a509aa094c07a81650356070c81286eb0622339c66f82412359094e1bf80bb19c1090616982d504d232fa11fc2fb06060dfc1f496612be2076c0c0812f0d4a15520e3cf5d19ce115c7a740bb898e02ecb30970081730dfc18180b9017659847df40bba4a6459205cc0bb01720dfc13c8ca0817702e41bf80bb04f233740c3d253030d02fe681919c817702ec05c81a506fe05940d5830305f60f5c0e382412abe02fc394872b0de2409c11f9025038635fa120c27919ce17bc1348cbc817f077417d830306fe069405d81c707ea02e40b281ab07ae557c394872b0de2409c05f823f204a070413c915918fd08fe6708f5d04ce09bc76a92bb1d4d02fe0b28339017e40946708f5d04ce33dc76a40bf867202fc0e0825304f231fc1a78cbc838f220c2f5955f0e4a1cc40e381c9a2c6022c8ce41c79106135425b83f507d21a4c8ae8a9922be11a40eb848103765a0491d4187834a0dfc17e830309a242fc0ee81d707d204ac34981bb227e516205dc0b9034a0dfc8c240b9834a0dfc0b281ab06060bec1eb8187017608fc03b86bd0de2071c0fa81c3037e02e47168f31011a45ec8b184d11eae3d1c12a9159069e3b4a05cc16506fe061c11f80770d7a1bc41eb81ab038e02e42cd81f5018206fc0e186b70e4240ec05d82fd03920fd42c7856108d908be27081348393166c1bf915906720ef42cb84d11e5e38ac61c834f06a20474ab38ed120423be20e3c37f034a39840b2837f030e08fc03b86b90d8a06ac0e39221039208bc26a90bf011634ca117c37f1cd107260d5816506fe061c11f80770d721b140e392210392397c69984d1011642fa0e4c37f04aa09a472541c786fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b6c76983ff0bf645323abc4af1da51c8e72587f5197a00e42738ed7001a1cac04d8ed50b46586c0b686b90d7a1b0436286f10e3a445c70a87ff1d9e1d5c24084850e451d5e395809b1daa038c064809909ca12bc3ab47ff8fea32f42738ed700721cacb0d86c10e3a1ae4362809b1daa168c00680c91d7e1d543ab47f589ce3b5c006872b01363b5407180c901f2352472585a30ffe3b3c24487f5035606b470a8439266e3b4c2b084af1692329a3fac0f91a92026c76a87ff1d9e12243fa8ed101fe3b243958ebf0d9a1c7485e963b1db51ffe3fa8f871da11fd62738ed701921b9e29691151b8d1ad60d6856109d74cdc70a44e7801a018c76884e71a9213ac3738ecf01363b5424486b48dcf13ac2738d4901363b5402588c109d6139c6a480631da2003435ace4b01363b54258872b01c6032486794410b361584272873b0dca1cc436286b50fbe0014769856f087205ec84c8e151b3a0622275c00d09ce018c7688e4b0753352465e803901363b54258853b0e56038c35f8105124e1b1c37386ef0e661cf4173955d0d6e13ac76783a909ca445c24084850e933854391d5711da50ea6041809b1daa12c403080e30b3616442b086b5090a3b4c2b78e15035a06fc0fa818b07521cba35ac0e3019202643ef875689d7557435c86f7007212247ff93ce89cf003439580f9197a392c493909d01363b5400680631da212c439580e30d6e1b0438e84e709d6166c86744e78e46003403180f9124e031c7678e4b01f63b2465e809b1daa3b4425880610e5630543258edb05863b348a785eb0bea429c28e91ed1da50b0e1d283d92baa0f9440140c79c9603ec76480f9197a026c76a8ed10962018439580e3007a469c03985eb0d6e1b0435d87210e3a031c3258edb229e3b340e196052c1e1fd476340c781363b5472580fb1d9212c4030872b01c6139c2758ed30b36322c70a8085037e234cb8180c680c700340668c1530c6452a006c00d01363b5476c85a11c95003676c80631da200346a48e4b0d6a020c030809b1daa12cc39580e3038a0b0c8be86d30da21ce435f905f09ca32f42408485091203fc7698ecf1d92012c4b942c38d6a026c76a84b30e9232f407f8ec9058e0b0c7668ec70ffe1cec398861f1da60fd4242921d08ce14c470a85611b8e0e640d447ff8e56026c76a80e309ca12143fac61f1da51d2635a863901363b54259872b01c61afc39e84e5090a3b4c30f82cd0d391afe035872b01921afa35acedb0d6a3b2407f8cbd1c960184395809b1daa03243a486410e061cf435fc6bb0d7d1d26725808301363b5439580c922fa1adc3ff46b58106018404d8ed50e560b243258ab31c950aa60b294b6801b018c76880611db21cac04d8ed501f63b24725800d1da602241548edb0592192c55942a99da603e465e809b1daa3b6439586b505523b3a35ac4b3007a515a154ced31c96071407d8ec901f232f404d8ed505523b1c16189310d690aa60288ed301f232f404d8ed505521d2415685e711311d2665e87f51d210aa604d8ed50d6e1c8c49890a6801b392c0e280fb1d92018404d8ed509661cac07182a909ca5c442408edb0c3e3b1c1619703001a1c9c3a4400d81f63b2403080e3001a0fc43688ecf20be01444b947498e56026c76a80fb1d925c4476d80f9197a1d24498c5eb0b9d0aa672580f9197a018404d8ed509661cac0718739126228d2031ced912c2018c76982a91a9224c607d893085533b644b080631da60aa465e80ff12633b2416482c3018f031c76d42a981363b54259872b01c6033415486c10e3a13942448930855301ac39580c90d7d018e04d8ed509661cac06482a90e7a1cec35d87310d8a018c76480fb01fe1ffc6a4406381363b5416382c31d9a3b1c5578d4900c63e1c7674063994e3afc2b085630356018c70a4aaf8e5603e465e96d102ca45144c842a98e56026c76a80e309ca12142418d491d9e03ec76482c90551258604d8ed51db21cac0058d4901f203ec65e8ec9155e5c444b08edb1da658943aa8ece955f32f402d8e4b01363b54259872b01c61ce451aca3521ee05944c88a95a96e385251ac05b0e7a1ce435d917d000601ca4b0c72b01363b54b8889608017002c72542a9ac4a3b6a005c08301363b5476c84b3146a1c848be800b21d20aa47694a358e56026c76a80e30e72139424289d5a1d23b4a395c09b1daa03343958ed708b611547678981a25a3b424bbc05d1b8d1d5e21c8ed28e571cacb1d872b019a3b6c3ab8931a25a3b3a3abc9311db2026c76a84b501c6117465e80ff01f23b246a48e4b0c9612243ab85a1289d24c604d8ed5096a1cac07180cd019244fc8748ecf1da6111422e8089090600c465e80ff01f24af47258ec91a92371c3ab82c900ba0704821472b81363b540718c831da203fc07c80610962113c7648d491c963b3c04189310d8a1cac76d82c90da206fc0e08e151cf6371a395c0ff1d92026c76a84b101f2352449886c30e4241a402589770e561b84769472b81fe3b2430f8ec72c6e1caa4bbc09b1daa12042428ed312e70fe430f842d1d8e179c9048e909263012c3ab88c18902121476983f9189d1d5e3c0872b84ea3a42063c61f1d8d026e07e81011a9232f4460916f018e3b6c0808cbd1c9603f46a481031d92038c35b86b90d761c84362872b126225cc76b89771db2) (ReplayFast.packedGroup 6 0x46a480f9002a06ac00381650f520c4c026837c800f00046a480f9197a016c07d8ec9000e3b6472581c501363b542d0800b0966003439580e30192012476380170532427438a86b70d7a1b0476686f10e3a0e5c0fe87031c2a0bac87b404980b6071425997030d76427200bc0011a9203e465e805b01f63b240038ed91c96071404d8ed50b4212cc006866d0cd219bc07180cb182a085c14b972d072a3854766808507b240d2000c0071db2392c04d8ed50b4212cc39580e30106005c272873b0e721cfc36286f100924f3404c8001007e00e48be8e91197a09bc76482e901390126725800b019206ac0d684ea802f026c76a84891d9e002c04d8ed5019a1204242870b1da5002e003800d0cde15d400a81ab01363b540038ed909660034064811b2e1a0684766839b06360744763800b1a9203e407d8cbd1d92392c9a685a107b21bc4c2e81650f51002e006801503565c34766811b019206841cd8ec7000e3b640e8809b1daa12cc071800b1d9203fc65e805b0d7e5812005c00d002a06ac08d80c903420e6c76380872e1a3b3416680071db2074404d8ed501c6005c65e8e4b0b42002c1ec81fd02ca011cb2d401781363b540038ed909661cac01c9612802b392c00a8d4901363b540038ed90966003439580e30b42005c76696951b8e012476780071db20334298898080931224a138ebe802f001c76c81c501363b542d080151a92003407180c9001607dc9e6816507b23b2407f8991022e0572005c0071db2071404d8ed50b42020c259872b01c61bac379871d09ca1a642428edb1da6187c166800b0e5e0184768401581363b540038ed90966003439580f901f632f47648e4b00b60054b4a8ecd07b24f3416186ea802b026c76a80071db2392c2d080f901c6371c4c896990dde1aec2734007801a1cac04d8ed501c6392c46080071d9e005c65e81150e0200f435b86b90d7a1b8c36286f101d6385400a8ebf104e07dc6a4859b01f61644764856107b20624766810910050056a2080491a9201340068111000e3b3c00b8115018e1cac04d8cbd0e021adc39080151daa03142b08ca71da60ffca4b95ff2daa04fa075c0071d9e1cac04d8017022a32f438086b70e4200540068ed50192046c0d18e930fe901260038ecf0e56026c00b8115197a1c0435b8721002a392c0068ed5019206b421c8e151da6046c0d18561194d005e00a80071c96003406480f91a92005c0d68e15023657bc8cd81a3008e051cb2d817b0f89005e0038ecf01363b5407c8d49002a003472588c11d7e1b0c37180172d2a5c34a208dc70f7e385200bc0ff002a1cac0244015802a005c05fc0f90375005e00a8e150356001c767800d1c962304395809b1daa038c65e81150e0200f475a86b70d7a209c6a486e30de203ec0fb8ec90b360f642c88ecd0ac25a540c481091b8d00560d580071d9e003472588c10cda19a4337872b01363b5407180cb182a005465e811500b61c0475a86bb1a9203ec06380a101463b24b9692a91d8e3b4c2579702802b06ac0038ecf001a392c460866d0cd21cac04d8ed501c6032460a80ff01f23b246a4804109123afc39186c90d961b3437887170e3a42f476d80bf1d9a0f6416381fb03ea0bd40b284db002e25dc4a84007801a084c65e8007002a3b5a024cec91c963b341f28956800f084c65e80f91a9203fc764800d1c962304395809b1daa038c06485a3009206ac0d684391c2a3b4c39195ef095e03ac1c4839b0002001c0f18ec680930ea41098cbd01f235240068e4b1182026c76a91370de61c74106804907ee0fe47688ed3090a456a106c09b1daa0ea4725800d118244dc37686c50b46084c65e80f91a9203fc76480e31efe0264106848507f23b4a460c1c303823b34401d6951b8d012607c8d49001a19a433780c5182a00fc748811100910ea6725800d0cda19a40648c1502ca05a400b8dc6842703344018dc704263b5c29689808427392c4018dc7038201ac08a805b001a026c76a80e3227e3b4425883a901f63b2410986bb2e063b1c10b88c1011202147698e150236591a460c00d00d6392c89f8ed1075203ec764805b1006371c0e0809b1daa12c4071811504261aecb818ec70cde03244608ecd11a63b6c1ca92a728c523060358e4b227e3b441d480fb1d92026c76a84b1022a016caea86b709cd200e00680c9022e058c189831d06365a5476690951c9605cc9558ed7100606acafd97b72881200e0e1809b1e4a3b523ffcc1502ca005c4c8420d801a032c062829905420a747488ec7041a015c9d982968feb15843fa4723801a19b4334866f0196305414c829d0e451fd66538ed28e475cb476344e7997a084e395909c80c700840a3401580420444109400d8ffe3b3c2738ed70fea32f43918d491c9605b404d8ed50b4603ec764805b001a1cac07180c9018a30540318ed10962005476d82c90c965c4429695f90e72371c001803b2baa1cbc8ac8e911d9a06fc08683511c2a43e47fa856d22ed00562738ed70fea32f4725816d0e56427404d8ed50e4635243ff8ecf00a2139c76b87f5197a392c0b685a301f63b2400680e3182a1af437880152c423b3200ac0cd01920314a209657224616f42fa86a7221e15b400a47ff89ce3b5c3fa8cbd0e463524725816d01363b542d180fb1d92003439580c70e021b0438e97110eaa)) (q (ReplayFast.packedGroup 6 0x352204ec09d0356000402681b91c2a02140df813524f203d40038001182a32f402d803d29f2209c35b86bd07ae1bc40fb84db0e5e0b041758ec9060a0acc98741f582ba0004b3b8cbd01da07d470a81fb03fa1adc3908fbf09e213e48f98ed9098a3b4c768848129bd07f60618ecf02ba59dc65e803d000e062c03941fb837607d60618ecf02ba59dc65e803d0356001c0dc8d4903c6026436386bb031655720f1c0010902121c27b84f320923b4a024c15d009215520c5c15d01863b3c000809d0f463ecc76a415d809205749e38ed682bb3b5c0618ecf009200040ae89131f7e3b540c581151da20766304914a8317163c2b08007197a53e435b8721194e3b4c26694930b2d057676c8ed71c96030c7678007000214a476890e91da60fcc25c815d197a00f422f80ed00e6494435b85610e421cb42338ed5090244d20aec049122605bc2958dc68187030c768815d1dae062c0d1c5291db1062e0ae80491dae030c768840b00023efc76a84550a4e392c2d18519164105760ae818b093601242aa8c15261d062e0ae84810092155c72581731b8e000408d8cbd0aaa030c7688c830a623b640c5936307f60ff441d95ea83173b4476a84b101da001c2f38e912af61adc35c87210d8a1b8476991ed19163524aa88e1482bb000408d80490a76030c20584f11daa320c28d93e2823705ec40241118bc651ea061c0550092305487d80c301d651542e2947b0cf64f1cc12400b822604441fb8c15001503ae01095fa8187012402a83f7085643ec93b80c30092015487d85e307ee3054a3d85ff0891030e024805521f60fdc11a842b0ca203ac70a80850902001c01a814502363b5cb128edb02ba05bc13c8e4b0c1644f46e38ec9292a43ac76c805d0592030c76a415d9dc6589476d8e911dae08041fb84810bae32f401d815d0c0e44f4c2f88751db23b547c9859d0e51057665e8e910902001c764958b0df21b046a4871d093a43cc76a411b809206ac0758e15000e000489f96cb02e63b6465e8dc71c9603b48c08117928a1af40768007209e3a42075c049012f015487d808d021e472c1fb842b0c66025c0dc86072bc1025e02a90fb07ee10ac31980211a95012600380491daa025c76b81171da2046c6e3813302ba03ac0c088fa831314ac0c440eb822e3b4407583f700923b5404b8ed70b3a062689e8ed881d7057465e80491daa025c76b81171da23b3c075800729f21b0438e875513a905760248ed5012e3b5c08b8ed10236371c099805d1c9603d42d181c110520624767815d07fe019c1ea8ed28313012476a80971dae045c768811b1b8e04cc72585a31052070407a805d07ee057613c8ca51d923b6cb8884b505921ac2099c05d0002116c2308ecf197a09d413c962529e23a447648edb025e392c07b84b50592192c2d181c10ed235248d58481092e1f8c0448ed28237025c76b80491daa000408d8461197a05bca78411b812e3b5c0248ed5022e3b440998ed90b3a001c47d812f21d2046a099d13f0f8a3f4208dced31db2472459492b92a45045e04b8ed700923b5422a8c150a5214b407f8ed91b8e04cc091812f03b6456472585a31056163c3e2850525c660ac59a859709aa3b6c31d8134822b14b407f816f1b8d0426003955d0d7a1b04378871d0a523b6472585a3222e456c70a848504a63b4a07fc5290a5a3b6484c8dc681d7168c725409781d6120404b40eb80923b542918ecf013a144400380ff02f603aa07fc0491daa148c767809d0a22001c00094f101d732f401e94f90d721bdc9e78417018f3b441f989d4813b000422e96cb1979025e2918ecf00923b5428880070002025c76896cb21d232f4769845d007a53e424183f30139025e2918ecf00923b542888001089e0fc404b812f02e605ec0588dc71c9632f46a4803d148e122404ed2ed0d71025e00387aa809313c402480971da2019c123409780923b5c04b85290e6a3b6204dc16f2189025e0248ed700eb14b46e340498902148c7679677197a14440008e4b00923ecc3d1404981da00f400380730d721bdc9e784171da20fbc1234007800e392a00bc10d0391002e2fb8448800f05940038cbd008e000403f400782ca01ac4c8810d000e002c0af815d1b765852005c00700d605b476b89271db2264408680ed02ca3b4400b8e150092002c00685110a46335476787a3007a0fc4010813f2cda01346a481ad04821c7c2448ed309025a0c76a400d8042050a005c02103b20e7c086806b03923b3c3d193f31c2a081c76c81bb0a2206ac0ec8ecd01b63b440e280ed00b601ac006800b07e200f40ec8ecd010a0714076805b012e110404d86b900e9026e1058e9107e23b3437b84190bb21a642f940978e4a1c9c37b86d3279e0b1c240923f1d9101260358882802f01ac1548990800f01ac0b68ed7124e3b644c8810d01da059460a86690cda001c6a48039002e0d2c18d831d062607247678049040e5f6c54a80391db2071407681ad04823b4c76680391db2016c0068083052e187c14c8edb012e0b548214049a96e38540d6824113a9005e03590e1132100560108144800f01ac493899101da016c0b2800721b6074c70a81d91d9a036c0268ed9038a043418d831d062604fc0d5800b001b3b1c1668585071602140c586e92a65002e9818296800f19b433487fe80030314064800d0cd2) (q (ReplayFast.packedGroup 6 0x166c00381f71daa16b47258ed9038a06fc76984b907e6121c1008e15041a61740ea82070e6507561eb8ed3012e119c2b0933703aa3b341ec92eb1d91083600386ef040f1aec8b74201835a09020fbc11b00025b2c65e80c1095e27520aec15d1da606fe874811a82bb06fc76a8001012e5b2c65e811b095e0304767852302b906fe0008049023630542d984c525c21a5a0d1c0010092025c60a9385016218dc0d187771da9068e000809701624e1408d84d70346148cb5941a389ae000404b80b1270a046cb5980970236057600580ea8237000402496cb197a166c768811b1daa320c25880f101823b3c291815d09021394063c0c70e7905760608ecf01e2025c024859b000e00048d594eb1a920fe4aae8ed30d821214b0b411b9da201242d68ed902363b3c0ae81730a62371a0aec09729a235242918055009216b476c8e4b000e3224bc78141092638549738ed3035a158c446411b8092392c2d68ed9038a0004b658cbd01da081c76880610b36001c229803d00e61af435d85310de2371cc2e8173228a1d8c76683af0da5030604b80490b36001c06194f92146415204bc0490b36001c00081ab012e35240dc8e4b1c2a06fc0608ecf02363b5407a81f70dde1aeca7c8cbd02ba5b2c76b415d8092025c6a4815d000e0304767811b1daa392c0dc8e15037e166c0d580f503ee1bbc35d94f9197a1bcc38e86eb0a76116c2db82010346045476841a383463edc27284831da5080600380c11d9e046c76a80971a92392c0dc8e15037e01242cd81ab01ea07dc37786bb29f232f437686e50ac21f14ab980151b8d068e25a84af1db6068c769415d800e0304767811b1daa025c6a48e4b037238540df80490b3606ac07a81f70dde1aeca7c8cbd0de61c74375848102ba3b5c2db870508b6139425a8edb0347340c30f8ecd050a3b1a0aec00701823b3c08d8ed5012e352472581b91c2a06fc024859b035603d40fb86ef0d7653e465e80012d95046e0608ecf012e352472581b91c2a06fc02481ab0b36001c0008c15023632f401e80ed03ee1bbc35d807308be1e8c76b84c509ea127c3bb411b812e35240268049000259dc76b811b098a01fc0b78dc709ea305424f8fb50401046eb3b8ed7012e35240248c151da2046c24f815c823759dc08d8ed682bb3ed40d1411b800214a4aa78ed88183025c6a48e4b037238540df804d0356012400080c1093a44ec0ae8cbd0236026c76b84f51b8e131c100c52b1db10576768859b000e305407681f70dde1bc435d815d1d2255ecac584591d923b5c727877682bb43fc24e8c1505620ab415a8ec91d8e081c9a640c1812e352472581b91c2a06fc0d580490b36001c76a80f503ee1bbc35d80c102ba32f4641909c82bb030476880490002046c76b85b70a5a371c0b790988183025c6a4804d009200041fb80c1197a046c2db807f229a04bc30390fa8183025c6a48e4b037238540df80490b36001c0d58ed501ea07dc37786bb0182427208bc481092e1d5c27240c1812e352472581b91c2a06fc024859b000e06ac76a80f503ee1bc42308ed70a46045a04bc0490356166c04980c11d9e025c65e8e4b041a3b540ae82011906118434983f71dae148c8cb94ea82bb0394003955d02ba1af476c86f1106d08361068e151c96025c65e80c11d9e012460a82131dae148c3bb849b0bca10a2109c08d01ca06ac2cd8007000244ec76884592aba1ae435e86c50de207dc2cf81c31db23b3426390a122ca3b1c17b8ec8841b024c97242018b7644fc6414097840201240608ecf0002046c76b80930b6e06ec0eb80970dce3b4204bc055012e04bc03f420181823b3c000811b1dae026c6e382011da20fdc0c4420181823b3c0fec09b1b8e000408d81fb8a5a3b5a060c0c101ce392a060c0490002030476b81fd1b8e5b2c020840b0356166c0038001197a3ad476a8e4b03f65a620fec0c11dae010420580490356166c0038001021a05cc84a8ed92d9632f475a8ed51c9607140fb81fb8dde1bb435d86c52aba02643d18481246503062058c150a7607ec6e380c103ea32f400a816f21b60b2c29241f59c2a01242cd800708be557435e86f1023b445c72540c183f6371c08681ab0002074c72580c11da211441f8811d0912121c76a8ed3209207d465e90651db215bc808829326da45620fac16f296d0476020800703ea1c7c65e851100290306725808d03f6371c0868041035601242cd800700023054060848101321b2437881f7038a070c76c8ecd09a2481c8a2969506a25ebc09593f50dbe047452440c19c9601040d580490b36001c0fe80990d861b2439086f103ee03040e28ed92552583476941fd891207f476a41fb8a5a3b4402480410356166c0038201013207ec3644201890e27520fec4c5000213d20fdc6f12d32392a0fad55d01ca45d20f1c10d004257fa0c5c0f5000e00040588481092e3b4c257914682bb03d400380392aba1ae435e86c50de20264910911709021d2200ac10d008e05bc00a40c7997a001c88240c380021204244809d81623522024ce4b00020574b6580490186062c04e40c381863b3c00084810162352424481e31da902760618ecf013a0fc4063409d82ba001c00096cb197a030c767803d01da01cc35c86f70a763ffc20b404980020574b658cbd0092030c7678007035607d476a809d1d6a) (ReplayFast.packedGroup 6 0x1d0a154c6771305056e2e6815a852f0e0c2a99788850b17b419e426fa1b6376212dd51b048b09fc7cc423b848a03fe120860b01fe096c11d95d707c60a5c31685c70c0e4e84598819d0c2908ee14b83bd15c604d4137823b050a26b211dc62d2bae171c11d81090f650a5e3038b40850b0ef49cc8ae284df04d470989ad0c0e09ba12dc0ff0c16096a137cb412731096e31683bd0cea436207fc60b04b62ac409a8607078651cc89280ff15c5096e09e86a9026a2b8c64f92df2ec10916120860b14c509061208add01aa27fc1228a5d167e3c3412d424584822b7406a926913fd09061228a5d026a0904137424580420912137c6af167509164ff824504b73f4c5554245848a0e9409a912504822cea129c30904524b5c8778fe50982071440e4245967e3c3456e81351cf2269c9cc863b1b5e2cea120c609167d08d654383ad160508ce94c84110b7e258a109ca2b0c1627f41098a27144a5114514422fa3f6025a109c609145508367cc87612731042608486aa840f2b3c3058acf0c122b245548acd288a2b2a100c3b90c9d07f60c98d0e83f759b42a796e483ef23840a98a4483eb57cc1944129825226320f1d269037f22b445d81bf116a138c9dd9390837f22f40df854d03c622dc30488b903ea199cb4f852483eb22f40df854d0d46182494e88a9117222ec7f686af1155078e0df88bd03c622ea0dfc8ad03ea22bc45d84df274606fa0fac8bd115a07d445b91fb116107d645881f5115a14fc3518605117207dc7fe88b283ef171c33041f5916222d492188ac83c71a8c2a681d50c0a22e20ead2e90afa16e20dfc8b90c1222f20d1d2950a0a030caa0418b916243bc4624189924a2db42a58b3083030084502415d8b9217a20a5c3c107d505264ca83ab13390506147936c802f05cc00b4133a2ce0e72094c7671521047601089e282372a64a8a407383765a0407e8072822f15c47d3411584761aaa084c5c72caa08cc12295d908fa00d207fc3a52d6903ae2779004818f060c9ce40c3809a043c0dc813e818300ac0478019012209243188628813b00cc00f824881375414673409796ea025c04e8aec812f0f5c0608b7501362dc40108097142503063048b74813b2dcc352879d0702212204dc60b16dd025e5b98aed27fa087411089b924d229c4a398abb06362cca03acb7116e6025c4dc807516e9025e0109393142501d65b8863b20565652039c49f25c247ba031c05b08be03b480e807480935ea42c7400b80360c8c8ed80ae800f137411740018002012404b811b00163b3c0398ed1000e371c08680631daa030c04d8cf5197a04740608d49096612bc045804d270a57fc76c8ed302820ffc1b185dc81371f142db81db079d018e0398ed1098a11140398ed10016046c04b84010a4a0422003c00700c601cc7688049023616dc268915480c7001c0188073048e3b42003c0731da2002c767811b1dae025c003845b08be3b5465e80470042051c2928507048d001e0a580731da2002c08d8097009230540318e15000e32f40238021028e1494333866f241e16dc2689692800f392c0058ecf02363b5c04b80490b36001c000806b00ea060435e86f1222e3524045804d270a02c40a0813f00ce5fac094406380c63b6408d852b1dad018e0a5800b0236025c3e08ccf0a4a026c0c0804700c5026e0a1814100a63f3203ac03d2c3501ce08d8ed700ea012404d800b0236149408987c50a223b3c76b8451012e166c00380012572392c70a85291db242540b78cbd007a03b403986b90d7a1bdc37893cf222e120404e409b812e031c6a4809b03c6371a063c11b1dae01d4075800b0126031c48640eb82363b5c0058ecf08a2025c0038001016235240758ed3090e026c6e38cf5197a3b2caae86b70a521c8476c87df1c96076c35a40eb8002025c0588d4902363b5c03a80c782363b5c0058ecf012e33d465e85291db2547c0fa409b823607ea005c11b1dae025c024859b000e00040058ed100c2031c76a94d11a92020c0758ed3096e026c08a8cbd2aba039435b86bd0a5214b407f86f11db2371c26381db1c96177488b8e15011a052407097af058214d4766411580163b4406381fd1da9026e0058ed1018e3b5408d8ed708b232f404d807481d7000406395e71da9031e0058ed1018e03ac39e40c780163b44063811502363b5c725915b090253aa08ac09702130084b7240eb82363b5c22a80970092166c00386bb022a32f4aae8e4b03163522063c11b012e0004063803107f2019c76991ab1a92121408e80eb1979031e768811b1dae11540758cbd01e2031c078811b1dae115425880490b36045c2728d4909020422075ced10236045476b400b80aa046c76b800107ee002c65e807f02de06246e3400b801644ec76a400b81d6352400583f7023a12147e38ed2823b001c08d8ed708c25574360871d0d7a1bc407280970092166c27284b3095e3b647698e93023a3852075c11b1dae025c00394d11daa03ac65e80f108c235f408b40eb812e534476a83f700aa002c0458035000202c49c2811b1dae012460a807f01d605bc6c485b72a925eac2908dc7229a04cc65a948f04b60cb208bc09729a23b5400080b102363b5c024859b01e2118408b411b8236068c0ae8ecf00aa148c1fb90fb29d618cc739415d82ba000402496cb197a068c6a4803901ca)))) (q (q (ReplayFast.packedGroup 6 0x1ee2275c83d09d5125e279849709fe1fdc43144ff80421fdc27f876b24ce212c35282a7237113fe3fb80750aa2212c921882489e7125c42c84db8a060214044856a892f125c273879b10e2136c0ce8847236a221a26dc02109b61f32275c0210f99139e04280830369139683e87fc89b720f43fe449780420a9c3ca4487851a18c49bc87d521e2189a242c75f00a63482220c0df1b7d10e600c96e88857372c9ca4419811e024406880d322d10ffe54f83fe882f575c31a8a57113e00d21ffc86f06590c66056831919a502fe05f807e85e704e409380c305e60f9e84982be873700cc31885d505160e6a1dcc035276656321d4c0911a8d0e6e31296ed0c510306aeb80c0871f03bc1628fd712bd0bce1c7803485073c4479783d91cbd08b63e0894283fb032c84b4075870201d20e3c1bf1fa60cf203ac3e700e904fe0b281530876151c0e390db1c0101d603a81fd004201d4a9b8a0d027e3bbc09a41fd8042182c517407587fe07f41f386d90c1604d411684170a7e150c03a839b077108b61f386a5026a182c1ff813f0d1e199433386d908320ea48a582f3012e0a0c11643a987ce0ffc352860b08322de409f8135087607f41d4868f0cca199c36c8f7d163a0a0c03a95b70771106609f83e7026a10ec30583ff0fae106480d8f4b0db2112491a834288330ea41f386d91efa452c1798da11f090ffe1d486a51b8107f61d486a50d1e199c292832703fa5f3c48941fd864e5f3c1f386a507520c9c34786670db23fdca7b81fd026a433c8a58fbf29e22a8a0fec14303fa15d21d4c3ff07ce0c9c09f86a50d1e199433386d90c165154120843b0ef224b41c1841707522e5c6d08f8f219e163c7df8dfd1f7a3e221d4d789075257ea20bc5430a7e2e5c1d48b7887ff0f9c7fb9269076e21cc4c543e787ce04fc31d87fa87cf04fc31d902b0d4a0f9a1fec49b09e10e0e1c1955487733fdc2ee82f2826f11242258033026d0e6e1dc89ab05e6131c589413f8c161a9436c839b027e0ff41ff84170832274c2c1878b2365106635286d9073604fc1fe8ff707fe105c1cb926914bd105e5ca89cd166a46cc1d29311170a47ec3e2809687ff0ffc4398b9487ff21cc5cf839704810ff61db840b027e0e6c352868f0cca199c36c860b07fa0ffc5cf82410a86160c271927b27fe2d6c6fe8b8a87ff1d344e989a90a86160c271927b27fe26cc6fe89c687fb2e543a689cc876f1a9440941fd833207f209fc3b7027e0ea61d486a50d1e199c29286732dae54244b38d09162504fe352868f0cce0edc1cd83272f12149402a813f00525f2a1dbc60b076d0ee617986a51fee1774bc4868f0cca1b6486a87e71dbe09e447343b7876e1a943478669250e22021dbd78907361a9434786d91fee0edc1dc8a8d15a20ed434f857d05e50ee61dc894d061213fc32d832f0bb214621dcc87307724ce49348a688773199486a87e713264a7c4e343b796ee1a94339815110e626f21cdc02107350ea67fb915903b60bca1cdc6d90c160ea41cd8a170d4a1a3c33397890f8e20cc57285d087530084352941504250e6e01086d90c1628048fd8a2c85e71a942dc4283a71237f48258b6a845b2d2c7778b7883df213c92241a18cfe08b2085cfd31445041e0108a3681633f4c10340638042084a02ec0571571003e2c1859b0736120427093590c7618fc320927b0d3e5af42d485450a860edc0f791b500ba13c40d5838900c602540d68e412346382417990450e1a003c08582830725018e24084911b2a018c67d8d0680bb12040d583891cd6433c02e8597099a134405881ad0922102c03197191b0e33ec67e40b18162041c8d18e3f20b238f2083ce0520b237fa058c52d208a38f408381a080bb12040eb81db0162369402e9045036a003c08580950e1102c60d581ad14b202c468f439b87720e6c30493890b060cdc8e2915307524a7c4358b6887534a7c57d89211c6a29fa1cdc3b90ce60e6c31783a903560e242cd847707fa1f9c335866d0cca47548678fbf16be5a221fec4770ce618bc2e682cb0cf620ec33785052d1213e4ac8877c87730e6c9c483c307720f56b7983cf8c724d621dcc583253e4ea459843a98b064ea41cd858327121a6c31c90072a162cc43028b2c87370e6c30485830b362c7c46c92f087370e5c9c48b1a872f160c9d441f98b8e07e481485cf0e250e1e0108a16870700bc01497ad218d0d36010834c867b238430488dd11be0cf49c4820686c70dbc3058064867b0cf41b188da867b0e0c01081bf10e60cf4470438391ae0cb41c188db082200840df874d112a18c411988de87070cb446b88e111be137c9d1860511b90df6318823286c7182c470435180420e1a1a5c02100c90cf619e86a30ce63eaa19ec32d114a1824a2288a2865b04d4481860b0ce60cb43528151112e03540df976b04810cb6471832d0c121abc47f432d865a225c01081bf2ed608ea196c8c311c6008419688d5075618c40df82b987b641ac173821d22660ae2196c6310ce61d9473c8821074a22247f891f711f50c4e2c086a082230154b36813f02224dca129c3ad26d20f74177825285ef13540244109abae0422099d2870265061e1fd818685eb18c42a042eb8c6e368a174c5d512b506760ce8cba859b4bdc80742cb8c8a5902161cda712f10ad61018f2a856701344a442b18076) (q (ReplayFast.packedGroup 6 0x1f8442183ad0d3e4f9c94440bd80aa203c05e880b033a201c8da8816817b1fdc40740a1863602040428089033238b41d182950c425a04b8a405581420dbc02a80850112020c6b681b91c59028602a80030112020c04383cd014202f43d087d1075a3c146bd87f905da3c6c16b9748817b15bc050c085017901560428055014202f63f490770fa5028605e857d00aa15bc96b87d080ab02f42be80030042028402a819681431fa441e87bc80ab167c001805505ba02f464580850ade1fe417683db27b20e943ae83710ee2388c10b94ba80ab02f46458085010e028402a87e9010a021c1e687d3076a3862050c0bd19160214043813b01420f343e883ad1c3104ee2be948c817b167c04380bd0276395c0d487e903e61d7411883cd0fa20eb4783423186e23c020d4c13b010e02f4a4681a906de3c020d4c087079a1f4c1da8f06832f1e94a4687a082332a8477e40bd817a000c09d81970b3e046430c86730d2e1884ba592ff0d121a2c2df8f291cce168c7ad41198006187c09d81970b3e02f497f80831b0236646ca811909c613843258d6529760b5c975801d0c12325c77a8edd103d065e310861f017a130c001959109e213e406590bb1de902f605e861f017a000c04280830c32188409d8d2d1c8a47cc720974b1c4a192c40b948d0ff1063e24a91ee8277160c2cf40bd810a021caab8e2123e6387405e867300420a9a05ec59f0b3a1a2470f40a1810e021402ac36f1c2d000e05e80a100aa34ac0418089010e355409d80031af644c485040038112015404180a100063644156819680070284041808900aa04ec69580bd000606a468e82ad1b1e14c46c285fb0106022404393eb1aa902f6001813b0142015415680830112037c69581a91a3a363c97e8d7b017a134c2988d84817b0224041823080ab0ab409d8003014219cc041805501be037426784cb07a20aac05e81a92422325c31086710cfa19ec17a84331f3e0bdc2954055855a04ec00180a100aa555c04082ff2ea24a2cbc0818f05e50bfe04380832aae06a46898d591f6e14c4b7d42f388ea5b7a155c0a12aae04ec15590890e310aae04180a1010e356c15682aa80ab0ab409d80030142020c30f80550cfa19ec1e6843310ea3e7c05e852b03520bca02ac13b0006187c3398055239e02f49088c972db502f615680a1010a020c9904055855a04ec30f80a1010a020c05e91bb26420d0c6cd8631019202040c7803500aa0c62179c2f705e902f6156813b000602843398fb708fe147c01882f3035252cc17a856b017a203a17bc0830d3236342988d2285eb020c18b8d8085e70ab409d80a1010a020c6968d2f0d3234a41a08d26855b000c2c742ab9ab21a646a842319b22065e34c8d8e8277028409d8081051a4bbc7bc955682770204b87828d2aae0644bc040038142469400180a10276064c31b80810112020c04384770e22129c6aa82e1099241c414580e1219e121209dc4771a55046608c8816800702840428083010e16fc2c880031a4a46ec6948119236a176208cc3ab0ff102f61d582068007000c86780cd0c62065c08c80a1010202f42b9847d046204ec14582ff090904ee09d82bc846315cc23e86310ce604ac69083e70516366c7dc82ad057902f605081930102022404180870cce19bc2b88d551b1e0a2ca5880bd02560d6a05ec6730112020c68e85312d263612001c0a1032618c404080890106000c335856d0ae2363c4178d85017a52dc2988d1c817b020c04483851ad9000e04080a1017a04ac00140bd8c62065c0c9815b017a00d41f3828b1b3652f41ba9644817b18c40cb815b032600cc1b28f80800718c40cb8193023202840d580811e160d34001921900a604ec1188a9b0d6611f417b4003800602f4040808901060bd4070847b1a3a15cc69c8c730afa059c848948d0eb904ee8fe9218823302840408505025e06ec0c98197023215cc23e847b05e604ec15542f3823206ec0cb80cb0a0a15cc23e86310ce604e454d815b05160af4b2282ad8cf63fd2155c63101c204e4179815b2979046631881bb032e1414645804909aa366c09c86b2814302140438119014215ac1cd880e814306e405080a70556476c18d83150fba49a410942ab8102021404391db0c621f54146832323e661cc70e83a122c6383c2d08e20823306e405685b309ee0aac40b8843026a137408c83a5075a0eac3f092c10ff1046605684f70142029c0428089010e38fc70e8e3705be14d408c84cd03ba57c2155c0ad010a021c2e985bf0b92179470e8e37055a0aac16f94cd0ebd1796042808709c20e443f745c9815a172427085d987561fba2e4c673010a021c70e82af0d2e1a2c71744f7a3e613dca6145bf810a021c3f4907d00421ef22dbd1b5100d16ce2e9859f901e16460428087073515be0428087072115ae04280870fee202c1c887f08a83056cb2a439b8722081a08dc0a1014e02b42e98191032a0a34633811b0736056c7d04535810a021c8da881707221fe2295cd4d1b3217bc6c544ff804213fa293c60b102113963058878892f125c27280d50d4e19cc153c2a70d2d13fe15391f889cb1394279c4e70f35139624b8081010a021c27984ff00421f34a35865f09ca146697783018c620a3418044ff8f72125c47b887d00420da43e693450fc913ce24b956505ce020c04382fd054a) (ReplayFast.packedGroup 6 0x138431880ff0c9a18ec439940088570eb47f7425b8d26096c07f83811025096e07f80d50d260e0409a825b2a6e18b44fb82410b6e10ac10945b781fe01d42a685b684b7096c07f86090b7e090459385bf048203fca9b80750a764e4c4cf9293082a26842a689a5274e4e422e9c5bf0481172630480fe8b7f182c07f45b781fe01d429d80d513ee4cb44fc425b86d204d4316824101fe18c4a9b836b0d26096c439899f0856269212dc0d501fe04d4a9b836b0d26084c21589f68477096c1094181a1d220bc2e696c681ff03fc0c040038d5e000a07fcfd3156208ec4d6926914c60c6c07f8ae3223a2cca11dd26910e608ea07fc0d5140a16dc07f85be8b6f035450285b710e626b22dbc5b71562035450292692b76298a2dfd26914c516de06a97748b4f09c42d345b3811e02448b945a186425cc202ac3e300a907ce77881f31a82357205cc0b9237d0fae1f583e924be42fa2cfd3990c7602a22cecd011c06059c741459182ca07222b7c58312d115b638d864c8ad708a496b84c1075a0c241ed83dd21de3f9407981c5081914d61b893c88a572bd427fc4ff0c122bc228fc0f709660dd227fcaf509fe147c56d45278c76170442f895f0be5147ea228af289ff182c577415d883e057227bc50721bd13ce13093492f2513ae93e809684a7197c33a931e8007000c12944e7800628ea158c00305611396001903689b7000c81f44cb80064daa250c0032cfd125e00195d4892b000c469448580061d0a23fc003207110ce0019526884b000c387440d800620720a6c0030299101e00192c487cf000c77543b580061b521cdc0030da10e4600186d286eb000c36b43658006427a1a0c003208d0cd60019040865b2a9c10343198b9e190c26495e72cb90c5e63e883084b74f04a3840bd89c24e6c05e8639043a096a17fcf7520e50bdeacb83c285eb184cb2b42f3ad1e104450342f18aa201d215cd383143d0ab634687ea8557182c48f42a78c162e32151c54925a908c62a68074842f182450f420d90ea208a100c4f11bc107e614e82a11d2d07ce7789607053e3a6a0f3c69107d644620d9d3f3028506be33b86730ab506a6b458335224d068e01081e682970f040c8814b0376548491f83a0833b060c7f941198ab65b32084cfd315ad02860508118817b1384b14840b0e82126432640a1814224cc05e8109125d028605088f3017a24bc3b9892b033a404c2058421102a146c48d419d926602f4497942925d202a205ec021037e02f431885d705e20cba08ac6570bbd02f605088f300421e0c05e838d11a102f60018933014200840df877f017a17341e1861d25d244949d19393040102f605e833d081a566a05ec0210bae028447980bd043a54bc17840bd804243bc0df40a1833a183405e890f126602844708115114e4f6c196419d833a02f44998021037e175c48793fd065a0df417841978c620eac15c40bd817a0466050833c817b24cc08c862f017a249401081971236068c0d488a7015a5324ba841a9a44a0e941d0839d030619b47bd91ae83470464010878304fe0a3445382ed0546489410e82f1074a58a4212841d1909065e3c18197034624ba0cbc197114e008443981be832f04641469751043a008419781be823300840df819707860464497887310be229c10e91d116650466499811912361e0c0d1c5c707c64774453821d0419065e0cb819d8c0e24ba0cbc021017a06fc43988a7051a4744c114119804206fc08c892f10e6229c0c7c32b16ae0cba08cc0210dfe06fa05ec021037e02f4497811910e6229c05088e114b60cbc10e8844823302f449780a111c200841eb85d3033a0bc4487905d120502f649980bd0213243c30383c3147a0cb205ec021037e02f437f891a817b008421081a28153181c1e140a180423f4c0df4089941e250404a897e810f12840dd810f0391021609393b32e6200d2041c62f08e234643114081a23a1aaa02ac1092649013e14683e303f1000e24b800300aa1e940278083010e00843de883f0a4d000e0408055000602140d987b0810b020402a87b50102000c02a8085010602243ac81e9035d02260408055009e53ec3cf86090d5e10ca040c081009e020c04391e3107e1392040c02123c61f22001c49700061e2402a878523c61e5a02ac08100aa000c0428089014215a43c740a18366015424b8085011215a440540558006125c04080550f12205c0508a5b001e1fa2050c055092e205c2db808080ab02040d9808100060224041805514b61e348d88796810318c4027800323f2139c3c940558006125c04280870f0e0e443c4404f89e6000e001804f0f72125c40d8083010e470c443404f809e125c2e9800309b6218a027c0030ffa13ac001c49709fe000c05080bd09b61f6430484330d5e2182001c0550142000c1b780850112020c7168d6d032245da001c05500060a5418d867d014219cc04084070c424d9ca3d8a030a1d000e02a8003014200841b7831b0746065433e86730112020c0438efb1a9e101c6b18f01009e3a540c780a900a25a0cb14811910d21ec41108212831f021c339831b0cfa022477d840701020ba401a404f810e022477d80831a9e013c0c781190b0a2162050c0550ce6065c33e836f0141065e02a8003033a02f40cb87b110da50f43ee4197832e1ebc8da87b4832f022404180872386))) (q (ReplayFast.packedGroup 6 0x2f8425f82d506690f0602d958b0d6e0dd46228bf518a212fc24b43758cea19dc33c8429218e1274afd81ab2b161ae4362803b21962f3c8cc8bc4858f19cc01f86770ab603fc06b803b007e07840e9805902ca05dc7848ee7058e30e42298c45185631445fa81c309b50b1e33a865f0cee1a5421484930c45035e01f81e103a619d433b8679180603fc06b8c0708a630142148493093a30245e384b7058e005c5ee42c780b22ffc16386750cf20734b5886ac81af01645ff80ef0c023c245fe824717ba035c0b38bec848f19cc33b81770ab500fe12381e10bd6074c02c86750cee03fc194803f177e03a66188c5708a63134214849d17ae30fcc24826b183900fe07f81d300b219d433b825f17622ed45dc82c700c211445db8429092612742408bbb174e12dc01f80e9054225440e18baa84bf03fc02c86750ce619dc34a845f08b231246168429093a120415f8bd305421d1c0b2825e86532eb460384591819091e0e984c501fe091c5d682d7981a117c8968c04848f078433a80ff0c0217ec26285eb0cee091c16b84f5085203f4194835f80b22ec422f8c2a85af1a5416b8e7286530b6c22f8baf30922e9a16dcc1730922f4216bd5bd0d2a197c311424780b207842fd86010bd62efc6188c4718ca307402d80ef058e4aecc2486fd20ce2f5c39880fd2b7a56849198c5b189a12041f984bb08ce0f9c1c8856118c606f485741e5a7460f0a0f0c6752e9d074e139826503a630dc5d9805b00b2309c07786750cee19e400082c5128a0cc491b8c390902124c120809d187600e414c84b70e8e25445f981e103ca357a0e9cbb3007a074c6218059184e19cc33b82650002091c07f845f187e43a42aa855b187616b40b284bb18822fcc0e284a0848f19d432f865d0ce65caa0e9c0af176630e4072c45301fd02be33a86730fd901660e980af0d2a039473995a121d201648d086790946091c01886772dc50166057869521d2039473995a10946091c04986750cf2027402c40e58cea19dc2148277186e03fc0578ebb04ee117461e40af84ee30e413b80ff08ae30f407f845304ee01ac05784052b9a41c4aad848101ca1d1c120cc37093a2f320d9c67329e903960b281b2815f09c414c80e5048209e416b824721d244ec32c801f0bd601645d38bad176e2eec8f7848104d258ec5d78bc325765c8437e405985ae44ec16d8247003e00c408186730cee1a5413b82691d76617c73980af00b205946fb94f280b306ac2cd8bf302061974331867300b201bc1eb835f25d646241aa947f02c62f9216dc03d0076301216bc2790206101407f86750d2219cc33b82772b9a0b6c83895ab09925b3caad83e90b365f2c8bd81dd22ce156c4a3816526c60b5c5e98ba708a62f4216bc6750cee556c4a39363037a03fc80c81ab05ae2ee46038bf72f0e2f9a16bc2d7178214c45d442d788a630149658bf48483090413b8c3c848309e41ba816501fe19d4339827704d20ca430640e58a3e0a6404980e507820b5c20286951ce6556c81840e581ca09dc13c8241176603fc32f86950b6243a4b1d86228483024c33a86770d2a10a47398c3881cb024c07f86750ce619dc34a843503a60394229845708b20f046258c5f181609a4214855b094e059482786b72076187c12043c185ae101433a86910cee1a540818277060a5734838955b0c3e0fa425483c12cf64d8a28fc51f053e09dc611451f84ee3002202c695011e197c04886288483306c12092bb18c10eee620853117c50dd6339827704f202840d9c1b306e9074e13b8279176506ce33b867904b6074c08681b286eb0d6c12dc25b17c50ca62f58bb3000230040788457209e30e435b85fb20764aec621425b9766059c5f94241983631842f78c54826b30f422b8c3881ff04d407f825b23f104d60108135048217245004241826a172419480ff04822b7c1ba82f1106a0e36010838c848316fc1208329026a10142e48aad06360eec439907b13520e948db4405a2a60eee09a85c916690dd607f81352eb204d42e4886b16450ca62e4813514be0dd456f80210ad62802027c41910aa013a09ac3bb06ea04d431d8329004227b4357869d13b20e9473c8b188777174c09a863b06520a6442f93a30d3a1a6c10f81d1080a193c02f82d10b6e147c001902704990dd607f825b0f290ca62df82410bbe1e9c2ec83bb0a5e04d4194863b0c9e449431e82ef0a4e0ec481383748a5f17043d691df0a5e4b5a2efc241272617661dd802112f60de409a43bb81fe0eec3528381109204d22dbc63b0d3a193434d81d1080a193c16884328777265c2df824100425d6a194c5c10c7617c425e92e884b704d4010825b0d2603fc339910a84b70ca412d89ed07760bb4318897a877718c4194897b04b627b42ef9409065225ec4fb85b70bb20c6c07f867d0ce60e741cf827f0526185c0c1972d09fa0eec49d8c590ace27ea2efc25b065227b42ef86992731177e194825b244a27b22ecc25b065227b4318897b248e48922dbc63104b60ca401089ed13ce25ec1d5922502690ca62e9825b065216dc3178ad88b6f04d419486310b6e18bc4cf45b7a7320ca431d862f01fe182458d4329826a096c19386310b6e176400185df130a330c9128f9906520e943088a388bbf03fc1b7860910e626a4b5180ff134a29344d045d98c62096c43989968b6f) (q (ReplayFast.packedGroup 6 0x88442f906b07865e4456341bd8042288c0d9c873139506be2408b1681df03bc541802124d2288a0d4cfd3158d05fe77780fe81df01d407785530a9a05fc0d7926914dd05fe01081bf026b499c50840ef826a03bc0bf81a9035f24d403a41a985e22d9c3028b6b27122da20bfc0ef026a0bc407f8177072e2daa0bbc0ff10ce01d209ac58f0d4a00840778583026a27740bb81be826b04d4077417782a60e04c008de4826b04d493488c6826b0cdc934894a81df0084109926914f502be1d2940280b31754017829506421684b289322807f03bc0d4803f02fe30f402c8c27015e310c07f81770cea19cc33b8135098a30dc13a826d1802000432c90e9088a4f1c2f58c3b07de56c425d85db0dfa120439884670ac2016461381770a761a445f985b9099606f42cc417f81fe05dc22a845b187204d461b4177807e05fc13d817702ea06ca0bfc17702fe06a605781a882ff06bc01f86750ce619dc34a8281227e43a407f85ad0946156c0bf85db186d06be33a86730c1a17ac01f8275015e016413d826d1802310c5f18c41184e000426081cf09962fca0d4c03f0cba19cc136825282ef00fc13d8c3e815f02bc077c27b007d02be057803f02ee03bcb1d8c3881df30f433980ff0cee1154077417782020892077c555187d02be07f8059184e02bc61e80f7007e19d4339860d04da09d42f585fb0002300461c82c53092080c2588455179a0d9461f92b702ea2fcc0e08be2815f132401f810100b2309c33a867301fe13d413a80af0c1a300461c826d0bd60004c248bcd04824adc2288c3f0b5a05d41dd40e988b603fa06bc45501fd01de0dc96e4807f03fc03b80d7007e19d4339867701d22ef45d780ef176e10a42408177175a183410185eb2b5e612437e8ba70e6256848f88bb9177612c4370417781d256b2077c0e92b5a00fc0748bbd089e2ee433a86730c1a17ec5e184b50bd6116c5df807701ee035c5d7805904fa2eb412380ef081903a603b80d7007e016433a86732b8203a460d81772b6a317c30685eb187a09cc1238c0b17d256c481d86b7209e059c5fc4177807e03a40bb8c5508b2317c0d48273187906a633a8673007e18342f580d718360164ae080770cee302cad8903b0d6e413c0b2855a82ef19d433b8429007e035c60d80770d2a0fdcad092372bc22f5460585eb309103a603b80d70cea19dc22e845701d2305c60c84292b422514b12848117922ff461082c90c961bea074c45708ba03a41398c370cee251461c40e980ee117401f86750ce619dc306817701d230141fb936282ef17ac22b846108ba0164ae086730cee56c481d86b7209e05940bb855b189905de0b286730cee04d42ad8c56826b19dc33a84290d2a04d203bc0d7007e016433a86730cee30bc5d88c132b8201dc35b903b01fe117422b8c2b185a2514b12860d17fe56ccaa9407780b219d433b86792c7a30ac0bb918f2afe01dc5ff8bcb02ca309c0d492fb028602b4218417780b258f461586750cee1a5422b8429185a04d6ad08e7281df2ea40e08baa81af07840f3803f0c0209ac06b40e9ab92302a06bc13501fd00fe01f81d300b219d433980ff01ae18342f580e917622efc5d68177176e11445dc84c50bf618045e18baf2b62612437e8ba70e6203f4ade84f501de2eea0bbcbad177e01645d886750cee1a54214849d0902330415f8ba72b461e0427684ef0d8e569483380e12b620b8c5d740e98cea19cc0e980d70c1a17ac07f80e9098a0b5c33a867303a6035c30685eb01d2131489680ff01ae19d433981d30c1a17ac07485fb0c0205dc22f865f0d2a0d7c16d95bd0c4505de26280591862319460e82b530921bf45eb873101fa56f4ad084f518b63134077c4812d2d03a607f80590cea19dc194825f01d1035e33a86730c1a05dc16f857d007e035c0e980590bd603bcb91827d18022fcc6138f0918865714171803b01da0714164825118e2096c24240ef80b209ac12380ef17fe2fc461a8c1317c21304ad9833481df016c07781af17da30445fe8bdd038a130424a840702ce440a0d7c1af098212e46108c5d309256f45ec41af81de06bc5f78bdb039e10320d7c0ef038a10346108bdf05920cd20bbc2df007e035c0e980590992448c77384c9224619cc33b80af0bfa15541a281af02ee44420d7c4c9224617ac17280590cc606bcbb683cd07a637140de861f06ba0dd46038bf71832314c25c84ca86eb03bc25e853117ba10345ef435d80b230b42988be0868b0db40d742df807e035c0e9834506ba00fc0e980590cea19cc06580df05be0b8c27c85ad0c1a303c6198c1f184a17ac6de434583a6016433986770672571413e836d068a157c2d68c3317f6307c3a58bea86bb016433a867306ba0dd46078c3317f6183413585eb183e56c481d86b72b16059c8368bea86eb19cc33b81dd0b5a5e2c1e9435d80b25c8c62082c783ba0f4a06bcbab050216b45e081e7038a19d4339860d0bd6074c5d6805917622ebcc2484cb174e12e4ade8bba807f00fc06b81d3175a2ed402c8bb103c217ac5d581c303ce2ebcc2484cb174e12b407e95bd09f22eec2d684b91781079e1358bb281af035c01f81e103a60b1c02c865d0cc60dd43008f0906ba05f40f3437580b203fc0d7816502fa3b9c1ba845318710dd602c83c1185a0dd462443c180b20f046148bf1186a) (ReplayFast.packedGroup 6 0x152133c0ef036608dc14094fb06e205941ef83db0ca6193c07a83af07621a6431d863f068200049fe8223090a163c78b826719c90a060d98a8101de50ec140938914f50a0607788510c1215f454092e914fd08de12d823700062e3211bc0ef0c160ad20d9c23701de0b5c0d98281056a181415f428185020c2421542bf857e2a0216bc873046d0afe1bc8a7e856b06cc53e4237856a0c9c02a925301de0d8c15a82d705020f5c53d8237057d0b5e8e68280856b0ad407786a304be271c4e480ff007e18ec941910b135d0afe1848fee856b00fc07786a302a10a0607782ab050221cc44e42818eda015414c8281120e02b4236833d2cea08748778821118d0a06140889c854f4a0c07f428181de552c48e892309c2091e9d580fe8367096c0d989c5048e3f4c560424780aa217441041b38366091c176825b1706097c5c5863b2736502c34d425f8c1203ba12dc60b01dd091e15380ee836703bc15380ef0c160bb414c83d7036603fc077836f0c122e2c31d843b1e3248d478841b381de53ec193836f0c1229345c58e5501fe10ec31d8f4f25f61122099c2610cfe0c6c4b840ef81fe04cc5c78b9301de2d4c1be8021144604cc0d98b8e83eb104407f4133972603bc5a9810b81fe137c30381e481df2e4c0778b8f0b8e01543198865021617a4041821d02662b1c04082470d5203ac1298a8321de07d2129c31b2f5e0e74bfd839e848f03bc5c787731712090630381bd81fe37d41e1413381de2e3c31985c7021617a410e8132821703bc5c7842116da102c3a940ef81de042a099c02120d6288a077c05501de06f409980ad1396102c3a681f58042288a099c1bd03ea0204349805510ca129c120929102660a4c97980e0826702043498055037a07d494884a7048259d44e585d710ca079c9cc8aff25e604cc070866d0c1a191c312424181021a4c02a80cb04820a542ea832126de5912120cfeb032a4aaa0fac4d70b2619349d186392c7e0f0a0dec05525ea06f20f3c6390c760bda077c05301021a4c02a85d710ca03bc44c8abd190a4ecc1d283a3032a49b4c3940ef81021a4c4328055015a0a34b878abd05ce4ecc32791db0c72350a040c03f2215015602a81e701022a0c5c9800301dd048620780fe8103015407781e71fa62b1c5c98121171e02042cf89ca826b137c07f412180aa079c7e98ac710e6272c18d812080ab091c09a805529f607d454086a303ce182c53e887301fe51bc1208986848f03bc09a805529f607d454086a305da261c3058a7d0c1203fc53f8eef0483074c53341f5a4d2079e010813500aa288ca7d81e6836f14fc07f40ef81de00844f7813500aa2bfc2a98240826b04d405082ab026a248c01080ef026a06fc47481b70006231a0dbc13500aa02846e78135122200840df81a9a05a062620980fe827f153c17f4135826a03fa063c0c7036104d609a81f5031206dc09f8b5317263f4ca378ac705ce319a09fc135027e06a4165860c835304d407781b7031221940fa81a918ce0a3452793272f0106de09a813f171e06cc0fa4189a23a07d209fc1f5223a03bc09a813f15fe07a40fa8189048e2d4c7e98ac7036e025435589ca848f1084b1441f5804204d45114189826a00845118165026a06248268b6c827f25bc09ac05503ea04d430494610c1604fc9348a7f288a2a0209fca7d027e2e2a120c60901de2bec40480550d46182c94e8afd15f2292c9a285b683eb01542a68165001904d6010805503ea153409a41f583ea518402a41f58042079e4ee80ef13de288430486af143d02c6297856a80ab015405881e7158a03bc57e96d912d9079e077805503ce02c454e800f12b1079e058805501de07d44a9896f03ce0f344a583ab0ade163ca8b8f37070a22320f3c055016207d44a983ab01de15bc2c781e71e6e03fc1f6913109c64b620fac1f107ba03fc271856c81630084109805501610786316841a80ab078402a8b8701de2bdc0108003042507860f08055048203bc1238afd0c124e2457d405583c2015453d802113ba03bc5258a8103e23fc49bd83a5130e46dc1ef830705ce07d2123c1f1251109060f0805501de2bfc54183ad1fe22e220f0c05512da008449e894b01de000c4ac405580aa07844b7867d03ce0c6cb5b41e1874a0154077895904a60784912893683c300fc1e483c7074a03bc3c8831b23b631a47d3801b00622cac892896a80ab00fc12980ef0636078402a8aff101a266412d83a5078e0f248ed8c691f4e006c0188b2b224a2bea02ac31b00aa2e2433e825f007e094c02a81e11386216c077831b074a0f1c1e491db18d23e9c00d8031165644945c2405584a6078418d8247048231ac02a425b86360e7c95c867d04b509064e585d70481091e0f882471396271433e83dd074a0dbc6d78dd3138e092c485425f873e4ae412dc36f06ad0786077802103c2084c9bd89ee83c303bc12d887303c24dec1bc93a51705096e57f937b1711094e0778afd170e25b40f89665275a03fa123c1f1221239e2120c60b1389079e1b7896e83c3182c57c41d3807e3eaa077c1d301de008478681e103ce03bc78682411fa62b12120c1e101de3c34058822581fe138c03a853b2721079e49e89e90426003c51041e186d203ba0e9c1d302172b1c010810a83a7074cadd80ee83a7272c0108a2301de074c09e8b8e83a7))))) (q (q (q (ReplayFast.packedGroup 6 0x4a4c04243dd89c2283a1e4d35909323e721e3c8ed0a490f061d283ab045227ac73c89e4834309840d0429d86f20f0a122c221273218e412295968537153cbd641f9853a07e46a9829b1ac107e60fc8ef2877700844a04079a3520f0a00dc079003600d21dbc93903e2267206cc0ff0eb6214c06c8a3e8617397c3468e8086130c2c1848a44853b3a5c6a2829d1d3d08de11b8212876b153c05043a9941e08844da439da67e2112005c059012202ac01a810f00150e5e7e98aa486fb375402a437585da51bc07f43738c0e021219ec87301090a161d687ad0ad60c24142869c866b403407f42e98a8e03fa16cc39701fd0aae96a80fe852f0e6497f4289a9820152113c62f0832148c75741d98a0a01520d3c31b0471067614a85ca833708e49779655295a59541468226831f17342d980cb01b60a1c6d6418d85560d12052c637094e2d542514079851659e200dc01b0c6e11dca5880790512029423741418ae60152092ccd500a903ae3178c6b063603ac12984ed08e20cf2091ceaf052a0ba412c8141041e3f7490d94b704e64d4207bc07501fe08c492982970336598441c83770a12076416c9434818f0b3c272408586e60dd404280c700a902162c28085161a06741db4085810a614c34f808501ee01541d283ad15222e8c0999387078503de042805507ae2902063c085161a03545189269077a2a4205bc12501fd02160428975034e031c0f4892f004228c405b8b7b036e413205bc021146202dc43f832b060e14142a785c3024649a45488335078603dc4e88379174503de010818f1461031e1b981a7010a25d49348a91018e0f7205bc38907ae02144ba887b173202dc1be83b1075e008451885830ac216a434d84b507be0c3c07b83b5031a438a1bec08517323fc44ba41a795a600841ce4085834e2c34042837d15a60ea41d283ad18b22a421d4c87f0d3e15f465c437d834e2c341d5869f0b12161c0d38b0d0756166c0108a31035621ec1ee83db0d3a03cc16484e502ca41d42be94c10042060c66a93f2834f008404283d7075104b6b408034810b2e6443f837d025a2b4c0cc8139034e0212096c12d17310ea61dd83a8817303bc05c43bb86d22c32096c3bb161a04b4aef892e87770eecb5e8a90877721fc1c6812d825a0e72140c28119090ede06a9343075350cc518439d9fa628c21bec86b16f50dd67e98ad286e7008451842d78a424d8a156c01d05ad076635185bb03b20ab21b5caa301fd0d7e0e18714833f49a40cf432588720444a1a85bc807f00fc192405d807e01721aec03f2005044601f811086af00fc4844347807e483a1a2c03f1655054601f8150867f00fcb9f433d807e5a2219bc03f165d0cd601f982a866700fc1f04329807e5ca217fc03f068d0be601f8db685ef00fcb1a42f1807e17d2171c03f291d089e01f822685bf00fcab342db807e492216bc03f22a10afe01f947a857300fc9bf42b5807e1dda10ac03f04290aae01f920c854700fc8974281807e43e2133c03f1f91097e01f8fb484b700fc34b4239807e19c211bd075040d085ea15890c840300cc016906e83df39cc26293ae839761ec81741b3807e3eba0cdc03f010e3eba05cc37f0d4e20e4b3092cf01720b642dd929720f204ac08f935a81df00fca3540798b1a066c03c405581de182c02a81b315fa01540d98af901de02bc3048afa815f511407f4055842e072c0b2805521b602bc07f81ef14f6054c10084df170d080602a80af090203bc1c0820083df01542c780af090203fc07784dd0b060e0453041cb80aa03bc0e581ef05e24914427809683df02bc07780ff0c12248477782aa839702bc9eb80fe80ab072c077805500ea153414b80af01fe4f5c48841cb80aa03bc1c097d1015e1204352900b252e085c63b8d0f032a598483c829700ea436c2a680d50a1203fc2c892fb27e24864b0081cb06e6103ca548333053e26da057c0ef01aa1a9402a821703de0a5c11b8a671412241c1848153015e0cfa11bc03f01de1a94885422f8fd603fa0f7c03f01de1a948858b4f045e01d40f78556845f00fc07786a500aa085c09790db2216299c5a7890709e2054c58a83811bc1085e07782171e1a0084304860b045e2e2c50f8ac3046e0ae48354237842e03bc1b583b6845f03bc10b836b0c161a94010822f171a28844099393139108be10b80ef0c160dac0108055271208bc5b2812f10b60192117c21701fe03bc9c4863b046e449411783a52d7508de07782170c162e0c81596ba842f03bc07f81b304be2bec10b84ff0c161f5c57c4217836603bc1b78afd04be2bec526938915ed06ce0d98021042e096c50e4217804206cc0778a21046e18ec10b4237836603bc10b8409036608dc4ee80ef14420dbc89280ef0cfa06cc1d283ab1ba627a211bc0210366288411b943d12f908de01081b3046e27a451082990d5e540a11bc33907ae08dc11c866d237a18e41144239851a18c41ce8dc50c260b94445423784720c84191833907ae08dc1d4848684730154056833907ae2d4417c970e846f08e452741b3836602c411b41b381de06cc14094fb04ce0dc411b80ff01de2e1c2c796650a863d7c2a882a316d5099e0d98281046e0ad413382ed27fa087407794fb01fe0afc16b8fe3287e03ba16bc055081610442098b4525ea26da15fc63b2526104c27542b5825e) (ReplayFast.packedGroup 6 0x2f453642a5a4a608b60cc81d90826168409c8407262906be0c1908b0331046e0459542814f046c1d2822d014d046e8db81af062a003c18380a701de4cd4318916d023659d2053c0a7051a0e82053c3a5262206ec0d780ef22da029c152828900aa0fcc1dc42a5835e03bcb9741af835e066414687d502a20e84048840d06021aa20d7c2a5035e0a348ed83a10cda0e948de8b9d0c720c4a0d7c855010a0a94318828d23b610641d081e70cda0c5418d83a50a32003c18981ae854b0a945ce8631051a079c9d042ad8b02489c5c042a58306268c9bc84650ad10a7e010800e847f3dd41e3421188f23d420dac199083506be58380b11515052e06e80cd01a63f6a094c1ad016a600c010808502520da405a980300420f0c0a5897f010a11ccb5181af08f902e605c80b48297021405a980307ae21cc3db85b68253275c08cc873146d031e2e6846d1aee181c333866f03b20ab205ac6a701020da40a581b50232003410884d7016a031c4c68a6d065e480c10e96ef0251031e93480b58296031c05a800d00421a9c85684608423031ca7e414b818e1a9c04081b3016a55941d294fd10720d9c108814b019a01cc116d3110331052e353814b018e53f492980b52aca0efc040800d05ae459c824839909923202108d56529fa405c83084f4836b003401089411fa62554950821082330da400680b50042003c19795f3053d031eb9d9565016b008400682e705fa0c0c17d81ad04ee0464063897f146e08b405a894101120a9413f81b5030608fc92583a1071627aa11fc0b50f9e08fc23d422d80421f3c18182d72cc2075c1d290bf26221012063c00d05fa031c9348fd3065e181c042812910e65e444ca41198d4e09dc17c92a1300200340d683030042028408c85bb09ea130c069822d04f20c262c292da85f309dc0d683030d4e16ec27a955b01a60e346874119801a046214fc30906550846934894e818f23dc063419599ce03de7a280e51e9d031e006860c8037006c47e400d8c1608c4304838100421a9c2cd800d0356494c28488392cc2402c17c838d01ee0ddc86d8e1b05ae10a485f819520f20814256821106220a7c72e8cdb1bb658047a28ef727e20704c3780c6853f00840a2921927e2007401b85ab000201bc665809b196231bc14f874480df039472f806f1bb90036118800c893306243a644978aa601d2246d2530719121e51b8135141d11f650d934514f111ee5078089026a35ba23ccf5b0ac638ba08ac11509160ea208ac115141e25fc901894088ef2e549a98b0887d7517430984f8845b1a9caad81d9082605042d684c7045a0e3427a83eb0332405a239ca0f10e626d2236c40f1aee104c0a0802f2ab1118e2c184332445118600784610112283c0c289f512fe25042319203091a1194236931108e307640a0446d941e048450d44638d4e4b42230c18513ea06b631781b2830b003c4bf8a37244a003c4bf8a3705da061404482a504fe0e941d583ad13d647844f24185946e003c4bf82ed08c6060c4a08461030a27ac236862f03ce09fc15281ad029d11b611489e50636475c9124463801e25fc51b8463273228dc31c863b0786103cb1f4463946e003c4bf82ed08c642144f5446388c628dc236894103d206fc3e7846f1436016414d446f8b0a489a236c00f029e25fa231c10704262504007937b12fd1186207841a88bf4a4c1e140ff88c603fa21bc43701fd113e22780fe88bb136407f445788ae03fa22cc45901fd116e22e80fe80db01b407f445588be03fa229c54b01fd114627180fe8883114407f443b88c203fa21cc43b01fd10ce2a180fe8863152407f442b8ac2143a20fc561202101562ba8054883715dc02a44138af20152208c57b00a9103e23b8054881b11ec02a419383260152204c57100a9101e23e8054880b162c02a43f78b1a01520ccc19900a90fce28580548467143402a421181ba08ca0d2c21103490786aeb81e0803f007cb3643c98c5e110216bc0ef252d08061fd82d6803f007c10042d1883e13da159c67d0a690aa63188418847b141cbbb423381a611e20d2c25903490746159823c814b16cc66b404fa50e2d1a00dc5d7111d003e51b800f03a2021431882d10036173407f8233141e013c52d847708e619344f584d72b3613ec25380a513ca0144154401b801e021414c87cb0786170431d93a30be64ba434e801b0c9d0b460e882d1009e1fca168c631001e0214507823301fd074616880550c62074431d83c323520f06232931285a318e40e8d3a100a9013e31c863b2de60f0a00dc2d103a20f04219400f8c0e003c31a804e801f27ac00788f507e628da007c00f0036283c51b8a1b273e084a007c01b141e0f241098a3709c2003c09780a10a8a4e42007c3c9042628dc4f5800f12810f261e487cf07ee04e496f85050b8e441c1458d210b5e0f1a1fbc6352ac227ac00d8a0f146e1f3c07f84df1282171c89c83f720de53bc6cd43f793ea5b7405043c9946e01541e4821313d603bc1f9c9f528e602a21f1c5c50cfe069a00dc65112821f3c51b83e313d6006c0078212803719443e783e313d6171c8a088f5003627d4b568054803718bc23b87e708e65b8400d43d58426160c51b821325d20f0c2e683d500aa141441d43d5ad8a03fa0dec62f037a01542c090230edd06f61ea81bc87cf084c16c8a3687c3)) (q (ReplayFast.packedGroup 6 0x11d4005417d881e128a0b8c37f0169058679680e51e5d05764eb8451139d050666c814108b6115c06e8f2d088e3cba0a0c161195d04f601783211fba082cafb956a827327d407590b3030904b617c8084825710ec66e41279e7e33840728f488233008408c40fb81f6021443989d681f703ec4bc812380aa042207dc0fb16222e745b189d703560254940812304f623642788c75240611547e2412396c6025409340fb81f6048a093c8d909e235ba091c9d7010a048c56b83bd0479048e4eb81159d3a021207dc13d24d22a5a05cca3712fe02e4c0789f4817328dc0d68213025a06f450d40a98712076433f80b90152283a05cc5cd0c5e103c0078328815328dc0ec85cd0cfe08e418380a90282104c2be8183072609fc938869a81531f3c1c4800f0152021424081d908ca101c1a2813503ea04e408a40a983b20ae433f85cd0c5a4a9419484072f610156011862d002b03ec0d98055017202a400a818308dd03ee07d812314aa008493489f48247015405c80a901f614040918a97050a041a091c0230b3e001a07dc055063650bc0c18055017202a4913858500a902e601180b9043a057492985c70bd2109cc0e8055024e05f205cc021017206cc00a818300aa1614a0281af042502e6003832f13ea28dc9128f99074a47fc0754023804604ac2c285030ace060cb40402382464a1c05c8023190a0e9407d9311054a3962011c123250e029c011817101f600cc018822d054a3e942c2835727c23fca116c0b901f63962091c02322da4ecc091819905f9048e011831b060e00840038123010906d601780330baa05f20b8c0a7004600841e180b901f6001c04282fb05ae046442f9397075103ee05c80230d520202011c02301720ef407d862f00aa055c2c280150306489c054920704e609d409792db0141008e07d80b90c5e015400380230b0a021400a8183244e02a40ab8221025e2ad42ae8ec481f705c405c83bd01f629b454b84e127224f542a281b482e302e41de8a8b01f702140039345004702e403180fb02e2008c0da857f004250341ee8a36804708b401187ce83bf024420941b5825e02820b8c0fb0172021401093d32b863f8450d40fb817203ec096c0d507a903ee31780fa804732b40cc82fd0b42008a05cc12b0172507409640b9804202e40958007010a0c1c18d8123a6224d1c075c9e5075a27d205cc0eb0c5e0ef405c4113822616e2075c17100420214929825b000e06d409180a9093228dc176813105964da44f2831b0cfe094c91280eb1f520e941404123836a0214003812303be08cc11ed345152d08ce9cc82450c760f0a0efc05524822792091c085025e06d49298007024604c4929812f02460f0c9c98006836b06cc0da89f482470b2c09c831b04a6063409184ef0a3a40120dac08510e6001a0bec035052a61cc31484cf105905c601081b3010a001c4398a3713ea121c7d14131853a28da096d42f0257066402a82fd0b4204b494383a3045a18642098023046600d409593f2825b06642d082fd0cde0c8c20980910259047e01089f48227259c8c54007814e001c4ce89d702264c449d083a5075a18ec4c681330785044e053802112fe1eec02a862f136a18b4116808526722702003c3bd000e06cc31780b8800f029c4e7811f02621604003811313824f9400a41318226029c317862d136a02144e09413139d047e08980a71382273c02a862f0c5a26d4a0980848227029c3dd822d025e02840538007077a26347f489ce800f1aa405389cf079e029c04089b5139e001c040811f00aa46e40548501014e26d44ce813108ca208c0894131a51a273a08fc0a7136a2674316966b0227029c0428113131a02c4010897e8227029c4e7831b02264abc1524113814e02144eb89c1082a4e8c1e1867f0b9a069c27e94950a2502a605389c10042286c5c081130786047c0d9852b05da02a4042822121de29e418d8d67014e48944e040a98152044e05389c1170218ec08981b3273214aa08fc5cd00aa025c2c0859500aa3e7404b4113812e4e2c02a40fb81f60054354825a81f7060c02a80fb08de025a07dc18300aa0ab402a858103061a6c2b480b38c7218ec232807880ab066402a4015a686029c2d08055002a0334b40929701660e7c19982cb24a6055c2c2868101f6049c08f8559102a3d7a07dd0dd006a0cfc1fd808281670b2c1e192530cda4ecc041840b083a0f8200ac055078201540ab92532d0206ec2d08055002a03f407c80b3066603ec501811308560fec200855506d503ee1499169072a5a0402a925301f6043408f8309014103ee19f90dd27de17e431140b383765a0400a80fd014601542c28f6b073e03240dd80fb07ca05c40be9008802b029c929829300aa0384059888522ce213419193b303be08f427c8145002a128c0b9841d21f616149e38f8f1f2a115c685405580aa024406280cf01a2034c8b681b5036657c202ac25b026206cc2d082fd00aa08cc096405585120bf42d080a700aa104c2d7840f03765a0402280b3277200d4a2e810d023e0bfc54f80a0851319ac336974d082504c6144840d036a104c26a813085270a4c1d183a10cda572a144c2fd0b425a049dc93b3006a0e8c14490cf12010bf61f9840708250bee4ce939313e902f64c68a97017a2a2a17cca97146e513487742d7939e4e4c10940bd94aa) (q (ReplayFast.packedGroup 6 0x2e44f540c7801604e201fc00b018e016404281190042003c0998fd315ae02c4522803f0d3a449431c83c3029f18c40d0403f810a041c1878007074a0ebc1d8803f04c2053c05081e906560cbc18681b1060e088c63681832b3a4c4c84c8124829f09842f5836d0002082421b83648267002c02c819712a90466005804980b2012455240c7810a002c063811901d601a2098c87313e903ae010808501d604b6439894081d7021408f80a110e60eac00583a501d627ac9b88130823f07a40a786cf146d046600580c7074a02144ce814913ae24e41d783b1075a2634010897f026600fe03083c3087e10f401f40ef810a1a7c2be88730379031e0058085000e024c4ce87bb13ae24e4988907b224a59cc34f81d9139e0f0c05080210afa14c42a7897f08e2477c2e18407068a2632049c11900164894034c873023d014e005802113ea0eac4f540498042048a01fd3fd043e088c083830f08fd002e003800b0d4e00fc1de8ae5012500fe0298007009207640058069007d024e58b80b480d302d41b480692dae5dbc58b8493018d014e077800a809301240d6800a8093001c024800a809f0d6c96d40498d4e05c405a854f2dae53a458b84c702262c4c724400b8092002c027805325a62a2a029c58502ba1144acc8a968017013c2c2800b15ae081c228815c809f00fc003804f031e00fc1b9800b0092014c0f688d903ea12442f08093043a5122029c03f000e013e1658128801700fc0038055025a014c31b92550c6e173414692ef2caa013c55e920b2766002c17b937c80a704b401f85cd2caa545431c82a900aa211434d869d0b0a0e9420391b700a64eca115c247173904b601080490456021411c82d9025908e6109822d90e6273a0c7c22b0092063c46c8246831f0084042934b042501261de80490c6200fc30380850042063c51b944d20d62b5a0c7c021007e181c042818f05b2084a0c7c2d9040e3a744e7415d88661692024c15d11b200fc003818f03b208b42388d57009108b6003803f031e02441c682612f8a36ac9de8124831f05741b384f1031d08ae303803e83470764171808d199204920c7c58502ae3d6a0aec03f0c0e49540d18007007e4954130836702ba5f1433f93c90596063c1e282eb2dbd0576042822b139e0574123422b804221cc1f341ed96b229b4b5e8ab683c307b400340fb81f628da094c1d9081e01240f3403f800e00fc09481e10aba07b6166860c83c300fc00381e10c19079e20784708253001c05a9827025100fe003803f0892079c0f68369162d07be4eb8b63012a25e20f6c8d909e200fc22481e706fe0f0c21c8f4883cf0f0c05a855d156a13c446c84391f1100fe003803f03ce0b4430641e7a05e18320e5c40b08bd00fe016802103960e34340803f00aa59b20e5c3f9000e141c1bf8069080e055c2c2887503960f0a034c0690169072e21c8f4c80f3036c7fc40078042001c05b8a1a802b18e431d8078800f07bc00381cb2b7607b400a9269151500560e58015051a18c40f39358839708ac0f681ca84570cbc1108085043a08acb14840b205908ae0f680150482025a0f6c00703da4a840f7cfd3016e2afa0f6c0b724d229e20e5c9c110d6273a003c007002b02dc5c04007802a072c4ce80070a5640b4439832f081640cc04241cb800e00547e980591549005605b8015000e01644e08873039500560038327002a2afa003c0070776047c0108007030a15f4007897f25d24b5c1e189e5244a053cc0783a503d227ac9b880a0837b00840c2410785de07b41ef40159fa6286a003c021037a001c00a89951fa625fa00ac015037a001c0838123157e07bc1e18135024206dc07f41ef86e606dc9964015837a001c00a8a0f1fa62ada0dec055037a00545758107023e042e552906b0442042c04241cb8b3e02120dec055020e005417683db07560dd455b4015820e005401081bd039627d4c07897e83973f4c00a41bd80420054091cfd3001d00560108107024600544ca8015154a27ac14e862f03dd048e0838651010a048c1e1863b10be08743fd9000824700544f5832f015a00544f581bd043a5d448dd848f23a213ca00ac62f0029041e0918106837b01540e58fd30379072e0de81cb15ad07be122837283972a940018a44837b06f402a802113d506f6010800f13ea279451b83a7244a25fa0bec40f1046171c31482e10bd205f42549231002a39da0d9c58502ae3e3a0d7c40f27dd03fe21c80fe8337060c2be8124831b101c0e582d0814f43a405384a28183084402ec8e508ae3d3471585631e8d015e2f380570c12017202bc05700421a4c31b94071e05017613282b300ae056c1b885e704ca0acc0608057004219f444c805d1aea61cc8479488818300840608265056608acb6f952506860c64253411789e21204b80810301be0c1414c8746814f07bc278409f813e336c22b8f3a813f113c22d8cdc80b3029c04f831b23b60164b3a810f00a6045a02cc09f014e016208bc31b23b60a349b693270c62106486e85412c8a045c0c640598636476c146936d0c6210640878f97009a00d486e80592c8a19fc0cd409f814e0a343188419035e19b41918629037a0e8469e81b30192027cab58407276506f614681af0cda18c4314945d1a7a06ce005839c835f0a343188b51236e57dc065945305ca0aecb8786270017) (ReplayFast.packedGroup 6 0x19e003807500ce09e4346985680cf019c00382310141019e003860900ea1a3403380d50aa20c7c11740a1aa6e13c204ad3b109e1024e225822e80cf001c35280750d1a154480594f100cd023e7a28f5d089e3d3a033c0070d4a08c40338089810213c2033c007011201d4033868d0c121a14352900b01aa08bc224833706ba02041f4881328bd022600380750aa21232042cfbf229608ba034c1990825019e003852300e9016644982211195015602a805919d611547b740598882039467740559ed233a422c8f6480a70a0c220948680931824003403f9f163e5422c8d06802b002c0ec860b0ba1003eaa580068017001c35195492ab6044a003c021000e00540058053001e171c883828b047e148c02a401f887216142ce400b8092001c00780150b8e44e401f8053003e002c09f802f082d002e00786070016005402c82c30786019c00a863b0092002c02c82a7156d019e091801480ab003c709801480a7575c007403f80161aa400a92df001d0056010800b007e014c5758b11001e001c2108633002a05f2029c03f00162674029895d162227d400580550215014e0058b1113ea04d4901840b001e40cc197403f801e001c01f81d90092014c0338069003e02142438089026a275c4bc811f1fa649a40508ad7152e0674b6940898092003c003803f03b2021424389b516c63f4c0018ab714da0f8c14e40858092003c003803f03b202144da8a0f16c63f4c0018ab72736489453683e30d322102042c0930092003c003803f03b2019c04281ef012a023c044409380ce24e47d18978810b003c003803f03b202144bf89d7011f3f4c0018995131a0f8c0f2408580d2001c01f81d90922102c292811f076901a602488d90092001c01f80670016003c03483c30b8a18b40c692a5034604e41158003017901a602493a301f5019e0248055010a01a40334085932a2adc1ba8ad680d300fc8688007030604ec0924053811a077a024c03f001e001c21081d92b0e611c024854f251e16bc06181248093002c354403f8b0a140c2b293a108ca0d840074023a1d211c2007c00b001e01640118021009200fc4bf4049809202140758092807f00fc04289b503ea479a007c021001e01a47e9805280d3012401f806792fe121c7d18a3680a700fc0428995156e07d43a6400f801e00fc0428fd3156e2b5c0fa81350c9a122c31880b28093002c0248085001601a44ce403f807e002c029808f00ce3e6c299406780ce029c05480a5127102a60338053014a118c4e740a580420cf4052408f8042002c0478059014a014c042822d015202ae219932a8153021405380530016023c02c80a5045a21cc1db40a580a6029c00582131282118c4fa408f800e014c08c80678016014c354965f000d014e029808f00cd014e14f8052811f002c02980590c6e042400ac5030b0a159423280152741019e00381e70afa1e2c053800b00a601640038ccf0042019c0ec840f0825019e05380530016016400780b90266029c005805300b202142be800f021202e404780670c6e4ff4083821d014a135c22e88f9015209fc15e90d701560b9c05640b98016257494f8aa4815b002c02c813307b60f7ca3f81e9292202849a481e08153002c0298059014e0214007803f0152140c2998ff305d202c434f83af0a7102a6005895d258e2a92052c00b00a60164053800f0212023c033913d0c6e0a642cd803f0ca6097c73f8f6d1f120ba41af408f80a6001c2d7965e80cf001c033802103f5014e0108007007e002c054854f00ce02e4029802b011e006404580c501a2034c1248305088a07e2029c00701520a6c017801d0172153c053800b022a27d40c280c701de15f4029869b015a18e433580a4822b0cf405cc0070152153c4bf87bb053600bc00e80070016267404280b1131a3f4c4ca80ad0cd607649d08639014902b600380850a4a0ae40e540a9814e002c003803f014202a449c897f133a0ba419595e5259a14cc0cd40a98016021409880850142029c08f812c814f008c05380a9004202e2054c29f014f008c00380a90c5e02b44a38119022a112405382cb225904562c28157004600fc0058f4d022a06cc55a836d28fe0f347b8411983ce04a426a83c8822b4e0400340ad8152002c3548150815302a408c80ad022a0eac4eb869d0c5e0054988840e823302b40118995004602a40428ad70c5e08ca056c085015a102c003822705164cc4ba840ad800e04bc05082e90c6e02b4739803f19a64684207825f056a4f2a054c00b00460e5a01fc0a9007e008c08d811902e1046e005947f0d3d046605481190d3618e40a740a9823200fc003857d02ba02a42c28471024a02440c9906b043a1034bc0962322260a1c08d415d82be05740b8c4390785057e01f8023001651fc1e6815f007e04bc003415f80160d440fb826e82bb00fc011811902ba2adc31881a115ae18e4153415d807e0574130821d0cfe046400384352ea21734301861f1bf2089c8d0415d810a4ff40544119810a02a4439811882931a7c2be858502490466005803f004602a40038149132a1a7c2be85852a260492054c0a90042003c4bf40a98042002c01f8023000e27ac4fa83ab02324c440978439078602a4507808503ea028401f802313d6002c4fa83ab079a27941a88f2d02a655540af8dd882330a6401f80230173)))) (q (q (ReplayFast.packedGroup 6 0x20427c959100921a4c0ae813f012a3fac2e7811903de08540d28c968233083c10586248107131402484c701ba033406f803300560074af4808309e2053c0b8817700fe046402a8c8501b1020eaf4801d0c5e056c04141ef89f25c0432a41eda29a16d20f5c5070a49003600682c683d300341f541e7801a11da08bc00d022d036600680d883cb00343ad41e1801a0fb20efc00d052d073600682f4800f0d8c00341cb801a08d20e4c00d28a5069600681a4837b00346cb41b3949a001a0d8c00d2ffd06be2118006835b003472a41a3801a4baa0d0c00d0c25067e0068262833b0034843419bad72001a0cbc00d131d064e00688be831f5524003418d801a45b20c2c00d22610606006945c82ff47e4003417d8f86001a0bbd29d000d05c6428800682d300347fd415f8aa6001a0aec68b000d053e3518006829b1a1c003413f8d06001a09dc67d000d04e633d8006826f00345814135801a14aa099c00d15d104c60068ae6825b00341e84127801a0f32091c00d1615047e0068b00823700341e54119801a0f4a08ac00d11e1043e00688ea821b00344f8410b801a27ca084c00d11dd041e0068a5081f7003452940ef8d1a001a076c68f000d03ae006899a81c71a2400340bf8aa2001a045c54d000d015e00682428007000c4b240518356000a022c385000d00f600683cd0c26186a01dc1d92f4500d631781ae806300342198b051602510c5814017800e008405f80310aa200d402280170116049c344860b066257a4a9f82a300ad005e01a9705000e014478980ef007600041628035017e00c42a880170c122514225914b1e7e12b47ad803d090a07147314045806a09d40038051008a00d405f80310aa2008434486090c16112c11783312bd2074ca9f405184e200d2022c00d095a3c4c02286131e650116077803b00020b1402f8031017e005c0758391067605cc6f0403b84ca00d6003800d006a092c045827d0c1200ec22580d301be0334071403b800e022c30580311d4e338401d8045017e1544117842900a2398a071c0dd060a18c40c0408b806205ec05f4051890233847a88f4907ea12dc00b80ed2c5e01c2022c0bf006243a47a48ea7006a080c1258049008a3c4c13e81751bc2398c0e080f309ce3d74847861f1e661c1c77e4045800e003405f803121d23d242a880170c1609e4670822f2c6610a46b784810e8e45bc14c86b71caa40ec3a78f5c806b000413680071d4e02fc0188551002e338402d868504d218243058f131a0a562c35b86b90e421b140228f49045e431c21495e909021e046b7808b00a258cc01a8f5107de12dc2344045a46a43a409b83371eba3d4412e962b06920b248d68de1039a3cca018c0070c123d6407d803101c63382018c00d01f609b400082751d4e011419c844b08920374309803102c6364a022c0fb020e04247ae82d30f32112c06e82791e2601140098d6e8213134c3244045811602fc03e887508925b1c1a181810c560abc022410781be112a07dcf491eb2116467080bf0a5a05bc6f040ef81e6398a075c1c31cc502fe05f8f59009203ac7a484590882338479f92b7100a09e46b7826d04ea173c78980011d4e12947ae40eb809203ac2218ce081d7012405f8f5901c71154a2a8f3e818f074c00d40bf800e00840238f3f017e005c3058609229621d47ad80c70a9a2242063c01b0c5e128a05fc021002e06fc023822f256e09d413c8d6f04da3a9c789819f0001011e0e491e5000e1a142f182be802f398c010804719c205940b697a71eb2005c086822f212a43a4a5b89050422037409292fb0889011e0038021008e031c0b280e30a9a551c0a1810f017d038e003816501d6011cbb98f13256e35bca7880e31bc2031c2ab85231e7e0104304826d04ea110c0008ea71e92080cc2482c500260fc421f814d049903ae0b280d586b60324a7840c7800e008473181651eb205a46f0835b21b6552406783628187001c29d868d061632a40728e5c804744fc01140b9a8aa5ee200ac00701721a8c04080148173084c23180b7801a10cc2c1833513e5005600380b70a9a02e400a40bd800e1534aa440b9800e02dc2a6804929f60e14305853d0cce149420593750172135cb64857d017a030c9748a0c818704d40bf8a2e817b282c09a8a328173003402480b9017a27c41d6869f262215f423840bda5264e8c51740b993c64e8c4f040b7800e084c05b8551070a13c411d84331eb102de0038213037e07ac9dd84f1047660b2055c857000d000e00380ab0c1618240018a7714ea02bc5394003800e02ac010860b0c1202dc0018b79001a02c42954003801a001c05580210c12000c05bc00d0a56276c50c86af142d000e001852a8157001c055802129f6050a055c00d0a56025c0f880ab012d01d6006852b016229d40bf8a6480cf0dbc003400d800e0e04006886b001a02dc00380670d4a204c024807516fa26fc050939316f102de1128006801b003403380b7012d02d6751840b196202cc22d86591d4d02ce7528ea301ca32c2056c53b0555029e0c49292804f10e40134075800e029c03a853b0042003410980a1145e02a62289390801b001c24b800c814f001c01080a7037e125c10982d9000e008403381771431029e003806700ea059405a8556814b084c5449345172d019e00380750a46019a050c60b000d) (q (ReplayFast.packedGroup 6 0x2e6c21c801d1e9500360048017000606bcac8918d014201240038511001a00747af8583002b0aac5ca400d80124e8a003c009002e000c0d79591231a001c00e81ff012d001e00181af02ee002400b84f10d26495401080072b2204ecbd6800d04b20c7427c835501be1324041812c800700540048017009200d4ac8918d000604dc21981fe8007002400b80352b22005402486590006028421c863b007600ac08084f9099200c47c8403b8012005c01a959122b100d60018009002e053c07686670cca00d406d955b015607740ed96f9002a002400b80a10092041c90d862f08063e7c1d988010a4a06dc09a4035833600f4015826d0012005c080814f01da199400a8049020e00ec01a81a1098e3b8201ed6f9000500d60a784f5022600d201dc57d015500ae00a8003001201248ec8a9f2746042200ac0150302002400b81a103d2053c07684f50156012489186651202484a00ac009002e00ac080803b1f7e131c27a80490cb20054029803d0936097a01ecf2d1e1e0f6472e403b8012005c0248659002a0a0ca4380ab086614a421c81cb0d3d00ae00480170056177403980ab2b2100ae00a90db290e002400b80490cb20a0c22c852d1ba231e200ac2e70012194c001c009002e000c0f4802b0076005400e83ad1e6900ee00a80a100922a3c5498033814e29da00ac009002e000cac881e90056012405c915900662a4c00a8a888067002400b9591231a0eb412a4015886610e47a540038092000c549802124d228ca001c4390012005c0248659002a00cc0a780ed0cd200ac7a581b705d2000c48c8171075a3cbc0ee803c806729dc21c81b71e9500560a780ed0cce002400b80490cb200ac05085250b72259c00a8a8f023a21cc21c898b1e960ba4467812f0bba534403e827504f20adc4808282802b10e40a780ed0cce149400480170092196472f8f4b002a05940b690c519b900560109269037e04bc00a893e8057008407d92690215004e03c91c68013004c26b80a100920084019818f28aa00ac00480d70876168c66e827904da3c44000805f00620a0c0e68f4d038a00ec0d091231e9d00ee32580a508490026024803328aa00ac07a801309ae02847a58061096200ec13c804b04ea09b478a8ea90012173c03f8383007e448c9f58f35290e3bfc0e1901e807f037426a816310323d7a019c013009200cc7a0844f1e96112c8a584d303425292019c013009203a406b8f3b0896068401f4013809204ec009803301d2035c79d844b066e037c06e803f063604b2019c0130066012404a807d02ee1a4c7a0844f1e96112c43a96c701a60374417401380920254136800100be04ec01993c900f609d413c80a102ee1a4c19c9455005603d405184b101ae3c5475482c512be419c009841921ba0e446b881c52c66100c7af40a381ea017c19c8f111d4a0b144af9067002635acb198f47095e0e440e0816f1bb9025604a803b28aa04ac7a54033835e0124010800701a6183c0194095812a03a421d8cda812b3d0422d8ce2807f035c79d84d309a23a8201dc0d708ae338a019c03319c6116c22b8f41088e3d2a019c0e90876035c66d844719b900962c28024805f00cc017843b01ae33aa019cced1eda11647b9402f99de115c7b7402b9cca035c72f401d836e10cc04b400d801a0074010802f00fa551a00ec01d001a04040c78033019a0284094803a803b028401f912b0c5e00fc290801d005600bc01990dd019602549d9829501060bc4b224095801a0084064802f083e03e40dd807d017500fe0068101031e03e401085250cce09ec076817d002e12ac11d803f1fa60cb201fc02b003a06d2006c0cd00660074024844d007e0034349862d0c5e00ec216800b01120daa006c00d052a0074015802f21ba01240659644810700bc015801d21ba0a54312403f807e003406680330092113401780a12bd20dac0418181034a04ec0338177035e09f434984f1023204f41338fdd08120252041c00d006600745a6403f820603340198049089a032401582772f02005c0d685a70876035c66e400d801a0074019802b292204ec0338259030a0d52006c0cd00660124226801d0142003401f842d00760dac00584f0807f03240398021010600fc05d408389de063a01fc0a3019202840068073005e058c066803300921134041803f020a09dc1ff403f81420ecc01f4083819203342cb80a308e2107c0dd4073808a476201fc0a30142003406480cb023603340198049089a015429294cb03b201cc254938d033d003606680330092113401795e906d600fc006811909e100fe010802f003a051a012c03f004a340406b8d0a804b10ec22b8f8e801b063c0a2813b001a049c05095e9006604e409f80d900aa00940178083162500960a78966801b051409d8669029e0094006839f0322056a006c14f001a16e2012c145027619a40a780db051e009401e85b8828b053c017801d004203b40228144827f053c8c381ec810701240508119029e05dc0199187010657a43348665029a074c09f80db0346190c2dc857d001a075c1fb952100e6036402a827504da086c10c8f2d08ca014c8c18134827f19a402480a10232053c2778033230e020c01580e1027e0a3c1d1815b8226066209fc2570cca19a402480a1029e05dcaf4812701b2015413a82910435046605080832bd2) (ReplayFast.packedGroup 6 0x6cc010815f25f611240508013085200445ad813116ba26c431d843905da00340ca81ad1e21005600180050a76048428d40138002053c0404005801200040508049036600840028a15143202bc1c34005800a00460078000800b002400081b3026a0124001815f000a245c48c8379113500160048001036601440508049000a26f44dd80af137d0016000800d000a01b4008814f0092000c0af8021008e013400d822f010247ba008c001001a001400a80090092000c009826903460044482819d06a50056004800302be04ec6c180a10042375a009c00d009209f40f982dd00230024001813b06360cdc0d9815f0b3600840a18047045e420c2d6806f00390036001815f256e09e413a826d03e6035401640058002001400481b3026a028402482ed19a209c41348057035a32c4225809b04422dda002c009014201240d980210a2e2de44df8cdd0442112404e8cb0800301240048339000600540b280bf00020284002801f002e115c078802728aa10a46ee848100523d3c0098f4d001a12cc0e78071090a1adc16086db0e4219240aa84cf002211a47a340298006005400080a1017e001400f8027218e57a4a2a801708ae00840148157005600dc01c842f030e3a646b58077082500ae00a80010012000c0508005003e009ca2a802902ae005c25a80bf0852120422b8ddd01e2059419c807121ea1adc7158721191611ac7a34029802e12d4004800308ae377407880bf02ca0ce47a681cf0052003487a84851c560b3c0ef8ef8801b431caf4801708ae01ac0018021006e00e421781871d3235ac03b800c8053005c25a80f108ae0594004950f1e5e099416a82b11d49009e00b80f108b600240358165027608bc6ed844b2c760cdc8a584ad1e8a0c6c7a181e1039e543c796826505aa0ac405a401f800a000c00a800101c6059432c84f103fa56448c68643003e03dc0148031004d00a6128805b00d6000c08b916f0d76030c0148ddd1e9a3c440e78494805303947a185311bb5009e6b480e51ad5007e00180e300330ff412d4005800605cc00a40018006005405f800102ae433c8a580131f7e005c00f84cd003233740428cdf014210a424087df0e661cdc36e86cd02e60284004833902ca31fc81e8c93000602fc21484810042328407a81c126c65b940aa81ab0372001404c8c6e8033000400a8003001204ec0ba8019004e05a200cc003002a05d400c8008803f00248678fbf002e332403c816501c2595c0ac81d72a1e09b4004833919ce328466c8c7f192612d407a82d514b1000600180150002007c6728173246a00aa00fc00902760054001817504da541c6798353034e07848914001805209d4014801519ca09941388cd1000231fc00f803501be07f4049400180120004162805f02764f246738ce509820ce40ac8ca101e607141cd83410e62026c874945508920cdc32c8cdf19b60fbc18d80170906119c20f88a0805300240018339005209e46588ce519ce038c13484c10002017c10182d3049a419c65081c5072203d4073801718de13c4018c49f04b500a60018015005205ec6734029801200a4672827d04ba007c1a7869919b1007e004813b18fe00c422583372d8e08140a580dd063618c400f4035a8aa00c62988cdc805b002409d950719e60d4c0d382de805300540bd8002804f0c6c1368358803f002409d81bd05b50066136950e802b007c00b80150bae002409d80211b06009c0328031011a0064014802d0122183c95a805c803f00542eb8009004213c400f83fd24aa019200fc4f1001200542eb80211e4e019200ac0a1002a1dd41a58008802b0054004813b0042360c013803100ca0064014802d018a033c06880d30c1e4ad4829801e8063000c2ab8009004204940468064804f00240108cc900c90056004802110ee0192004c003001205cc86d8008801b03042084009814200340048049000614ec0188027002a0aac01a86af172d009e01880030a76160c013803b26a62a32018c0030a7600c405482ab024500c601d811e801300240068135012e000c29d858301524b5c53b4009809200340018021017e00240df803101c6010401f81e710e600f201fc041007e4d4c35789288083233c4669389119100fe08481152712043a004c003001259dc00b8049000602fc0048443256e09b413c827500025c9401f8041000602fc22192b700863c3c6b48ea3094a5b2c2e7808e8087148c00140418fb6000a01fc05f089e377472f8d6b1e223a940e0848900820b1415086fb08ba2542004c021000602fc02491e52c02002400b822f08b6452c225923519ca339c0d086990281002600180490cb2008405f91e5001a56440fe81e90c8646340048de70d32013a01ec1d3114500ee0568002806b0aac5424031800602fc27887ab002d00360108003011600340af8142801b000c045800d014210a4010815f010e05fa006c049001a006e0a78514801b000c00680a1045e16b40d5808b02be053c2cd802127f6007400d92db02a2375c059804300de00ae3a88cdc8037000c0af808b00424fec0a781bf0036074c6eb80b303c6016200ecddb1e7614c47a1400d8006057c95b808b069900260b08cd8800f17049d1929309ae102c3bd843506d5000e0038009002e000c0d79591231a1444006843103fd00360068009002e012432c8003035e))) (q (ReplayFast.packedGroup 5 0x4a4c07493a2801700040018387001a114c0df40038092028400480190006277c01586af1459000e024800900260044001800a8027000400e808105e5004600080170022004c00f80a10032007400a801b010210a200dcf1f19f23b9475c82ed058a080c76186f520764a4c1274019816e084c0a7810b002a01240ea810c801f24b40588114801728cc014869c800704741d6810a8003000c0c680008007005402480b9003e0084006800b001e006400d811109e2000a00cc01d15c9003e0058015009202e4050801f00020074044808100064dd4100800f02ae01a2007c001003e005402480b900160074044802506f9002e00a80170022000400c8525001613a4501400b802a006400e800f03a2005429281d909fa02ac005857d042d006600a8019003a02f44b384f5093646e200cc021001a005400d8001003a032c06480cd0156462c0ec8525017a0c9407e8199037500060048015006200042cd8027024e00640ab93b507fa007412d40198002166c093801d0046007c00c802e804f00c40198023004e007c01b4033800210cc2bf859b02ae3a3c0008433004e007c7058d0b02ce00d2018c01b0002166c292866f03b2007c0ab84330afe342c7c2845b01ca3e541a38f8e800300c40cf808b017a02ac0198027000200de0068049002600440c9819703ca0ba418b80391d0238046668ee8806b00340c940318062049c00a801b006e14943378347006900de00a8037024e44ec00690db2d82095201bc0210116049c013800102d600340e3403580020152019c08b227607ac89e4031817a018c0938327216600540a480bd03064ed411b4029806600a400480310c76005400680170142004c008811d119e2a3c21c82e91d7a3c8c7748221071d00ce0048015006218ec2f58639041a00ca014c6390bd618ec01880090052083400a8033817200cc5474029814200d400480310c7618e401b821d023a2a3c0149466806f18ec0188009003e049c00880fb14860eac01b4035802e007c0088034807310e41748cfe806f33ac2f78cbe806b32ac2f78cb68063008401692690c76042a016d269004200340df83ad02a60ba421c853680570284517402998ce53fc8de828d039219b4afb400182f20002013d0e50001007e13d8000803b0574000401b829a000200bc273000100560778000802709dc000401184d60002006c045000100260338000800b074c4c44003800203bc1b54001801200040d9800302be008402480a1000a0044009842925f6112400a801703123cec006837b136500360018009014206cc21480490a7600840068873013e03fc5054017802a000400480490006) (q (ReplayFast.packedGroup 3 0xc003802d02464d140e980ea800f000400380050142002c9338b788017000400285c1005a04d49398132800f003c002c007000a004a003c001000a00740508009001a000c0c5891504424a4c063889a800b000c0028007000204d405080090bd601d40054007802241340014005802a007c00380290142007400b9399001208a400240178002499c09a401180060044229800f0022114c009c0a10012003405381b12249003e0508009001a000c00788ce8023000400e80a1001200445bc8a77268a05444df4011800204d400f801501420024003800b8d5e29ca001c04900160004001800d014206fc2298a151432) (ReplayFast.packedGroup 2 0x840508049001a00140058007000600240588000801b00240018005001a49a4546400d8352000a000c00114e9002e0008b76800f000409a8005009200349338108800b00040508009000600740028007151e29dc2e0818924e645c453581d31315001e002801d0142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37176 : (runProg 6 (evenMask 217) (s37176,get4 s37176 0) p37176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h74 h80 h84 h94 h100 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s37176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4422 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,(R Z5358 u100 100),Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z6362 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2649 116),Z7274,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z194,(R Z4699 u120 120),Z194,Z194⟩,⟨Z1044,(R Z5485 u120 120),Z1044,Z1044⟩,⟨Z1924,Z6755,Z1924,Z1924⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7470 u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4846 u100 100) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,Z5632,Z1222,Z1222⟩,⟨(R u57 Z2089 57),Z6866,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3503,(R Z7649 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z597 u80 80),Z5208,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u84 Z1438 84),(R (R Z5786 u60 60) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 Z2404 63),Z7006,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R Z4042 u60 60),Z7808,(R Z4042 u60 60),(R Z4042 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4474 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,(R Z5394 u120 120),Z882,Z882⟩,⟨Z1755,Z6446,Z1755,Z1755⟩,⟨(R u117 Z2764 117),Z7340,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z287,Z4778,Z287,Z287⟩,⟨Z1088,Z5515,Z1088,Z1088⟩,⟨Z1969,(R (R Z6783 u28 28) u80 80),Z1969,Z1969⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7518,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u74 Z469 74),Z4878,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u121 Z1279 121),(R Z5665 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u74 Z2171 74),Z6913,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3641,Z7713,Z3641,Z3641⟩⟩,⟨⟨Z646,(R Z5248 u100 100),Z646,Z646⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5855 u60 60),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2463,Z7179,Z2463,Z2463⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4542 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),Z5426,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,(R Z6558 u28 28),Z1788,Z1788⟩,⟨(R u63 Z2834 63),Z7389,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4800,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5560,Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6810,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3359,Z7557,Z3359,Z3359⟩⟩,⟨⟨(R u74 Z488 74),(R Z4950 u60 60),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1368,(R (R Z5700 u60 60) u100 100),Z1368,Z1368⟩,⟨(R u43 Z2246 43),(R Z6949 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3696,(R Z7744 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z710 7),(R Z5275 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1582,Z6018,Z1582,Z1582⟩,⟨(R u57 Z2509 57),Z7207,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4639 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5451 u100 100) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1836,Z6686,Z1836,Z1836⟩,⟨(R u121 Z2952 121),(R (R Z7447 u28 28) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4824 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R (R Z5595 u100 100) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,(R Z6843 u28 28),Z2044,Z2044⟩,⟨Z3428,Z7605,Z3428,Z3428⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z5000 u60 60) u100 100),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1422 84),(R Z5745 u60 60),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2295,Z6985,Z2295,Z2295⟩,⟨(R Z4002 u100 100),(R Z7765 u28 28),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨Z759,Z5322,Z759,Z759⟩,⟨Z1639,Z6190,Z1639,Z1639⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7252 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4359 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4437,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z5365,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z6378,Z1706,Z1706⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7284,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4739 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R Z5491 u120 120),Z1054,Z1054⟩,⟨Z1937,Z6760,Z1937,Z1937⟩,⟨(R u116 Z3114 116),(R Z7479 u80 80),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4852,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5638,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z6877,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3519,Z7678,Z3519,Z3519⟩⟩,⟨⟨Z621,Z5216,Z621,Z621⟩,⟨Z1447,(R Z5821 u60 60),Z1447,Z1447⟩,⟨(R u63 (R u43 Z2420 43) 63),Z7018,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z4071,Z7823,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4487 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z888 u20 20),(R Z5400 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1759 u100 100),Z6498,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7354 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z291,Z4784,Z291,Z291⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5525 u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1975 u110 110),(R Z6789 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7527 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z476 74),(R Z4886 u120 120),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5680 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2194 43),Z6923,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3647,Z7727,Z3647,Z3647⟩⟩,⟨⟨Z651,(R Z5253 u100 100),Z651,Z651⟩,⟨Z1555,Z5962,Z1555,Z1555⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7191 u80 80),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4548 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z915,Z5433,Z915,Z915⟩,⟨(R (R Z1815 u100 100) u107 107),Z6602,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7407 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4806,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5566,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z6818,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3376,(R Z7578 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u74 Z492 74),Z4956,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1378,Z5712,Z1378,Z1378⟩,⟨Z2253,(R Z6961 u28 28),Z2253,Z2253⟩,⟨Z3866,(R Z7749 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z719 7),(R Z5289 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,Z6050,Z1591,Z1591⟩,⟨(R u121 Z2541 121),Z7219,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5459,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1894 u53 53),Z6717,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2957 121),(R (R Z7452 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4830,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,(R Z5605 u120 120),Z1184,Z1184⟩,⟨Z2054,Z6848,Z2054,Z2054⟩,⟨Z3446,Z7614,Z3446,Z3446⟩⟩,⟨⟨Z553,Z5029,Z553,Z553⟩,⟨Z1426,Z5763,Z1426,Z1426⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6993 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z4010,Z7772,Z4010,Z4010⟩⟩,⟨⟨Z770,Z5332,Z770,Z770⟩,⟨(R (R Z1655 u80 80) u94 94),Z6214,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2611,Z7257,Z2611,Z2611⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4447,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z5374,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z6398,Z1724,Z1724⟩,⟨(R u117 Z2748 117),(R (R Z7297 u28 28) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4749 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5497 u60 60),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6766,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3200 126),(R Z7491 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4860,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u57 Z1248 57),(R (R Z5650 u60 60) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6904,Z2136,Z2136⟩,⟨Z3546,(R Z7690 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z628,(R Z5223 u100 100),Z628,Z628⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5830 u60 60),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2449 u107 107),Z7026,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z4092,Z7829,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4494 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R Z5406 u60 60),Z895,Z895⟩,⟨Z1763,Z6518,Z1763,Z1763⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7358 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z295,Z4789,Z295,Z295⟩,⟨Z1114,(R (R Z5530 u60 60) u100 100),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R Z6796 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3326,Z7535,Z3326,Z3326⟩⟩,⟨⟨(R u74 Z480 74),(R Z4896 u60 60),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u74 Z1317 74),(R (R Z5685 u60 60) u100 100),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u43 Z2207 43),(R Z6933 u80 80),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3663,(R Z7735 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z5262,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1563 63),Z5986,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2488,(R Z7195 u80 80),Z2488,Z2488⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4571,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z5438,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1820,Z6626,Z1820,Z1820⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7418 u80 80),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4811 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),Z5572,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z6829 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3384,(R Z7590 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z499,Z4966,Z499,Z499⟩,⟨Z1386,(R Z5729 u120 120),Z1386,Z1386⟩,⟨Z2284,Z6973,Z2284,Z2284⟩,⟨Z3947,(R Z7754 u28 28),Z3947,Z3947⟩⟩,⟨⟨(R u7 Z725 7),(R Z5301 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1603 u127 127),Z6070,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2548 121),(R Z7238 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4315⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4667 u60 60),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5466,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u117 Z1900 117),Z6724,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7456 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4835 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),Z5612,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6853,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3472,(R Z7633 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u74 Z575 74),Z5036,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1430,Z5769,Z1430,Z1430⟩,⟨Z2339,(R Z6997 u28 28),Z2339,Z2339⟩,⟨Z4024,Z7779,Z4024,Z4024⟩⟩,⟨⟨Z774,Z5347,Z774,Z774⟩,⟨(R u1 Z1663 1),(R Z6306 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),Z7261,(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4462 u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z5379 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1736,Z6422,Z1736,Z1736⟩,⟨(R u117 Z2755 117),Z7334,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z269,Z4773,Z269,Z269⟩,⟨Z1076,(R Z5509 u100 100),Z1076,Z1076⟩,⟨Z1960,Z6774,Z1960,Z1960⟩,⟨(R u63 Z3231 63),Z7508,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4865 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5657 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z6909,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3609,(R Z7696 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z635,Z5239,Z635,Z635⟩,⟨Z1487,(R Z5841 u60 60),Z1487,Z1487⟩,⟨(R (R Z2453 u107 107) u127 127),Z7035,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z4114 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4506 u60 60) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R Z5419 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,(R Z6542 u28 28),Z1771,Z1771⟩,⟨Z2825,Z7366,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),Z4794,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),Z5543,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),Z6801,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3352,Z7542,Z3352,Z3352⟩⟩,⟨⟨(R u74 Z484 74),(R Z4935 u60 60),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1341,(R (R Z5691 u60 60) u100 100),Z1341,Z1341⟩,⟨(R (R (R u43 Z2215 43) u59 59) u171 171),(R Z6940 u80 80),(R (R (R u43 Z2215 43) u59 59) u171 171),(R (R (R u43 Z2215 43) u59 59) u171 171)⟩,⟨Z3689,(R Z7740 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u74 Z683 74),Z5270,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u63 Z1571 63),Z6002,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7201 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,(R Z4247 u60 60)⟩⟩,⟨⟨⟨Z88,Z4623,Z88,Z88⟩,⟨(R u84 Z945 84),(R Z5444 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1827,Z6642,Z1827,Z1827⟩,⟨(R u57 Z2947 57),(R Z7440 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4816,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5587 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,(R Z6839 u28 28),Z2036,Z2036⟩,⟨Z3390,(R Z7594 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z525,Z4983,Z525,Z525⟩,⟨Z1391,(R Z5736 u60 60),Z1391,Z1391⟩,⟨(R Z2291 u107 107),Z6979,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3983,(R Z7759 u28 28),Z3983,Z3983⟩⟩,⟨⟨(R u71 Z748 71),(R Z5315 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z6098,Z1614,Z1614⟩,⟨Z2570,(R Z7248 u28 28),Z2570,Z2570⟩,Z4339⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4683 u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5471 u60 60),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u117 Z1909 117),(R Z6749 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7461 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4841 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),Z5626,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6859,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3491,(R Z7645 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u74 Z586 74),(R (R Z5054 u60 60) u120 120),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u84 Z1434 84),(R Z5776 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7002,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z4032,Z7795,Z4032,Z4032⟩⟩,⟨⟨Z781,(R Z5353 u100 100),Z781,Z781⟩,⟨(R u65 Z1692 65),(R Z6330 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2644 116),Z7268,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4411 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4423 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z5360 u100 100) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z6366,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z7275,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4703 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5486 u60 60),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1925,Z6756,Z1925,Z1925⟩,⟨(R u116 Z3102 116),(R Z7471 u80 80),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4847 u60 60) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),Z5633,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6869,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3505,(R Z7651 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z599,Z5209,Z599,Z599⟩,⟨Z1439,Z5817,Z1439,Z1439⟩,⟨(R u63 (R u43 Z2407 43) 63),Z7012,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨(R Z4044 u60 60),Z7809,(R Z4044 u60 60),(R Z4044 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4475 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,(R Z5395 u60 60),Z884,Z884⟩,⟨Z1756,(R Z6454 u28 28),Z1756,Z1756⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7343 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z288,Z4779,Z288,Z288⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5516,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1971 u110 110),(R Z6784 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3302 126),(R Z7523 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u74 Z470 74),(R Z4880 u120 120),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u121 Z1280 121),(R Z5667 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u74 Z2177 74),Z6916,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3642,Z7714,Z3642,Z3642⟩⟩,⟨⟨Z647,(R Z5250 u100 100),Z647,Z647⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5860 u60 60) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2472,Z7182,Z2472,Z2472⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4543 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R Z5428 u120 120),Z908,Z908⟩,⟨Z1803,(R Z6566 u28 28),Z1803,Z1803⟩,⟨(R u63 Z2842 63),Z7392,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4801 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5561,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z6811,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3372,Z7558,Z3372,Z3372⟩⟩,⟨⟨(R u74 Z489 74),Z4952,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1370,(R (R (R Z5705 u60 60) u100 100) u120 120),Z1370,Z1370⟩,⟨(R u43 Z2247 43),Z6950,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3756,(R Z7745 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z713 7),Z5285,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,Z6026,Z1584,Z1584⟩,⟨(R u57 Z2515 57),Z7208,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4271⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4643 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R (R Z5452 u60 60) u100 100),Z969,Z969⟩,⟨(R (R Z1839 u52 52) u164 164),Z6690,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u121 Z2953 121),(R (R Z7448 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,(R Z4826 u100 100),Z334,Z334⟩,⟨(R u71 Z1172 71),(R (R Z5596 u60 60) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,(R Z6844 u28 28),Z2047,Z2047⟩,⟨Z3441,Z7607,Z3441,Z3441⟩⟩,⟨⟨(R Z545 u107 107),Z5015,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1423,(R (R Z5750 u60 60) u120 120),Z1423,Z1423⟩,⟨Z2310,Z6988,Z2310,Z2310⟩,⟨(R Z4003 u100 100),(R Z7767 u28 28),(R Z4003 u100 100),(R Z4003 u100 100)⟩⟩,⟨⟨Z761,(R Z5324 u120 120),Z761,Z761⟩,⟨Z1641,(R Z6194 u28 28),Z1641,Z1641⟩,⟨(R u116 Z2589 116),(R Z7253 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4362 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4439,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),Z5368,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z6382,Z1712,Z1712⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7287,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4741,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5492 u60 60),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6761,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z3115 116),(R Z7480 u80 80),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4853,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1242 57),(R Z5640 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6878,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3521,Z7682,Z3521,Z3521⟩⟩,⟨⟨Z623,(R Z5219 u120 120),Z623,Z623⟩,⟨Z1461,Z5823,Z1461,Z1461⟩,⟨Z2429,Z7019,Z2429,Z2429⟩,⟨(R Z4074 u100 100),Z7824,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4488 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),(R Z5401 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1760 u100 100),Z6502,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7355 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z292,Z4786,Z292,Z292⟩,⟨Z1105,(R Z5526 u100 100),Z1105,Z1105⟩,⟨(R Z1976 u110 110),Z6793,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3318,(R Z7528 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u74 Z477 74),(R Z4887 u60 60),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z5681 u100 100),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2196 43),Z6926,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3649,Z7729,Z3649,Z3649⟩⟩,⟨⟨Z652,(R (R Z5255 u100 100) u120 120),Z652,Z652⟩,⟨(R u63 Z1557 63),(R Z5970 u80 80),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z7192 u28 28) u80 80),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,Z5435,Z917,Z917⟩,⟨(R (R Z1816 u100 100) u107 107),Z6610,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2888,(R (R Z7413 u28 28) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),Z4807,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5567,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z6819 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3378,Z7581,Z3378,Z3378⟩⟩,⟨⟨Z493,Z4958,Z493,Z493⟩,⟨Z1379,(R Z5714 u120 120),Z1379,Z1379⟩,⟨Z2257,Z6964,Z2257,Z2257⟩,⟨Z3868,(R Z7750 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z720 7),(R Z5290 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,Z6058,Z1600,Z1600⟩,⟨(R u121 Z2542 121),Z7220,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4305 u60 60)⟩⟩,⟨⟨⟨Z141,Z4655,Z141,Z141⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5461 u120 120),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1895 u53 53),Z6719,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2961 121),(R Z7453 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4831,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1191,(R Z5606 u60 60),Z1191,Z1191⟩,⟨Z2055,Z6849,Z2055,Z2055⟩,⟨Z3469,Z7615,Z3469,Z3469⟩⟩,⟨⟨Z555,Z5031,Z555,Z555⟩,⟨Z1427,(R Z5765 u120 120),Z1427,Z1427⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6994 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z4019,Z7773,Z4019,Z4019⟩⟩,⟨⟨Z771,(R Z5338 u60 60),Z771,Z771⟩,⟨(R (R Z1656 u80 80) u94 94),Z6222,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2613,Z7258,Z2613,Z2613⟩,(R Z4374 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4451,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z5375,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z6406,Z1726,Z1726⟩,⟨(R u117 Z2749 117),(R Z7298 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z247,Z4769,Z247,Z247⟩,⟨(R u117 Z1064 117),(R Z5500 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,(R Z6769 u28 28),Z1951,Z1951⟩,⟨(R u126 Z3201 126),Z7494,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4861,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1265 121),(R Z5653 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6905,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3547,(R Z7692 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z629,Z5230,Z629,Z629⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5835 u60 60) u120 120),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7027,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z4095,Z7836,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4495 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z5409 u120 120),Z897,Z897⟩,⟨(R Z1764 u100 100),Z6522,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2815 126),(R Z7359 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,Z4791,Z296,Z296⟩,⟨Z1118,Z5532,Z1118,Z1118⟩,⟨(R u7 Z1986 7),Z6797,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3327,Z7536,Z3327,Z3327⟩⟩,⟨⟨(R u74 Z481 74),(R (R Z4901 u60 60) u120 120),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u74 Z1322 74),(R Z5687 u100 100),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R Z6936 u28 28) u80 80),(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3665,(R Z7736 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5263,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1564,(R Z5990 u28 28),Z1564,Z1564⟩,⟨Z2497,(R Z7196 u80 80),Z2497,Z2497⟩,Z4235⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4578 u120 120),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z942 u20 20),(R Z5440 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,Z6630,Z1822,Z1822⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7422 u80 80),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z326 71),Z4813,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5575 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6831,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3385,(R Z7591 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u43 Z503 43),Z4971,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1388,(R Z5730 u60 60),Z1388,Z1388⟩,⟨Z2287,Z6975,Z2287,Z2287⟩,⟨Z3955,(R Z7755 u28 28),Z3955,Z3955⟩⟩,⟨⟨(R u71 Z742 71),(R Z5304 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u127 127),Z6074,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7240,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4319⟩⟩,⟨⟨⟨Z163,Z4674,Z163,Z163⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5467,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1902,Z6725,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7457 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4836 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),(R Z5614 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2078 u100 100),Z6856,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3475,Z7636,Z3475,Z3475⟩⟩,⟨⟨(R u74 Z576 74),(R Z5040 u60 60),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u84 Z1431 84),(R Z5771 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6998 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z4026,Z7787,Z4026,Z4026⟩⟩,⟨⟨Z777,(R Z5349 u120 120),Z777,Z777⟩,⟨(R u1 Z1666 1),(R (R Z6310 u28 28) u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),Z7262,(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4463 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z5380 u60 60),Z859,Z859⟩,⟨Z1743,Z6430,Z1743,Z1743⟩,⟨(R u117 Z2757 117),Z7337,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z270,Z4774,Z270,Z270⟩,⟨Z1077,Z5511,Z1077,Z1077⟩,⟨Z1962,(R Z6779 u80 80),Z1962,Z1962⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7512 u28 28),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4866 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R Z5658 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z6910,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3610,Z7699,Z3610,Z3610⟩⟩,⟨⟨Z638,(R Z5244 u120 120),Z638,Z638⟩,⟨Z1490,(R Z5844 u120 120),Z1490,Z1490⟩,⟨Z2454,(R Z7173 u80 80),Z2454,Z2454⟩,(R Z4115 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4507 u60 60) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z5421,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u43 Z1773 43),(R Z6546 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u63 Z2830 63),Z7367,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4796 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),Z5544,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),Z6802,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3353,Z7547,Z3353,Z3353⟩⟩,⟨⟨(R u74 Z485 74),(R Z4940 u100 100),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1358,(R Z5693 u100 100),Z1358,Z1358⟩,⟨Z2242,(R Z6941 u80 80),Z2242,Z2242⟩,⟨Z3690,(R Z7741 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5271,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1574,Z6006,Z1574,Z1574⟩,⟨(R (R Z2504 u80 80) u110 110),Z7203,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4624,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),(R Z5447 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1829,Z6658,Z1829,Z1829⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R Z7444 u28 28) u80 80),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z330 71),Z4820,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5588 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2038,(R Z6840 u28 28),Z2038,Z2038⟩,⟨Z3422,(R Z7596 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z540,Z4985,Z540,Z540⟩,⟨Z1392,Z5738,Z1392,Z1392⟩,⟨(R (R Z2292 u100 100) u107 107),Z6981,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3992,(R Z7760 u28 28),Z3992,Z3992⟩⟩,⟨⟨(R u71 Z749 71),Z5317,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6174 u80 80),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7249 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4342⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4685 u60 60),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5481,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u117 Z1911 117),Z6750,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z3046 121),(R Z7463 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4842 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),Z5627,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6860,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3498,(R Z7646 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u74 Z587 74),(R Z5196 u100 100),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R u84 Z1435 84),(R Z5777 u60 60),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2347 u125 125),Z7003,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R Z4038 u120 120),Z7798,(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩,⟨⟨Z782,(R Z5355 u100 100),Z782,Z782⟩,⟨(R u65 Z1694 65),(R Z6338 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2645 116),Z7269,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4412 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4426,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z5361 u60 60) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z6370,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2694 116),Z7278,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4722 u60 60) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u53 53),Z5488,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1928,Z6757,Z1928,Z1928⟩,⟨(R u116 Z3105 116),(R Z7474 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z386 u80 80),Z4849,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1232 u120 120),(R Z5635 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2115 121),Z6874,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3506,Z7654,Z3506,Z3506⟩⟩,⟨⟨Z609,(R Z5210 u100 100),Z609,Z609⟩,⟨(R u84 Z1440 84),Z5818,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z7016,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z4055,Z7812,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4483 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z5397,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,Z6482,Z1757,Z1757⟩,⟨(R (R u117 Z2767 117) u125 125),Z7350,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z289,(R Z4781 u120 120),Z289,Z289⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5519 u60 60),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z1972 u110 110),(R Z6785 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3303 126),(R Z7524 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u74 Z472 74),(R Z4881 u60 60),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1282,(R (R Z5669 u100 100) u120 120),Z1282,Z1282⟩,⟨(R Z2183 u110 110),Z6920,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3644,Z7715,Z3644,Z3644⟩⟩,⟨⟨Z649,(R Z5251 u100 100),Z649,Z649⟩,⟨Z1553,(R (R Z5866 u60 60) u120 120),Z1553,Z1553⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7183,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4546 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,(R Z5429 u60 60),Z909,Z909⟩,⟨(R (R Z1813 u100 100) u107 107),Z6570,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2863 117),Z7396,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4803,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5563 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z6813,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3373,Z7561,Z3373,Z3373⟩⟩,⟨⟨(R u74 Z490 74),Z4953,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1373,Z5709,Z1373,Z1373⟩,⟨(R u43 Z2249 43),Z6952,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3823,(R Z7747 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z714 7),Z5286,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,(R Z6042 u80 80),Z1585,Z1585⟩,⟨(R u121 Z2535 121),Z7211,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4295⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4644 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5454,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1871,Z6698,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R (R Z7449 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4827,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5598,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R Z6845 u28 28),Z2052,Z2052⟩,⟨Z3443,Z7608,Z3443,Z3443⟩⟩,⟨⟨Z546,(R Z5018 u120 120),Z546,Z546⟩,⟨Z1424,Z5761,Z1424,Z1424⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6989,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨(R Z4004 u100 100),Z7769,(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩,⟨⟨Z764,(R Z5325 u60 60),Z764,Z764⟩,⟨(R (R Z1653 u80 80) u94 94),Z6198,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2598 116),(R Z7254 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4363 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4440,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z5370 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1718,Z6386,Z1718,Z1718⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z7294 u80 80),(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4743,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1058 117),Z5494,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6764 u80 80),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z3117 116),(R Z7482 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4856 u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u57 Z1244 57),(R Z5641 u60 60),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),(R Z6902 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3524,(R Z7688 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z625,(R Z5220 u60 60),Z625,Z625⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5825 u120 120),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2431,Z7021,Z2431,Z2431⟩,⟨Z4079,Z7826,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4490 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z5403,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1761 u100 100),Z6506,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7356 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z293,(R Z4787 u100 100),Z293,Z293⟩,⟨Z1108,(R Z5527 u100 100),Z1108,Z1108⟩,⟨Z1977,Z6794,Z1977,Z1977⟩,⟨Z3319,Z7531,Z3319,Z3319⟩⟩,⟨⟨(R u74 Z478 74),(R Z4891 u120 120),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z5682 u100 100),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2198 43),Z6929,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3651,(R Z7733 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z654,(R (R Z5256 u60 60) u100 100),Z654,Z654⟩,⟨(R u63 Z1560 63),Z5974,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2485,(R Z7193 u80 80),Z2485,Z2485⟩,Z4210⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4562,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z938 u20 20),Z5436,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1817 u107 107),Z6614,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7414 u80 80),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z322 71),Z4808,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5569 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3380,(R Z7588 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z496,Z4961,Z496,Z496⟩,⟨Z1381,(R Z5715 u60 60),Z1381,Z1381⟩,⟨Z2280,Z6968,Z2280,Z2280⟩,⟨Z3895,(R Z7751 u28 28),Z3895,Z3895⟩⟩,⟨⟨(R u7 Z722 7),Z5293,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1601 u127 127),(R Z6062 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7223,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z4307 u60 60)⟩⟩,⟨⟨⟨Z156,(R Z4663 u120 120),Z156,Z156⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5462 u60 60),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1897 u53 53),Z6720,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2962 121),(R Z7454 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4832,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,Z5610,Z1197,Z1197⟩,⟨Z2058,Z6851,Z2058,Z2058⟩,⟨Z3470,Z7623,Z3470,Z3470⟩⟩,⟨⟨Z564,(R Z5033 u120 120),Z564,Z564⟩,⟨(R u84 Z1428 84),(R Z5766 u60 60),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2334,(R Z6995 u28 28),Z2334,Z2334⟩,⟨Z4020,Z7777,Z4020,Z4020⟩⟩,⟨⟨Z772,(R Z5340 u100 100),Z772,Z772⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6294 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2626,Z7259,Z2626,Z2626⟩,(R Z4376 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4458 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5376,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,(R Z6410 u28 28),Z1729,Z1729⟩,⟨(R u117 Z2751 117),(R Z7322 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z267,Z4770,Z267,Z267⟩,⟨(R u117 Z1067 117),(R Z5501 u60 60),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,Z6770,Z1954,Z1954⟩,⟨(R u126 Z3204 126),(R Z7502 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4862,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z5655 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z6906,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3548,(R Z7693 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z631,(R Z5233 u60 60),Z631,Z631⟩,⟨Z1484,Z5838,Z1484,Z1484⟩,⟨(R Z2451 u127 127),Z7028,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z4103,Z7843,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4496 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,(R Z5410 u60 60),Z899,Z899⟩,⟨Z1765,Z6530,Z1765,Z1765⟩,⟨(R u126 Z2816 126),Z7362,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z297,Z4792,Z297,Z297⟩,⟨Z1121,(R Z5539 u120 120),Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z6798,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3328,Z7539,Z3328,Z3328⟩⟩,⟨⟨(R u74 Z482 74),(R Z4925 u100 100),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u74 Z1328 74),(R Z5688 u100 100),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),(R Z6937 u80 80),(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,⟨Z3666,(R Z7737 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R Z5266 u60 60),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1566 63),Z5994,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2501 u110 110),(R Z7197 u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4583 u60 60),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z943,(R Z5441 u60 60),Z943,Z943⟩,⟨Z1823,Z6634,Z1823,Z1823⟩,⟨(R u57 Z2945 57),(R (R Z7424 u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4814 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z5579 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z6832,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3386,(R Z7592 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z514,(R Z4977 u60 60),Z514,Z514⟩,⟨Z1389,Z5732,Z1389,Z1389⟩,⟨(R (R Z2289 u100 100) u107 107),Z6976,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z3967 u60 60),(R Z7756 u28 28),(R Z3967 u60 60),(R Z3967 u60 60)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5305 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1605 u127 127),Z6082,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7241,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4320⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4675,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5468,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u117 Z1903 117),Z6726,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7458 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4838 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1206,(R Z5615 u60 60),Z1206,Z1206⟩,⟨(R (R Z2079 u100 100) u120 120),Z6857,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3488,Z7639,Z3488,Z3488⟩⟩,⟨⟨Z581,(R Z5045 u60 60),Z581,Z581⟩,⟨Z1432,(R Z5772 u60 60),Z1432,Z1432⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7000 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z4028,Z7788,Z4028,Z4028⟩⟩,⟨⟨Z779,(R Z5350 u60 60),Z779,Z779⟩,⟨(R u1 Z1672 1),(R Z6318 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2640 116),Z7265,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4470 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z5391,Z864,Z864⟩,⟨Z1744,Z6434,Z1744,Z1744⟩,⟨(R u117 Z2758 117),Z7338,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z271,Z4776,Z271,Z271⟩,⟨Z1079,Z5513,Z1079,Z1079⟩,⟨Z1963,(R Z6780 u80 80),Z1963,Z1963⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7513,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z431 65),Z4876,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5660 u100 100) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,Z6911,Z2164,Z2164⟩,⟨Z3613,Z7701,Z3613,Z3613⟩⟩,⟨⟨Z641,(R Z5245 u60 60),Z641,Z641⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5850 u60 60) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2459,Z7175,Z2459,Z2459⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),Z5424,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u43 Z1779 43),(R Z6550 u28 28),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2832,Z7378,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z308 7),(R Z4797 u60 60),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1127 u94 94),Z5545,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),(R Z6808 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3355,Z7548,Z3355,Z3355⟩⟩,⟨⟨(R u74 Z486 74),Z4944,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z5695 u100 100) u120 120),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u43 Z2243 43),(R Z6942 u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3691,(R Z7742 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z705,Z5272,Z705,Z705⟩,⟨Z1580,Z6010,Z1580,Z1580⟩,⟨(R (R Z2506 u80 80) u110 110),Z7204,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4628,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),(R Z5448 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1831,Z6670,Z1831,Z1831⟩,⟨(R u121 Z2949 121),(R (R Z7445 u28 28) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4821,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5592 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,(R Z6841 u28 28),Z2041,Z2041⟩,⟨Z3425,Z7601,Z3425,Z3425⟩⟩,⟨⟨(R Z541 u107 107),(R Z4989 u60 60),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1393,(R Z5740 u120 120),Z1393,Z1393⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6982 u28 28),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3995,(R Z7762 u28 28),Z3995,Z3995⟩⟩,⟨⟨(R u71 Z751 71),Z5319,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6178,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7250 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4343⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4687 u60 60),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1017 84),Z5482,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 Z1914 117),Z6753,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3048 121),(R Z7465 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4843 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1219 84),(R Z5629 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2083,Z6864,Z2083,Z2083⟩,⟨Z3500,(R Z7647 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u74 Z588 74),Z5200,(R u74 Z588 74),(R u74 Z588 74)⟩,⟨Z1436,(R Z5780 u120 120),Z1436,Z1436⟩,⟨Z2401,Z7004,Z2401,Z2401⟩,⟨(R Z4040 u120 120),Z7799,(R Z4040 u120 120),(R Z4040 u120 120)⟩⟩,⟨⟨Z783,(R Z5356 u100 100),Z783,Z783⟩,⟨(R u65 Z1695 65),Z6350,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2646 116),Z7272,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4415 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4427,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5363,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z6374,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7283,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4723 u60 60) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1053 117),Z5489,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1931,Z6759,Z1931,Z1931⟩,⟨(R u116 Z3106 116),(R Z7478 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z387,Z4851,Z387,Z387⟩,⟨Z1235,(R Z5636 u60 60),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z6875,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3517,Z7657,Z3517,Z3517⟩⟩,⟨⟨Z620,Z5214,Z620,Z620⟩,⟨Z1443,(R Z5820 u120 120),Z1443,Z1443⟩,⟨(R u63 (R u43 Z2418 43) 63),Z7017,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z4067,Z7818,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4486 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),Z5398,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1758,(R Z6494 u28 28),Z1758,Z1758⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7353 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z290,(R Z4782 u60 60),Z290,Z290⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5521 u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1974 u110 110),(R Z6786 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3306 126),(R Z7526 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u74 Z473 74),Z4883,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1288,(R (R Z5670 u60 60) u100 100),Z1288,Z1288⟩,⟨(R u43 Z2191 43),(R Z6922 u28 28),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3645,Z7723,Z3645,Z3645⟩⟩,⟨⟨Z650,(R Z5252 u100 100),Z650,Z650⟩,⟨Z1554,Z5954,Z1554,Z1554⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7189 u80 80),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4205 u100 100)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4547 u60 60),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z910,(R Z5431 u100 100),Z910,Z910⟩,⟨(R Z1814 u100 100),Z6586,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2864 117),(R (R Z7401 u28 28) u80 80),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4805,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5564 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z6814,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3375,(R Z7568 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u74 Z491 74),(R Z4954 u100 100),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1374,Z5710,Z1374,Z1374⟩,⟨(R u43 Z2251 43),Z6955,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3854,(R Z7748 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z716 7),Z5287,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,Z6046,Z1590,Z1590⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7217 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4296⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4650,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z5456,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1893,Z6714,Z1893,Z1893⟩,⟨(R u121 Z2956 121),(R (R Z7450 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4828,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5602,Z1182,Z1182⟩,⟨Z2053,(R Z6847 u28 28),Z2053,Z2053⟩,⟨Z3445,Z7613,Z3445,Z3445⟩⟩,⟨⟨Z551,(R Z5019 u60 60),Z551,Z551⟩,⟨(R u84 Z1425 84),Z5762,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6992 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z4006,Z7771,Z4006,Z4006⟩⟩,⟨⟨Z768,(R Z5328 u100 100),Z768,Z768⟩,⟨(R Z1654 u94 94),Z6206,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2602 116),(R Z7256 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4364 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5371 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,Z6390,Z1723,Z1723⟩,⟨(R u117 Z2746 117),(R Z7295 u80 80),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4745,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R Z5496 u120 120),Z1060,Z1060⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6765,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3120,(R Z7483 u80 80),Z3120,Z3120⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4857 u60 60),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1245 57),(R Z5645 u60 60),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2131 u107 107),Z6903,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3545,(R Z7689 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z626,Z5222,Z626,Z626⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5826 u60 60),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7024,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z4091,Z7827,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4491 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R Z5405 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1762 u100 100),Z6514,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7357 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z294,Z4788,Z294,Z294⟩,⟨Z1112,(R (R Z5529 u100 100) u120 120),Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z6795,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3321,Z7534,Z3321,Z3321⟩⟩,⟨⟨(R u74 Z479 74),(R Z4892 u60 60),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5684 u100 100) u120 120),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2202 43),Z6931,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3661,(R Z7734 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z5260,(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R Z673 u10 10) u30 30) u142 142)⟩,⟨(R u63 Z1562 63),Z5978,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2486,(R Z7194 u80 80),Z2486,Z2486⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4566,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),Z5437,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,Z6618,Z1819,Z1819⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7416 u80 80),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4810 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5570 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6824,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3382,(R Z7589 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u43 Z497 43),(R Z4964 u60 60),(R u43 Z497 43),(R u43 Z497 43)⟩,⟨Z1384,Z5725,Z1384,Z1384⟩,⟨Z2281,(R Z6972 u28 28),Z2281,Z2281⟩,⟨Z3923,(R Z7753 u28 28),Z3923,Z3923⟩⟩,⟨⟨(R u7 Z723 7),(R Z5296 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1602 u127 127),Z6066,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2547 121),Z7227,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4308 u60 60)⟩⟩,⟨⟨⟨Z159,(R Z4666 u60 60),Z159,Z159⟩,⟨(R u84 Z1008 84),Z5465,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1899,(R Z6721 u28 28),Z1899,Z1899⟩,⟨(R u121 Z2963 121),(R Z7455 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4833,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1202,Z5611,Z1202,Z1202⟩,⟨Z2071,Z6852,Z2071,Z2071⟩,⟨Z3471,Z7627,Z3471,Z3471⟩⟩,⟨⟨(R u74 Z574 74),(R Z5034 u60 60),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1429 84),Z5768,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2336,(R Z6996 u28 28),Z2336,Z2336⟩,⟨Z4022,Z7778,Z4022,Z4022⟩⟩,⟨⟨Z773,Z5344,Z773,Z773⟩,⟨Z1659,(R Z6298 u80 80),Z1659,Z1659⟩,⟨Z2632,Z7260,Z2632,Z2632⟩,Z4379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4459 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z5377,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,Z6418,Z1734,Z1734⟩,⟨(R u117 Z2752 117),(R Z7333 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z268,(R Z4772 u100 100),Z268,Z268⟩,⟨Z1070,(R (R Z5506 u60 60) u120 120),Z1070,Z1070⟩,⟨Z1957,Z6772,Z1957,Z1957⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7505,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4863,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5656 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2160 u10 10) u58 58) u170 170),Z6908,(R (R (R Z2160 u10 10) u58 58) u170 170),(R (R (R Z2160 u10 10) u58 58) u170 170)⟩,⟨Z3550,(R Z7694 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z632,(R Z5235 u100 100),Z632,Z632⟩,⟨Z1485,(R Z5840 u120 120),Z1485,Z1485⟩,⟨(R (R Z2452 u107 107) u127 127),Z7031,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z4502 u100 100) u120 120),Z35,Z35⟩,⟨(R u84 Z901 84),(R (R Z5415 u60 60) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u43 Z1770 43),(R Z6538 u28 28),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u126 Z2818 126),Z7365,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,Z4793,Z298,Z298⟩,⟨(R Z1123 u94 94),(R Z5540 u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),Z6799,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,Z7541,Z3351,Z3351⟩⟩,⟨⟨(R u74 Z483 74),Z4929,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R Z1336 u94 94),(R (R Z5690 u100 100) u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),(R Z6939 u80 80),(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,⟨Z3670,(R Z7738 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z5269,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1569 63),Z5998,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7198 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,(R Z4245 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4584 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z944 84),(R Z5443 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1825,Z6638,Z1825,Z1825⟩,⟨(R u57 Z2946 57),(R Z7431 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4815,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z5584 u60 60) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z6835,Z2030,Z2030⟩,⟨Z3388,(R Z7593 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z522,(R Z4979 u100 100),Z522,Z522⟩,⟨Z1390,Z5733,Z1390,Z1390⟩,⟨(R (R Z2290 u100 100) u107 107),Z6978,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3976,(R Z7758 u28 28),Z3976,Z3976⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5310 u60 60) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z6086,Z1606,Z1606⟩,⟨Z2560,Z7244,Z2560,Z2560⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4676,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5470 u120 120),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u117 Z1905 117),Z6727,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7460 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4839 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),Z5625,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2080 u120 120),Z6858,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3489,(R Z7644 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z582,(R Z5049 u60 60),Z582,Z582⟩,⟨Z1433,Z5774,Z1433,Z1433⟩,⟨(R (R Z2345 u110 110) u125 125),Z7001,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z4030,Z7791,Z4030,Z4030⟩⟩,⟨⟨Z780,(R Z5352 u100 100),Z780,Z780⟩,⟨(R u65 Z1689 65),(R Z6322 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2642 116),Z7267,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4471 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z5392,Z873,Z873⟩,⟨Z1746,Z6438,Z1746,Z1746⟩,⟨(R u117 Z2761 117),Z7339,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z285,Z4777,Z285,Z285⟩,⟨Z1082,Z5514,Z1082,Z1082⟩,⟨Z1966,(R Z6782 u80 80),Z1966,Z1966⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z7515,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u74 Z467 74),Z4877,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u121 Z1277 121),(R (R Z5661 u60 60) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u74 Z2166 74),Z6912,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3633,Z7708,Z3633,Z3633⟩⟩,⟨⟨Z644,(R Z5247 u100 100),Z644,Z644⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5854 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2461,(R Z7178 u28 28),Z2461,Z2461⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4535,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z5425,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u43 Z1782 43),(R Z6554 u28 28),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u63 Z2833 63),Z7383,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4799,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1128 u94 94),(R Z5549 u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),Z6809,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3357,Z7549,Z3357,Z3357⟩⟩,⟨⟨(R u74 Z487 74),(R Z4949 u120 120),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z5696 u60 60) u100 100),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u43 Z2244 43),(R Z6945 u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3692,(R Z7743 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u7 Z707 7),(R Z5274 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1581,Z6014,Z1581,Z1581⟩,⟨Z2507,(R Z7205 u28 28),Z2507,Z2507⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4631,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R Z5449 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1833,Z6674,Z1833,Z1833⟩,⟨(R u121 Z2951 121),(R (R Z7446 u28 28) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4823 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5593 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,(R Z6842 u28 28),Z2042,Z2042⟩,⟨Z3427,Z7602,Z3427,Z3427⟩⟩,⟨⟨(R Z543 u107 107),(R Z4992 u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1421,(R Z5741 u60 60),Z1421,Z1421⟩,⟨(R Z2294 u100 100),Z6983,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3996,(R Z7763 u28 28),Z3996,Z3996⟩⟩,⟨⟨(R Z754 u80 80),Z5321,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6182,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7251 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4688 u60 60),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1023,Z5483,Z1023,Z1023⟩,⟨Z1919,(R Z6754 u28 28),Z1919,Z1919⟩,⟨(R u121 Z3059 121),(R Z7469 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4844 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R Z5630 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6865,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3501,(R Z7648 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z592,(R Z5206 u60 60),Z592,Z592⟩,⟨(R u84 Z1437 84),(R Z5781 u60 60),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u43 Z2402 43),Z7005,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨(R Z4041 u60 60),Z7800,(R Z4041 u60 60),(R Z4041 u60 60)⟩⟩,⟨⟨Z784,(R Z5357 u100 100),Z784,Z784⟩,⟨(R u65 Z1698 65),Z6358,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2647 116),Z7273,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4416 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37176 ok37176)
